module
public import OAI.NumberTheory.BSD.Cat.Gen.Mark
public import OAI.NumberTheory.BSD.Cat.Gen.Sliver

/-!
# Transfer of coherence using spans

`Span` relates a generator object X to a stage object A by
a mono into M(X) and an epi onto A from a common presentation R.
We relate arrows by existence of commuting presentations. This relation
is functional: any equation on generators continues to hold for
related stage arrows. In particular, once we've extended tensor constraints
by naturality from generators, we can transfer all coherence conditions.

In proofs we often rewrite the M(X) endpoint of the span (e.g. split a
tensor there). We record such redescriptions by `Frame`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.GenProof
open Stage Stage.Obj
open scoped AddSeed

variable {S : AddSeed} {C D : Stage}
variable {M : S.Model C} {m : Prop}
variable {X Y X' Y' Z : S.Obj} {A B A' B' T U : C.Obj}

namespace Safe

variable {F : AddFun C D}

theorem surj (h : Safe m F) {f : A ⟶ₒ B} (hf : Function.Surjective f) :
    Function.Surjective (F.map f) :=
  have := h.rex
  F.map_surjective hf

theorem inj (h : Safe m F) (L : Span m M X A) :
    Function.Injective (F.map L.i) := by
  by_cases hm : m
  · exact (F.map_bijective ⟨L.inj, L.total hm⟩).1
  · have := h.more hm; exact F.map_injective L.inj

end Safe

namespace Span

def Rel (L : Span m M X A) (K : Span m M Y B) (f : X ⟶ₚ Y) (a : A ⟶ₒ B) : Prop :=
  ∃ g, Sq L.i K.i g (M.map f) ∧ Sq L.q K.q g a

theorem rel_id (L : Span m M X A) : Rel L L (S.id X) A.id := by
  unfold Rel
  rw [M.map_id]
  exact ⟨L.R.id, Sq.hid _, Sq.hid _⟩

variable {L : Span m M X A} {K : Span m M Y B}
variable {f : X ⟶ₚ Y} {a : A ⟶ₒ B}

theorem Rel.eq {f' : X ⟶ₚ Y} {a' : A ⟶ₒ B}
    (h : Rel L K f a) (k : Rel L K f' a') (e : f = f') :
    a = a' := by
  subst f'
  obtain ⟨g, hi, hq⟩ := h
  obtain ⟨g', hi', hq'⟩ := k
  have t : g = g' := (Hom.cancel_left K.inj).mp (hi.w.trans hi'.w.symm)
  subst g'
  exact (Hom.cancel_right L.surj).mp (hq.w.symm.trans hq'.w)

theorem Rel.comp (h : Rel L K f a)
    {L' : Span m M X' A'} {f' : X' ⟶ₚ X} {a' : A' ⟶ₒ A} (k : Rel L' L f' a') :
    Rel L' K (f ∘ₚ f') (a ∘ₒ a') := by
  obtain ⟨g, hi, hq⟩ := h
  obtain ⟨g', hi', hq'⟩ := k
  unfold Rel
  rw [M.map_comp]
  exact ⟨g ∘ₒ g', hi'.horiz hi, hq'.horiz hq⟩

def Frame (L : Span m M X A) (P : Mark M X T) (j : L.R ⟶ₒ T) : Prop :=
  P.iso.hom ∘ₒ L.i = j

theorem base (L : Span m M X A) : Frame L (Mark.base M X) L.i := rfl

theorem via_frame {P : Mark M X T} {Q : Mark M Y U}
    {j : L.R ⟶ₒ T} {k : K.R ⟶ₒ U}
    (h : Frame L P j) (h' : Frame K Q k)
    {b : T ⟶ₒ U} (hb : Mark.Rel P Q f b)
    (g : L.R ⟶ₒ K.R) (hj : Sq j k g b) (hq : Sq L.q K.q g a) :
    Rel L K f a := by
  unfold Frame at h h'
  subst j k
  exact ⟨g, hj.of_bot hb.sq Q.iso.injective, hq⟩

def ofMark (m : Prop) (P : Mark M X A) : Span m M X A :=
  ⟨A, P.iso.symm.hom, A.id, P.iso.symm.injective, Function.surjective_id,
    fun _ => P.iso.symm.surjective⟩

theorem ofMark_frame (m : Prop) (P : Mark M X A) : Frame (ofMark m P) P A.id :=
  P.iso.hom_symm_comp

variable [S.Tensor] {p : BiAddFun C C C} (b : M.BiExt p)
variable (hp : Safe₂ m p.curry)

def mul (L : Span m M X A) (K : Span m M Y B) : Span m M (X ⊗ₚ Y) (p.obj A B) where
  R := p.obj L.R K.R
  i := (b.tens X Y).symm.hom ∘ₒ p.map L.i K.i
  q := p.map L.q K.q
  inj := by
    rw [← p.left_comp_right]
    exact (b.tens X Y).symm.injective.comp
      (((hp.left _).inj K).comp ((hp.right _).inj L))
  surj := by
    rw [← p.left_comp_right]
    exact ((hp.left _).surj K.surj).comp ((hp.right _).surj L.surj)
  total t := by
    rw [← p.left_comp_right]
    exact (b.tens X Y).symm.surjective.comp
      (((hp.left _).surj (K.total t)).comp ((hp.right _).surj (L.total t)))

theorem Frame.mul {P : Mark M X T} {Q : Mark M Y U}
    {j : L.R ⟶ₒ T} {k : K.R ⟶ₒ U}
    (h : Frame L P j) (h' : Frame K Q k) :
    Frame (Span.mul b hp L K) (Mark.mul b P Q) (p.map j k) := by
  unfold Frame at *
  rw [Mark.mul_hom]
  change (_ ∘ₒ _) ∘ₒ (b.tens X Y).symm.hom ∘ₒ p.map L.i K.i = _
  rw [Hom.assoc, ← Hom.assoc (b.tens X Y).hom, Iso.hom_symm_comp,
    Hom.id_comp, ← p.map_comp, h, h']

theorem Rel.tens (h : Rel L K f a)
    {L' : Span m M X' A'} {K' : Span m M Y' B'}
    {f' : X' ⟶ₚ Y'} {a' : A' ⟶ₒ B'} (h' : Rel L' K' f' a') :
    Rel (mul b hp L L') (mul b hp K K') (f ⊗ₘₚ f') (p.map a a') := by
  obtain ⟨g, hi, hq⟩ := h
  obtain ⟨g', hi', hq'⟩ := h'
  exact via_frame (L.base.mul b hp L'.base) (K.base.mul b hp K'.base)
    ((Mark.rel M f).tens b (Mark.rel M f')) (p.map g g')
    (p.map_sq hi hi') (p.map_sq hq hq')

/-! ## Compatibility across spans for constraints -/

theorem rel_assoc (a : ∀ A B T, Assoc.Cell p A B T) (ha : Assoc.Natural₃ a)
    (L : Span m M X A) (K : Span m M Y B) (N : Span m M Z T)
    (hc : p.map (M.obj X).id (b.tens Y Z).hom ∘ₒ (b.tens X (Y ⊗ₚ Z)).hom ∘ₒ
      M.map (S.associator X Y Z).hom =
      (a (M.obj X) (M.obj Y) (M.obj Z)).hom ∘ₒ p.map (b.tens X Y).hom (M.obj Z).id ∘ₒ
        (b.tens (X ⊗ₚ Y) Z).hom) :
    Rel (mul b hp (mul b hp L K) N) (mul b hp L (mul b hp K N))
      (S.associator X Y Z).hom (a A B T).hom := by
  have e : Mark.Rel (Mark.mul b (Mark.leafPair b X Y) (Mark.base M Z))
      (Mark.mul b (Mark.base M X) (Mark.leafPair b Y Z))
      (S.associator X Y Z).hom (a (M.obj X) (M.obj Y) (M.obj Z)).hom := by
    rw [Mark.Rel, Mark.mul_hom, Mark.leafPair_hom, Mark.mul_hom, Mark.leafPair_hom]
    exact ⟨hc⟩
  exact via_frame ((L.base.mul b hp K.base).mul b hp N.base)
    (L.base.mul b hp (K.base.mul b hp N.base)) e
    (a L.R K.R N.R).hom ⟨(ha L.i K.i N.i).symm⟩ ⟨(ha L.q K.q N.q).symm⟩

theorem rel_braid (a : ∀ A B, p.obj A B ≅ₒ p.obj B A)
    (ha : ∀ {A A' B B'} (f : A ⟶ₒ A') (g : B ⟶ₒ B'),
      (a A' B').hom ∘ₒ p.map f g = p.map g f ∘ₒ (a A B).hom)
    (L : Span m M X A) (K : Span m M Y B)
    (hc : (b.tens Y X).hom ∘ₒ M.map (S.braid X Y).hom =
      (a (M.obj X) (M.obj Y)).hom ∘ₒ (b.tens X Y).hom) :
    Rel (mul b hp L K) (mul b hp K L) (S.braid X Y).hom (a A B).hom := by
  have e : Mark.Rel (Mark.leafPair b X Y) (Mark.leafPair b Y X)
      (S.braid X Y).hom (a (M.obj X) (M.obj Y)).hom := by
    rw [Mark.Rel, Mark.leafPair_hom, Mark.leafPair_hom]
    exact ⟨hc⟩
  exact via_frame (L.base.mul b hp K.base) (K.base.mul b hp L.base) e
    (a L.R K.R).hom ⟨(ha L.i K.i).symm⟩ ⟨(ha L.q K.q).symm⟩

variable (u : Mark M S.unit U)

theorem rel_unitLeft (a : ∀ A, p.obj U A ≅ₒ A)
    (ha : ∀ {A A'} (f : A ⟶ₒ A'),
      (a A').hom ∘ₒ p.map U.id f = f ∘ₒ (a A).hom)
    (L : Span m M X A)
    (hc : M.map (S.unitLeft X).hom =
      (a (M.obj X)).hom ∘ₒ p.map u.iso.hom (M.obj X).id ∘ₒ (b.tens S.unit X).hom) :
    Rel (mul b hp (ofMark m u) L) L (S.unitLeft X).hom (a A).hom :=
  via_frame (Frame.mul b hp (ofMark_frame m u) L.base) L.base
    (b := (a (M.obj X)).hom) ⟨hc⟩
    (a L.R).hom ⟨(ha L.i).symm⟩ ⟨(ha L.q).symm⟩

theorem rel_unitRight (a : ∀ A, p.obj A U ≅ₒ A)
    (ha : ∀ {A A'} (f : A ⟶ₒ A'),
      (a A').hom ∘ₒ p.map f U.id = f ∘ₒ (a A).hom)
    (L : Span m M X A)
    (hc : M.map (S.unitRight X).hom =
      (a (M.obj X)).hom ∘ₒ p.map (M.obj X).id u.iso.hom ∘ₒ (b.tens X S.unit).hom) :
    Rel (mul b hp L (ofMark m u)) L (S.unitRight X).hom (a A).hom :=
  via_frame (Frame.mul b hp L.base (ofMark_frame m u)) L.base
    (b := (a (M.obj X)).hom) ⟨hc⟩
    (a L.R).hom ⟨(ha L.i).symm⟩ ⟨(ha L.q).symm⟩

end Span

open Span
variable [S.Tensor] {p : BiAddFun C C C}

/-! ## Transfer the axioms -/

theorem complete_of_constraints [p.RExact] (b : M.BiExt p)
    (d : Dense M) (hp : Safe₂ M.Covers p.curry) (k : b.Constraints) :
    Nonempty b.Complete := by
  let I := ofMark M.Covers (Mark.base M S.unit)
  have assoc := fun {X Y Z : S.Obj} {A B T : C.Obj}
      (L : Span _ M X A) (K : Span _ M Y B) (N : Span _ M Z T) =>
    rel_assoc b hp k.assoc k.assoc_nat L K N (k.assoc_compat X Y Z)
  have braid := fun {X Y : S.Obj} {A B : C.Obj} (L : Span _ M X A) (K : Span _ M Y B) =>
    rel_braid b hp k.braid k.braid_nat L K (k.braid_compat X Y)
  refine ⟨{
    toConstraints := k
    pentagon := ?_
    triangle := ?_
    symmetry := ?_
    hexagon := ?_
    rexact := fun X => (p.left X).map_rexact }⟩
  · intro W X Y Z
    obtain ⟨w, ⟨t⟩⟩ := exists_span d W
    obtain ⟨x, ⟨l⟩⟩ := exists_span d X
    obtain ⟨y, ⟨s⟩⟩ := exists_span d Y
    obtain ⟨z, ⟨r⟩⟩ := exists_span d Z
    exact Rel.eq
      ((t.rel_id.tens b hp (assoc l s r)).comp
        ((assoc t (mul b hp l s) r).comp ((assoc t l s).tens b hp r.rel_id)))
      ((assoc t l (mul b hp s r)).comp (assoc (mul b hp t l) s r))
      (AddSeed.Tensor.pentagon w x y z)
  · intro X Y
    obtain ⟨x, ⟨l⟩⟩ := exists_span d X
    obtain ⟨y, ⟨r⟩⟩ := exists_span d Y
    have e₁ := rel_unitLeft b hp (Mark.base M S.unit) k.unitLeft k.unitLeft_nat r (by
      change _ = _ ∘ₒ p.map (M.obj S.unit).id _ ∘ₒ _
      rw [p.map_id]; exact k.unitLeft_compat y)
    have e₂ := rel_unitRight b hp (Mark.base M S.unit) k.unitRight k.unitRight_nat l (by
      change _ = _ ∘ₒ p.map _ (M.obj S.unit).id ∘ₒ _
      rw [p.map_id]; exact k.unitRight_compat x)
    exact Rel.eq ((l.rel_id.tens b hp e₁).comp (assoc l I r)) (e₂.tens b hp r.rel_id)
      (AddSeed.Tensor.triangle x y)
  · intro X Y
    obtain ⟨x, ⟨l⟩⟩ := exists_span d X
    obtain ⟨y, ⟨r⟩⟩ := exists_span d Y
    exact Rel.eq ((braid r l).comp (braid l r)) (mul b hp l r).rel_id
      (AddSeed.Tensor.symmetry x y)
  · intro X Y Z
    obtain ⟨x, ⟨l⟩⟩ := exists_span d X
    obtain ⟨y, ⟨s⟩⟩ := exists_span d Y
    obtain ⟨z, ⟨r⟩⟩ := exists_span d Z
    exact Rel.eq
      ((assoc s r l).comp ((braid l (mul b hp s r)).comp (assoc l s r)))
      ((s.rel_id.tens b hp (braid l r)).comp
        ((assoc s l r).comp ((braid l s).tens b hp r.rel_id)))
      (AddSeed.Tensor.hexagon x y z)

theorem complete [p.RExact] (b : M.BiExt p)
    (h : M.Covers ∨ (M.Generates ∧ p.Exact))
    (hc : (M.Full ∧ M.Covers) ∨ b.Compatible) :
    Nonempty b.Complete := by
  have d : Dense M := h.imp_right And.left
  have hp : Safe₂ M.Covers p.curry := .mkCurry fun n => (h.resolve_left n).2
  obtain ⟨k⟩ := constraints d hp b hc
  exact complete_of_constraints b d hp k

end OAI.NumberTheory.ShaFiniteness.GenProof

namespace OAI.NumberTheory.ShaFiniteness.GenProof
open Stage Stage.Obj
open scoped AddSeed

/-!
## Monoidal extension

We construct comparison isos on generator objects using marks,
extend them, then use span transfer as above to prove coherence.
-/

variable {S : AddSeed} {C D : Stage}
variable {M : S.Model C} {N : S.Model D} {m : Prop}
variable (e : M.Extension N)
variable {X Y Z : S.Obj} {A B T : C.Obj}

namespace Mark

def push (l : Mark M X A) : Mark N X (e.F.obj A) :=
  ⟨(e.link X).iso.symm.trans (e.F.mapIso l.iso)⟩

theorem push_hom (l : Mark M X A) :
    (push e l).iso.hom = e.F.map l.iso.hom ∘ₒ (e.link X).iso.symm.hom := rfl

theorem push_base_hom (X : S.Obj) :
    (push e (base M X)).iso.hom = (e.link X).iso.symm.hom := by
  rw [push_hom, base, Iso.refl_hom, e.F.map_id]
  rfl

variable {l : Mark M X A} {r : Mark M Y B}

theorem Rel.push {f : X ⟶ₚ Y} {a : A ⟶ₒ B} (h : Rel l r f a) :
    Rel (push e l) (push e r) f (e.F.map a) :=
  (e.rel f).sq.vinv.vert (h.sq.map e.F)

theorem Cut.push {U : (M.obj X).Cut} {u : A.Cut} (h : Cut l U u) :
    Cut (push e l) ((e.link X).cut U) (e.F.cut u) := by
  unfold Cut at *
  rw [push_hom, Hom.comp_map, AddFun.Link.cut, Iso.symm_hom_map, ← h,
    AddFun.cut_map_of_injective _ l.iso.injective]

end Mark

namespace Span

variable (he : Safe m e.F)

def push (L : Span m M X A) : Span m N X (e.F.obj A) where
  R := e.F.obj L.R
  i := (e.link X).iso.hom ∘ₒ e.F.map L.i
  q := e.F.map L.q
  inj := (e.link X).iso.injective.comp (he.inj L)
  surj := he.surj L.surj
  total t := (e.link X).iso.surjective.comp (he.surj (L.total t))

theorem Rel.push {L : Span m M X A} {K : Span m M Y B}
    {f : X ⟶ₚ Y} {a : A ⟶ₒ B} (h : Rel L K f a) :
    Rel (push e he L) (push e he K) f (e.F.map a) :=
  let ⟨g, hi, hq⟩ := h
  ⟨e.F.map g, (hi.map e.F).vert (e.rel f).sq, hq.map e.F⟩

set_option backward.isDefEq.respectTransparency false in
theorem Frame.push {L : Span m M X A} {P : Mark M X T} {j : L.R ⟶ₒ T}
    (h : Frame L P j) :
    Frame (push e he L) (Mark.push e P) (e.F.map j) := by
  rw [Frame, Mark.push_hom]
  change (_ ∘ₒ _) ∘ₒ (e.link X).iso.hom ∘ₒ e.F.map L.i = _
  unfold Frame at h
  rw [Hom.assoc, ← Hom.assoc (e.link X).iso.symm.hom, Iso.symm_hom_comp,
    Hom.id_comp, ← e.F.map_comp, h]

end Span

variable [S.Tensor] [C.Tensor] [D.Tensor] [M.Monoidal] [N.Monoidal]

def Mark.unit (M : S.Model C) [M.Monoidal] : Mark M S.unit C.unit :=
  ⟨M.unitIso⟩

structure Comparison where
  tens (A B : C.Obj) : e.F.obj (A ⊗ₒ B) ≅ₒ e.F.obj A ⊗ₒ e.F.obj B
  unit : e.F.obj C.unit ≅ₒ D.unit
  naturality {A A' B B'} (f : A ⟶ₒ A') (g : B ⟶ₒ B') :
    (tens A' B').hom ∘ₒ e.F.map (f ⊗ₕ g) = e.F.map f ⊗ₕ e.F.map g ∘ₒ (tens A B).hom
  tens_rel (X Y : S.Obj) :
    Mark.Rel (Mark.push e (Mark.leafPair M.biExt X Y))
      (Mark.mul N.biExt (Mark.push e (Mark.base M X)) (Mark.push e (Mark.base M Y)))
      (S.id _) (tens (M.obj X) (M.obj Y)).hom
  unit_rel : Mark.Rel (Mark.push e (Mark.unit M)) (Mark.unit N) (S.id _) unit.hom

private theorem leftCut (hc : e.Cyl) (X : S.Obj) (V : (M.obj Y).Cut) :
    (e.link (X ⊗ₚ Y)).cut (M.leftCut X V) = N.leftCut X ((e.link Y).cut V) := by
  rw [← M.map_rightCut_braid, ← N.map_rightCut_braid, ← hc X V]
  rw [AddFun.Link.cut, AddFun.Link.cut]
  have hinj : Function.Injective (M.map (S.braid Y X).hom) :=
    (M.mapIso (S.braid Y X)).injective
  rw [AddFun.cut_map_of_injective _ hinj, (e.rel _).sq.w_map]

open Mark in
theorem comparison_exists (d : Dense M)
    (hp : Safe₂ M.Covers C.biTensor.curry)
    (hq : Safe₂ M.Covers D.biTensor.curry)
    (he : Safe M.Covers e.F)
    (hc : (M.Full ∧ M.Covers) ∨ e.Cyl) :
    Nonempty (Comparison e) := by
  let left := fun X Y => push e (leafPair M.biExt X Y)
  let right := fun X Y => mul N.biExt (push e (base M X)) (push e (base M Y))
  let s := fun X Y => adapt (left X Y) (right X Y) (.refl _)
  have r := fun X Y =>
    show Rel (left X Y) (right X Y) (S.id _) (s X Y).hom from
      rel_adapt _ _ (.refl _)
  have := he.rex
  have hx (Y : S.Obj) :
      Good M (e.F.comp (M.obj Y).tensRight) ((e.F.obj (M.obj Y)).tensRight.comp e.F) (s · Y) := by
    apply good_cases hc (he.comp (hp.right _)) ((hq.right _).comp he)
    · intro X X' f
      exact square (((rel M f).tens M.biExt (base M Y).rel_id).push e)
        (((rel M f).push e).tens N.biExt (push e (base M Y)).rel_id)
        (r X Y) (r X' Y)
        (by rw [S.id_comp, S.comp_id])
    · intro c X U
      have := (hq.right (e.F.obj (M.obj Y))).rex
      rw [AddFun.comp_cut, AddFun.comp_cut]
      exact cut_eq
        (((cut M U).whiskerRight M.biExt (base M Y)).push e)
        (((cut M U).push e).whiskerRight N.biExt (push e (base M Y)))
        (r X Y)
        (by rw [N.map_id, Hom.id_map]; exact c Y U)
  have hy (X : S.Obj) :
      Good M (e.F.comp (M.obj X).tensLeft) ((e.F.obj (M.obj X)).tensLeft.comp e.F) (s X) := by
    apply good_cases hc (he.comp (hp.left _)) ((hq.left _).comp he)
    · intro Y Y' f
      exact square (((base M X).rel_id.tens M.biExt (rel M f)).push e)
        ((push e (base M X)).rel_id.tens N.biExt ((rel M f).push e))
        (r X Y) (r X Y')
        (by rw [S.id_comp, S.comp_id])
    · intro c Y V
      have := (hq.left (e.F.obj (M.obj X))).rex
      rw [AddFun.comp_cut, AddFun.comp_cut]
      exact cut_eq
        (((cut M V).whiskerLeft M.biExt (base M X)).push e)
        (((cut M V).push e).whiskerLeft N.biExt (push e (base M X)))
        (r X Y)
        (by rw [N.map_id, Hom.id_map]; exact leftCut e c X V)

  obtain ⟨t, tx, ty, et⟩ :=
    d.lift₂ (hp.post he) ((hq.preLeft he).preRight he) s hx hy
  refine ⟨{
    tens := t
    unit := adapt (push e (Mark.unit M)) (Mark.unit N) (.refl _)
    naturality := ?_
    tens_rel := fun X Y => by rw [et]; exact r X Y
    unit_rel := rel_adapt _ _ (.refl _) }⟩
  intro A A' B B' f g
  have sx : Sq (t A B).hom (t A' B).hom
      (e.F.map (C.biTensor.map f B.id))
      (D.biTensor.map (e.F.map f) (e.F.obj B).id) :=
    ⟨tx B f⟩
  have sy : Sq (t A' B).hom (t A' B').hom
      (e.F.map (C.biTensor.map A'.id g))
      (D.biTensor.map (e.F.obj A').id (e.F.map g)) :=
    ⟨ty A' g⟩
  have h := sx.horiz sy
  rw [← e.F.map_comp, BiAddFun.map_id_comp, BiAddFun.map_id_comp] at h
  exact h.w

open Span

namespace Span

abbrev unit (m : Prop) (M : S.Model C) [M.Monoidal] := ofMark m (Mark.unit M)

variable (hp : Safe₂ m C.biTensor.curry)
variable (L : Span m M X A) (K : Span m M Y B) (R : Span m M Z T)

abbrev pair := mul M.biExt hp L K

open AddSeed.Model (Monoidal)

theorem assoc :
    Rel (pair hp (pair hp L K) R) (pair hp L (pair hp K R))
      (S.associator X Y Z).hom (A.assoc B T).hom :=
  rel_assoc M.biExt hp Obj.assoc Obj.assoc_nat L K R (Monoidal.assoc X Y Z)

theorem braid :
    Rel (pair hp L K) (pair hp K L) (S.braid X Y).hom (A.braid B).hom :=
  rel_braid M.biExt hp Obj.braid Obj.braid_nat L K (Monoidal.braid X Y)

theorem unitLeft :
    Rel (pair hp (unit m M) L) L (S.unitLeft X).hom A.unitLeft.hom :=
  rel_unitLeft M.biExt hp _ Obj.unitLeft Obj.unitLeft_nat L (Monoidal.unitLeft X)

theorem unitRight :
    Rel (pair hp L (unit m M)) L (S.unitRight X).hom A.unitRight.hom :=
  rel_unitRight M.biExt hp _ Obj.unitRight Obj.unitRight_nat L (Monoidal.unitRight X)

end Span

variable {e}

namespace Comparison
variable (k : Comparison e)

section

variable (hp : Safe₂ m C.biTensor.curry) (hq : Safe₂ m D.biTensor.curry)
variable (he : Safe m e.F)

theorem rel_tens (L : Span m M X A) (K : Span m M Y B) :
    Rel (push e he (pair hp L K))
      (pair hq (push e he L) (push e he K))
      (S.id _) (k.tens A B).hom :=
  via_frame ((L.base.mul M.biExt hp K.base).push e he)
    ((L.base.push e he).mul N.biExt hq (K.base.push e he))
    (k.tens_rel X Y)
    (k.tens L.R K.R).hom
    ⟨(k.naturality L.i K.i).symm⟩ ⟨(k.naturality L.q K.q).symm⟩

theorem rel_unit :
    Rel (push e he (Span.unit m M)) (Span.unit m N) (S.id _) k.unit.hom :=
  have s : Sq (e.F.map C.unit.id) D.unit.id k.unit.hom k.unit.hom := by
    rw [e.F.map_id]
    exact Sq.vid _
  via_frame ((ofMark_frame m (Mark.unit M)).push e he)
    (ofMark_frame m (Mark.unit N)) k.unit_rel k.unit.hom s s

end

variable (d : Dense M) (hp : Safe₂ M.Covers C.biTensor.curry)
variable (hq : Safe₂ M.Covers D.biTensor.curry) (he : Safe M.Covers e.F)

@[implicit_reducible] def monoidal : e.F.Monoidal where
  tens := k.tens
  unit := k.unit
  naturality := k.naturality
  assoc A B T := by
    obtain ⟨_, ⟨L⟩⟩ := exists_span d A
    obtain ⟨_, ⟨K⟩⟩ := exists_span d B
    obtain ⟨_, ⟨R⟩⟩ := exists_span d T
    let l := push e he L
    let n := push e he K
    let r := push e he R
    exact Rel.eq
      ((l.rel_id.tens N.biExt hq (k.rel_tens hp hq he K R)).comp
        ((k.rel_tens hp hq he L (pair hp K R)).comp
          ((Span.assoc hp L K R).push e he)))
      ((Span.assoc hq l n r).comp
        (((k.rel_tens hp hq he L K).tens N.biExt hq r.rel_id).comp
          (k.rel_tens hp hq he (pair hp L K) R)))
      (by simp only [S.id_tens_id, S.id_comp, S.comp_id])
  braid A B := by
    obtain ⟨_, ⟨L⟩⟩ := exists_span d A
    obtain ⟨_, ⟨K⟩⟩ := exists_span d B
    exact Rel.eq
      ((k.rel_tens hp hq he K L).comp ((Span.braid hp L K).push e he))
      ((Span.braid hq (push e he L) (push e he K)).comp (k.rel_tens hp hq he L K))
      (by rw [S.id_comp, S.comp_id])
  unitLeft A := by
    obtain ⟨_, ⟨L⟩⟩ := exists_span d A
    let l := push e he L
    exact Rel.eq
      ((Span.unitLeft hp L).push e he)
      ((Span.unitLeft hq l).comp
        (((k.rel_unit he).tens N.biExt hq l.rel_id).comp
          (k.rel_tens hp hq he (Span.unit _ M) L)))
      (by simp only [S.id_tens_id, S.comp_id])
  unitRight A := by
    obtain ⟨_, ⟨L⟩⟩ := exists_span d A
    let l := push e he L
    exact Rel.eq
      ((Span.unitRight hp L).push e he)
      ((Span.unitRight hq l).comp
        ((l.rel_id.tens N.biExt hq (k.rel_unit he)).comp
          (k.rel_tens hp hq he L (Span.unit _ M))))
      (by simp only [S.id_tens_id, S.comp_id])

theorem done : letI := k.monoidal d hp hq he; e.Monoidal := by
  let := k.monoidal d hp hq he
  refine ⟨?_, fun X Y => ?_⟩
  · have h := k.unit_rel.sq.w
    rw [N.map_id] at h
    exact h.symm
  · have h := (k.tens_rel X Y).sq.w
    rw [N.map_id, Hom.comp_id, Mark.mul_hom, Mark.push_base_hom,
      Mark.push_base_hom, Mark.push_hom, Mark.leafPair_hom] at h
    have h' := congrArg (fun f => D.biTensor.map
      (e.link X).iso.hom (e.link Y).iso.hom ∘ₒ f) h
    rw [← Hom.assoc, ← BiAddFun.map_comp, Iso.hom_symm_comp,
      Iso.hom_symm_comp, BiAddFun.map_id] at h'
    exact h'.symm

end Comparison

theorem Safe₂.tensor (h : ¬m → C.TensorFlat) : Safe₂ m C.biTensor.curry where
  left A := show Safe m A.tensLeft from
    ⟨inferInstance, fun n => by have := h n; infer_instance⟩
  right A := show Safe m A.tensRight from
    ⟨inferInstance, fun n => by have := h n; infer_instance⟩

theorem monoidal_exists (e : M.Extension N) [e.F.RExact]
    (h : M.Covers ∨ (M.Generates ∧ C.TensorFlat ∧ D.TensorFlat ∧ e.F.Exact))
    (hc : (M.Full ∧ M.Covers) ∨ e.Cyl) :
    ∃ _ : e.F.Monoidal, e.Monoidal := by
  have d : Dense M := h.imp_right And.left
  have hp := Safe₂.tensor fun n => (h.resolve_left n).2.1
  have hq := Safe₂.tensor fun n => (h.resolve_left n).2.2.1
  have he : Safe M.Covers e.F := ⟨inferInstance, fun n => (h.resolve_left n).2.2.2⟩
  obtain ⟨k⟩ := comparison_exists e d hp hq he hc
  exact ⟨k.monoidal d hp hq he, k.done d hp hq he⟩

end OAI.NumberTheory.ShaFiniteness.GenProof
