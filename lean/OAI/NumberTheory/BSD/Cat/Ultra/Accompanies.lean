module
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Diagonal transport

`A : P.Accompanies F G` is a natural identification of the
composite of a family of functors `G` and transport `P` with a
limiting functor `F`. It includes admission. On each object it gives
a link `A.app X` for `P`.

* `A.Compat l r b`: compatibility of three links;
  `A.link l r`, `A.right l b` for solving.
* `A.pre`: precomposition.
* `A.mapIso B`: lift a family of natural isomorphisms.
* `A.monoidal`: if transport and family are monoidal,
  the limit has a compatible monoidal structure.
* `P.diag G h` (assuming admission): construct such a limiting functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {C : ι → Stage} {D E : Stage} {P : Transport C D}
variable {F F' : AddFun E D} {G G' : ∀ i, AddFun E (C i)}
variable {X X' : E.Obj} {Y Y' : ∀ i, (C i).Obj} {x x' : D.Obj}
variable (A : P.Accompanies F G)
variable {l : ∀ i, (G i).Link X (Y i)} {r : F.Link X x} {b : P.Link Y x}
variable {l' : ∀ i, (G i).Link X' (Y' i)} {r' : F.Link X' x'} {b' : P.Link Y' x'}

namespace Accompanies

include A in
theorem adm (X : E.Obj) : P.adm (fun i => (G i).obj X) := (A.app X).adm

theorem rel_mapIso (e : X ≅ₒ X') :
    (A.app X).relIso (A.app X') (fun i => (G i).mapIso e) (F.mapIso e) :=
  A.rel_map _

theorem rel_cut [P.Exact] (U : X.Cut) :
    (A.app X).relCut (fun i => (G i).cut U) (F.cut U) :=
  (A.rel_map U.incl).range

section
variable (l r b)

/-- Link compatibility. -/
def Compat : Prop := (A.app X).relIso b (fun i => (l i).iso) r.iso

theorem compat_app (X : E.Obj) :
    A.Compat (fun i => (G i).root X) (F.root X) (A.app X) :=
  (A.app X).rel_refl

/-- Bottom link induced by the left and right links. -/
def link : P.Link Y x :=
  (A.app X).move (fun i => (l i).iso) r.iso

def right : F.Link X x :=
  ⟨(A.app X).mapIso b fun i => (l i).iso⟩

theorem compat_link : A.Compat l r (A.link l r) :=
  (A.app X).rel_move _ _

theorem compat_right : A.Compat l (A.right l b) b :=
  (A.app X).rel_mapIso _ _

end

namespace Compat

variable {A}

theorem rel (h : A.Compat l r b) :
    (A.app X).relIso b (fun i => (l i).iso) r.iso := h

theorem right_unique (h : A.Compat l r b) {s : F.Link X x} (k : A.Compat l s b) :
    r = s :=
  AddFun.Link.ext (h.rel.unique k.rel)

theorem bottom_unique (h : A.Compat l r b) {c : P.Link Y x} (k : A.Compat l r c) :
    b = c :=
  Link.eq_of_epi h.rel.hom k.rel.hom r.iso.surjective

theorem right_eq (h : A.Compat l r b) : A.right l b = r :=
  (A.compat_right l b).right_unique h

theorem link_eq (h : A.Compat l r b) : A.link l r = b :=
  (A.compat_link l r).bottom_unique h

theorem relHom (h : A.Compat l r b) (k : A.Compat l' r' b')
    {f : X ⟶ₒ X'} {g : ∀ i, Y i ⟶ₒ Y' i} {a : x ⟶ₒ x'}
    (hl : ∀ i, (l i).relHom (l' i) f (g i)) (hr : r.relHom r' f a) :
    b.relHom b' g a := by
  apply h.rel.hom.of_comp_surjective r.iso.surjective
  rw [← hr.comm]
  exact (k.rel.hom.comp (A.rel_map f)).congr fun i => (hl i).comm

theorem relIso (h : A.Compat l r b) (k : A.Compat l' r' b')
    {f : X ≅ₒ X'} {g : ∀ i, Y i ≅ₒ Y' i} {a : x ≅ₒ x'}
    (hl : ∀ i, (l i).relIso (l' i) f (g i)) (hr : r.relIso r' f a) :
    b.relIso b' g a :=
  h.relHom k (fun i => (hl i).hom) hr.hom

theorem relCut [P.Exact] (h : A.Compat l r b)
    {U : X.Cut} {V : ∀ i, (Y i).Cut} {u : x.Cut}
    (hl : ∀ i, (l i).relCut U (V i)) (hr : r.relCut U u) :
    b.relCut V u := by
  rw [← hr.eq]
  exact (h.rel.hom.map (A.rel_cut U)).congr fun i => (hl i).eq

theorem map (h : A.Compat l r b) (k : A.Compat l' r' b') (f : X ⟶ₒ X') :
    b.map b' (fun i => (l i).map (l' i) f) = r.map r' f :=
  h.relHom k (fun i => (l i).rel_map _ f) (r.rel_map r' f)

theorem cut [P.Exact] (h : A.Compat l r b) (U : X.Cut) :
    b.cut (fun i => (l i).cut U) = r.cut U :=
  h.relCut (fun i => (l i).rel_cut U) (r.rel_cut U)

theorem relHom_iff (h : A.Compat l r b) (k : A.Compat l' r' b')
    {f : X ⟶ₒ X'} {g : ∀ i, Y i ⟶ₒ Y' i} {a : x ⟶ₒ x'}
    (hl : ∀ i, (l i).relHom (l' i) f (g i)) :
    r.relHom r' f a ↔ b.relHom b' g a := by
  have e := h.relHom k hl (r.rel_map r' f)
  rw [AddFun.Link.relHom, Link.relHom, e.eq]

theorem prod (h : A.Compat l r b) (k : A.Compat l' r' b') :
    A.Compat (fun i => (l i).prod (l' i)) (r.prod r') (b.prod b') := by
  have g := A.compat_link (fun i => (l i).prod (l' i)) (r.prod r')
  rwa [← Link.eq_prod b b'
    (g.relHom h (fun i => (l i).rel_fst _) (r.rel_fst r'))
    (g.relHom k (fun i => (l i).rel_snd _) (r.rel_snd r'))]

theorem pi {κ : Type} [Finite κ]
    {X : κ → E.Obj} {Y : κ → ∀ i, (C i).Obj} {x : κ → D.Obj}
    {l : ∀ j i, (G i).Link (X j) (Y j i)}
    {r : ∀ j, F.Link (X j) (x j)} {b : ∀ j, P.Link (Y j) (x j)}
    (h : ∀ j, A.Compat (l j) (r j) (b j)) :
    A.Compat (fun i => .pi fun j => l j i) (.pi r) (.pi b) := by
  have g := A.compat_link (fun i => .pi fun j => l j i) (.pi r)
  rwa [← Link.eq_pi b (fun j => g.relHom (h j)
    (fun i => AddFun.Link.rel_eval (fun j => l j i) j) (AddFun.Link.rel_eval r j))]

section

variable [P.Exact]
variable {U : X.Cut} {V : ∀ i, (Y i).Cut} {u : x.Cut}

theorem sub [∀ i, (G i).LExact] [F.LExact] (h : A.Compat l r b)
    (hl : ∀ i, (l i).relCut U (V i)) (hr : r.relCut U u) :
    A.Compat (fun i => (l i).sub (hl i)) (r.sub hr) (b.sub (h.relCut hl hr)) := by
  have g := A.compat_link (fun i => (l i).sub (hl i)) (r.sub hr)
  rwa [← b.eq_sub _ (g.relHom h (fun i => (l i).rel_incl (hl i)) (r.rel_incl hr))]

theorem quot [∀ i, (G i).RExact] [F.RExact] (h : A.Compat l r b)
    (hl : ∀ i, (l i).relCut U (V i)) (hr : r.relCut U u) :
    A.Compat (fun i => (l i).quot (hl i)) (r.quot hr) (b.quot (h.relCut hl hr)) := by
  have g := A.compat_link (fun i => (l i).quot (hl i)) (r.quot hr)
  rwa [← b.eq_quot _ (h.relHom g (fun i => (l i).rel_proj (hl i)) (r.rel_proj hr))]

end

end Compat

@[simp] theorem link_root (X : E.Obj) :
    A.link (fun i => (G i).root X) (F.root X) = A.app X :=
  (A.compat_app X).link_eq

@[simp] theorem right_app (X : E.Obj) :
    A.right (fun i => (G i).root X) (A.app X) = F.root X :=
  (A.compat_app X).right_eq

section
variable (l r b)
@[simp] theorem link_right : A.link l (A.right l b) = b := (A.compat_right l b).link_eq
@[simp] theorem right_link : A.right l (A.link l r) = r := (A.compat_link l r).right_eq
end

section

include A

theorem lexact [P.Exact] [∀ i, (G i).LExact] : F.LExact where
  map_lexact {_ _ _ f g} h := by
    have e i := (G i).map_lexact h
    exact ⟨(A.rel_map f).injective fun i => (e i).injective,
      (A.rel_map f).exact (A.rel_map g) fun i => (e i).exact⟩

theorem rexact [P.Exact] [∀ i, (G i).RExact] : F.RExact where
  map_rexact {_ _ _ f g} h := by
    have e i := (G i).map_rexact h
    exact ⟨(A.rel_map f).exact (A.rel_map g) fun i => (e i).exact,
      (A.rel_map g).surjective fun i => (e i).surjective⟩

theorem exact [P.Exact] [∀ i, (G i).Exact] : F.Exact where
  toLExact := A.lexact
  toRExact := A.rexact

theorem vol {u : Ultrafilter ι} (h : P.Limit u) [∀ i, (G i).Vol] : F.Vol where
  vol_obj X := by
    apply tendsto_nhds_unique (h.tendsto_vol (A.app X))
    simpa only [Pi.one_apply, one_mul, AddFun.vol_obj] using
      (tendsto_const_nhds (x := X.vol) (f := (u : Filter ι)))

end

section Pre

variable {S : Stage} (H : AddFun S E)

def pre : P.Accompanies (F.comp H) (fun i => (G i).comp H) where
  app X := A.app (H.obj X)
  rel_map f := A.rel_map (H.map f)

theorem Compat.pre {A : P.Accompanies F G} {H : AddFun S E} {W : S.Obj}
    (h : A.Compat l r b) (k : H.Link W X) :
    (A.pre H).Compat (fun i => (l i).comp k) (r.comp k) b :=
  (A.rel_mapIso k.iso).trans h.rel

end Pre

variable (B : P.Accompanies F' G')

section Change

def map (η : ∀ i, (G i).NatTrans (G' i)) : F.NatTrans F' where
  app X := (A.app X).map (B.app X) (fun i => (η i).app X)
  naturality {X X'} f :=
    (((A.app X').rel_map (B.app X') (fun i => (η i).app X')).comp (A.rel_map f)).congr_eq
      ((B.rel_map f).comp ((A.app X).rel_map (B.app X) (fun i => (η i).app X)))
      (fun i => (η i).naturality f)

theorem rel_map_app (η : ∀ i, (G i).NatTrans (G' i)) (X : E.Obj) :
    (A.app X).relHom (B.app X) (fun i => (η i).app X) ((A.map B η).app X) :=
  rfl

def mapIso (η : ∀ i, (G i).NatIso (G' i)) : F.NatIso F' where
  app X := (A.app X).mapIso (B.app X) (fun i => (η i).app X)
  naturality f := (A.map B fun i => (η i).hom).naturality f

theorem rel_mapIso_app (η : ∀ i, (G i).NatIso (G' i)) (X : E.Obj) :
    (A.app X).relIso (B.app X) (fun i => (η i).app X) ((A.mapIso B η).app X) :=
  (A.app X).rel_mapIso _ _

variable (η : ∀ i, (G i).NatIso (G' i)) (α : F.NatIso F')

def move : P.Accompanies F' G' where
  app X := (A.app X).move (fun i => (η i).app X) (α.app X)
  rel_map {X X'} f := by
    have h Y := ((A.app Y).rel_move (fun i => (η i).app Y) (α.app Y)).hom
    apply (h X).of_comp_surjective (α.app X).surjective
    rw [← α.naturality f]
    exact ((h X').comp (A.rel_map f)).congr fun i => (η i).naturality f

theorem rel_move (X : E.Obj) :
    (A.app X).relIso ((A.move η α).app X) (fun i => (η i).app X) (α.app X) :=
  (A.app X).rel_move _ _

theorem move_compat {m : ∀ i, (G' i).Link X (Y i)} {r' : F'.Link X x} :
    (A.move η α).Compat m r' b ↔
      A.Compat (fun i => (m i).pull (η i)) (r'.pull α) b := by
  constructor
  · intro h
    exact (A.rel_move η α X).trans h.rel
  · intro h
    apply (A.rel_move η α X).hom.of_comp_surjective (α.app X).surjective
    exact h.rel.hom

@[simp] theorem move_mapIso : A.move η (A.mapIso B η) = B := by
  apply Accompanies.ext
  funext X
  exact Link.eq_of_epi (A.rel_move η (A.mapIso B η) X).hom (A.rel_mapIso_app B η X).hom
    ((A.mapIso B η).app X).surjective

@[simp] theorem mapIso_move : A.mapIso (A.move η α) η = α := by
  apply AddFun.NatIso.ext
  funext X
  exact (A.rel_move η α X).eq

end Change

section Monoidal

variable [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor] [P.Monoidal]
variable [∀ i, (G i).Monoidal]

/-- Transfer monoidal structure to F. -/
@[implicit_reducible] def monoidal : F.Monoidal :=
  let t X Y := (A.app (X ⊗ₒ Y)).mapIso ((A.app X).tens (A.app Y))
    (fun i => (G i).tensIso X Y)
  let e := (A.app E.unit).mapIso P.unitLink (fun i => (G i).unitIso)
  have ht X Y : (A.app (X ⊗ₒ Y)).relHom ((A.app X).tens (A.app Y))
      (fun i => ((G i).tensIso X Y).hom) (t X Y).hom := rfl
  have he : (A.app E.unit).relHom P.unitLink (fun i => (G i).unitIso.hom) e.hom := rfl
  { tens := t
    unit := e
    naturality f g := ((ht _ _).comp (A.rel_map (f ⊗ₕ g))).congr_eq
      (((A.rel_map f).tens (A.rel_map g)).comp (ht _ _))
      (fun i => (G i).tensIso_nat f g)
    assoc X Y Z :=
      (((A.app X).rel_id.tens (ht Y Z)).comp
        ((ht _ _).comp (A.rel_map (X.assoc Y Z).hom))).congr_eq
        (((A.app X).rel_assoc (A.app Y) (A.app Z)).hom.comp
          (((ht X Y).tens (A.app Z).rel_id).comp (ht _ _)))
        (fun i => ((G i).tensIso_assoc X Y Z).w)
    braid X Y :=
      ((ht Y X).comp (A.rel_map (X.braid Y).hom)).congr_eq
        (((A.app X).rel_braid (A.app Y)).hom.comp (ht X Y))
        (fun i => ((G i).tensIso_braid X Y).w)

    unitLeft X :=
      (A.rel_map X.unitLeft.hom).congr_eq
        ((A.app X).rel_unitLeft.hom.comp ((he.tens (A.app X).rel_id).comp (ht _ _)))
        (fun i => ((G i).tensIso_unitLeft X).w)
    unitRight X :=
      (A.rel_map X.unitRight.hom).congr_eq
        ((A.app X).rel_unitRight.hom.comp (((A.app X).rel_id.tens he).comp (ht _ _)))
        (fun i => ((G i).tensIso_unitRight X).w) }

theorem isMonoidal :
    letI := A.monoidal
    A.IsMonoidal := by
  let := A.monoidal
  exact ⟨rfl, fun _ _ => rfl⟩

variable [f : F.Monoidal] [F'.Monoidal] [∀ i, (G' i).Monoidal]

namespace IsMonoidal

variable {A B}

theorem eq (h : A.IsMonoidal) : A.monoidal = f :=
  AddFun.Monoidal_hom_ext (fun X Y => (h.rel_tens X Y).hom.eq) h.rel_unit.hom.eq

theorem unit (h : A.IsMonoidal) :
    A.Compat (fun i => (G i).unitLink) F.unitLink P.unitLink := h.rel_unit

theorem tens (h : A.IsMonoidal) (v : A.Compat l r b) (v' : A.Compat l' r' b') :
    A.Compat (fun i => (l i).tens (l' i)) (r.tens r') (b.tens b') :=
  (h.rel_tens X X').trans (v.rel.tens v'.rel)

theorem link_unit (h : A.IsMonoidal) :
    A.link (fun i => (G i).unitLink) F.unitLink = P.unitLink :=
  h.unit.link_eq

theorem link_tens (h : A.IsMonoidal)
    (l : ∀ i, (G i).Link X (Y i)) (r : F.Link X x)
    (l' : ∀ i, (G i).Link X' (Y' i)) (r' : F.Link X' x') :
    A.link (fun i => (l i).tens (l' i)) (r.tens r') = (A.link l r).tens (A.link l' r') :=
  (h.tens (A.compat_link l r) (A.compat_link l' r')).link_eq

variable {κ : Type*} [Finite κ]

theorem rel_fold (h : A.IsMonoidal) {n : ℕ} (X : Fin n → E.Obj) :
    (A.app (fold X)).relIso (.fold fun j => A.app (X j))
      (fun i => (G i).foldIso X) (F.foldIso X) := by
  induction n with
  | zero => exact h.rel_unit
  | succ n ih =>
    exact (h.rel_tens _ _).trans ((A.app (X 0)).rel_refl.tens (ih fun j => X j.succ))

theorem rel_pack (h : A.IsMonoidal) {n : ℕ} (X : Fin n → E.Obj) :
    (A.app (pack X)).relIso (.pack fun j => A.app (X j))
      (fun i => (G i).packIso X) (F.packIso X) :=
  (A.rel_mapIso (packFoldIso X).symm).trans
    ((h.rel_fold X).trans (Link.rel_packFoldIso fun j => A.app (X j)))

theorem rel_tensor (h : A.IsMonoidal) (X : κ → E.Obj) :
    (A.app (tensor X)).relIso (.tensor fun j => A.app (X j))
      (fun i => (G i).tensorIso X) (F.tensorIso X) :=
  h.rel_pack fun j => X (BSD.Cat.enumFin κ j)

theorem tensor (h : A.IsMonoidal)
    {X : κ → E.Obj} {Y : κ → ∀ i, (C i).Obj} {x : κ → D.Obj}
    {l : ∀ j i, (G i).Link (X j) (Y j i)}
    {r : ∀ j, F.Link (X j) (x j)} {b : ∀ j, P.Link (Y j) (x j)}
    (k : ∀ j, A.Compat (l j) (r j) (b j)) :
    A.Compat (fun i => .tensor fun j => l j i) (.tensor r) (.tensor b) :=
  (h.rel_tensor X).trans (Link.rel_tensor_iso fun j => (k j).rel)

theorem pre {S : Stage} [S.Tensor] (h : A.IsMonoidal) (H : AddFun S E) [H.Monoidal] :
    (A.pre H).IsMonoidal where
  rel_unit := (A.rel_mapIso H.unitIso).trans h.rel_unit
  rel_tens X Y := (A.rel_mapIso (H.tensIso X Y)).trans (h.rel_tens _ _)

theorem map (h : A.IsMonoidal) (k : B.IsMonoidal) {η : ∀ i, (G i).NatTrans (G' i)}
    (m : ∀ i, (η i).IsMonoidal) : (A.map B η).IsMonoidal where
  tens X Y :=
    ⟨(((A.rel_map_app B η X).tens (A.rel_map_app B η Y)).comp
      (h.rel_tens X Y).hom).congr_eq
      ((k.rel_tens X Y).hom.comp (A.rel_map_app B η _))
      (fun i => ((m i).tens X Y).w)⟩
  unit :=
    ⟨(P.unitLink.rel_id.comp h.rel_unit.hom).congr_eq
      (k.rel_unit.hom.comp (A.rel_map_app B η _)) (fun i => (m i).unit.w)⟩

theorem mapIso (h : A.IsMonoidal) (k : B.IsMonoidal) {η : ∀ i, (G i).NatIso (G' i)}
    (m : ∀ i, (η i).IsMonoidal) : (A.mapIso B η).IsMonoidal :=
  h.map k (η := fun i => (η i).hom) m

theorem move (h : A.IsMonoidal) {η : ∀ i, (G i).NatIso (G' i)} {α : F.NatIso F'}
    (m : ∀ i, (η i).IsMonoidal) (k : α.IsMonoidal) :
    (A.move η α).IsMonoidal where
  rel_unit := by
    apply (A.rel_move η α _).hom.of_comp_surjective (α.app _).surjective
    rw [← k.unit.w]
    exact (P.unitLink.rel_id.comp h.rel_unit.hom).congr fun i => (m i).unit.w
  rel_tens X Y := by
    apply (A.rel_move η α _).hom.of_comp_surjective (α.app _).surjective
    rw [← (k.tens X Y).w]
    exact (((A.rel_move η α X).hom.tens (A.rel_move η α Y).hom).comp
      (h.rel_tens X Y).hom).congr fun i => ((m i).tens X Y).w

end IsMonoidal
end Monoidal
end Accompanies

section Diagonal

variable (P G) (h : ∀ X : E.Obj, P.adm (fun i => (G i).obj X))

/-- Diagonal composition. -/
@[implicit_reducible]
def diag : AddFun E D where
  obj X := P.obj (h X)
  map f := P.map (h _) (h _) fun i => (G i).map f
  map_id X := by simp only [AddFun.map_id, P.map_id]
  map_comp _ _ := by simp only [AddFun.map_comp]; exact P.map_comp _ _ _ _ _
  map_add _ _ := by simp only [AddFun.map_add]; exact P.map_add _ _ _ _

def diagAccompanies : P.Accompanies (P.diag G h) G where
  app X := P.root (h X)
  rel_map _ := P.root_rel_map _ _ _

theorem diag_vol {u : Ultrafilter ι} (l : P.Limit u) [∀ i, (G i).Vol] :
    (P.diag G h).Vol :=
  (P.diagAccompanies G h).vol l

instance [P.Exact] [∀ i, (G i).LExact] : (P.diag G h).LExact :=
  (P.diagAccompanies G h).lexact

instance [P.Exact] [∀ i, (G i).RExact] : (P.diag G h).RExact :=
  (P.diagAccompanies G h).rexact

instance [P.Exact] [∀ i, (G i).Exact] : (P.diag G h).Exact :=
  (P.diagAccompanies G h).exact

variable [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor] [P.Monoidal] [∀ i, (G i).Monoidal]

instance : (P.diag G h).Monoidal :=
  (P.diagAccompanies G h).monoidal

theorem diag_isMonoidal : (P.diagAccompanies G h).IsMonoidal :=
  (P.diagAccompanies G h).isMonoidal

end Diagonal

theorem Ultra.diag_adm [P.Exact] {u : Ultrafilter ι} (h : P.Ultra u)
    (G : ∀ i, AddFun E (C i)) [∀ i, (G i).Vol] (X : E.Obj) :
    P.adm (fun i => (G i).obj X) := by
  apply h.adm
  exact ⟨X.vol, Filter.Eventually.of_forall fun i => by rw [Pi.one_apply, one_mul, AddFun.vol_obj]⟩

section PreId

variable {T : Transport (fun _ : ι => E) D}
variable {A : T.Accompanies F (fun _ => AddFun.id E)}
variable {S : Stage}

/-- Special case of precomposition with outer family identity. -/
@[implicit_reducible]
def Accompanies.preId (A : T.Accompanies F (fun _ => AddFun.id E)) (H : AddFun S E) :
    T.Accompanies (F.comp H) (fun _ => H) :=
  A.pre H

theorem Accompanies.IsMonoidal.preId
    [S.Tensor] [E.Tensor] [D.Tensor] [T.Monoidal] [F.Monoidal]
    (h : A.IsMonoidal) (H : AddFun S E) [H.Monoidal] :
    (A.preId H).IsMonoidal :=
  h.pre H

end PreId

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
