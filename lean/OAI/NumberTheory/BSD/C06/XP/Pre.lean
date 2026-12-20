module

public import OAI.NumberTheory.BSD.C06.XP.Flatten
public import OAI.NumberTheory.BSD.C06.Lex.Pre

/-!
# External products and precomposition

`PreSplit` records the compatibility needed on split bundles.
It uses all representatives to make composition easy.
Includes pullback and twisting by lines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open ShaFiniteness Stage AG

section

variable {ι : Type} [Finite ι] {S S' S'' : ι → LexChart} {T T' T'' : LexChart}
variable (p : ∀ i, AG.Hom T.X (S i).X) (p' : ∀ i, AG.Hom T'.X (S' i).X)
variable {p'' : ∀ i, AG.Hom T''.X (S'' i).X}

/-- Compatibility of precomposition data on split bundles. -/
structure PreSplit (c : ∀ i, (S i).Pre (S' i)) (d : T.Pre T') where
  via (U : ∀ i, (S i).Obj) (V : T.Obj)
      (e : V.vb ≃ᵥ splitVB p fun i => (U i).vb) :
    (d.obj V).vb ≃ᵥ splitVB p' fun i => ((c i).obj (U i)).vb
  naturality (U : ∀ i, (S i).Obj) (V : T.Obj)
      (e : V.vb ≃ᵥ splitVB p fun i => (U i).vb)
      (U' : ∀ i, (S i).Obj) (V' : T.Obj)
      (e' : V'.vb ≃ᵥ splitVB p fun i => (U' i).vb)
      (f : ∀ i, (U i).vb ⟶ᵥ (U' i).vb) (g : V.vb ⟶ᵥ V'.vb)
      (h : e'.hom.comp g = (splitHom p f).comp e.hom) :
    (via U' V' e').hom.comp (d.map V V' g) =
      (splitHom p' fun i => (c i).map (U i) (U' i) (f i)).comp (via U V e).hom

variable {p p'} {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}

namespace PreSplit

open XP

variable (b : PreSplit p p' c d)

/-- Preserves frame-defined identifications. -/
def Perm : Prop :=
  ∀ (U : ∀ i, (S i).Obj) (V : T.Obj) (e : V.vb ≃ᵥ splitVB p fun i => (U i).vb),
    e.IsPerm → (b.via U V e).IsPerm

variable (S T p)

def id : PreSplit p p (fun i => .id (S i)) (.id T) where
  via _ _ e := e
  naturality _ _ _ _ _ _ _ _ h := h

theorem perm_id : (id S T p).Perm := fun _ _ _ h => h

variable {S T p} {c' : ∀ i, (S' i).Pre (S'' i)} {d' : T'.Pre T''}

def comp (b' : PreSplit p' p'' c' d') (b : PreSplit p p' c d) :
    PreSplit p p'' (fun i => (c' i).comp (c i)) (d'.comp d) where
  via U V e := b'.via (fun i => (c i).obj (U i)) (d.obj V) (b.via U V e)
  naturality U V e U' V' e' f g h :=
    b'.naturality _ _ _ _ _ _ _ _ (b.naturality U V e U' V' e' f g h)

variable (b' : PreSplit p' p'' c' d')

theorem comp_via (U V e) :
    (b'.comp b).via U V e =
      b'.via (fun i => (c i).obj (U i)) (d.obj V) (b.via U V e) := rfl

variable {b b'}

theorem Perm.comp (h' : b'.Perm) (h : b.Perm) : (b'.comp b).Perm :=
  fun U V e he => h' _ _ _ (h U V e he)

variable {c₂ : ∀ i, (S i).Pre (S' i)} {d₂ : T.Pre T'}
variable (b) (a : ∀ i, (c i).Iso (c₂ i)) (z : d.Iso d₂)

def congr : PreSplit p p' c₂ d₂ where
  via U V e :=
    (z.app V).symm.trans
      ((b.via U V e).trans (splitIso p' fun i => (a i).app (U i)))
  naturality U V e U' V' e' f g h := by
    refine compose_square (z.symm.naturality V V' g)
      (compose_square (b.naturality U V e U' V' e' f g h) ?_)
    exact prodTensor_square fun i =>
      congrArg (·.pull (p' i)) ((a i).naturality (U i) (U' i) (f i))

theorem congr_via (U V e) :
    (b.congr a z).via U V e =
      (z.app V).symm.trans
        ((b.via U V e).trans (splitIso p' fun i => (a i).app (U i))) := rfl

variable {b}

theorem Perm.congr (hb : b.Perm) (ha : ∀ i U, ((a i).app U).IsPerm)
    (hz : ∀ V, (z.app V).IsPerm) :
    (b.congr a z).Perm :=
  fun U V e he => (hz V).symm.trans
    ((hb U V e he).trans (splitIso_isPerm _ fun i => ha i _))

theorem square_symm {X : Space} {A B C D : VB X}
    {e : A ≃ᵥ B} {d : C ≃ᵥ D} {f : A ⟶ᵥ C} {g : B ⟶ᵥ D}
    (h : d.hom.comp f = g.comp e.hom) :
    d.symm.hom.comp g = f.comp e.symm.hom := by
  have h' := congrArg (fun a => d.inv.comp (a.comp e.inv)) h
  rw [VB.Hom.assoc, ← VB.Hom.assoc d.inv, d.inv_hom, VB.Hom.id_comp,
      VB.Hom.assoc g, e.hom_inv, VB.Hom.comp_id] at h'
  exact h'.symm

section Pull

variable (S S' T T' p p')
variable (u : ∀ i, AG.Hom (S' i).X (S i).X) (v : AG.Hom T'.X T.X)
variable (h : ∀ i, (p i).comp v = (u i).comp (p' i))

def pull : PreSplit p p' (fun i => .pull (S i) (S' i) (u i)) (.pull T T' v) where
  via U _ e :=
    (e.pull v).trans ((pullSplit p v _).symm.trans (splitProjEq (funext h) fun i => (U i).vb))
  naturality U V e U' V' e' f g comm := by
    have w : (e'.pull v).hom.comp (g.pull v) =
        ((splitHom p f).pull v).comp (e.pull v).hom :=
      congrArg (·.pull v) comm
    have t := compose_square w (compose_square (square_symm (pullSplit_natural p v f))
      (splitProjEq_natural (funext h) f))
    exact t

theorem pull_via (U V e) :
    (pull S S' T T' p p' u v h).via U V e =
      (e.pull v).trans ((pullSplit p v _).symm.trans (splitProjEq (funext h) fun i => (U i).vb)) := rfl

theorem perm_pull : (pull S S' T T' p p' u v h).Perm :=
  fun _ _ _ he => (he.pull v).trans
    ((pullSplit_isPerm ..).symm.trans (splitProjEq_isPerm ..))

end Pull

section Twist

variable {Y : Space}

def twistIso {A B : VB Y} (K : Line Y) (e : A ≃ᵥ B) :
    A.twist K ≃ᵥ B.twist K where
  hom := e.hom.twist K
  inv := e.inv.twist K
  inv_hom := congrArg (·.twist K) e.inv_hom
  hom_inv := congrArg (·.twist K) e.hom_inv

theorem twistIso_isPerm {A B : VB Y} (K : Line Y) {e : A ≃ᵥ B}
    (he : e.IsPerm) : (twistIso K e).IsPerm := by
  obtain ⟨f, hf⟩ := he
  exact ⟨f, fun p => hf p⟩

omit [Finite ι] in
private theorem frame_sum (s : Finset ι) (L : ι → Line Y) (p : Point Y) :
    ((∑ i ∈ s, L i).frame p).val = ∏ i ∈ s, ((L i).frame p).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

variable [Fintype ι]

section

variable {X : ι → Space} (p : ∀ i, AG.Hom Y (X i))
variable (L : ∀ i, Line (X i)) (K : Line Y)
variable (h : K = ∑ i, (L i).pull (p i))

def twistSplit (U : ∀ i, VB (X i)) :
    VB.FramePerm ((splitVB p U).twist K) (splitVB p fun i => (U i).twist (L i)) where
  e := Equiv.refl _
  frame b x y := by
    have k : (K.frame b).val = ∏ i, (((L i).pull (p i)).frame b).val := by
      rw [h, frame_sum]
    change _ = (K.frame b).val * ((splitVB p U).frame b).val x y
    unfold splitVB
    rw [VB.prodTensor_frame, VB.prodTensor_frame,
      Tensor.mat_apply, Tensor.mat_apply, k, ← Finset.prod_mul_distrib]
    rfl

theorem twistSplit_natural {U U' : ∀ i, VB (X i)} (f : ∀ i, U i ⟶ᵥ U' i) :
    (twistSplit p L K h U').iso.hom.comp ((splitHom p f).twist K) =
      (splitHom p fun i => (f i).twist (L i)).comp (twistSplit p L K h U).iso.hom :=
  VB.FramePerm.square _ _ _ _ (fun _ _ => rfl)

end

variable (S T p) (L : ∀ i, Line (S i).X) (K : Line T.X)
variable (h : K = ∑ i, (L i).pull (p i))

def twist : PreSplit p p (fun i => .twist (S i) (L i)) (.twist T K) where
  via U _ e := (twistIso K e).trans (twistSplit p L K h fun i => (U i).vb).iso
  naturality _ _ e _ _ e' f g comm := by
    have w : (twistIso K e').hom.comp (g.twist K) =
        ((splitHom p f).twist K).comp (twistIso K e).hom :=
      congrArg (·.twist K) comm
    exact compose_square w (twistSplit_natural p L K h f)

theorem twist_via (U V e) :
    (twist S T p L K h).via U V e =
      (twistIso K e).trans (twistSplit p L K h fun i => (U i).vb).iso := rfl

theorem perm_twist : (twist S T p L K h).Perm :=
  fun _ _ _ he => (twistIso_isPerm K he).trans (VB.FramePerm.iso_isPerm _)

end Twist

end PreSplit

variable {C : Stage} [C.Tensor]

namespace XP

variable {F F' : ∀ i, LexMod (S' i) C} {H H' : LexMod T' C}
variable (x : XP p' F H)
variable (b : PreSplit p p' c d)

/-- Precompose an external product. -/
def pre : XP p (fun i => (F i).pre (c i)) (H.pre d) where
  iso U :=
    x.via (fun i => (c i).obj (U i)) (d.obj (.ofVB _))
      (b.via U (.ofVB _) (.refl _))
  naturality U U' f := x.via_naturality _ _ _ _ _ _ _ _
    (b.naturality U (.ofVB _) (.refl _) U' (.ofVB _) (.refl _) f (splitHom p f) (by rfl))

theorem pre_iso (U : ∀ i, (S i).Obj) :
    (x.pre b).iso U =
      x.via (fun i => (c i).obj (U i)) (d.obj (.ofVB _)) (b.via U (.ofVB _) (.refl _)) := rfl

theorem IsMap.pre {x : XP p' F H} {y : XP p' F' H'}
    {f : ∀ i, (F i).Hom (F' i)} {g : H.Hom H'}
    (w : x.IsMap y f g) :
    (x.pre b).IsMap (y.pre b) (fun i => (f i).pre (c i)) (g.pre d) :=
  fun _ => w.via ..

theorem split_id {X : ι → Space} {Y : Space} (p : ∀ i, AG.Hom Y (X i)) (U : ∀ i, VB (X i)) :
    (splitHom p fun i => (U i).id) = (splitVB p U).id :=
  VB.Hom.prodTensor_id _

theorem pre_via (U : ∀ i, (S i).Obj) (V : T.Obj) (e) :
    (x.pre b).via U V e =
      x.via (fun i => (c i).obj (U i)) (d.obj V) (b.via U V e) := by
  have w := b.naturality U V e U (.ofVB _) (.refl _)
    (fun i => (U i).vb.id) e.hom (by rw [split_id]; rfl)
  simp only [LexChart.Pre.map_id, split_id, VB.Hom.id_comp] at w
  refine Obj.Iso.ext fun a => ?_
  rw [via_apply, pre_iso, via_apply, via_apply, pre_map, ← map_comp_apply, w]

@[simp] theorem pre_id :
    x.pre (.id S' T' p') = x :=
  ext fun U => x.via_refl U

theorem pre_comp {a : ∀ i, (S'' i).Pre (S i)} {g : T''.Pre T}
    (b' : PreSplit p'' p a g) :
    x.pre (b.comp b') = (x.pre b).pre b' := by
  refine ext fun U => ?_
  rw [pre_iso, pre_iso, pre_via]
  rfl

theorem pre_congr {c₂ : ∀ i, (S i).Pre (S' i)} {d₂ : T.Pre T'}
    (a : ∀ i, (c i).Iso (c₂ i)) (z : d.Iso d₂) :
    x.pre (b.congr a z) =
      (x.pre b).congr (fun i => (F i).preIso (a i)) (H.preIso z) := by
  refine ext fun U => ?_
  rw [pre_iso, PreSplit.congr_via, via_trans _ _ (d.obj (.ofVB _)),
    x.via_splitIso (fun i => (c i).obj (U i)), congr_iso, pre_iso, mapIso_symm]
  rfl

/-- Precompose via pullback by a commuting diagram. -/
abbrev pull (S : ι → LexChart) (T : LexChart) (p : ∀ i, AG.Hom T.X (S i).X)
    (u : ∀ i, AG.Hom (S' i).X (S i).X) (v : AG.Hom T'.X T.X)
    (h : ∀ i, (p i).comp v = (u i).comp (p' i)) :
    XP p (fun i => (F i).pull (S i) (u i)) (H.pull T v) :=
  x.pre (.pull S S' T T' p p' u v h)

theorem pull_base (S : ι → LexChart) (T : LexChart) (p : ∀ i, AG.Hom T.X (S i).X)
    (u : ∀ i, AG.Hom (S' i).X (S i).X) (v : AG.Hom T'.X T.X)
    (h : ∀ i, (p i).comp v = (u i).comp (p' i)) :
    (x.pull S T p u v h).base = x.base := by
  rw [base, pull, pre_via]
  refine Eq.symm (x.base_eq_via _ ?_)
  exact PreSplit.perm_pull _ _ _ _ _ _ _ _ _ _ _ _ (Line.basePartsFrame p).iso_isPerm

abbrev twist [Fintype ι] (L : ∀ i, Line (S' i).X) (K : Line T'.X)
    (h : K = ∑ i, (L i).pull (p' i)) :
    XP p' (fun i => (F i).twist (L i)) (H.twist K) :=
  x.pre (.twist S' T' p' L K h)

end XP

end

/-! Binary precomposition uses the same `PreSplit` at Bool. -/

variable {C : Stage} [C.Tensor] {T T' : LexChart}

section

variable {S S' : Bool → LexChart}
variable {p : ∀ i, AG.Hom T.X (S i).X} {p' : ∀ i, AG.Hom T'.X (S' i).X}
variable {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}

namespace PreSplit

open XP

def via₂ (b : PreSplit p p' c d)
    (U : (S false).Obj) (V : (S true).Obj) (W : T.Obj)
    (e : W.vb ≃ᵥ splitVB₂ (p false) (p true) U.vb V.vb) :
    (d.obj W).vb ≃ᵥ splitVB₂ (p' false) (p' true)
      ((c false).obj U).vb ((c true).obj V).vb :=
  let Z : ∀ i, (S i).Obj := Bool.rec U V
  (b.via Z W (e.trans (splitBool p fun i => (Z i).vb).symm)).trans
    (splitBool p' fun i => ((c i).obj (Z i)).vb)

theorem Perm₂ {b : PreSplit p p' c d} (h : b.Perm)
    (U : (S false).Obj) (V : (S true).Obj) (W : T.Obj)
    (e : W.vb ≃ᵥ splitVB₂ (p false) (p true) U.vb V.vb) (he : e.IsPerm) :
    (b.via₂ U V W e).IsPerm :=
  (h _ _ _ (he.trans (VB.prodTensorBool_isPerm _).symm)).trans
    (VB.prodTensorBool_isPerm _)

end PreSplit

namespace XP₂

omit [C.Tensor] in
private theorem cancel {X Y Z : C.Obj} (a : X ≅ₒ Y) (b : Z ≅ₒ Y) :
    (a.trans b.symm).trans b = a :=
  Obj.Iso.ext fun _ => b.apply_symm_apply _

variable {F F' : LexMod (S' false) C} {G G' : LexMod (S' true) C} {H H' : LexMod T' C}
variable (x : XP₂ (p' false) (p' true) F G H) (b : PreSplit p p' c d)

def pre :
    XP₂ (p false) (p true) (F.pre (c false)) (G.pre (c true)) (H.pre d) :=
  ((XP.ofBool p' (Bool.rec F G) H x).pre b).bool

theorem pre_via (U : (S false).Obj) (V : (S true).Obj) (W : T.Obj) (e) :
    (x.pre b).via U V W e =
      x.via ((c false).obj U) ((c true).obj V) (d.obj W) (b.via₂ U V W e) := by
  have w := ((XP.ofBool p' (Bool.rec F G) H x).pre b).bool_via (Bool.rec U V) W e
  rw [XP.pre_via, XP.ofBool_via] at w
  exact w.trans (cancel ..)

theorem pre_iso (U : (S false).Obj) (V : (S true).Obj) :
    (x.pre b).iso U V =
      x.via ((c false).obj U) ((c true).obj V) (d.obj (.ofVB _))
        (b.via₂ U V (.ofVB _) (.refl _)) := by
  rw [← via_refl, pre_via]

variable {x}

theorem IsMap.pre {y : XP₂ (p' false) (p' true) F' G' H'}
    {f : F.Hom F'} {g : G.Hom G'} {h : H.Hom H'}
    (w : x.IsMap y f g h) :
    (x.pre b).IsMap (y.pre b) (f.pre (c false)) (g.pre (c true)) (h.pre d) := by
  intro U V
  rw [pre_iso, pre_iso]
  exact w.via ..

end XP₂

end

namespace XP₂

variable {S' R' : LexChart} {p' : AG.Hom T'.X S'.X} {q' : AG.Hom T'.X R'.X}
variable {F : LexMod S' C} {G : LexMod R' C} {H : LexMod T' C}
variable (x : XP₂ p' q' F G H)

section Pull

variable (S R T : LexChart)
variable (p : AG.Hom T.X S.X) (q : AG.Hom T.X R.X)
variable (u : AG.Hom S'.X S.X) (v : AG.Hom R'.X R.X) (w : AG.Hom T'.X T.X)
variable (hu : p.comp w = u.comp p') (hv : q.comp w = v.comp q')

/-- Precompose via pullback by a commuting diagram. -/
abbrev pull :
    XP₂ p q (F.pull S u) (G.pull R v) (H.pull T w) :=
  x.pre (PreSplit.pull (Bool.rec S R) (Bool.rec S' R') T T'
    (Bool.rec p q) (Bool.rec p' q') (Bool.rec u v) w (Bool.rec hu hv))

theorem pull_base :
    (x.pull S R T p q u v w hu hv).base = x.base := by
  rw [base, pull, pre_via]
  refine Eq.symm (x.base_eq_via _ ?_)
  have t := PreSplit.Perm₂ (PreSplit.perm_pull (Bool.rec S R) (Bool.rec S' R') T T'
    (Bool.rec p q) (Bool.rec p' q') (Bool.rec u v) w (Bool.rec hu hv))
    S.baseObj R.baseObj T.baseObj _ (Line.basePartsFrame₂ p q).iso_isPerm
  exact t

end Pull

abbrev twist (K : Line S'.X) (L : Line R'.X) (M : Line T'.X)
    (h : M = K.pull p' + L.pull q') :
    XP₂ p' q' (F.twist K) (G.twist L) (H.twist M) :=
  x.pre (PreSplit.twist (Bool.rec S' R') T' (Bool.rec p' q') (Bool.rec K L) M
    (by rw [Fintype.sum_bool, add_comm]; exact h))

end XP₂

end OAI.NumberTheory.BSD.LexMod
