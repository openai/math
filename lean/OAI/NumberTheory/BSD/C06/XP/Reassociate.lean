module

import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.C06.XP.BoxAssoc
public import OAI.NumberTheory.BSD.C06.XP.Grid
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Associativity of external products in width coordinates

* With both parenthesizations given, `assocIso` extends to an
  isomorphism of the output modules.
* With just one and suitable inputs to the other,
  `assocLeft` or `assocRight` constructs the missing witness
  on the same output module.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

namespace BoxTriple
variable {s1 s2 s3 : Scope}

def sumRight {u v w : Width}
    (hu : GoodWidthIn s1 u) (hv : GoodWidthIn s2 v) (hw : GoodWidthIn s3 w) :
    BoxTriple s1 s2 s3 :=
  { sum hu hv hw with z := u + (v+w), hz := (add_assoc u v w).symm }

theorem eta_sumRight (d : BoxTriple s1 s2 s3) : sumRight d.hu d.hv d.hw = d := by
  rcases d with ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩
  unfold sumRight sum
  simp only [add_assoc]

end BoxTriple

namespace BoxAssoc

variable {s1 s2 s3 s12 s23 t : Scope}
variable [stage.SetupAPI] (h : BoxAssoc s1 s2 s3 s12 s23 t)

variable {F1 F1' : LexMod (widthChart E s1) C}
variable {F2 F2' : LexMod (widthChart E s2) C}
variable {F3 F3' : LexMod (widthChart E s3) C}
variable {F12 F12' : LexMod (widthChart E s12) C}
variable {F23 F23' : LexMod (widthChart E s23) C}
variable {L L' R R' : LexMod (widthChart E t) C}

variable [stage.GradeAPI]
variable (x : IsBox₂ F1 F2 F12) (y : IsBox₂ F2 F3 F23)
  (l : IsBox₂ F12 F3 L) (r : IsBox₂ F1 F23 R)
variable (d : BoxTriple s1 s2 s3)

/-- The two final witnesses on the same output module agree (after rotation). -/
def Coherent (r : IsBox₂ F1 F23 L) : Prop :=
  ∀ d, (h.splitL l d).trans (h.rotate x y d) = h.splitR r d

omit [stage.SetupAPI] in
theorem coherent_left_iff (r : IsBox₂ F1 F23 L) :
    h.Coherent x y l r ↔ ∀ d, h.splitL l d = h.refoldL x y r d := by
  constructor
  · intro hc d
    rw [refoldL, ← hc d, Obj.Iso.trans_assoc, Obj.Iso.trans_symm, Obj.Iso.trans_refl]
  · intro hc d
    rw [hc d, refoldL, Obj.Iso.trans_assoc, Obj.Iso.symm_trans_self, Obj.Iso.trans_refl]

omit [stage.SetupAPI] in
theorem coherent_right_iff (r : IsBox₂ F1 F23 L) :
    h.Coherent x y l r ↔ ∀ d, h.splitR r d = h.refoldR x y l d :=
  forall_congr' fun _ => eq_comm

section

variable [LexCogenAPI] [EncodeAPI] [MarkAPI]

/-- Canonical comparison between the two parenthesizations. -/
def assocIso : L.Iso R :=
  Iso.ofRange _ h.gridZ (h.around x y l r)
    (fun d d' _ ha => (h.around_sq x y l r d d' ha).w)

theorem assocIso_eval :
    (h.assocIso x y l r).eval d.z = h.around x y l r d :=
  Iso.ofRange_eval _ h.gridZ _ _ d

theorem assocIso_rotate :
    ((h.assocIso x y l r).eval d.z).trans (h.splitR r d) =
      (h.splitL l d).trans (h.rotate x y d) := by
  rw [h.assocIso_eval, around, Obj.Iso.trans_assoc, Obj.Iso.symm_trans_self]
  rfl

theorem assocIso_eq_iff (g : L.Iso R) :
    h.assocIso x y l r = g ↔
      ∀ d : BoxTriple s1 s2 s3, (g.eval d.z).trans (h.splitR r d) =
        (h.splitL l d).trans (h.rotate x y d) := by
  constructor
  · rintro rfl d
    exact h.assocIso_rotate ..
  · intro hg
    refine Iso.range_ext _ h.gridZ fun d => ?_
    rw [assocIso_eval, around, refoldR, ← hg d, Obj.Iso.trans_assoc, Obj.Iso.trans_symm,
      Obj.Iso.trans_refl]

theorem assocIso_refl_iff (r : IsBox₂ F1 F23 L) :
    h.assocIso x y l r = .refl L ↔ h.Coherent x y l r := by
  rw [assocIso_eq_iff]
  exact forall_congr' fun _ => eq_comm

end

section Constructors

variable [XPUpgradeAPI]

theorem splitL_ext {l l' : IsBox₂ F12 F3 L}
    (eq : ∀ d, h.splitL l d = h.splitL l' d) : l = l' := by
  refine XP₂.ext_grid h.left (h.h12.addGrid (.all _) (.all _)) (.all _) ?_
  rintro _ _ ⟨_,hu,_,hv,rfl⟩ hw
  exact eq (.sum hu hv hw)

theorem splitR_ext {r r' : IsBox₂ F1 F23 R}
    (eq : ∀ d, h.splitR r d = h.splitR r' d) : r = r' := by
  refine XP₂.ext_grid h.right (.all _) (h.h23.addGrid (.all _) (.all _)) ?_
  rintro _ _ hu ⟨_,hv,_,hw,rfl⟩
  exact eq (.sumRight hu hv hw)

variable {h x y} in
theorem Coherent.left_unique {l l' : IsBox₂ F12 F3 R} {r : IsBox₂ F1 F23 R}
    (hc : h.Coherent x y l r) (hc' : h.Coherent x y l' r) : l = l' := by
  rw [coherent_left_iff] at hc hc'
  exact h.splitL_ext fun d => (hc d).trans (hc' d).symm

variable {h x y} in
theorem Coherent.right_unique {l : IsBox₂ F12 F3 L} {r r' : IsBox₂ F1 F23 L}
    (hc : h.Coherent x y l r) (hc' : h.Coherent x y l r') : r = r' :=
  h.splitR_ext fun d => (hc d).symm.trans (hc' d)

variable [EncodeAPI] [MarkAPI]

private abbrev AllW (s : Scope) := {w // GoodWidthIn s w}

section Left

variable (flat12 : ∀ U, (F12.obj U).Flat) (flat3 : ∀ U, (F3.obj U).Flat)

include flat12 flat3

theorem exists_left : ∃ l : IsBox₂ F12 F3 R, h.Coherent x y l r := by
  let D (i : AllW s1 × AllW s2) (j : AllW s3) :=
    BoxTriple.sum i.1.property i.2.property j.property
  have gp := h.h12.addGridRange (IsGrid.all s1).range_val (IsGrid.all s2).range_val
  refine (XP₂.splitUpgrade h.left (fun i : AllW s1 × AllW s2 => i.1.val + i.2.val) (fun j : AllW s3 => j.val)
    gp.range_valid (fun j : AllW s3 => j.property)
    (gp.cogen_range E) ((IsGrid.all s3).cogen E)
    flat12 flat3 (fun i j => (D i j).z) (fun i j => (D i j).hz)
    (fun i j => h.refoldL x y r (D i j))
    (fun i j i' j' _ _ ha hb => (h.refoldL_sq x y r (D i j) (D i' j') ha hb).w)).imp ?_
  intro l hl
  rw [coherent_left_iff]
  intro d
  rw [← d.eta_sum]
  exact hl (⟨_,d.hu⟩, ⟨_,d.hv⟩) ⟨_,d.hw⟩

def assocLeft : IsBox₂ F12 F3 R :=
  (h.exists_left x y r flat12 flat3).choose

theorem assocLeft_coherent :
    h.Coherent x y (h.assocLeft x y r flat12 flat3) r :=
  (h.exists_left x y r flat12 flat3).choose_spec

end Left

section Right

variable (flat1 : ∀ U, (F1.obj U).Flat) (flat23 : ∀ U, (F23.obj U).Flat)

include flat1 flat23

theorem exists_right : ∃ r : IsBox₂ F1 F23 L, h.Coherent x y l r := by
  let D (i : AllW s1) (j : AllW s2 × AllW s3) :=
    BoxTriple.sumRight i.property j.1.property j.2.property
  have gq := h.h23.addGridRange (IsGrid.all s2).range_val (IsGrid.all s3).range_val
  refine (XP₂.splitUpgrade h.right (fun i : AllW s1 => i.val)
    (fun j : AllW s2 × AllW s3 => j.1.val + j.2.val)
    (fun i => i.property) gq.range_valid
    ((IsGrid.all s1).cogen E) (gq.cogen_range E)
    flat1 flat23 (fun i j => (D i j).z) (fun i j => (D i j).hz')
    (fun i j => h.refoldR x y l (D i j))
    (fun i j i' j' _ _ ha hb => (h.refoldR_sq x y l (D i j) (D i' j') ha hb).w)).imp ?_
  intro r hr
  rw [coherent_right_iff]
  intro d
  rw [← d.eta_sumRight]
  exact hr ⟨_,d.hu⟩ (⟨_,d.hv⟩, ⟨_,d.hw⟩)

def assocRight : IsBox₂ F1 F23 L :=
  (h.exists_right x y l flat1 flat23).choose

theorem assocRight_coherent :
    h.Coherent x y l (h.assocRight x y l flat1 flat23) :=
  (h.exists_right x y l flat1 flat23).choose_spec

end Right

end Constructors

/-! ## Maps -/

variable {x y l r}
variable {x' : IsBox₂ F1' F2' F12'} {y' : IsBox₂ F2' F3' F23'}
  {l' : IsBox₂ F12' F3' L'} {r' : IsBox₂ F1' F23' R'}
variable {f1 : F1.Hom F1'} {f2 : F2.Hom F2'} {f3 : F3.Hom F3'}
  {f12 : F12.Hom F12'} {f23 : F23.Hom F23'}
  {f : L.Hom L'} {g : R.Hom R'}

omit [stage.SetupAPI] in
theorem rotate_map (hx : x.IsMap x' f1 f2 f12) (hy : y.IsMap y' f2 f3 f23) :
    Sq (h.rotate x y d).hom (h.rotate x' y' d).hom
      (f12.eval d.p ⊗ₕ f3.eval d.w)
      (f1.eval d.u ⊗ₕ f23.eval d.q) := by
  unfold rotate
  refine (Sq.tens (Sq.mk (hx.splitTo h.h12 _ _ _ d.hu d.hv d.hp)) (Sq.vid (f3.eval d.w))).vert ?_
  refine (Sq.mk (Obj.assoc_nat ..)).vert ?_
  apply Sq.vinv
  exact Sq.tens (Sq.vid _) (Sq.mk (hy.splitTo h.h23 _ _ _ d.hv d.hw d.hq))

omit [stage.SetupAPI] in
theorem splitL_map (hl : l.IsMap l' f12 f3 f) :
    Sq (h.splitL l d).hom (h.splitL l' d).hom
      (f.eval d.z) (f12.eval d.p ⊗ₕ f3.eval d.w) :=
  ⟨hl.splitTo h.left ..⟩

omit [stage.SetupAPI] in
theorem splitR_map (hr : r.IsMap r' f1 f23 g) :
    Sq (h.splitR r d).hom (h.splitR r' d).hom
      (g.eval d.z) (f1.eval d.u ⊗ₕ f23.eval d.q) :=
  ⟨hr.splitTo h.right ..⟩

/-- Canonical rotation is natural under compatible maps. -/
theorem assocIso_map [LexCogenAPI] [EncodeAPI] [MarkAPI]
    (hx : x.IsMap x' f1 f2 f12) (hy : y.IsMap y' f2 f3 f23)
    (hl : l.IsMap l' f12 f3 f) (hr : r.IsMap r' f1 f23 g) :
    (h.assocIso x' y' l' r').hom.comp f = g.comp (h.assocIso x y l r).hom := by
  refine Hom.range_ext _ h.gridZ fun d => ?_
  change ((h.assocIso x' y' l' r').eval d.z).hom.comp (f.eval d.z) =
    (g.eval d.z).comp ((h.assocIso x y l r).eval d.z).hom
  rw [assocIso_eval, assocIso_eval]
  exact (((h.splitL_map d hl).vert (h.rotate_map d hx hy)).vert (h.splitR_map d hr).vinv).w

variable [XPUpgradeAPI]

theorem isMap_of_splitL
    (hl : ∀ d, Sq (h.splitL l d).hom (h.splitL l' d).hom
      (f.eval d.z) (f12.eval d.p ⊗ₕ f3.eval d.w)) :
    l.IsMap l' f12 f3 f := by
  refine XP₂.isMap_grid h.left (h.h12.addGrid (.all _) (.all _)) (.all _) ?_
  rintro _ _ ⟨_,hu,_,hv,rfl⟩ hw
  exact (hl (.sum hu hv hw)).w

theorem isMap_of_splitR
    (hr : ∀ d, Sq (h.splitR r d).hom (h.splitR r' d).hom
      (g.eval d.z) (f1.eval d.u ⊗ₕ f23.eval d.q)) :
    r.IsMap r' f1 f23 g := by
  refine XP₂.isMap_grid h.right (.all _) (h.h23.addGrid (.all _) (.all _)) ?_
  rintro _ _ hu ⟨_,hv,_,hw,rfl⟩
  exact (hr (.sumRight hu hv hw)).w

variable {h}

theorem Coherent.isMap_iff {r : IsBox₂ F1 F23 L} {r' : IsBox₂ F1' F23' L'}
    (hc : h.Coherent x y l r) (hc' : h.Coherent x' y' l' r')
    (hx : x.IsMap x' f1 f2 f12) (hy : y.IsMap y' f2 f3 f23) :
    l.IsMap l' f12 f3 f ↔ r.IsMap r' f1 f23 f := by
  constructor
  · intro hl
    refine h.isMap_of_splitR fun d => ?_
    rw [← hc d, ← hc' d]
    exact (h.splitL_map d hl).vert (h.rotate_map d hx hy)
  · intro hr
    refine h.isMap_of_splitL fun d => ?_
    rw [coherent_left_iff] at hc hc'
    rw [hc d, hc' d]
    exact (h.splitR_map d hr).vert (h.rotate_map d hx hy).vinv

end BoxAssoc
end OAI.NumberTheory.BSD.LexMod
