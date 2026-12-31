module
public import OAI.CategoryTheory.Langlands.RibbonGr.GradeMap
public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# The coherent ribbons in the graded arithmetic
-/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open scoped Ac

section
variable (C : Ac) [Tensor C]
local notation "I" => tUnit C
local notation "e" => tLUnit (tUnit C)

@[instance_reducible]
def line (i : ℝ) : Gr C := inc i I

theorem change_under {i j : ℝ} (h : i = j) :
    U.map (ribbonChange (line C) i j) = aid I := by
  subst j; rw [ribbonChange_self]; rfl

def grRibbon : Ribbon (Gr C) where
  obj := line C
  unit := IsoA.refl _
  mul i j := iso e (((single_inc i I).tensor (single_inc j I)).allows (single_inc ..) _)
  change := ribbonChange _
  change_self := ribbonChange_self _
  change_ne := ribbonChange_ne _
  assoc i j k := by
    apply faithful
    simp only [U.map_seq]
    -- Underlying all units. `change` along equal grades is identity there.
    erw [change_under C (add_assoc i j k)]
    change (e).hom ▷ₐ I ≫ₐ (e).hom ≫ₐ aid I =
      (tAssoc I I I).hom ≫ₐ I ◁ₐ (e).hom ≫ₐ (e).hom
    rw [Mor.seq_aid, ← Mor.seq_assoc (tAssoc ..).hom, tTriangle, ← tLUnit_tUnit]
  braid i j := by
    apply faithful
    simp only [U.map_seq]
    erw [change_under C (add_comm i j)]
    change (e).hom ≫ₐ aid I = (tBraid I I).hom ≫ₐ (e).hom
    rw [Mor.seq_aid, tBraid_tLUnit, tLUnit_tUnit]
  lunit i := by
    apply faithful
    simp only [U.map_seq]
    erw [change_under C (zero_add i)]
    change aid I ⊗ₐ aid I ≫ₐ (e).hom ≫ₐ aid I = (e).hom
    simp
  runit i := by
    apply faithful
    simp only [U.map_seq]
    erw [change_under C (add_zero i)]
    change aid I ⊗ₐ aid I ≫ₐ (e).hom ≫ₐ aid I = (tRUnit I).hom
    simp [tLUnit_tUnit]
end

open ArithmeticIntersections Arith

def ribbons (R : Arith) : Ribbon (extn R).B where
  obj i := placeB i R.unit
  mul i j := isoObj ((grRibbon R.C).mul i j)
  unit := isoObj (grRibbon R.C).unit
  change := (grRibbon R.C).change
  change_self := (grRibbon R.C).change_self
  change_ne := (grRibbon R.C).change_ne
  assoc := (grRibbon R.C).assoc
  braid := (grRibbon R.C).braid
  lunit := (grRibbon R.C).lunit
  runit := (grRibbon R.C).runit

theorem scale_zero (i : ℝ) : scale i 0 = 0 :=
  mul_zero (Real.exp (-i) : EReal)

theorem place_neutral (i : ℝ) {R : Arith} (A : R.Bundle) :
    (placeB i A).Neutral ↔ A.Neutral := by
  have d : (placeB i A).deg = Real.exp (-i) * A.deg := deg_inc i A.obj
  constructor
  · intro h
    have hz := h.deg
    rw [d, mul_eq_zero] at hz
    refine ⟨hz.resolve_left (Real.exp_ne_zero _), fun s => (scale i).le_iff_le.mp ?_⟩
    rw [← d_place, scale_zero]
    exact h.nonpos _
  · intro h
    refine ⟨by rw [d, h.deg, mul_zero], fun s => ?_⟩
    obtain ⟨t,rfl⟩ := (cuts i A.gen).surjective s
    rw [d_place, ← scale_zero i]
    exact (scale i).monotone (h.nonpos t)

theorem valid (R : Arith) [NeutralTensor R] : (ribbons R).Valid where
  neutral i := (place_neutral i R.unit).mpr NeutralTensor.unit
  rank i := (rank_inc i (tUnit R.G)).trans (by rw [R.rank_unit, mul_one])

/-! ### Neutral tensoring after grading -/

theorem neutral_parts {R : Arith} {A B : R.Bundle} (h : (A.bip B).Neutral) :
    A.Neutral ∧ B.Neutral := by
  have ha := (bip.short_inl A.obj B.obj).monic
  have hb := (bip.short_inr A.obj B.obj).monic
  have hx : NeutralObj (bip A.obj B.obj) := h.obj
  have d₁ : R.deg A.obj ≤ 0 := by rw [← R.deg_range_of_monic ha]; exact hx.nonpos _
  have d₂ : R.deg B.obj ≤ 0 := by rw [← R.deg_range_of_monic hb]; exact hx.nonpos _
  have d := (R.deg_bip ..).symm.trans hx.deg
  exact ⟨Bundle.neutral_iff.mpr (hx.of_monic ha (by linarith)),
         Bundle.neutral_iff.mpr (hx.of_monic hb (by linarith))⟩

variable {R : Arith} [NeutralTensor R]

private theorem neutral_tensor (A B : (extn R).Bundle) :
    A.Neutral → B.Neutral → (A.tensor B).Neutral := by
  induction A using splitB with
  | one i X =>
    induction B using splitB with
    | one j Y =>
      intro h k
      exact ((place_neutral (i+j) (X.tensor Y)).mpr
        (((place_neutral i X).mp h).tensor ((place_neutral j Y).mp k))).of_iso (tensorPlace ..)
    | iso e ih =>
      intro h k
      exact (ih h (k.of_iso e)).of_iso ((IsoA.refl _).tensor e.symm)
    | @plus B B' _ _ _ ih ih' =>
      intro h k
      obtain ⟨k,k'⟩ := neutral_parts k
      exact ((ih h k).bip (ih' h k')).of_iso
        ((tLeft (placeB i X).obj).bipIso B.obj B'.obj)
  | iso e ih =>
    intro h k
    exact (ih (h.of_iso e) k).of_iso (e.symm.tensor (IsoA.refl _))
  | @plus A A' _ _ _ ih ih' =>
    intro h k
    obtain ⟨h,h'⟩ := neutral_parts h
    exact ((ih h k).bip (ih' h' k)).of_iso ((tRight B.obj).bipIso A.obj A'.obj)

instance : NeutralTensor (extn R) where
  unit := ((place_neutral 0 R.unit).mpr NeutralTensor.unit).of_iso (IsoA.refl _)
  tensor := neutral_tensor _ _
