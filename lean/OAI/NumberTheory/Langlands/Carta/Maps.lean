module

public import OAI.NumberTheory.Langlands.Carta.Dictionary
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Elementary coordinate checks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta

open Analysis.Langlands Langlands

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace

set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F] (n : ℕ)
local notation "A" => atlas F n

theorem fields : (A).Fields where
  dense v := v.denseRange
  norm := Place.norm_algebraMap
  ring := Place.mem_finite_ring
  diagonal := Adele.algebraMap_apply _
  degree_pos v := absDegree_pos v.Comp
  uniformizer v := by
    refine ⟨uniformizer v.Comp,
      norm_pos_iff.mpr (uniformizer v.Comp).ne_zero,
      norm_uniformizer_lt_one _, ?_, fun y hy => ?_⟩
    · rw [← v.resCard_comp, ← coe_modulus_uniformizer, coe_modulus]
      rfl
    · rw [← ord_le_ord, ord_uniformizer]
      rw [← ord_pos] at hy
      generalize ord _ y = o at *
      cases o with
      | top => exact le_top
      | coe z =>
        exact WithTop.coe_le_coe.mpr
          (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp hy))
  axis v := isometry_archEmb v.Comp
  range v := by
    rcases absDegree_arch v.Comp with h | h
    · left; refine ⟨h, ?_⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := surjective_realHom h x
        exact ⟨y, (archEmb_realHom _ y).symm⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨_, archEmb_realHom _ y⟩
    · right; exact ⟨h, surjective_archEmb h⟩


lemma localNorm (v : Place F) {m : ℕ} (g : MGL m v.Comp) :
    (A).localNorm v g = MGL.detNorm g := by
  rw [MGL.detNorm_eq_modulus, coe_modulus]
  rfl

theorem charts (cell : ∀ (v : FinPlace F) {r : ℕ} (W : Satake.Cell n v.Comp r),
    Satake.colLattice W.rep = W.lattice) : (A).Charts where
  total g := by
    simp_rw [localNorm]
    exact ⟨MGL.eventually_detNorm_one g, MGL.detNorm_eq_finprod g⟩
  single v g := ⟨MGL.eval_single v g, fun _ h => MGL.eval_single_of_ne h g⟩
  integral _ _ := MGL.mem_maxK_iff
  lattice := cell
  archK v k := by
    simpa only [MGL.rowSize, ite_eq_left (inferInstance : IsArch v.Comp)] using!
      (MGL.mem_maxK (g := k))
  compact v := MGL.isCompact_maxK n v.Comp

lemma unip (l r : ℕ) (h : l + r = n) (g : MGL n (Adele F)) :
    g ∈ (A).unip l r h ↔ ∀ i j : Fin n, (l ≤ i.val ∨ j.val < l) →
      g.val i j = if i = j then 1 else 0 := by
  have aux (i j : Bool) : j ≤ i ↔ i = true ∨ j = false := by cases i <;> cases j <;> decide
  simpa only [aux, Blocks.idx_bin_eq_true, Blocks.idx_bin_eq_false, Matrix.one_apply] using!
    ((Blocks.bin l r h).mem_unipotent (g := g))


open scoped NNReal

private def scale (t : Multiplicative ℝ) : ℝ≥0ˣ :=
  rpowHom (Idele.archDegree F : ℝ)⁻¹ (rpowHom (n : ℝ)⁻¹ (logEquiv.symm t))

private lemma surj_scale [NeZero n] : Function.Surjective (scale F n) := by
  have surj (m : ℕ) (hm : m ≠ 0) : Function.Surjective (rpowHom (m : ℝ)⁻¹) := by
    intro a
    refine ⟨a^m, Units.ext ?_⟩
    rw [rpowHom_val, Units.val_pow_eq_pow_val, NNReal.pow_rpow_inv_natCast _ hm]
  exact (surj _ (Idele.archDegree_pos F).ne').comp
    ((surj n (NeZero.ne n)).comp logEquiv.symm.surjective)

private lemma scaled (t : Multiplicative ℝ) :
    (A).Scalar (MGL.split n F t) (scale F n t) := by
  have e : MGL.split n F t =
      MGL.scalar (Fin n) (Idele.archScalar F (scale F n t)) := by
    change MGL.scalar (Fin n) (Idele.split F _) = _
    rw [Idele.split_apply']; rfl
  rw [e]
  constructor
  · intro v
    change MGL.eval v.toPlace _ = _
    rw [MGL.eval_scalar, Idele.archScalar_finite, map_one]
  · intro v i j
    change archEmb v.Comp ((MGL.eval v.toPlace _).val i j) = _
    rw [MGL.eval_scalar, Idele.archScalar_infinite]
    change archEmb v.Comp ((Matrix.diagonal fun _ => (Idele.scalarAt _ _).val) i j) = _
    rw [Matrix.diagonal_apply, Idele.scalarAt_val]
    split
    · exact archEmb_realHom _ _
    · exact map_zero _


variable [NeZero n]

lemma split (a : ℝ) (ha : 0 < a) :
    ∃ t, (A).Scalar (MGL.split n F t) a := by
  let b : ℝ≥0 := ⟨a, ha.le⟩
  obtain ⟨t, e⟩ := surj_scale F n (Units.mk0 b (show 0 < b from ha).ne')
  exact ⟨t, by simpa only [e] using! scaled F n t⟩

lemma center (g : MGL n (Adele F)) :
    g ∈ (A).center ↔ ∃ γ z a, 0 < a ∧ (A).Scalar z a ∧ g = Atlas.rational γ * z := by
  constructor
  · rintro ⟨⟨γ, t⟩, rfl⟩
    exact ⟨γ, _, _, Units.coe_nnreal_pos _, scaled F n t, rfl⟩
  · rintro ⟨γ, z, a, ha, s, rfl⟩
    obtain ⟨t, s'⟩ := split F n a ha
    have e : z = MGL.split n F t := by
      apply MGL.ext_eval
      rintro (v|v)
      · exact (s.1 v).trans (s'.1 v).symm
      · exact Units.ext (Matrix.ext fun i j => ((A).axis v).injective
          ((s.2 v i j).trans (s'.2 v i j).symm))
    subst z
    exact ⟨⟨γ, t⟩, rfl⟩

end OAI.NumberTheory.Langlands.Carta
