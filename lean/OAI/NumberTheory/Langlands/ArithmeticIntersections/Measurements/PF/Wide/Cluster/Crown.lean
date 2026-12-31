module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Spire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster.Event

/-!
# Singleton sensor dictionary
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster

variable {N L : Type} (r : Cluster N L)

section
variable [Finite L] [Nontrivial N] [VerticalSystem] (S : Samples N)

lemma solo_paint [Subsingleton r.I] (i : r.I)
    (w : r.W → Plane) (f : r.I → Plane → ℝ) (c d) :
    solo S r.apt r.symbol c (Set.range w) (fun x => r.F.emb (r.y i x)) (f i) d =
      r.paint S c d w f := by
  unfold solo paint
  congr 3
  funext p j
  simp only [canvas, sense, iSup_subtype, iSup_range]
  congr 2
  refine le_antisymm (le_iSup_of_le i le_rfl) (iSup_le fun k => ?_)
  rw [Subsingleton.elim k i]
  exact le_rfl

theorem ray_paint [Subsingleton r.I] [TestAPI]
    (i : r.I) (hy : ∀ x, IsIntegral ℤ (r.y i x))
    (w : r.W → Plane) (hw : 0 ∈ Set.range w)
    {f : r.I → Plane → ℝ} (hf : IsDepth (f i)) (c d) :
    Ray S (fun t => r.paint S (t * c) (t • d)
      (fun j => t • w j) (fun k q => t * f k q)) :=
  (Spire.ray_solo S r.apt r.symbol c r.F (r.y i) w d hy hw hf).congr fun t _ =>
    r.solo_paint S i _ (fun k q => t * f k q) ..

end


open _root_.MeasureTheory Exposure
open scoped RealInnerProductSpace ENNReal

/-- Ordinary excess condition. -/
@[expose] def Affordable (w : r.W → Plane) (f : r.I → Plane → ℝ) : Prop :=
  ∀ i, (∫⁻ q, ENNReal.ofReal (f i q - ⨆ j, ⟪w j, q⟫) ∂Λ Plane) < ∞

lemma Affordable.fair [Reading.BranchLaws] {p : ℕ} [Fact p.Prime] (σ : r.F →+* QpBar p)
    (c : ℝ) {w f} (h : r.Affordable w f) (hw : 0 ∈ Set.range w)
    (hf : ∀ i, IsDepth (f i)) : (r.event σ c w f).Fair where
  zero := hw
  read _ := Reading.valid_physical _
  depth i := ExtendedTest.ofReal_lsc.mpr (hf i)
  cheap i := by
    refine (lintegral_mono fun q => ?_).trans_lt (h i)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⟪w j, q⟫)
    change ENNReal.ofReal (f i q) - (⨆ j, ENNReal.ofReal ⟪w j, q⟫) ≤ _
    rw [← hj]
    refine tsub_le_iff_right.mpr ?_
    conv_lhs => rw [← sub_add_cancel (f i q) ⟪w j, q⟫]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl (le_iSup_of_le j le_rfl))


lemma Affordable.scale {w f} (h : r.Affordable w f) {t : ℝ} (ht : 0 ≤ t) :
    r.Affordable (fun j => t • w j) (fun i q => t * f i q) := by
  intro i
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := t)) (h i))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro q
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⟪w j, q⟫)
  dsimp only
  rw [← ENNReal.ofReal_mul ht, mul_sub, ← hj, ← real_inner_smul_left]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (le_ciSup (Finite.bddAbove_range _) j) _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster
