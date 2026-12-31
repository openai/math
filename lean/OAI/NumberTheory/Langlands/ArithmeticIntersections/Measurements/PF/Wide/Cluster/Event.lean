module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Fair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ToGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Underlying observation of a cluster reading

Interpretation at each sample as:
a managed observation (Scope meaning, realization, simultaneous
on sectors with fixed y-values), center score, and pullback via symbol.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster

open Exposure MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {N L : Type} (r : Cluster N L)
variable {p : ℕ} [Fact p.Prime] (σ : r.F →+* QpBar p)

/-- Value being read. -/
theorem physical_eq (h : r.Valid) (i x) :
    (letter (σ (r.y i x)) : Cp p) = algebraMap _ _ (σ (r.y i x)) :=
  val_letter (integral_norm (h.integral ..) _)

def event (c : ℝ) (u : r.W → Plane) (f : r.I → Plane → ℝ) :
    Request p N r.X r.I r.W :=
  ⟨r.apt, c, u, (fun i => .physical (fun x => letter (σ (r.y i x)))),
    (fun i q => ENNReal.ofReal (f i q))⟩

abbrev showAt (t c : ℝ) :=
  r.event σ c (fun j => t • r.m.w j) (fun i q => t * r.m.f i q + 0)

theorem fair [Reading.BranchLaws] (h : r.Valid) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    (r.showAt σ t c).Fair where
  zero := by
    obtain ⟨j, e⟩ := h.model.zero_mem
    exact ⟨j, by simp [showAt, event, e]⟩
  read i := Reading.valid_physical _
  depth i := ExtendedTest.ofReal_lsc.mpr (r.m.isDepth t 0 i)
  cheap i := by
    refine lt_of_le_of_lt ?_
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := t)) (h.model.excess_lt i))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro q
    dsimp only
    rw [← ENNReal.ofReal_mul ht, mul_sub,
      ENNReal.ofReal_sub _ (mul_nonneg ht (h.model.g_nonneg _))]
    simp only [showAt, event, Request.support, add_zero]
    refine tsub_le_tsub_left ?_ _
    obtain ⟨j, e⟩ := exists_eq_ciSup_of_finite (f := fun j => ⟪r.m.w j, q⟫)
    rw [Model.g, ← e]
    exact le_iSup_of_le j (by rw [real_inner_smul_left])

variable [Finite L] [Nontrivial N] [VerticalSystem] [TestAPI] (B : Samples N)

theorem underlying (p : Nat.Primes) (k : B.sample p)
    (c : ℝ) (s : r.X → ℝ)
    (u : r.W → Plane) {f : r.I → Plane → ℝ} (hf : ∀ i, IsDepth (f i)) :
    let R := r.event ((B.emb p k).comp r.F.emb) c u f
    let d := B.loc p k
    r.paint B c s u f p k = ((R.exactObs d).val * d.D.score (0, c) id s).pull r.symbol := by
  intro R d
  let y := fun i x => B.emb p k (r.F.emb (r.y i x))
  have eq : d.D.vertState c (sense d r.apt y u f) = R.exactObs d := by
    rw [vert_sense d c _ y u hf]
    refine congrArg₂ _ (iSup_congr fun j => ?_) (iSup_congr fun i => ?_)
    · change d.D.record (r.apt.star _, (u j).im + c) id = _
      rw [add_comm]
      rfl
    · exact (d.etest_ofReal r.apt c (Reading.valid_physical _) (hf i)).symm
  change (d.D.vert c ((sense d r.apt y u f).val * d.D.score 0 id s)).pull r.symbol = _
  rw [Scene.vert_mul, Scene.vert_score, ← eq]
  rw [show higher c (0 : Book N) = (0, c) from Prod.ext rfl (zero_add c)]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster
