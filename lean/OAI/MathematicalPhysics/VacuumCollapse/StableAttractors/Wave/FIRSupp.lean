module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRPeriodAux

-- internal

/-!
# Extra results for supported evolution
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

open FIR -- internal

variable {ι : Type} [Fintype ι] {D : Set (X 3)}

/-- Trace norm equivalence, physical vs projected, for supported fields. -/
theorem CylDomain.energy_trace (hd : CylDomain D) :
    ∃ C > 0, ∀ {t u : ℝ}, t < u → ∀ {h : X 4 → ι → ℝ}, CylReg 2 .supp D t u h → ∀ r ∈ Icc t u,
      let J := norm2 (volume.restrict D) (slice (jet h (pd 0 h)) r)
      let Y1 := (Y ι).norm 1 (cylTrace .supp D h r)
      J ≤ C * Y1 ∧ Y1 ≤ C * J := /-impl-/ by
  refine ⟨max (costA ι) (max 1 (costB ι)), by positivity, ?_⟩
  intro t u htu h hh r hr
  obtain ⟨_, m⟩ := hh.model₂ hd htu
  exact ⟨(m.phys_le hr).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      ((Y ι).norm_nonneg ..)),
    (m.trace_le hr rfl).trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) (norm2_nonneg ..))⟩

variable {t u : ℝ}

theorem CylReg.trace_sub {bc : Boundary} {h j : X 4 → ι → ℝ}
    (hh : CylReg 2 bc D t u h) (hj : CylReg 2 bc D t u j)
    (hd : CylDomain D) (htu : t < u) {r : ℝ} (hr : r ∈ Icc t u) :
    cylTrace bc D (h - j) r = cylTrace bc D h r - cylTrace bc D j r := /-impl-/ by
  exact hh.sub_trace hj hd htu hr

namespace LinearBlock.CylValid

variable {b : LinearBlock ι} {k : ℕ}

/-- Supported forward solve for a period-translation-invariant operator
that agrees with the block equation (cf. FIR.Retarded). -/
theorem retarded_supp (hb : b.CylValid k .supp D t u) (hk : 200 ≤ k)
    {F : (X 4 → ι → ℝ) → X 4 → ι → ℝ}
    (hF : ∀ {y}, CylReg 2 .supp D t u y → EqOn (b.resid y) (F y) (cyl D t u))
    (hc : ∀ (m : ℤ) (y), (fun x => F y (x + X.cons (m * (u - t)) 0)) =
      F (fun x => y (x + X.cons (m * (u - t)) 0)))
    (hj : b.Seam k D t u)
    {p : X 4 → ι → ℝ} (hp : COn 200 p {x | x.tail ∈ D})
    (hz : ∀ x : X 4, x 0 ≤ t → p x = 0) (hs : ∀ x : X 4, x.tail ∉ D → p x = 0) :
    ∃ y, COn 100 y {x | x.tail ∈ D} ∧
      (∀ x : X 4, x 0 ≤ t → y x = 0) ∧ (∀ x : X 4, x.tail ∉ D → y x = 0) ∧
      EqOn (F y) p {x | x.tail ∈ D} := /-impl-/ by
  have z : EqOn p 0 (Early D t) := fun x hx => hz x hx.1
  obtain ⟨g, reg, gz, sol⟩ := hb.forward hk hF hc hj ⟨hp, fun _ => hs⟩
    (n := 0) (by simpa)
  simp only [Int.cast_zero, zero_mul, add_zero] at gz
  refine ⟨g, reg.smooth, fun x hx => ?_, reg.supp rfl, sol⟩
  by_cases hy : x.tail ∈ D
  · exact gz ⟨hx, hy⟩
  · exact reg.supp rfl x hy

end LinearBlock.CylValid

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
