module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Limits modulo time shifts

Utility for the compactness arguments on the cylinders. Compare echoes
with *fixed* positive period. Given internal points in a tube, slip each
point in time to the reference block and take a limit there. This controls
the jets of a periodic field at the original points too: remember that
`CvJet` is convergence of jets, even without convergence of basepoints.

* Extract the echo + limit: `PeriodCompact.slip_cv`. See also
  `slip_time_cv`, for just convergence in time;
  `slip_window` for a slip consistent with window recentering.
* If the times also converge: `unslip_cv` for convergence of original points.
* Bring jet convergence back: `CvJet.of_slip` / `CvJet.of_slip_time`.
* Combined: `PeriodCompact.jet_limit` / `time_jet_limit`.
* As a corollary: `Periodic.sym_tube` for uniform bounds.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Cyl Set

variable {L : ℝ}

/-- Slip to a bounded time and pass to a limit.
Version of `exists_cv_mod` with addition. -/
theorem Cyl.slip_time_cv (hL : 0 < L) (t : ℋ ℝ) :
    ∃ (n : ℋ ℤ) (u : ℝ), Cv (t+n*L) u := /-impl-/ by
  obtain ⟨n, u, h⟩ := exists_cv_mod t hL
  exact ⟨-n, u, by simpa only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] using h⟩

/-- Recenter a whole window around τ at once: for convergence purposes
the slip and the shift taking τ to a fixed center r are interchangeable. -/
theorem Cyl.slip_window (hL : 0 < L) (τ : ℋ ℝ) :
    ∃ (m : ℋ ℤ) (r : ℝ), ∀ (x : ℋ (X 4)) (y : X 4),
      Cv (x + X.cons (r - τ) 0) y → Cv (x + X.cons (m*L) 0) y := /-impl-/ by
  obtain ⟨m, r, h⟩ := slip_time_cv hL τ
  refine ⟨m, r, fun x y hc => tendsto_pi_nhds.mpr (Fin.cases ?_ fun i => ?_)⟩
  · have e := (tendsto_pi_nhds.mp hc 0).add h |>.sub_const r
    rw [add_sub_cancel_right] at e
    refine Cv.congr_ev e ?_
    evt []
    simp only [Pi.add_apply, X.cons_zero]
    abel
  · simpa only [Pi.add_apply, X.cons_succ] using tendsto_pi_nhds.mp hc i.succ

theorem Cyl.PeriodCompact.slip_cv {s : Set (X 4)} (hs : PeriodCompact L s)
    {x : ℋ (X 4)} (hx : Ev (x ∈ s)) :
    ∃ n : ℋ ℤ,
      Ev (x + X.cons (n*L) 0 ∈ s ∩ {z | z 0 ∈ Icc 0 L}) ∧
      ∃ y ∈ s ∩ {z | z 0 ∈ Icc 0 L}, Cv (x + X.cons (n*L) 0) y := /-impl-/ by
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp (hx.mono hs.slip)
  exact ⟨n, hn, exists_cv_mem hs.compact hn⟩

/-- If the times converge and slipped points converge, so do the points
themselves. The limit is an echo of the slipped limit. -/
theorem Cyl.unslip_cv {x : ℋ (X 4)} {t : ℝ} {n : ℋ ℤ} {y : X 4} (hx : Cv (x 0) t)
    (hc : Cv (x + X.cons (n*L) 0) y) :
    ∃ m : ℤ, Cv x (y + X.cons (m*L) 0) := /-impl-/ by
  have h : t - y 0 ∈ AddSubgroup.zmultiples L := by
    refine Cv.mem_closed (hx.sub (tendsto_pi_nhds.mp hc 0)) AddSubgroup.isClosed_of_discreteTopology ?_
    evt []
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  refine ⟨m, tendsto_pi_nhds.mpr (Fin.cases ?_ fun j => ?_)⟩
  · rw [Pi.add_apply, X.cons_zero, ← zsmul_eq_mul, hm, add_sub_cancel]
    exact hx
  · simpa only [Pi.add_apply, X.cons_succ, Pi.zero_apply, add_zero] using
      tendsto_pi_nhds.mp hc j.succ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞} {n : ℋ ℤ}

theorem CvJet.of_slip_time {f : ℋ (ℝ → F)} {g : ℝ → F} {t : ℋ ℝ} {u : ℝ}
    (hp : Ev (Function.Periodic f L)) (hc : CvJet k f (t+n*L) g u) :
    CvJet k f t g u := /-impl-/
  (periodic_iff (hp.mono fun p => p.int_mul n) (Ev.all rfl)).mpr hc

variable {x : ℋ (X 4)}

theorem CvJet.of_slip {f : ℋ (X 4 → F)} {g : X 4 → F} {y : X 4}
    (hp : Ev (Periodic f L)) (hc : CvJet k f (x + X.cons (n*L) 0) g y) :
    CvJet k f x g y := /-impl-/
  (periodic_iff (hp.mono fun p => p.int_mul n) (Ev.all rfl)).mpr hc

/-- A limiting time-jet, even at times escaping to infinity. -/
theorem Cyl.time_jet_limit (hL : 0 < L) {f : ℋ (ℝ → F)} {g : ℝ → F}
    (hp : Ev (Function.Periodic f L))
    (hc : ∀ (t : ℋ ℝ) (u : ℝ), Cv t u → CvJet k f t g u) (t : ℋ ℝ) :
    ∃ u : ℝ, CvJet k f t g u := /-impl-/ by
  obtain ⟨n, u, cv⟩ := slip_time_cv hL t
  exact ⟨u, .of_slip_time hp (hc _ _ cv)⟩

/-- Limiting jet at a point in the fundamental block, from jet convergence
at converging points. See also `Wave.JetsCv` for this hypothesis. -/
theorem Cyl.PeriodCompact.jet_limit {s : Set (X 4)} (hs : PeriodCompact L s)
    {f : ℋ (X 4 → F)} {g : X 4 → F} (hp : Ev (Periodic f L))
    (hc : ∀ x : ℋ (X 4), Ev (x ∈ s) → ∀ y ∈ s, Cv x y → CvJet k f x g y)
    (hx : Ev (x ∈ s)) :
    ∃ y ∈ s ∩ {z | z 0 ∈ Icc 0 L}, CvJet k f x g y := /-impl-/ by
  obtain ⟨n, hm, y, hy, cv⟩ := hs.slip_cv hx
  exact ⟨y, hy, .of_slip hp (hc _ (hm.mono fun h => h.1) _ hy.1 cv)⟩

variable {G : Gauge} {f : X 4 → F}

theorem Cyl.PeriodCompact.sym {s : Set (X 4)} (hs : PeriodCompact L s)
    (hp : Periodic f L) (hf : COn k f s) (hx : Ev (x ∈ s)) :
    G.Sym k f x 1 1 := /-impl-/ by
  obtain ⟨_, _, h⟩ := hs.jet_limit (Ev.all hp) (fun _ _ _ hy => CvJet.fixed (hf _ hy)) hx
  exact h.sym.of_ordinary

/-- Uniform bounds for a fixed periodic field on a tube. -/
theorem Cyl.Periodic.sym_tube (hp : Periodic f L) (hL : 0 < L) {r : ℝ}
    (hf : COn k f (tube r)) (hx : Ev (x ∈ tube r)) :
    G.Sym k f x 1 1 := /-impl-/
  (PeriodCompact.tube hL r).sym hp hf hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
