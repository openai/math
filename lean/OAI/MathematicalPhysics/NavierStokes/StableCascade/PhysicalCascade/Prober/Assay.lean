module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober.Probe
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Lapse
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus

/-!
# Single-history residual test

Calibration lets us load a play from the hypotheses of a year-renewal
test in Paper IV and test a single-history field.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Calendar Set
open scoped FastVector

namespace Prober.Reading

open Score

variable [Scale] [P : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i a j : ℕ} {p : GeoBudget} {f : Film}
variable [sep : Separated P] [Funded i] [Stamped i] [Snapshots i]

variable {u v : Flow} (h : Reading i p a j f u)
variable (hv : (f.site i a j).Vort p u v)

section
include h hv

omit sep [Funded i] [Stamped i] in
lemma static (np : ¬ Positive i j) {x} (hx : x ∈ Lens.arena i a j) :
    (f a (j + 1)).error v x =
    (f a j).error u x - ((f a (j + 1)).q x - (f a j).q x) := by
  have zero := (not_lt.mp (h.rate.duration_pos.not.mpr np)).antisymm h.rate.prices.nonneg
  have h := hv _ hx
  change ‖Cubature.defect _ (f a j).duration _ _ _ _‖ ≤ _ * (f a j).duration at h
  rw [zero, Cubature.defect_short, Pi.sub_apply, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  rw [Spot.error, Spot.error, h, sub_sub_sub_cancel_right]

variable [Reserves i]

lemma mark [Laid i] (ha : a = 0) :
    Marked i j ((f a j).error u) ((f a (j + 1)).error v) := by
  have cut : receiptErr i ≤ cutFee i := by unfold receiptErr; bank []
  subst a
  constructor
  · rintro rfl x hx
    have e : (∑ b ∈ Markers.donors i, edit i (f.raw 0 (dona i)) b x) =
        ∑ b ∈ Markers.donors i, b.read ((f 0 (dona i)).error u) x :=
      Finset.sum_congr rfl (fun _ hb => congrFun (h.correct (h.donor hb)) x)
    rw [h.static hv (not_positive_dona i) hx, ← e, sub_sub_sub_cancel_left, norm_sub_rev]
    exact (Snapshots.donation h.roll.paid x).trans cut
  · rintro rfl x hx
    rw [h.static hv (not_positive_leave i) hx, norm_sub_rev, sub_sub_cancel]
    exact (Snapshots.abandon h.roll.paid x).trans cut
  · rintro rfl x hx
    rw [h.static hv (not_positive_assign i) hx, ← Pi.sub_apply,
      Snapshots.assign_jump h.roll.paid, h.correct h.main]

lemma move [Profile i] [PaidUp i] (hj : j < K i) :
    Move .single i p.ν a j (f a j).duration u ((f a j).error u) ((f a (j + 1)).error v) where
  jet _ hx := ((h.bound hx).order (by decide)).weaken (by bank [])
  paused np _ hx ha := by
    rw [h.static hv np hx, q_paused h.roll hj np ha, sub_self, sub_zero]
  positive pos := by
    refine ⟨0, .zero, fun x hx => ?_⟩
    change ‖Cubature.defect _ _ _ (curl u - _) (curl v - _) x - _ • (0 : R3)‖ ≤ _
    rw [smul_zero, sub_zero, Cubature.defect_sub _ _ _ (h.u_safe.curl.two x) (h.q_safe.two x)]
    have charge : p.ε + tier i a ≤ dustFee i a := by
      rw [h.cost.ε, tier, dustFee]
      split <;> bank []
    apply le_trans _ (mul_le_mul_of_nonneg_left charge h.rate.prices.nonneg)
    rw [mul_add, mul_comm _ p.ε]
    exact norm_sub_le_of_le (hv x hx) (h.motion pos hx)

end

variable [Reserves i] [Profile i] [Laid i] [PaidUp i]

/-- The hypotheses in `Site.Renews` set up a play. -/
public theorem play {c : ℕ} (cost : Cost i p) (roll : Roll i a f) (hc : c ≤ K i)
    (u : ℕ → Flow)
    (obs : ∀ j < c, Observation i p a j f (u j))
    (vort : ∀ j < c, (f.site i a j).Vort p (u j) (u (j + 1))) :
    Play .single i p a f c u (fun j => (f a j).error (u j)) := by
  have read {j} (hj : j < c) : Reading i p a j f (u j) :=
    ⟨cost, roll, hj.le.trans hc, obs j hj⟩
  exact {
    cost := cost
    roll := roll
    knot := hc
    observe hj := obs _ hj
    prior req := (obs _ req.lt).aims
    ready hj := ⟨(read hj).safe, fun _ hx =>
      (((read hj).bound hx).order (by decide)).weaken (by bank [])⟩
    marked hj := (read hj).mark (vort _ hj)
    correction := ⟨fun j => (f a j).error (u j), {
      move hj := (read hj).move (vort _ hj) (hj.trans_le hc)
      change _ _ := by rw [sub_self, norm_zero, corrFee]; split <;> bank []
    }⟩
  }

end Prober.Reading

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
