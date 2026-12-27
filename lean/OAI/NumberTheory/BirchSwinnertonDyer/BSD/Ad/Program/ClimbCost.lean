module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Vessel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Warm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer.LayerTail

/-!
Raw cost of diagonal GL by spectrum second moment.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open MeasureTheory _root_.Filter Filter Topology Set

namespace Program

variable {A : Slot} [Live A] {s : Profile A}

private def raised (e : Env) (s : Profile A) : Program e A := push (e.climb s).mat 0

omit [Live A] in
private theorem mono_raised (e : Env) : Monotone (raised e (A:=A)) := by
  intro x y k
  have h : raised e (x-y) ≤ (0 : Program e A) :=
    e.cost_base _ (.climb (Eventually.of_forall fun i a => sub_nonpos.mpr (k i a)))
  have h := push_mono (e.climb y).mat h
  rw [raised, push_push, ← BasisChange.mul_mat, ← Place.climb_add, add_sub_cancel] at h
  exact h

private theorem pp_raised (e : Env) (s : Profile A) : (raised e s).PP A.own :=
  (PP.zero (e.fits_own A)).push (e.climb s).surj

private theorem v_raised (e : Env) (s : Profile A) :
    (raised e s).v A.own = e.ζ s.avg := by
  rw [raised, v_change (PP.zero (e.fits_own A)), v_zero (e.fits_own A),
    zero_add, Place.tally_jac_climb]

variable {e : Env}

private theorem affordable_raised (h : e.RMS s) : Affordable A.own (raised e s) 0 := by
  have i := h.spectrum_int
  refine ⟨_, (P2.Layer.tail_sq ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
    h.spectrum_sq)).1, fun t _ => ?_⟩
  have up : raised e (.flat t) ≤ raised e (s ⊔ Profile.flat t) := mono_raised e le_sup_right
  rw [shift, ← Place.climb_flat, ← raised]
  refine (fee_mono (pp_raised ..) (pp_raised ..) (pp_raised ..)
    (mono_raised e (le_sup_left (b := Profile.flat t)))).trans ?_
  have lin (x y : Profile A) : (x + y).avg = x.avg + y.avg := by ext; simp
  rw [fee_eq up, v_raised, v_raised, ← map_sub,
    show s ⊔ Profile.flat t = s.map (fun x => (x-t)⁺) + Profile.flat t by
      ext; simp [posPart_def]; grind,
    lin, add_sub_cancel_right, e.ζ_cash.mpr (h.call t), e.cash_le]
  exact integral_mono ((i.sub (integrable_const _)).pos_part)
    ((i.abs.sub (integrable_const _)).pos_part)
    (fun x => max_le_max (sub_le_sub_right (le_abs_self x) _) le_rfl)

public theorem ready_climb (h : e.RMS s) : e.Ready (e.climb s) := by
  refine ⟨pp_raised .., affordable_raised h, ?_⟩
  have k := Affordable.push (pp_raised ..) (.zero (e.fits_own A)) (affordable_raised h.neg)
    (e.climb s).surj
  rw [raised, push_push, ← BasisChange.mul_mat, ← Place.climb_add] at k
  simpa using k

end Program
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
