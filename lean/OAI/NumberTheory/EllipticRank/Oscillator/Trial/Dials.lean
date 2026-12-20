module
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Crust
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Sound
public import OAI.NumberTheory.RankCircuits.Ramp.Headphone

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

open Bands Hearth

private theorem debit (r : Row) {t : ℝˢ} (h : |t| ≤ clockCap) :
    invoice E (trialP E r (skipTime t)) (heightN E (rowLevel r)) ≤
      demand E r t + U^1040 := by
  obtain ⟨l,u⟩ := maskP_bounds E r h
  have s := trialP_shift E r (skipTime t) t
  have d := skip_error h
  exact invoice_debit E (by trop) u (by trop) (by trop)

variable [Oven V] (c : Console E V)

private theorem listen_tally (a : Schema E) (r : Row) {t u}
    (h : |t| ≤ clockCap) (g : |u| ≤ clockCap) (d : |t-u| ≤ 4*T) :
    c.DialPair (letterAt 1 r)
      (listenKeys a 1 r (skipTime t)) (listenKeys a 1 r (skipTime u))
      (demand E r t + U^1040) ((t-u)^2) := by
  obtain ⟨_,i,s,l,b⟩ := ears_spec a 1 r
  have m := trial_middle (E:=E) r (skip_cap h)
  have m' := trial_middle (E:=E) r (skip_cap g)
  have k : |trialP E r (skipTime t)-trialP E r (skipTime u)| ≤ 4*T := by
    rw [trialP_shift]; exact skip_dist d
  have e : trialP E r (skipTime t)-trialP E r (skipTime u)-(t-u) ≼ 1 := by
    rw [trialP_shift]; trop [skip_error h,skip_error g]
  have n : (heightN E (rowLevel r) : ℝˢ) ≤ Q 600 := by rw [height_cast]; trop
  have west : Course (westEar a 1 r) (heightN E (rowLevel r)) :=
    ⟨l,n,by brief,by brief,by brief⟩
  have east : Course (eastEar a 1 r) (heightN E (rowLevel r)) :=
    ⟨b,n,by brief,by brief,by brief⟩
  have T₁ : Briefly (trialP E r (skipTime t)) := by brief [skip_terse h]
  have T₂ : Briefly (trialP E r (skipTime u)) := by brief [skip_terse g]
  have both := ((west.tally c m m' T₁ T₂ k e).joint (east.tally c m m' T₁ T₂ k e) i).same s
  rw [add_halves,add_halves] at both
  rw [listen_brine,listen_brine]
  exact both.mono (debit r h)

/-- Combine ears; certify snapped listeners against valuations
from the original times. -/
theorem score_tally (a : Schema E) {f g : Fuel} (h : f.Swing g) :
    c.DialPair (engaged 1 (skipFuel f))
      (activeKeys a 1 (skipFuel f)) (activeKeys a 1 (skipFuel g))
      (f.debit E + U^1041) (f.sigma g ^ 2) := by
  induction f,g,h using Fuel.swing_cases with
  | one r t t' h =>
    rw [Fuel.swing_one,Fuel.ok_one,Fuel.ok_one] at h
    rw [Fuel.sigma_one,sq_abs,Fuel.debit_one,skipFuel_one,skipFuel_one,active_one,active_one]
    exact ((listen_tally c a r h.1 h.2.1 h.2.2).same (engaged_one ..)).mono (by trop)
  | pair r t t' s u u' h =>
    rw [Fuel.swing_pair,Fuel.ok_pair,Fuel.ok_pair] at h
    obtain ⟨⟨ne,ht,hu⟩,⟨_,ht',hu'⟩,dt,du⟩ := h
    have e : ((Fuel.pair r t s u).sigma (.pair r t' s u')) ^ 2 =
        (t-t')^2 + (u-u')^2 := by
      rw [Fuel.sigma_pair]; standardize; exact Real.sq_sqrt (by positivity)
    rw [e,Fuel.debit_pair,skipFuel_pair,skipFuel_pair,active_pair,active_pair]
    exact (((listen_tally c a r ht ht' dt).joint (listen_tally c a s hu hu' du)
      (letter_indep _ ne)).same (engaged_pair ..)).mono (by trop)
