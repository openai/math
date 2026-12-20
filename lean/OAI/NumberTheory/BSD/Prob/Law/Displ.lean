module

public import OAI.NumberTheory.BSD.Prob.Law.Defs
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.HeckeWeil.AR.Displ

/-!
# Displacement law

Bridge `OAI.NumberTheory.BSD.Law` ↔ `OAI.NumberTheory.HeckeWeil.AR.displ`. Also a call variational formula for flags.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR MeasureTheory
open scoped unitInterval

variable {X : Type*}

section

variable [WBT X]

def displLaw (x y : X) : Law := ⟨displ x y, displ_int x y⟩

variable (x y : X)

lemma μ_displLaw : (displLaw x y).μ = displ x y := rfl

@[simp] lemma mass_displLaw : (displLaw x y).mass = rate X := displ_mass ..

@[simp] lemma mean_displLaw : (displLaw x y).mean = len y - len x := displ_mean ..

@[simp] lemma absMean_displLaw : (displLaw x y).absMean = d1 x y := displ_abs ..

@[simp] lemma sq_displLaw : (displLaw x y).Sq := displ_sq ..

lemma second_displLaw_eq : (displLaw x y).second = area x y := displ_area ..

@[simp] lemma call_displLaw (s : ℝ) : (displLaw x y).call s = call x y s := displ_call ..

@[simp] lemma rev_displLaw : (displLaw x y).rev = displLaw y x := by
  apply Law.μ_injective
  rw [Law.μ_rev, μ_displLaw, displ_rev, μ_displLaw]

@[simp] lemma put_displLaw (s : ℝ) : (displLaw x y).put s = call y x (-s) := by
  simpa using (Law.call_rev (displLaw x y) (-s)).symm

lemma displLaw_self : displLaw x x = (1 : Law).amp (rate X) := by
  apply Law.μ_injective
  rw [μ_displLaw, displ_self, Law.μ_amp, Law.μ_one]
  rfl

lemma displLaw_shift_right (s : ℝ) :
    displLaw x (shift y s) = (displLaw x y).shift s := by
  apply Law.μ_injective
  rw [Law.μ_shift, μ_displLaw, μ_displLaw, displ_shift_right]

lemma displLaw_chord (t : I) :
    displLaw x (chord x y t) = (displLaw x y).scale t := by
  apply Law.μ_injective
  rw [Law.μ_scale, μ_displLaw, μ_displLaw, displ_chord]

end

@[simp] lemma second_displLaw [BT X] (x y : X) :
    (displLaw x y).second = dist x y ^ 2 :=
  (second_displLaw_eq ..).trans (area_bt ..)

lemma displLaw_dil [WBTCone X] (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    displLaw (dil s x) (dil s y) = (displLaw x y).scale s := by
  apply Law.μ_injective
  rw [Law.μ_scale, μ_displLaw, μ_displLaw, displ_scale_dil _ _ hs]

variable [Flags X]

@[simp] lemma tail'_displLaw (x : X) (s : ℝ) :
    (displLaw 0 x).tail' s = len (cut x s) := tail_displ ..

/-! ## Variational formula -/

lemma pair_ind_le_gap (x : X) (U : Obj X) :
    pair x (ind U) ≤ gap x 0 := by
  rw [← integral_layer_pair, ← integral_gap_cut]
  refine integral_mono (integrable_layer_pair ..) (integrable_gap_cut ..) (fun t => ?_)
  rw [layer, pair_ind, pair_ind, gap_eq, cut_zero]
  split
  · simpa using len_mono (show cut x t ⊓ U ≤ U from inf_le_right)
  · simpa using len_mono (show cut x t ⊓ U ≤ cut x t from inf_le_left)

lemma pair_ind_cut_zero (x : X) : pair x (ind (cut x 0)) = gap x 0 := by
  rw [← integral_layer_pair, ← integral_gap_cut]
  congr 1
  ext t
  rw [layer, pair_ind, pair_ind, gap_eq, cut_zero]
  split
  · next ht => simp [antitone_cut x ht]
  · next ht => simp [antitone_cut x (le_of_not_ge ht)]

lemma pair_ind_le_call (x : X) (U : Obj X) (s : ℝ) :
    pair x (ind U) - s * len U ≤ call 0 x s := by
  rw [call_left]
  simpa [pair_shift_left, sub_eq_add_neg] using pair_ind_le_gap (shift x (-s)) U

lemma pair_ind_cut_sub (x : X) (s : ℝ) :
    pair x (ind (cut x s)) - s * len (cut x s) = call 0 x s := by
  rw [call_left]
  simpa [pair_shift_left, sub_eq_add_neg, cut_shift]
    using pair_ind_cut_zero (shift x (-s))

end OAI.NumberTheory.BSD
