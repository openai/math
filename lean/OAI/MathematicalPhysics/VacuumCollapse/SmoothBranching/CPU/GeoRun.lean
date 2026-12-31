module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoTrail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale

/-!
# Kicked rays on calendar windows

`Travels`: a string in the sense of Ch3. Here we formulate it
continuously, i.e., interpolated through all slice times, with an
error against true flow allowed on *any* bounded subinterval. "Bounded"
as well as "standard", etc. in this description refer to level YY.

Sets the notation for Ch–k, Vd. See also `CPU.Geo.Trail`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Bichar Set Ultra Param

local notation "limb" => Budget.level YY

/-- Basic admissibility in a time interval: goes forward through
the chamber with nonzero momentum. -/
def Follows (s t : Hy ℝ) (f : Hy Track) : Prop :=
  Ev (s ≤ t ∧ ∀ u ∈ Icc s t, f.Ok u)

section
variable [Scale]

/-- Short-gap kicks negligible against arbitrary standard powers of
log inverse wavelength. -/
def SlowBeat (g : Hy Met) (s t : Hy ℝ) (f : Hy Track) : Prop :=
  ∀ ⦃u v : Hy ℝ⦄, Ev (u ∈ Icc s t) → Ev (v ∈ Icc s t) → v - u ≲[limb] 1 →
    f.err g u v ≺[Budget.poly YY L] 1

/-- Short-gap kicks costing a given amount (typically appreciably
positive; then `FastBeat` implies `SlowBeat`). -/
def FastBeat (g : Hy Met) (a s t : Hy ℝ) (f : Hy Track) : Prop :=
  ∀ ⦃u v : Hy ℝ⦄, Ev (u ∈ Icc s t) → Ev (v ∈ Icc s t) → v - u ≲[limb] 1 →
    f.err g u v ≲[sub] hh ^ a

/-- String in a time interval, with small kicks. -/
def Travels (g : Hy Met) (s t : Hy ℝ) (f : Hy Track) : Prop :=
  Follows s t f ∧ t - s ≲[limb] L ∧ SlowBeat g s t f

end

variable {g : Hy Met} {a a' s t u v s' t' : Hy ℝ} {f : Hy Track}

namespace Follows
variable (hf : Follows s t f)
include hf

theorem le : Ev (s ≤ t) := Ev.left hf

theorem left : Ev (s ∈ Icc s t) := hf.le.mono (fun h => left_mem_Icc.mpr h)
theorem right : Ev (t ∈ Icc s t) := hf.le.mono (fun h => right_mem_Icc.mpr h)

theorem ok (hu : Ev (u ∈ Icc s t)) : Ev (f.Ok u) := by
  filter_upwards [hf, hu] with i hf hu
  exact hf.2 _ hu

theorem pos (hu : Ev (u ∈ Icc s t)) : Ev (0 < f.freq u) :=
  (hf.ok hu).mono fun h => norm_pos_iff.mpr h.1

theorem mono (hs : Ev (s ≤ s')) (he : Ev (s' ≤ t')) (ht : Ev (t' ≤ t)) :
    Follows s' t' f := by
  filter_upwards [hf, hs, he, ht] with i hf hs he ht
  exact ⟨he, fun u hu => hf.2 u (Icc_subset_Icc hs ht hu)⟩

end Follows

private theorem expand (hu : Ev (u ∈ Icc s' t')) (hs : Ev (s ≤ s')) (ht : Ev (t' ≤ t)) :
    Ev (u ∈ Icc s t) := by
  filter_upwards [hu, hs, ht] with i hu hs ht
  exact Icc_subset_Icc hs ht hu

variable [Scale]

theorem SlowBeat.mono (hf : SlowBeat g s t f) (hs : Ev (s ≤ s')) (ht : Ev (t' ≤ t)) :
    SlowBeat g s' t' f :=
  fun _ _ hu hv => hf (expand hu hs ht) (expand hv hs ht)

theorem FastBeat.mono (hf : FastBeat g a s t f) (hs : Ev (s ≤ s')) (ht : Ev (t' ≤ t)) :
    FastBeat g a s' t' f :=
  fun _ _ hu hv => hf (expand hu hs ht) (expand hv hs ht)

theorem FastBeat.of_le (hf : FastBeat g a s t f) (h : Scale.Ok) (he : Ev (a' ≤ a)) :
    FastBeat g a' s t f :=
  fun _ _ hu hv d => (hf hu hv d).trans (h.rpow_le he)

theorem FastBeat.slow (hf : FastBeat g a s t f) (h : Scale.Ok)
    (ha : Std YY a) (hp : Ev (0 < a)) :
    SlowBeat g s t f :=
  fun _ _ hu hv d hm => h.strict_rpow ha hp
    ((hm.mono h.huge.poly_log_le).trans (hf hu hv d))

namespace Travels
variable (hf : Travels g s t f)
include hf

theorem follows : Follows s t f := hf.1
theorem le : Ev (s ≤ t) := hf.follows.le
theorem left : Ev (s ∈ Icc s t) := hf.follows.left
theorem right : Ev (t ∈ Icc s t) := hf.follows.right
theorem duration : t - s ≲[limb] L := hf.2.1
theorem slow : SlowBeat g s t f := hf.2.2

theorem dur (hu : Ev (u ∈ Icc s t)) (hv : Ev (v ∈ Icc s t)) : v - u ≲[limb] L := by
  refine Budget.Bound.trans ?_ hf.duration
  refine Budget.of_bound _ (.of_abs_le ?_)
  filter_upwards [hu, hv] with i hu hv
  exact le_trans (abs_le.mpr ⟨by rw [neg_sub]; exact sub_le_sub hv.1 hu.2,
    sub_le_sub hv.2 hu.1⟩) (le_abs_self (t - s))

theorem mono (hs : Ev (s ≤ s')) (he : Ev (s' ≤ t')) (ht : Ev (t' ≤ t)) :
    Travels g s' t' f :=
  let w := hf.follows.mono hs he ht
  ⟨w, hf.dur (expand w.left hs ht) (expand w.right hs ht), hf.slow.mono hs ht⟩

end Travels

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
