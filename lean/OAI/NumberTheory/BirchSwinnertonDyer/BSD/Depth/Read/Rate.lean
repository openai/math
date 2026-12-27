module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Linear tail decay rates

`decay r K d = -max (d - r) 0 / K`: a log-weight that vanishes to
the left of `r` and is linear to the right. Here the shift `r` may
be arbitrary; `K > 0` controls the rate.

The useful uniform estimates let `r` and `K` vary moderately with
the parameter (we do not require `1 / K` to vary moderately).
For example, after giving the depth `d` only logarithmic cost in
the parameter, weights of this form can be summed over `d ≥ a`,
recovering the weight at `a`. This uses the *extra decay*
`decay r K a - decay r K d` to pay for the sum; if `a` is moderate,
then `d` is moderate in that extra decay.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.Depth.Read

def decay (r K d : ℝ) : ℝ := -max (d - r) 0 / K

structure Rate {A : Type*} (u r K : A → ℝ) : Prop where
  shift : Moderate u r
  scale : Moderate u K
  pos : ∀ i, 0 < K i

section
variable {r s K K' d a : ℝ}

theorem decay_of_le (h : d ≤ r) : decay r K d = 0 := by
  simp [decay, h]

theorem decay_of_ge (h : r ≤ d) : decay r K d = (r - d) / K := by
  simp [decay, h]

@[simp] theorem decay_self (r K : ℝ) : decay r K r = 0 :=
  decay_of_le le_rfl

theorem decay_nonpos (hK : 0 ≤ K) : decay r K d ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) hK

theorem decay_step (r K : ℝ) (ha : a ≤ d) :
    decay r K d = decay r K a + decay (max r a) K d := by
  rcases le_total a r with har | har
  · rw [max_eq_left har, decay_of_le har, zero_add]
  · rw [max_eq_right har, decay_of_ge har, decay_of_ge ha, decay_of_ge (har.trans ha)]
    ring

theorem decay_anti (hK : 0 ≤ K) : Antitone (decay r K) := by
  intro a d ha
  rw [decay_step _ _ ha]
  exact add_le_of_nonpos_right (decay_nonpos hK)

theorem decay_mono (hK : 0 < K) (hK' : K ≤ K') (hr : r ≤ s) :
    decay r K d ≤ decay s K' d := by
  simp only [decay, neg_div, neg_le_neg_iff]
  gcongr

theorem decay_add_right (r K d a : ℝ) : decay r K (d + a) = decay (r - a) K d := by
  simp only [decay, show d + a - r = d - (r - a) by ring]

theorem decay_add_left (r K a d : ℝ) : decay r K (a + d) = decay (r - a) K d :=
  add_comm a d ▸ decay_add_right r K d a

theorem abs_le_decay (r : ℝ) (hK : 0 < K) (ha : a ≤ d) :
    |d| ≤ |a| + |r| + K * (-decay r K d) := by
  rw [decay, neg_div, neg_neg, mul_div_cancel₀ _ hK.ne']
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h]
    linarith [le_abs_self r, le_max_left (d - r) 0, abs_nonneg a]
  · rw [abs_of_nonpos h]
    linarith [neg_le_abs a, le_max_right (d - r) 0, abs_nonneg r]

end

namespace Rate

variable {A : Type*} {u r K a d : A → ℝ}

theorem const (u : A → ℝ) (r : ℝ) {K : ℝ} (hK : 0 < K) :
    Rate u (fun _ => r) (fun _ => K) :=
  ⟨Moderate.const .., Moderate.const .., fun _ => hK⟩

theorem comp (h : Rate u r K) {B : Type*} (f : B → A) :
    Rate (fun i => u (f i)) (fun i => r (f i)) (fun i => K (f i)) :=
  ⟨h.shift.comp f, h.scale.comp f, fun _ => h.pos _⟩

theorem mono (h : Rate u r K) {v : A → ℝ} (hv : Poly v u) : Rate v r K :=
  ⟨h.shift.mono hv, h.scale.mono hv, h.pos⟩

theorem reindex (h : Rate u r K) {B : Type*} {v : B → ℝ}
    (f : B → A) (hf : Poly v (fun i => u (f i))) :
    Rate v (fun i => r (f i)) (fun i => K (f i)) :=
  (h.comp f).mono hf

theorem shift_max (h : Rate u r K) (ha : Moderate u a) :
    Rate u (fun i => max (r i) (a i)) K :=
  ⟨h.shift.max ha, h.scale, h.pos⟩

theorem shift_sub (h : Rate u r K) (ha : Moderate u a) :
    Rate u (fun i => r i - a i) K :=
  ⟨h.shift.sub ha, h.scale, h.pos⟩

/-- Recover moderate depth from a lower bound and moderate (minus) decay.
Useful in regrading series. -/
theorem moderate (h : Rate u r K) (ha : Moderate u a)
    (had : ∀ i, a i ≤ d i)
    (hd : Moderate u (fun i => -decay (r i) (K i) (d i))) :
    Moderate u d :=
  ((ha.abs.add h.shift.abs).add (h.scale.mul hd)).of_le'
    (fun i => abs_le_decay _ (h.pos i) (had i))

theorem moderate_floor (h : Rate u r K) (ha : Moderate u a)
    (had : ∀ i, a i ≤ d i)
    (hd : Moderate u (fun i => (⌊-decay (r i) (K i) (d i)⌋₊ : ℝ))) :
    Moderate u d := by
  apply h.moderate ha had
  refine (hd.add (Moderate.const u 1)).of_le' fun i => ?_
  rw [abs_of_nonneg (neg_nonneg.mpr (decay_nonpos (h.pos i).le))]
  exact (Nat.lt_floor_add_one _).le

end Rate

end BSD.Depth.Read

end OAI.NumberTheory.BirchSwinnertonDyer
