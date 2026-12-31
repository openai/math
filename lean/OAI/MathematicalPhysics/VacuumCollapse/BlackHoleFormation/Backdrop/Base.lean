module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec

/-!
# The late-time backdrop

A `Backdrop` records an auxiliary exterior obtained by the Kerr stability
result, with marking of the parameters in that result. It doesn't need to know
what came before. There is a notion of sufficiently nice backdrop, relative to
which one can state all kinds of estimates on horizons, delays, etc. We can ask
for the initial error small enough, and even a version with error small compared
to the reference spin. We split the shared structure and its filters off here
to simplify collecting the possible kinds of estimates in one application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Filter Topology Kerr

structure Backdrop where
  k : ℕ
  /-- Target Kerr parameters near zero, convention of `Kerr.Model`. -/
  p : V 4
  /-- Rescaled metric for positive `x`. -/
  g : V 4 → Mat 4 4
  m : Motion
  /-- Size of error after allowing for constants. -/
  ε : ℝ

namespace Backdrop

/-- Stability theorem conclusions with lower bound on differentiability order
and upper bounds on parameter size and error. -/
structure Valid (d : Backdrop) (n : ℕ) (δ : ℝ) : Prop where
  order : n ≤ d.k
  small : ‖d.p‖ ≤ δ
  pos : 0 < d.ε
  le : d.ε ≤ δ
  settles : Settles d.k d.p d.g d.m d.ε

/-- Small even compared to spin. -/
structure Spinning (d : Backdrop) (n : ℕ) (δ : ℝ) : Prop extends d.Valid n δ where
  spin : d.ε ≤ δ * rad (Model.spin d.p)

variable {d : Backdrop} {n k : ℕ} {δ η : ℝ}

lemma Valid.mono (h : d.Valid k η) (ho : n ≤ k) (he : η ≤ δ) : d.Valid n δ :=
  ⟨ho.trans h.order, h.small.trans he, h.pos, h.le.trans he, h.settles⟩

lemma Spinning.mono (h : d.Spinning k η) (ho : n ≤ k) (he : η ≤ δ) :
    d.Spinning n δ :=
  ⟨h.toValid.mono ho he, h.spin.trans (mul_le_mul_of_nonneg_right he (rad_nonneg _))⟩

def boundsFilter (V : Backdrop → ℕ → ℝ → Prop)
    (mono : ∀ ⦃d k η n δ⦄, V d k η → n ≤ k → η ≤ δ → V d n δ) : Filter Backdrop where
  sets := {s | ∃ n, ∃ δ > 0, ∀ d, V d n δ → d ∈ s}
  univ_sets := ⟨0, 1, one_pos, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨n, δ, hp, h⟩ hsub
    exact ⟨n, δ, hp, fun d v => hsub (h d v)⟩
  inter_sets := by
    rintro _ _ ⟨n, δ, hp, h⟩ ⟨n', δ', hp', h'⟩
    exact ⟨max n n', min δ δ', lt_min hp hp', fun d v =>
      ⟨h d (mono v (le_max_left ..) (min_le_left ..)),
       h' d (mono v (le_max_right ..) (min_le_right ..))⟩⟩

/-- Validity bounds may be requested as tightly as needed. -/
def general := boundsFilter Valid (fun _ _ _ _ _ h => h.mono)

/-- Also allowing spin-relative error requests. -/
def spinning := boundsFilter Spinning (fun _ _ _ _ _ h => h.mono)

lemma eventually_general {P : Backdrop → Prop} :
    (∀ᶠ d in general, P d) ↔ ∃ n, ∃ δ > 0, ∀ d, d.Valid n δ → P d := Iff.rfl

lemma eventually_spinning {P : Backdrop → Prop} :
    (∀ᶠ d in spinning, P d) ↔ ∃ n, ∃ δ > 0, ∀ d, d.Spinning n δ → P d := Iff.rfl

lemma eventually_valid (n : ℕ) (hδ : 0 < δ) :
    ∀ᶠ d in general, d.Valid n δ :=
  eventually_general.mpr ⟨n, δ, hδ, fun _ => id⟩

lemma eventually_spin (n : ℕ) (hδ : 0 < δ) :
    ∀ᶠ d in spinning, d.Spinning n δ :=
  eventually_spinning.mpr ⟨n, δ, hδ, fun _ => id⟩

lemma spinning_le : spinning ≤ general := by
  rintro _ ⟨n, δ, hp, h⟩
  exact ⟨n, δ, hp, fun d v => h d v.toValid⟩

lemma eventually_settles : ∀ᶠ d in general, Settles d.k d.p d.g d.m d.ε :=
  (eventually_valid 0 one_pos).mono fun _ v => v.settles

lemma eventually_pos : ∀ᶠ d in general, 0 < d.ε :=
  (eventually_valid 0 one_pos).mono fun _ v => v.pos

lemma tendsto_k : Tendsto Backdrop.k general atTop :=
  tendsto_atTop.2 fun n => (eventually_valid n one_pos).mono fun _ v => v.order

lemma tendsto_ε : Tendsto ε general (𝓝 0) :=
  tendsto_order.2
    ⟨fun _ h => eventually_pos.mono fun _ v => h.trans v, fun _ h =>
      (eventually_valid 0 (half_pos h)).mono fun _ v => v.le.trans_lt (half_lt_self h)⟩

lemma tendsto_p : Tendsto p general (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun _ h =>
    (eventually_valid 0 (half_pos h)).mono fun _ v => ?_
  rw [dist_zero_right]
  exact v.small.trans_lt (half_lt_self h)

lemma tendsto_final : Tendsto (fun d => d.m.final) general (𝓝 0) := by
  have : Tendsto (fun d => d.m.final - d.p) general (𝓝 0) :=
    squeeze_zero_norm' (eventually_settles.mono fun _ h => h.final_near) tendsto_ε
  simpa only [zero_add, sub_add_cancel] using this.add tendsto_p

/-- Delay clock in macro coordinate time. -/
def K (d : Backdrop) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Model.kappa (d.m.path s)

end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
