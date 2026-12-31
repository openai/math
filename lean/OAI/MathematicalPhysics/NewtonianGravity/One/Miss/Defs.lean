module

public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Physical orbit interface

Paper I, §§Q, ZD, M. Properties of through and stopping steps and of the central
launch tube. These are in ordinary (not rescaled or regularized) coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss
open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ}

variable (m : Mass ι)

/-- We can assume this on cut points when drawing positive-volume conclusions,
see `CentralSweep.volume_le`. It will justify using the through or miss step
even though the construction allows regularized encounters. -/
def NoCollision (x : Phase ι d) : Prop :=
  ∀ s, ¬ m.Collision s x

/-- One through step of duration `t`, diameter scale `D`. -/
structure Segment (C D t : ℝ) (x y : Phase ι d) : Prop where
  nonneg : 0 ≤ t
  time : t ∈ (m.vf d).times x
  flow : (m.vf d).flow t x = y
  diam ⦃u : ℝ⦄ : u ∈ Icc 0 t → diameter ((m.vf d).flow u x).1 ∈ Icc (D / C) (C * D)

/-- Consequences of scattering after a miss. `T` is a bound for duration so far
and `v` is the speed scale. At all sufficiently late times the bodies fly rapidly
out, allowing binary motion on scale `1 / v^2`. -/
structure Signal (side : Side) (C T v : ℝ) (x : Phase ι d) : Prop where
  normal : m.Normal side x
  tail : ∃ t₀ ∈ Icc 0 (C * T),
    ‖((m.vf d).flow (side.time t₀) x).1‖ ≤ C * (T * v) ∧
    ∀ s, t₀ ≤ s →
      ‖((m.vf d).flow (side.time s) x).2‖ ≤ C * v ∧
      ∀ t, s ≤ t → ∀ i, ∀ n : V d, ‖n‖ = 1 → 3 / 5 ≤ ⟪n, axis d 0⟫ →
        v * (t - s) ≤ C *
          (|⟪n, ((m.vf d).flow (side.time t) x).1 i -
            ((m.vf d).flow (side.time s) x).1 i⟫| + (v ^ 2)⁻¹)

/-- Very loose size and cost bound. -/
def budget (n : ℕ) : ℝ :=
  2 ^ (n ^ 2)

/-- Compact launch region for the central sweeps; ordinary, centered and with
full joint rank by the strict lower bounds on distances, `U+2H` and an areal
velocity. The specific cutoff isn't important: it gives a region uniform in all
(levels, settings, etc.) at fixed central index `n`. -/
def launch (d n : ℕ) : Set (Phase ι d) :=
  {x | m.com x = 0 ∧
    ‖x‖ ≤ budget n ∧
    (∀ i i', i ≠ i' → (budget n)⁻¹ ≤ ‖x.1 i - x.1 i'‖) ∧
    (budget n)⁻¹ ≤ m.U x.1 + 2 * m.H x ∧
    ∃ i i', (budget n)⁻¹ ≤ ‖wedge (x.1 i - x.1 i') (x.2 i - x.2 i')‖}

/-- Lower-volume transfer from flux on the central link (`μ`) to phase volume on
the joint level (`ν`). We sweep each projected cut for time `T / C`. For an event
`E`, it suffices to lower-bound length along each such sweep for the chosen cuts
and one can assume neither end a collision. No measurability required. -/
structure CentralSweep {α : Type} [MeasurableSpace α] (n : ℕ) (C T D : ℝ)
    (μ : Measure α) (cuts : Set α) (π : α → Phase ι d) (ν : Measure (Phase ι d)) :
    Prop where
  sweep ⦃a⦄ : a ∈ cuts → ∀ t ∈ Icc 0 (T / C),
    t ∈ (m.vf d).times (π a) ∧ (m.vf d).flow t (π a) ∈ launch m d n ∧
    D / C ≤ diameter ((m.vf d).flow t (π a)).1
  volume_le {S : Set α} {b : ℝ} {E : Set (Phase ι d)} : S ⊆ cuts → 0 ≤ b → b ≤ T / C →
    (∀ a ∈ S, NoCollision m (π a) →
      ENNReal.ofReal b ≤ volume {t ∈ Icc 0 (T / C) | (m.vf d).flow t (π a) ∈ E}) →
    ENNReal.ofReal (b / C) * μ S ≤ ν E

lemma budget_pos (n : ℕ) : 0 < budget n := pow_pos (by norm_num) _

section Mono
variable {m} {C C' T D : ℝ}

lemma Segment.mono {t : ℝ} {x y : Phase ι d} (h : Segment m C D t x y)
    (hD : 0 ≤ D) (hC : 0 < C) (hC' : C ≤ C') :
    Segment m C' D t x y :=
  { h with
    diam := fun _u hu => Icc_subset_Icc
      (div_le_div_of_nonneg_left hD hC hC')
      (mul_le_mul_of_nonneg_right hC' hD) (h.diam hu) }

lemma Signal.mono {v : ℝ} {side : Side} {x : Phase ι d} (sig : Signal m side C T v x)
    (hT : 0 ≤ T) (hv : 0 ≤ v) (hC' : C ≤ C') :
    Signal m side C' T v x := by
  obtain ⟨t₀, ht, hp, h⟩ := sig.tail
  refine ⟨sig.normal, t₀, ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right hC' hT)⟩,
    hp.trans (mul_le_mul_of_nonneg_right hC' (mul_nonneg hT hv)), ?_⟩
  intro s hs
  exact ⟨(h s hs).1.trans (mul_le_mul_of_nonneg_right hC' hv), fun t hst i n hn hx =>
    ((h s hs).2 t hst i n hn hx).trans (mul_le_mul_of_nonneg_right hC' (by positivity))⟩

lemma CentralSweep.mono {α : Type} [MeasurableSpace α] {μ : Measure α} {cuts : Set α}
    {π : α → Phase ι d} {ν : Measure (Phase ι d)} {n : ℕ}
    (h : CentralSweep m n C T D μ cuts π ν)
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hC : 0 < C) (hC' : C ≤ C') :
    CentralSweep m n C' T D μ cuts π ν := by
  have shrunk := div_le_div_of_nonneg_left hT hC hC'
  constructor
  · intro a ha t ht
    obtain ⟨ht', hl, hd⟩ := h.sweep ha t ⟨ht.1, ht.2.trans shrunk⟩
    exact ⟨ht', hl, (div_le_div_of_nonneg_left hD hC hC').trans hd⟩
  · intro S b E hS hb hb' hE
    apply le_trans _ (h.volume_le hS hb (hb'.trans shrunk) ?_)
    · exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hb hC hC')) _
    · intro a ha hc
      exact (hE a ha hc).trans (measure_mono fun _t ht =>
        ⟨⟨ht.1.1, ht.1.2.trans shrunk⟩, ht.2⟩)

end Mono

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss
