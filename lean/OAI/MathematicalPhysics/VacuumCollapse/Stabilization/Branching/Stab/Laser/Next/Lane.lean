module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Rep
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

open scoped Names

open_stabilization_methods

/-!
# Optical lanes with long flight times

The geometry we use in continuing into the expanding chamber. There
a forward ray needn't leave the deck, and can fly towards the horizon.
Rather than uniform chart bounds or small pointwise gradients of ray vectors,
we keep **transported labels** with very gentle deterioration of jets
(in both directions) as a function of age.

A lane is the relatively open set `ρ < 10` in the region `A` of interest.
We do not require any regularity of labels/beam at its potential accumulation
points with unbounded age. For bounded ages there is no loss of label unless
one leaves `A` or reaches the edge `10`.

Use time vector normalized axiomatically (`flight` and `lifetime`): the
time and age coordinates advance at **the same rate**.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
namespace Beam
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next.Beam

open Set
open scoped Real

variable (b : Beam)

def lane (A : Set Sp) : Set Sp :=
  {x | x ∈ A ∧ b.ρ x < 10}

variable (a : Sp → Mat 4 4)

def frame (L : Sp → V 3) : Sp → Sp := fun x => tx (x 0) (L x)

structure Paved (L : Sp → V 3) (q : ℕ) (δ C : ℝ) (x : Sp) : Prop extends b.Optical a x where
  cd_ρ : ContDiffAt ℝ q b.ρ x
  cd_φ : ContDiffAt ℝ q b.φ x
  cd_age : ContDiffAt ℝ q b.age x
  cd_L : ContDiffAt ℝ q L x
  nonneg : 0 ≤ b.ρ x
  age : -C ≤ b.age x
  lifetime : fderiv ℝ b.age x (b.vec a x) = b.vec a x 0
  station : fderiv ℝ L x (b.vec a x) = 0
  phase : L x 0 = b.φ x
  j_ρ : jnorm q b.ρ x ≤ C * Real.exp (δ * b.age x)
  j_φ : jnorm q b.φ x ≤ C * Real.exp (δ * b.age x)
  j_age : jnorm q b.age x ≤ C * Real.exp (δ * b.age x)
  j_L : jnorm q L x ≤ C * Real.exp (δ * b.age x)
  time : |b.vec a x 0|⁻¹ ≤ C * Real.exp (δ * b.age x)
  det_ne : (jacmat (frame L) x).det ≠ 0
  det : |(jacmat (frame L) x).det|⁻¹ ≤ C * Real.exp (δ * b.age x)

structure Road (A collar : Set Sp) (a : Sp → Mat 4 4) (P : ℝ) (q : ℕ) (δ : ℝ) : Prop where
  collar : b.Valid collar a P q
  closed (r : ℝ) (hr : r < 10) (M : ℝ) :
    IsClosed {x | x ∈ closure A ∧ b.ρ x ≤ r ∧ b.age x ≤ M}
  data : ∃ L : Sp → V 3, ∃ C > (0 : ℝ), Function.Periodic L (tx P 0) ∧
    ∀ x ∈ closure A, b.ρ x < 10 → b.Paved a L q δ C x

variable {b a} {A collar : Set Sp} {P : ℝ} {q : ℕ} {δ : ℝ}
variable (h : b.Road A collar a P q δ)
include h

lemma Road.open_lane (op : IsOpen A) : IsOpen (b.lane A) := by
  obtain ⟨_, _, _, _, p⟩ := h.data
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, ha⟩
  exact Filter.inter_mem (op.mem_nhds hx)
    ((p x (subset_closure hx) ha).cd_ρ.continuousAt (gt_mem_nhds ha))

open Filter
open scoped Topology

lemma Road.off {r : ℝ} (hr : r < 10) (M : ℝ) {x : Sp}
    (hx : x ∉ b.lane (closure A)) :
    ∀ᶠ y in 𝓝 x, y ∈ A → r < b.ρ y ∨ M < b.age y := by
  have off : x ∈ {y | y ∈ closure A ∧ b.ρ y ≤ r ∧ b.age y ≤ M}ᶜ :=
    fun ⟨ha, hρ, _⟩ => hx ⟨ha, hρ.trans_lt hr⟩
  filter_upwards [(h.closed _ hr M).isOpen_compl.mem_nhds off] with y ho hy
  by_cases hl : b.ρ y ≤ r
  · exact .inr (lt_of_not_ge fun hm => ho ⟨subset_closure hy, hl, hm⟩)
  · exact .inl (lt_of_not_ge hl)

end Beam
end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

/-- Desired small growth exponent in a lane, at design order `q`. -/
def Tiny (q : ℕ) : ℝ := (q ^ 32 : ℝ)⁻¹

/-- Age cutoff coefficient, to be multiplied by `log K`. -/
def Long (q : ℕ) : ℝ := 10 ^ 6 * q

lemma tiny_pos {q : ℕ} (h : 0 < q) : 0 < Tiny q := by
  unfold Tiny
  positivity

lemma long_pos {q : ℕ} (h : 0 < q) : 0 < Long q := by
  unfold Long
  positivity

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
