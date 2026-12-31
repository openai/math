module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tickets
public import OAI.NumberTheory.Langlands.BlochKato.SR.Ports.Survey

/-!
# Survey records for the trace theorem

Analog of Definition 52 (admissibility) in SR, and interface
for a pointwise lower bound.

Keep two orientations in each record, and keep fixed across the
sequence a bound K for the cost coefficient of bare pulses.
Instead of tracking limits of pressure derivative etc., use
* `i`: limit trace (twice the fee),
* `ρ`: effective claim (compare \(r_0-K_{\mathrm{SR}}^2-2\zeta\)),
* `budget ρ i`: asymptotic upper bound on energy.

The definition **does not** impose any rates of convergence.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

/-- Bound as in SR. -/
def budget (ρ i : ℝ) : ℝ := (2*i - ρ)/4

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable (R : Spectrum ι) (K : ℝ)

/-- Measurements in a campaign, with companion mirrored campaign. -/
structure Shot extends Game ι where
  x : G.X
  B : ℝ
  L : ℝ
  t : ℝ
  hB : 3 ≤ B
  ht : 0 < t
  w : p.D.X → R.M.Space
  w' : q.D.X → R.M.Space
  bright : p.Bright K w
  bright' : q.Bright K w'

variable {R K}

namespace Shot
variable (z : Shot R K)

def trace : ℝ := 2 * z.p.fee z.B z.t z.L z.x
def energy : ℝ := z.p.energy z.B z.t z.L z.x
def doubling : ℝ :=
  z.p.mean z.B (2*z.t) z.L z.x - z.p.mean z.B z.t z.L z.x

def Λ : ℝ := thetaMass z.B
def τ : ℝ := z.t * z.Λ

def sft (s : ℝ) : ℝ := s + 2*z.L

/-- Axis point. -/
def ax (s r : ℝ) : z.p.D.X := z.p.ax z.x (z.sft s) (z.sft r)

/-- Measurement station at input y. -/
def st (y : z.p.D.X) : Station z.p.D := ⟨z.t, z.t, y, z.ht, z.ht⟩

/-- Horizontal drop from left endpoint. -/
def H (s : ℝ) : ℝ :=
  (z.p.H z.x z.t (z.sft (-z.B)) - z.p.H z.x z.t (z.sft s)) / z.Λ

/-- Vertical drop. -/
def V (r : ℝ) : ℝ :=
  (z.p.V z.x z.t (z.sft (-z.B)) - z.p.V z.x z.t (z.sft r)) / z.Λ

/-- Horizontal cost of doubling time. -/
def DH (s : ℝ) : ℝ :=
  (z.p.H z.x (2*z.t) (z.sft s) - z.p.H z.x z.t (z.sft s)) / z.Λ

def DV (r : ℝ) : ℝ :=
  (z.p.V z.x (2*z.t) (z.sft r) - z.p.V z.x z.t (z.sft r)) / z.Λ

def surplus (y : z.p.D.X) : ℝ := (z.st y).S / z.Λ^2

def S (s r : ℝ) : ℝ := z.surplus (z.ax s r)

def W (y : z.p.D.X) : R.M.Space :=
  z.Λ⁻¹ • (z.w (z.st y).z - z.w (z.st (z.ax (-1) (-1))).z)

/-- Flip orientation. -/
def flip : Shot R K where
  G := z.G
  p := z.q
  q := z.p
  mirror := {
    horiz := fun x _ s h => (z.mirror.vert x s h).symm
    vert := fun x _ r h => (z.mirror.horiz x r h).symm
    both := fun x _ _ s r ha hb => (z.mirror.both x r s hb ha).symm
  }
  x := z.x
  B := z.B
  L := z.L
  t := z.t
  hB := z.hB
  ht := z.ht
  w := z.w'
  w' := z.w
  bright := z.bright'
  bright' := z.bright

end Shot

open Filter
open scoped Topology

/-- Admissible along a filter; usually a sequence indexed by ℕ. -/
structure Admiss (ρ i : ℝ) {A : Type*} (l : Filter A) (z : A → Shot R K) : Prop where
  width : Tendsto (fun n ↦ (z n).B) l atTop
  time : Tendsto (fun n ↦ (z n).τ) l (𝓝 0)
  doubling : Tendsto (fun n ↦ (z n).doubling) l (𝓝 0)
  trace : Tendsto (fun n ↦ (z n).trace) l (𝓝 i)
  energy : ∀ a, budget ρ i < a → ∀ᶠ n in l, (z n).energy ≤ a

variable (R)

/-- Existence of admissible sequences. -/
def Traced (ρ : ℝ) : Prop :=
  ∃ (K i : ℝ) (z : ℕ → Shot R K), 0 < K ∧ Admiss ρ i atTop z

/-- Witness lemma to be supplied to the optimization proof
by the recurrence and transfer. -/
def FindsWitness : Prop :=
  ∀ (A : Device R → Prop), CompleteLayers A →
  ∀ K, 0 < K →
  ∃ C, 0 ≤ C ∧
  ∀ᶠ k : ℕ in atTop,
    ∃ ε, 0 < ε ∧ ∀ δ, 0 < δ → δ ≤ ε →
      ∀ (g : Game ι) π, g.Campaign A k δ K π → g.p.Witness k C

/-- Normalizer (integral of θ exp). -/
def Jθ : ℝ := tip Real.exp

/-- Shape function. -/
def profile (s r : ℝ) : ℝ := Real.exp (s+r) / Jθ^2

/-- Interface for the pointwise bound (includes impact at zero b). -/
def Pointwise (b : ℝ) : Prop :=
  ∀ (ρ i K : ℝ), 0 < K → ∀ z : ℕ → Shot R K,
  Admiss ρ i atTop z →
  ∀ (s r : ℝ), s < 0 → r < 0 →
  ∀ a : ℝ, (∃ᶠ n in atTop, (z n).S s r ≤ a) →
    i^2 * profile s r ≤ 4 * b * a


variable {R}

namespace Shot
variable (z : Shot R K)

theorem one_le : 1 ≤ z.B := le_trans (by norm_num) z.hB
theorem Λpos : 0 < z.Λ := thetaMass_pos z.one_le
theorem τpos : 0 < z.τ := mul_pos z.ht z.Λpos
theorem surplus_nn (y) : 0 ≤ z.surplus y :=
  div_nonneg (z.st y).S_nonneg (sq_nonneg _)
theorem S_nn (s r) : 0 ≤ z.S s r := z.surplus_nn _
theorem DH_nn (s) : 0 ≤ z.DH s :=
  div_nonneg (sub_nonneg.mpr (z.p.H_mono z.ht (by linarith [z.ht]) ..)) z.Λpos.le
theorem DV_nn (r) : 0 ≤ z.DV r :=
  div_nonneg (sub_nonneg.mpr (z.p.V_mono z.ht (by linarith [z.ht]) ..)) z.Λpos.le

variable [Nonempty ι]

theorem trace_nn : 0 ≤ z.trace :=
  mul_nonneg zero_le_two (z.p.fee_nonneg z.one_le z.ht ..)
theorem energy_nn : 0 ≤ z.energy := z.p.energy_nonneg z.one_le z.ht ..
theorem doubling_nn : 0 ≤ z.doubling :=
  sub_nonneg.mpr (z.p.mean_mono z.one_le z.ht (by linarith [z.ht]) ..)

end Shot

namespace Admiss
variable {ρ i : ℝ} {A A' : Type*} {l : Filter A} {l' : Filter A'} {z : A → Shot R K}

lemma comp (h : Admiss ρ i l z) {f : A' → A} (hf : Tendsto f l' l) :
    Admiss ρ i l' (fun n ↦ z (f n)) where
  width := h.width.comp hf
  time := h.time.comp hf
  doubling := h.doubling.comp hf
  trace := h.trace.comp hf
  energy a ha := hf.eventually (h.energy a ha)

lemma budget_nn [Nonempty ι] [l.NeBot] (h : Admiss ρ i l z) : 0 ≤ budget ρ i :=
  le_of_forall_gt_imp_ge_of_dense fun a ha =>
    let ⟨_, hn⟩ := (h.energy a ha).exists
    Shot.energy_nn _ |>.trans hn

end Admiss
end OAI.NumberTheory.Langlands.BlochKato.SR
