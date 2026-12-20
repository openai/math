module

public import OAI.NumberTheory.BSD.C09.Center.API

/-!
# Uncentered inputs for the centering argument

The numerical centering proof will use `N.Basic`, `N.Compare`, and
`N.CenterInputs` (here). Keeping these inputs isolated means the
arithmetic proofs need not import the numerical centering proof.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Numerics

open Filter Topology

variable (N : Numerics)
variable {ι : Type} [Fintype ι]

section Defs

/-- Probe edges are supplied on arcs directed *into* the probe.
Their contributions to actual widths on the base ... -/
def baseFee (p : ι → WaveSum) : ι → ℝ := fun i => (p i).comass

/-- ... and on the probe. -/
def probeFee (p : ι → WaveSum) : ℝ := ∑ i, (p i).mass

/-- Loss without deducting probe width charges on the rank term. -/
def rawLoss (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum) (t : ℝ) : ℝ :=
  (t + probeFee p) * N.vol B k - N.vol (B.aug p) (Sum.elim k (fun _ => t))

/-- Upper stability test on a null addition, at all fixed widths and
backgrounds. -/
def Quiet {α : Type} (l : Filter α) (A : α → WGraph ι) : Prop :=
  ∀ (B : WGraph ι) (k : ι → ℝ), ∀ s : ℝ, N.vol B k < s →
    ∀ᶠ n in l, N.vol (B + A n) k < s

end Defs

class CenterInputs (N : Numerics) : Prop where
  quiet_aug (N) {ι α : Type} [Fintype ι] {l : Filter α} {A : α → WGraph ι}
      {p : α → ι → WaveSum} (h : N.Quiet l (fun n => (A n).aug 0))
      (hd : ∀ i, Tendsto (fun n => N.discrepancy (p n i) 0) l (𝓝 0))
      (hf : Tendsto (fun n => probeFee (p n)) l (𝓝 0)) :
    N.Quiet l (fun n => (A n).aug (p n))
  /-- Raw loss monotonicity in base widths. -/
  rawLoss_mono (N) {ι : Type} [Fintype ι] (B : WGraph ι) (p : ι → WaveSum)
      {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun k => N.rawLoss B k p t)
  proj_last (N) {ι : Type} [Fintype ι] (B : WGraph ι) (k : ι → ℝ)
      (q p : ι → WaveSum) (e : WaveSum)
      (r : ℝ) {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let C := B.aug q
    let X := C.aug (Sum.elim p (fun _ => e))
    let a := Sum.elim k (fun _ : Unit => r)
    let b := Sum.elim k (fun _ : Unit => r + s)
    N.vol X (Sum.elim b fun _ => T) - N.vol X (Sum.elim a fun _ => T) ≤
      (T - t) * (N.vol C b - N.vol C a) +
      s * N.vol (B.aug p) (Sum.elim (k + baseFee q) (fun _ => t + e.mass))
  rawLoss_two (N) {ι : Type} [Fintype ι] (B : WGraph ι) (k : ι → ℝ)
      (q p : ι → WaveSum) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    N.rawLoss (B.aug q) (Sum.elim k (fun _ => s)) (Sum.elim p 0) t ≤
      (s + probeFee q) * N.rawLoss B k p t
  loss_step (N) {ι : Type} [Fintype ι] (B : WGraph ι) (k : ι → ℝ)
      (p : ι → WaveSum) {u v : ι → WaveSum}
      (hd : ∀ i, Disjoint (u i).support (v i).support)
      {t T : ℝ} (hu : probeFee u ≤ t) (hv : probeFee v ≤ t) (hT : t ≤ T) :
    N.loss B k p T - N.loss B k p t ≤
      N.loss B (k - baseFee u) (p + u) (T - probeFee u)
      + N.loss B (k - baseFee v) (p + v) (T - probeFee v)
      + (T - t) * ((N.vol B k - N.vol B (k - baseFee u)) -
          (N.vol B (k - baseFee v) - N.vol B (k - baseFee v - baseFee u)))

export CenterInputs (quiet_aug rawLoss_mono proj_last rawLoss_two loss_step)

section Fees

variable (p q : ι → WaveSum)

omit [Fintype ι] in
theorem baseFee_nonneg : 0 ≤ baseFee p := fun i => (p i).comass_nonneg

omit [Fintype ι] in
theorem baseFee_add : baseFee (p + q) = baseFee p + baseFee q :=
  funext fun _ => WaveSum.comass_add ..

theorem probeFee_nonneg : 0 ≤ probeFee p :=
  Finset.sum_nonneg fun _ _ => WaveSum.mass_nonneg _

theorem probeFee_add : probeFee (p + q) = probeFee p + probeFee q := by
  simp [probeFee, Finset.sum_add_distrib]

@[simp] theorem probeFee_elim (e : Unit → WaveSum) :
    probeFee (Sum.elim p e) = probeFee p + (e ()).mass := by
  simp [probeFee, Fintype.sum_sum_type]

end Fees

theorem rawLoss_eq (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum) (t : ℝ) :
    N.rawLoss B k p t = N.loss B k p t + probeFee p * N.vol B k := by
  unfold rawLoss loss
  ring

end OAI.NumberTheory.BSD.C09.Numerics
