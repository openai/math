module

public import OAI.NumberTheory.BSD.C02.Compare.Arrow
public import OAI.NumberTheory.BSD.C02.Graphs.Defs
import OAI.NumberTheory.BSD.C02.Compare.Slim

/-!
# Matching literal scales

To read a single matrix system at rate `σ`, we synchronize D (literal
index) to internal time, taking a large multiple of n, thus still refining
`dlarge`. Growth and depth then convert with the desired factor.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing
open Filter Graphs NumberField
open scoped Topology RankCircuits

variable {B : Bench}

structure Dial (B : Bench) where
  σ : ℝ
  pos : 0 < σ
  D : Time → ℕ+
  large : Tendsto D timeF Lit.dlarge
  ratio : Tendsto (fun i => (Lit.K (D i) : ℝ) / B.rate i) timeF (𝓝 σ)

private theorem fit (n : ℕ+) {σ : ℝ} (hσ : 0 < σ) (r : ℕ+ → ℝ)
    (hr : ∀ i, 0 < r i) (ht : Tendsto r divF atTop) :
    ∃ d : ℕ+ → ℕ+, (∀ i, n ∣ d i) ∧
      Tendsto (fun i => (Lit.K (d i) : ℝ) / r i) divF (𝓝 σ) := by
  let x i := √(σ * r i) / (n : ℝ)
  have hx i : 0 < x i := by unfold x; have := hr i; positivity
  have hu : Tendsto x divF atTop :=
    (Real.tendsto_sqrt_atTop.comp (ht.const_mul_atTop hσ)).atTop_div_const (by positivity)
  let y (i : ℕ+) : ℕ+ := ⟨⌈x i⌉₊, Nat.ceil_pos.mpr (hx i)⟩
  have hv : Tendsto (fun i => (y i : ℝ) / x i) divF (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp hu
  refine ⟨fun i => n * y i, fun i => dvd_mul_right .., ?_⟩
  rw [show σ = 1 ^ 2 * σ by simp]
  refine ((hv.pow 2).mul_const σ).congr fun i => ?_
  have := hr i
  simp only [x, Lit.K, PNat.mul_coe, Nat.cast_pow, Nat.cast_mul, div_pow,
    Real.sq_sqrt (mul_pos hσ this).le]
  field_simp

theorem exists_dial (B : Bench) {σ : ℝ} (hσ : 0 < σ) : ∃ d : Dial B, d.σ = σ := by
  choose d hd ht using fun n => fit n hσ (fun t => B.rate ⟨n,t⟩) (fun _ => B.rate_pos _)
    (tendsto_real.atTop_mul_const (B.fuel_pos n))
  refine ⟨⟨σ, hσ, fun i => d i.n i.t, ?_, ?_⟩, rfl⟩
  · apply tendsto_iff_eventually.mpr
    rintro _ ⟨m, hm⟩
    rw [eventually_timeUF]
    filter_upwards [eventually_dvd m] with n hn
    exact Eventually.of_forall fun t => hm _ (hn.trans (hd _ _))
  · exact tendsto_iff_eventually.mpr fun _ hp => eventually_timeUF.mpr
      (Eventually.of_forall fun n => (ht n).eventually hp)

namespace Dial
variable (d : Dial B) {j : ℕ}

def row (j : ℕ) : Row Time := fun i => { carrier := Idx j (d.D i), ne := idx_nonempty .. }

theorem card_row (i : Time) :
    Fintype.card (d.row j i) = Lit.K (d.D i) ^ j := card_idx ..

theorem slim (j : ℕ) : Slim (d.row j) := by
  have h := d.ratio.eventually_le_const (show d.σ < d.σ + 1 from lt_add_one _)
  apply Slim.polynomial
  filter_upwards [eventually_timeUF.mp h] with n hn
  refine ⟨j, ((d.σ + 1) * B.fuel n) ^ j, ?_⟩
  filter_upwards [hn] with t ht
  rw [d.card_row, Nat.cast_pow, ← mul_pow, mul_assoc, mul_comm (B.fuel n)]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (B.rate_pos _)).mp ht) _

/-- Literal square, integral. -/
def literal (M : Sq B.F j) (i : Time) :
    Matrix (d.row j i) (d.row j i) (𝓞 B.F) :=
  Matrix.of fun a c => ⟨M (d.D i) a c, M.integral ..⟩

theorem literal_coe (M : Sq B.F j) (i : Time) (a c : d.row j i) :
    (d.literal M i a c : B.F) = M (d.D i) a c := rfl

/-- Called for both the graph and fork payments. -/
theorem arch {M : Sq B.F j} {b : ℝ} (h : Growth M b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in timeF, ∀ f : B.F →+* ℂ, ∀ a c,
      ‖f (d.literal M i a c)‖ ≤ Real.exp ((d.σ * b + ε) * B.rate i) := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (div_pos hε d.pos)
  have hlt : d.σ * (b+δ) < d.σ * b + ε := by
    rw [mul_add]
    exact add_lt_add_right ((lt_div_iff₀' d.pos).mp hδ') _
  filter_upwards [(d.ratio.mul_const (b+δ)).eventually_le_const hlt,
    d.large.eventually (h.2 δ hδ)] with i hi hh f a c
  refine (hh f a c).trans (Real.exp_le_exp.mpr ?_)
  rwa [← div_le_iff₀ (B.rate_pos _), ← div_mul_eq_mul_div]

theorem depth {M : Sq B.F 0} {v : B.V} {t : ℝ} (h : M.Deeper v t) :
    ∀ᶠ i in timeF, ∀ a c,
      ‖B.intEmb v (d.literal M i a c)‖ ≤ Real.exp (-(d.σ*t*B.rate i)) := by
  obtain ⟨s,hs,hd⟩ := h
  filter_upwards [(d.ratio.mul_const s).eventually_const_le
    (mul_lt_mul_of_pos_left hs d.pos), d.large.eventually hd] with i hi hh a c
  refine (hh a c).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rwa [← le_div_iff₀ (B.rate_pos _), ← div_mul_eq_mul_div]

def U : Ultrafilter ℕ+ := timeUF.map d.D

theorem U_le : (d.U : Filter ℕ+) ≤ Lit.dlarge := d.large

def frac (M : Sq B.F j) : ℝ := limUnder d.U M.rank

theorem tends_frac (M : Sq B.F j) : Tendsto M.rank d.U (𝓝 (d.frac M)) := by
  have h : Set.Icc (0:ℝ) 1 ∈ d.U.map M.rank := by
    change ∀ᶠ D in d.U, M.rank D ∈ Set.Icc (0:ℝ) 1
    refine Eventually.of_forall fun D => ?_
    have := Lit.K_pos D
    constructor
    · unfold Sq.rank; positivity
    · rw [Sq.rank, div_le_one (by positivity), ← Nat.cast_pow, ← card_idx, Nat.cast_le]
      exact Matrix.rank_le_card_width _
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact tendsto_nhds_limUnder ⟨x,hx⟩

end Dial

end OAI.NumberTheory.BSD.C02.Landing
