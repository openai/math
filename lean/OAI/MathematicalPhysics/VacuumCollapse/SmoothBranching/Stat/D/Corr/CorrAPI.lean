module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroScaled
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs

/-!
# The oscillatory coefficients and change to the parametrix

V.D11. We use dyads for the ultra symbol. The change in the principal
coefficients of the patch operator is low-passed at a scale depending
on the dyad; for the order-one coefficients the change can be used
directly. Also change the characteristic symbol in the parametrix.
Here is the specification for the corrected estimate; this will let us
use the solver of `Render.High.StatAPI` with estimates on the final
model error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat.High Render.High
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl

/-- Data for the change: order-two and order-one coefficients, and
metric perturbation. -/
structure Ink where
  a : Fin 4 → Fin 4 → V 4 → RM
  b : Fin 4 → V 4 → RM
  h : Tensor

instance : Sub Ink := ⟨fun K K' => ⟨K.a - K'.a, K.b - K'.b, K.h - K'.h⟩⟩

def Compatible (P : Page) (c : Config) (K : Ink) : Prop :=
  ∀ x, Chart.ν c.w x ≠ 0 → ∀ i j, K.a i j x =
    Gravity.linA (P.met x + K.h x) (P.b x) i j - P.coeffA x i j

/-! ## The left symbol -/

def step (U : ℝ) (n : ℕ) := U * 2 ^ (n+1)

def bandSize (N q : ℝ) := N * (q/N) ^ (0.2 : ℝ)

/-- A dyadic symbol assembly on scales strictly above `U`. -/
def stack {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (U : ℝ) (a : ℝ → High.Phase → E) (z : High.Phase) : E :=
  ∑ᶠ n : ℕ, lpBandSym (step U n) z.2 • a (step U n) z

abbrev pass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  Physical.lift (lpLowC p)

def draft (N : ℝ) (K : Ink) (q : ℝ) : DiffOp where
  a i j := pass (bandSize N q) (K.a i j)
  b := K.b

def principal (N U : ℝ) (K : Ink) : High.Sym :=
  stack U fun q => (draft N K q).top

def first (U : ℝ) (K : Ink) : High.Sym :=
  fun z => (1 - lpLowSym U z.2) • (-Complex.I) •
    cpx (∑ i, z.2 i • K.b i z.1)

def shift (N U : ℝ) (K : Ink) : Endo :=
  qt 0 (principal N U K + first U K)

/-- The part changing the residue-based symbol is opaque to the rest of
the solver. -/
abbrev Pen := Page → Ink → Endo

def draw (N U : ℝ) (V : Pen) (P : Page) (K : Ink) : Change :=
  (shift N U K, V P K)

/-! ## Estimates -/

local notation "N" => Freq.N

section
variable [Freq]

def LineMute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (V 4 → E)) : Prop :=
  ∀ (ζ : ℝ), 0 < ζ → ζ < gap → ∀ x v : Hy (V 4), ‖v‖ ≐ₛ N ^ (-1 + ζ) →
    ‖∫ t in Set.Ioc (0 : ℝ) 1, f (x + t • v)‖ ≺ₛ 1

structure InkBounds (K : Hy Ink) (r : Hy ℝ) : Prop where
  a (i j : Fin 4) : TorC subpow N 100 (N⁻¹ * r) (K.a i j)
  b (k : ℕ) (i : Fin 4) : TorC subpow N k r (K.b i)
  h : TorC subpow N 100 (N⁻¹ * r) K.h

structure Prepared (c : Hy Config) (P : Hy Page) (K : Hy Ink) : Prop where
  match_coeff : Ev (Compatible P c K)
  bound : InkBounds K 1
  mute_a (i j k : Fin 4) : LineMute (pd k (K.a i j))
  mute_b (i : Fin 4) : LineMute (K.b i)
  mute_h (k : Fin 4) : LineMute (pd k K.h)

def Minor (s : ℝ) (Δ : Hy Change) (r : Hy ℝ) : Prop :=
  ∃ h : Hy ℝ, h ≲ₛ r ∧ Ev (High.Small s h Δ)

/-- Nominal page (after scaling by the annulus index). -/
structure Suitable (P : Hy Page) : Prop where
  zero : Ev (P.h = 0)
  g : CNice sharp 1 1 P.g
  block : CNice sharp 1 1 P.b
  metric ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {a | Sliced (EAlg.mat a)} (P.g x)
  blockPos ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {a | Render.Block.Pos a} (P.b x)
  good : Ev (Cyl.Good P.g)
  pos : Ev (BlockField.Pos P.b)
  noReplace : Ev (P.replaceB = none)

structure Works (β : ℝ) (c : Hy Config) (τ : Hy ℝ) (m : Hy ℕ)
    (V : Hy Pen) : Prop where
  check {P : Hy Page} {K : Hy Ink} (s : ℝ) :
    let Δ : Hy Change := draw N (N ^ (1+β)) V P K
    Suitable P → Prepared c P K →
      Ev (Check P c m s τ Δ) ∧ Minor s Δ N⁻¹
  lip {P P' : Hy Page} {K K' : Hy Ink} (s : ℝ) {r : Hy ℝ} :
    let Δ : Hy Change := draw N (N ^ (1+β)) V P K
    let Δ' : Hy Change := draw N (N ^ (1+β)) V P' K'
    Suitable P → Suitable P' → Prepared c P K → Prepared c P' K' →
      Ev (0 < r) → r ≲ 1 →
      CNice subpow 1 (N⁻¹ * r) (P.g - P'.g) →
      CNice subpow 1 (N⁻¹ * r) (P.b - P'.b) →
      InkBounds (K-K') r →
      Minor s (Δ-Δ') (N⁻¹ * r)

end

class CheckAPI : Prop where
  recipe [Freq] [Later] {β : ℝ} {c : Hy Config} {τ : Hy ℝ} {m : Hy ℕ} :
    0 < β → β ≤ 0.0000000001 → Std 2 c → (∃ st : Stencil 4, Ev (c.stencil = st)) →
      Ev (0 < τ) → τ ≐ₛ 1 → Huge 0 ↑m → ∃ V, Works β c τ m V

/-! ## Local opening of stacked symbols -/

section

open Filter Set
open scoped Topology

theorem step_zero (U : ℝ) : step U 0 = 2 * U := by
  rw [step, pow_one, mul_comm]

theorem step_add (U : ℝ) (n k : ℕ) :
    step U (n+k) = step U n * 2 ^ k := by
  rw [step, step, add_right_comm, pow_add, mul_assoc]

variable {U : ℝ} (h : 1 ≤ U)
include h

theorem step_mono : Monotone (step U) := by
  intro n m hnm
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hnm)) (zero_le_one.trans h)

theorem step_ge (n : ℕ) : 2 * U ≤ step U n :=
  (step_zero U) ▸ step_mono h (Nat.zero_le n)

theorem one_lt_step (n : ℕ) : 1 < step U n :=
  lt_of_lt_of_le (by linarith only [h]) (step_ge h n)

theorem step_pos (n : ℕ) : 0 < step U n := zero_lt_one.trans (one_lt_step h n)

theorem step_tendsto : Tendsto (step U) atTop atTop :=
  Tendsto.const_mul_atTop (zero_lt_one.trans_le h) <|
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
  (a : ℝ → High.Phase → E) {ξ : V 4}

theorem stack_zero {z : High.Phase} (hz : brk z.2 ≤ U) :
    stack U a z = 0 := by
  have hb : ∀ n, lpBandSym (step U n) z.2 = 0 := by
    intro n
    by_contra hn
    have := (lpBandSym_support (step_pos h n) hn).2 (one_lt_step h n).ne'
    linarith only [this, (eucl_le_brk _).trans hz, step_ge h n]
  simp [stack, hb]

theorem stack_through {z : High.Phase} (n : ℕ) (hz : eucl z.2 ≤ step U n) :
    stack U a z =
      ∑ j ∈ Finset.range (n+1), lpBandSym (step U j) z.2 • a (step U j) z := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  have hb : lpBandSym (step U j) z.2 ≠ 0 :=
    fun e => hj (by simp only [e, zero_smul])
  have hp := (lpBandSym_support (step_pos h j) hb).2 (one_lt_step h j).ne'
  exact Finset.mem_range.mpr (lt_of_not_ge fun hi => by
    have := step_mono h hi
    rw [step_add, pow_one] at this
    linarith only [this, hp, hz])

theorem step_sum (n : ℕ) (ξ : V 4) :
    ∑ j ∈ Finset.range (n+1), lpBandSym (step U j) ξ =
      lpLowSym (step U n) ξ - lpLowSym U ξ := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, lpBandSym_sub _ (one_lt_step h 0).ne', step_zero,
      mul_div_cancel_left₀ _ (by norm_num)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, lpBandSym_sub _ (one_lt_step h (n+1)).ne', step_add,
      pow_one, mul_div_cancel_right₀ _ (by norm_num)]
    abel

theorem stack_const (f : High.Phase → E) (z : High.Phase) :
    stack U (fun _ => f) z = (1 - lpLowSym U z.2) • f z := by
  obtain ⟨n, hn⟩ := ((step_tendsto h).eventually <| eventually_ge_atTop (eucl z.2)).exists
  rw [stack_through h _ n hn, ← Finset.sum_smul, step_sum h,
    lpLowSym_eq_one (step_pos h n) hn]

omit h in
/-- A block of five terms starting at a comparable dyad. -/
structure BlockFive (U : ℝ) (ξ : V 4) (n : ℕ) : Prop where
  scale : step U n ∈ Icc (brk ξ / 4) (2 * brk ξ)
  earlier ⦃i : ℕ⦄ : i < n → step U i < brk ξ / 4

theorem block_five (hp : U ≤ brk ξ) : ∃ n, BlockFive U ξ n := by
  have ex : ∃ n, brk ξ / 4 ≤ step U n :=
    ((step_tendsto h).eventually (eventually_ge_atTop _)).exists
  let n := Nat.find ex
  have early ⦃i⦄ (hi : i < n) := lt_of_not_ge (Nat.find_min ex hi)
  refine ⟨n, ⟨Nat.find_spec ex, ?_⟩, early⟩
  rcases hn : n with _|m
  · rw [step_zero]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  · rw [step_add, pow_one]
    have := early (show m < n from hn.symm ▸ Nat.lt_succ_self m)
    linarith only [this, brk_pos ξ]

namespace BlockFive

variable {n : ℕ} (b : BlockFive U ξ n)
include b

theorem scale_step {i : ℕ} (hi : i < 5) :
    step U (n+i) ∈ Icc (brk ξ / 4) (32 * brk ξ) := by
  refine ⟨b.scale.1.trans (step_mono h (Nat.le_add_right ..)), ?_⟩
  refine (step_mono h (Nat.add_le_add_left (show i ≤ 4 from Nat.le_of_lt_succ hi) n)).trans ?_
  rw [step_add]
  linarith only [b.scale.2]

theorem stack_eq {z : High.Phase} (hz : brk z.2 ∈ Icc (0.8 * brk ξ) (2 * brk ξ)) :
    stack U a z =
      ∑ i ∈ Finset.range 5, lpBandSym (step U (n+i)) z.2 • a (step U (n+i)) z := by
  have he : eucl z.2 ≤ step U (n+4) := by
    rw [step_add]
    linarith only [b.scale.1, hz.2, eucl_le_brk z.2, brk_pos ξ]
  rw [stack_through h _ _ he, add_assoc, Finset.sum_range_add]
  rw [Finset.sum_eq_zero, zero_add]
  intro i hi
  have hi := b.earlier (Finset.mem_range.mp hi)
  have : lpBandSym (step U i) z.2 = 0 := by
    by_contra hb
    have := (lpBandSym_brk (one_lt_step h i).le hb).2
    linarith only [hz.1, this, hi, brk_pos ξ]
  rw [this, zero_smul]

theorem stack_eq_near (z : High.Phase) (hz : z.2 = ξ) :
    stack U a =ᶠ[𝓝 z]
      fun t => ∑ i ∈ Finset.range 5, lpBandSym (step U (n+i)) t.2 • a (step U (n+i)) t := by
  subst ξ
  have hp := brk_pos z.2
  have continuous_brk : Continuous (brk (I := Fin 4)) := by unfold brk; fun_prop
  exact ((continuous_brk.comp continuous_snd).continuousAt.eventually
    (Icc_mem_nhds (show 0.8 * brk z.2 < brk z.2 from by linarith)
      (show brk z.2 < 2 * brk z.2 from by linarith))).mono
    fun _ => b.stack_eq h a

theorem partition :
    ∑ i ∈ Finset.range 5, lpBandSym (step U (n+i)) ξ = 1 - lpLowSym U ξ := by
  have := (b.stack_eq_near h (fun _ _ => (1 : ℝ)) (0, ξ) rfl).self_of_nhds
  rw [stack_const h] at this
  simpa only [smul_eq_mul, mul_one] using this.symm

end BlockFive
end

/-! ## Support on the real lowpass -/

class LowAPI : Prop where
  pd_pass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : V 4 → E} {p : ℝ} (hp : 0 < p) (hf : TPer f) (hf' : ContDiff ℝ 1 f) (i : Fin 4) :
    pd i (pass p f) = pass p (pd i f)
  bernstein {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : Hy (V 4 → E)} {p R A : Hy ℝ} {b : Budget} {k : ℕ}
      (hp : Ev (1 ≤ p)) (hR : Ev (1 ≤ R)) (hf : TorC b p k A f) (j : ℕ) :
    TorC b R j A (pass R f)
  tail {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : Hy (V 4 → E)} {p R A : Hy ℝ} {b : Budget} {k : ℕ}
      (hp : Ev (1 ≤ p)) (hR : Ev (1 ≤ R)) (hf : TorC b p k A f) (i j : ℕ) (h : i+j ≤ k) :
    TorC b p i ((p/R)^j * A) (pass R f - f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr
