module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Schedule
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Rank comparison

Labels are dyadic row vectors. We work with a sequence of bit-depths
`m n` tending to infinity along an ultrafilter; a width of 1 corresponds
to `m n` binary positions; an interval `[0,D]` of widths is observed.

A rank is a real-valued score on sequences of submodules of labels.
Think of this as measuring the size of the grade at that subgroup of labels,
in an ultralimit wire calculus (per-pair mean). Only a few elementary
properties of scores matter.

The comparison principle involves an action by a group `G` (matrix action
on columns, contragredient on labels). The principle gives ranks with
desired properties, and lets us prescribe finitely many tests on which
the results match up between packets, after moving labels by `G`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank

open Matrix Submodule Filter
open scoped Topology

variable {ι : Type}

/-- Space of labels. Also used for columns. -/
abbrev L (ι : Type) := ι → ℤ_[2]

/-- Submodules of labels. -/
abbrev Cell (ι : Type) := Submodule ℤ_[2] (L ι)

/-- Rank at sequences of submodules. -/
abbrev Score (ι : Type) := (ℕ → Cell ι) → ℝ

/-- A width `p` expressed in bits. -/
def step (s : Schedule) (p : ℕ) (n : ℕ) := p * s.m n

/-- The numbers `a n` of bits have limiting width `α`. -/
def Ratio (s : Schedule) (a : ℕ → ℕ) (α : ℝ) : Prop :=
  Tendsto (fun n ↦ (a n : ℝ) / s.m n) s.u (𝓝 α)

/-- The multiples of `2^a e`. -/
def cycle (e : L ι) (a : ℕ) : Cell ι := ℤ_[2] ∙ ((2 ^ a : ℤ_[2]) • e)

/-- Sequence of cycles. -/
def ray (e : ℕ → L ι) (a : ℕ → ℕ) (n : ℕ) : Cell ι := cycle (e n) (a n)

/-- Rank rules: monotonicity, diminishing returns, and per-bit capacity. -/
structure Law (s : Schedule) (D : ℕ) (R : Score ι) : Prop where
  bot : R ⊥ = 0
  mono {H K} : (∀ᶠ n in s.u, H n ≤ K n) → R H ≤ R K
  submod {H H'} (K) : (∀ᶠ n in s.u, H n ≤ H' n) →
    R (H' ⊔ K) - R H' ≤ R (H ⊔ K) - R H
  cutoff (e) : R (ray e (step s D)) = 0
  width (e) {a b α β} : Ratio s a α → Ratio s b β →
    (∀ᶠ n in s.u, a n ≤ b n ∧ b n ≤ step s D n) →
    R (ray e a) - R (ray e b) ≤ β - α

/-- The initial width `p` on these rows is cold, up to `δ`. -/
def Cold (s : Schedule) (R : Score ι) (e : ℕ → L ι) (p : ℕ) (δ : ℝ) : Prop :=
  R (ray e 0) - R (ray e (step s p)) ≤ δ

section
variable [Fintype ι]

/--
Above width `p`, these columns read their full capacity, up to `δ`.

If `H ≤ K` and passing from `H` to `K` unlocks all bits from `a` through
`b-1` of the column evaluation, the rank increase is at least the
width of that bit interval minus `δ`.
-/
def Hot (s : Schedule) (D : ℕ) (R : Score ι) (x : ℕ → L ι) (p : ℕ) (δ : ℝ) : Prop :=
  ∀ {H K : ℕ → Cell ι} {a b α β}, Ratio s a α → Ratio s b β →
  (∀ᶠ n in s.u, step s p n ≤ a n ∧ a n ≤ b n ∧ b n ≤ step s D n ∧ H n ≤ K n ∧
    (∀ e ∈ H n, 2 ^ b n ∣ e ⬝ᵥ x n) ∧ ∃ e ∈ K n, e ⬝ᵥ x n ∣ 2 ^ a n) →
  β - α - δ ≤ R K - R H

variable [DecidableEq ι] {G : Type} [Group G] (ρ : G →* Matrix ι ι ℤ_[2])

/-- The contragredient action on labels. -/
def label (g : G) : L ι →ₗ[ℤ_[2]] L ι := (ρ g⁻¹).vecMulLinear

/-- Transport a sequence of submodules. -/
def shift (h : ℕ → G) (H : ℕ → Cell ι) (n : ℕ) : Cell ι :=
  (H n).map (label ρ (h n))

/-- The actions agree to precision `d` on labels. -/
def Near (d : ℕ) (h g : G) : Prop :=
  ∀ i j, 2 ^ d ∣ ρ h⁻¹ i j - ρ g⁻¹ i j

/-- Comparison with precision `d`.

For finitely many packets `g i` and tests `H j`, we get actions `h i` agreeing
with `g i` up to `d`, and scores `R i` satisfying `good` that agree across packets
on tests transported by the respective actions. -/
def CompareAt (s : Schedule) (D : ℕ) (good : Score ι → Prop) (d : ℕ → ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (g : I → ℕ → G) (H : J → ℕ → Cell ι),
    ∃ (h : I → ℕ → G) (R : I → Score ι),
      (∀ i, ∀ᶠ n in s.u, Near ρ (d n) (h i n) (g i n)) ∧
      (∀ i, Law s D (R i)) ∧
      (∀ i, good (R i)) ∧
      (∀ i k j, R i (shift ρ (h i) (H j)) = R k (shift ρ (h k) (H j)))

/-- Full comparison, with precision a positive fraction of the basic width. -/
def Compare (s : Schedule) (D : ℕ) (good : Score ι → Prop) : Prop :=
  ∃ d α, Ratio s d α ∧ 0 < α ∧ CompareAt ρ s D good d

lemma Compare.mono {ρ : G →* Matrix ι ι ℤ_[2]} {s : Schedule} {D : ℕ}
    {p q : Score ι → Prop} (hc : Compare ρ s D p) (imp : ∀ R, Law s D R → p R → q R) :
    Compare ρ s D q := by
  obtain ⟨d, α, rd, pos, cmp⟩ := hc
  refine ⟨d, α, rd, pos, ?_⟩
  intro I J _ _ _ g H
  obtain ⟨h, R, near, law, good, agree⟩ := cmp g H
  exact ⟨h, R, near, law, fun i ↦ imp _ (law i) (good i), agree⟩

/-! ## For the arithmetic statements -/

/-- The translates of an integral row `e` all kill `x`. -/
def Dead (e : ι → ℤ) (x : ι → ℚ_[2]) : Prop :=
  ∀ g, (fun i ↦ (e i : ℚ_[2])) ⬝ᵥ (((ρ g).map (↑)) *ᵥ x) = 0

/-- Bounds to show rationality: cold row, and hot short columns (above a cutoff). -/
structure ShortScores (s : Schedule) (D C u : ℕ) (e : ι → ℤ)
    (R : Score ι) : Prop where
  cold : Cold s R (fun _ i ↦ (e i : ℤ_[2])) 1 0
  hot (x : ℕ → ι → ℤ) : (∀ᶠ n in s.u, ∀ i, |x n i| ≤ 2 ^ (u * s.m n)) →
    Hot s D R (fun n i ↦ (x n i : ℤ_[2])) (C+u) 0

/-- Bounds to show no spanning: cold row below `l`, all coordinates hot
above, one coordinate has extra size (all up to `δ`). -/
structure ExtraScores (s : Schedule) (D l : ℕ) (δ : ℝ) (e : ι → ℤ)
    (j : ι) (R : Score ι) : Prop where
  cold : Cold s R (fun _ i ↦ (e i : ℤ_[2])) l δ
  hot (i) : Hot s D R (fun _ ↦ Pi.single i 1) l δ
  extra : (D : ℝ) - l + 1 - δ ≤ R (ray (fun _ ↦ Pi.single j 1) 0)


/-- One short column, dual rows representing all coordinate functionals mod 2,
and balancing exponents. Used on all but a dummy coordinate `v`. -/
structure Fan (ι : Type) where
  x : ι → ℤ
  y : ι → ι → ℤ
  p : ℕ
  q : ℕ
  u : ℕ

/-- Extended and scaled column (v is the dummy coordinate). -/
def Fan.probe (F : Fan ι) (v : ι) : ι → ℤ :=
  (2 ^ F.p : ℤ) • F.x + (2 ^ F.u : ℤ) • Pi.single v 1

/-- Dual row; correction in dummy coordinate for exact annihilation. -/
def Fan.echo (F : Fan ι) (v j : ι) : ι → ℤ :=
  (2 ^ F.q : ℤ) • F.y j + (- (F.y j ⬝ᵥ F.x) * 2 ^ F.u) • Pi.single v 1

structure Fan.Fits (F : Fan ι) (v : ι) (gap : ℕ) : Prop where
  x0 : F.x v = 0
  primitive : ∃ i, ¬ 2 ∣ F.x i
  y0 : ∀ j, F.y j v = 0
  parity : ∀ j i, i ≠ v → 2 ∣ F.y j i - (Pi.single j 1 : ι → ℤ) i
  sum : F.q + F.p = gap
  double : F.u + F.u = gap

/-- Bounds to force a fixed vector: each dual echo is cold,
the complementary probe hot. -/
structure PairScores (s : Schedule) (D a b : ℕ) (v : ι)
    (F : ℕ → Fan ι) (R : Score ι) : Prop where
  cold (j : ι) : Cold s R (fun n i ↦ ((F n).echo v j i : ℤ_[2])) a 0
  hot : Hot s D R (fun n i ↦ ((F n).probe v i : ℤ_[2])) b 0

end

/-! ## Basic API -/

variable {s : Schedule} {D : ℕ}

lemma cycle_le {e : L ι} {a : ℕ} {H : Cell ι} :
    cycle e a ≤ H ↔ (2 ^ a : ℤ_[2]) • e ∈ H :=
  Submodule.span_singleton_le_iff_mem ..

lemma cycle_mem (e : L ι) (a : ℕ) :
    (2 ^ a : ℤ_[2]) • e ∈ cycle e a :=
  cycle_le.mp le_rfl

lemma mem_cycle {e x : L ι} {a : ℕ} :
    x ∈ cycle e a ↔ ∃ c : ℤ_[2], c • (2 ^ a : ℤ_[2]) • e = x :=
  Submodule.mem_span_singleton

lemma cycle_anti (e : L ι) : Antitone (cycle e) := by
  rintro a b h
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cycle_le, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ (cycle_mem _ _)

lemma step_mono {p q : ℕ} (h : p ≤ q) (n : ℕ) :
    step s p n ≤ step s q n :=
  Nat.mul_le_mul_right _ h

lemma step_add (p q n : ℕ) :
    step s (p+q) n = step s p n + step s q n :=
  Nat.add_mul ..

lemma ratio_step (s : Schedule) (p : ℕ) : Ratio s (step s p) p := by
  refine tendsto_const_nhds.congr fun n ↦ ?_
  simp [step, (s.m_pos n).ne']

lemma ratio_const (s : Schedule) (k : ℕ) : Ratio s (fun _ ↦ k) 0 :=
  tendsto_const_nhds.div_atTop s.m_top

lemma ratio_zero (s : Schedule) : Ratio s 0 0 := ratio_const s 0

lemma Ratio.tendsto {a α} (h : Ratio s a α) :
    Tendsto (fun n ↦ (a n : ℝ) / s.m n) s.u (𝓝 α) := h

lemma Ratio.add {a b α β} (h : Ratio s a α) (k : Ratio s b β) :
    Ratio s (fun n ↦ a n + b n) (α + β) :=
  (h.tendsto.add k.tendsto).congr fun n ↦ by rw [Nat.cast_add, add_div]

lemma Ratio.ev_le {a b α β} (h : Ratio s a α) (k : Ratio s b β) (lt : α < β) :
    ∀ᶠ n in s.u, a n ≤ b n :=
  (h.tendsto.eventually_lt k.tendsto lt).mono fun n hn ↦
    Nat.cast_le.mp ((div_lt_div_iff_of_pos_right (s.m_pos n)).mp hn).le

/-- Width `α` rounded down to bits. -/
def mark (s : Schedule) (α : ℝ) (n : ℕ) := ⌊α * s.m n⌋₊

lemma mark_zero (s : Schedule) : mark s 0 = 0 :=
  funext fun n ↦ by simp [mark]

lemma mark_nat (s : Schedule) (k : ℕ) : mark s k = step s k :=
  funext fun n ↦ by rw [mark, ← Nat.cast_mul, Nat.floor_natCast]; rfl

lemma ratio_mark (s : Schedule) {α : ℝ} (h : 0 ≤ α) :
    Ratio s (mark s α) α := by
  rcases h.eq_or_lt with e|pos
  · subst α
    simpa [mark_zero] using ratio_zero s
  have t := (tendsto_nat_floor_div_atTop.comp
    (s.m_top.const_mul_atTop pos)).mul_const α
  rw [one_mul] at t
  refine t.congr fun n ↦ ?_
  dsimp [mark]; field_simp

variable {R : Score ι} {e : ℕ → L ι} {p q : ℕ} {δ ε : ℝ}

lemma Law.congr (law : Law s D R) {H K} (h : ∀ᶠ n in s.u, H n = K n) : R H = R K :=
  le_antisymm (law.mono (h.mono fun _ => Eq.le)) (law.mono (h.mono fun _ => Eq.ge))

lemma Law.ray_anti (law : Law s D R) (v : ℕ → L ι)
    {a b : ℕ → ℕ} (h : ∀ᶠ n in s.u, a n ≤ b n) :
    R (ray v b) ≤ R (ray v a) :=
  law.mono (h.mono fun n hn ↦ cycle_anti (v n) hn)

lemma Cold.onBand (cold : Cold s R e p δ) (law : Law s D R)
    (a) {b} (h : ∀ᶠ n in s.u, b n ≤ step s p n) :
    R (ray e a) - R (ray e b) ≤ δ :=
  le_trans (sub_le_sub
    (law.ray_anti e (Eventually.of_forall fun _ ↦ Nat.zero_le _))
    (law.ray_anti e h)) cold

lemma Cold.mono (cold : Cold s R e p δ) (law : Law s D R)
    (le : q ≤ p) (loss : δ ≤ ε) : Cold s R e q ε :=
  (cold.onBand law 0 (Eventually.of_forall (step_mono le))).trans loss

lemma Cold.congr (cold : Cold s R e p δ) (law : Law s D R)
    {f} (he : ∀ᶠ n in s.u, e n = f n) :
    Cold s R f p δ := by
  have key (a) : R (ray e a) = R (ray f a) :=
    law.congr (he.mono fun n hn ↦ by simp [ray, hn])
  rw [Cold, ← key, ← key]
  exact cold

lemma Hot.mono [Fintype ι] (hot : Hot s D R e p δ)
    (le : p ≤ q) (loss : δ ≤ ε) : Hot s D R e q ε := by
  intro H K a b α β ra rb h
  exact (sub_le_sub_left loss _).trans
    (hot ra rb (h.mono fun n hn ↦ ⟨(step_mono le n).trans hn.1, hn.2⟩))

lemma Hot.congr [Fintype ι] (hot : Hot s D R e p δ)
    {f} (he : ∀ᶠ n in s.u, e n = f n) :
    Hot s D R f p δ := by
  intro H K a b α β ra rb h
  apply hot ra rb
  filter_upwards [he, h] with n hn h
  rwa [hn]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank
