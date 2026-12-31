module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Words
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.FactoryDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-! # Quantitative kinematics

* Quadratic sampler (simultaneous margins).
* Weighted score and concentration lemma, for Grid and Star.
* Print frequency tweaking.
* Separation criterion, perturbation radii.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far

noncomputable section
open scoped Dominance Price
set_option autoImplicit false

section
namespace Sampler
open scoped Est

open Finset

/-! ## A common choice passing countably many quadratic tests

Tests in finite blocks (one block per word mass bound); polynomial losses
in slot count for each fixed block. See `budget`.

Finite case: convex combination of maximizing points with independent
weights on small grids. On each weight fiber at most two choices are bad
for the corresponding test by quadratic interpolation (after multiplying
by the square of total weight). Union bound.
-/

variable {ι : Type}
abbrev Box (ι : Type) := ι → ℝ
def cube : Set (Box ι) := Set.Icc 0 1

lemma zero_mem : (0 : Box ι) ∈ cube :=
  ⟨le_rfl, fun _ => zero_le_one⟩

/-- Quadratic in direction y with leading coefficient z, via interpolation
at 0 and 1. We keep `1 • y` rather than `y` so a calculation
can rewrite at both step sizes by the same pattern. -/
def Leading (f : Box ι → ℝ) (y : Box ι) (z : ℝ) :=
  ∀ (x : Box ι) (t : ℝ),
    f (x + t • y) = (1 - t) * f x + t * f (x + (1 : ℝ) • y) + t * (t - 1) * z

structure Quad (f : Box ι → ℝ) : Prop where
  cont : Continuous f
  line (y : Box ι) : ∃ z, Leading f y z

lemma Quad.homog {f : Box ι → ℝ} (h : Quad f) (x y : Box ι) (c : ℝ) :
    ∃ a b : ℝ, ∀ t : ℝ, c + t ≠ 0 →
      (c + t) ^ 2 * f ((c + t)⁻¹ • (x + t • y)) = a + t * b + t ^ 2 * f y := by
  obtain ⟨C, hf⟩ := h.line (x - c • y)
  let B := f (y + (1 : ℝ) • (x - c • y)) - f y - C
  refine ⟨c ^ 2 * f y + c * B + C, 2 * c * f y + B, fun t ht => ?_⟩
  have e : (c + t)⁻¹ • (x + t • y) = y + (c + t)⁻¹ • (x - c • y) := by
    ext; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  rw [e, hf]
  unfold B
  field_simp
  ring

private def weight {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) / (n : ℝ) ^ 2

/-- A quadratic in the integer index with leading coefficient c.
Three values smaller than `|c|/4` in modulus are impossible:
first differences give slopes smaller than `|c|/2`. -/
private lemma three {n : ℕ} (a b c : ℝ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, |a + i.val * b + (i.val : ℝ) ^ 2 * c| < |c| / 4) : s.card ≤ 2 := by
  have stretch {i j : Fin n} (ne : i ≠ j) (x : ℝ) :
      |x| ≤ |((i.val : ℝ) - j.val) * x| := by
    rw [abs_mul]
    apply le_mul_of_one_le_left (abs_nonneg _)
    have e : (1 : ℤ) ≤ |(i.val : ℤ) - j.val| := by rw [le_abs]; omega
    exact_mod_cast e
  have slope {i j} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
      |b + ((i.val : ℝ) + j.val) * c| < |c| / 2 := by
    refine (stretch ne _).trans_lt ?_
    price only [h i hi, h j hj]
  by_contra! H
  obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk⟩ := two_lt_card.mp H
  price only [stretch jk c, slope hi hj ij, slope hi hk ik]

private lemma fiber {n : ℕ} (hn : (0 : ℝ) < n) (a b c : ℝ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, 4 * (n : ℝ) ^ 4 * |a + weight i * b + weight i ^ 2 * c| < |c|) :
    s.card ≤ 2 := by
  refine three ((n : ℝ) ^ 4 * a) ((n : ℝ) ^ 2 * b) c s fun i hi => ?_
  have id : (n : ℝ) ^ 4 * a + i.val * (n ^ 2 * b) + i.val ^ 2 * c =
      n ^ 4 * (a + weight i * b + weight i ^ 2 * c) := by
    unfold weight; field_simp
  rw [id, abs_mul, abs_of_pos (pow_pos hn 4), lt_div_iff₀' (by norm_num), ← mul_assoc]
  exact h i hi

section
variable {J : Type} [Fintype J] (N : J → ℕ)
variable (hN : ∀ j, 0 < N j) (few : ∑ j, (2 : ℝ) / N j < 1)
include hN few

open Classical in
private theorem union_bound (bad : J → (∀ j, Fin (N j)) → Prop)
    (fiber : ∀ j h, #{i | bad j ((Equiv.piSplitAt j _).symm (i, h))} ≤ 2) :
    ∃ g, ∀ j, ¬ bad j g := by
  let G := ∀ j, Fin (N j)
  let cost j g : ℝ := if bad j g then 1 else 0
  have bound (j) : ∑ g, cost j g ≤ ∑ _g : G, (2 : ℝ) / N j := by
    let split := (Equiv.piSplitAt j (fun i => Fin (N i))).symm
    conv_lhs => rw [← split.sum_comp, Fintype.sum_prod_type_right]
    conv_rhs => rw [← split.sum_comp, Fintype.sum_prod_type_right]
    refine sum_le_sum fun h _ => ?_
    simp only [cost, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast (hN j).ne')]
    exact_mod_cast fiber j h
  have : Nonempty G := ⟨fun j => ⟨0, hN j⟩⟩
  have : ∑ g, ∑ j, cost j g < ∑ _g : G, (1 : ℝ) := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum fun j _ => bound j)
    rw [sum_comm]
    exact sum_lt_sum_of_nonempty univ_nonempty (fun _ _ => few)
  obtain ⟨g, _, hg⟩ := exists_lt_of_sum_lt this
  refine ⟨g, fun j e => ?_⟩
  have : cost j g ≤ ∑ k, cost k g := single_le_sum
    (f := fun k => cost k g) (by intro; unfold cost; split <;> norm_num) (mem_univ j)
  simpa [cost, e] using this.trans_lt hg

/-- Finite sampler. The budgets N permit the union bound; loss
polynomial in each test's own budget. -/
theorem finite (f : J → Box ι → ℝ) (q : ∀ j, Quad (f j)) :
    ∃ x ∈ cube, ∀ j, ∀ y ∈ cube, |f j y| ≤ 16 * (N j : ℝ) ^ 4 * |f j x| := by
  classical
  choose y hy hmax using fun j =>
    (isCompact_Icc.exists_isMaxOn ⟨_, zero_mem⟩ (q j).cont.abs.continuousOn)
  -- The product of grids. Add weight one for the zero vector.
  let G := ∀ j, Fin (N j)
  have hp (j) : (0 : ℝ) < N j := by exact_mod_cast hN j
  have hwt {n} (k : Fin n) : 0 ≤ weight k := by unfold weight; positivity
  let s (g : G) := 1 + ∑ j, weight (g j)
  have spos (g : G) : 0 < s g := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => hwt _)
  have smax (g : G) : s g ≤ 2 := by
    apply le_trans (b := 1 + ∑ j, (2 : ℝ) / N j)
    · refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
      unfold weight; price only [hp j, show ((g j).val : ℝ) < N j by exact_mod_cast (g j).isLt]
    · linarith only [few]
  let x (g : G) := (s g)⁻¹ • ∑ j, weight (g j) • y j
  have hx (g : G) : x g ∈ cube := by
    constructor <;> intro i <;>
      simp only [x, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply, Pi.one_apply]
    · exact mul_nonneg (inv_nonneg.mpr (spos g).le)
        (sum_nonneg fun j _ => mul_nonneg (hwt _) ((hy j).1 i))
    · rw [inv_mul_le_iff₀ (spos g), mul_one]
      exact le_add_of_nonneg_of_le zero_le_one
        (sum_le_sum fun j _ => mul_le_of_le_one_right (hwt _) ((hy j).2 i))
  -- On each fiber, the test times s² is quadratic with known leading coefficient.
  let bad j g := 16 * (N j : ℝ) ^ 4 * |f j (x g)| < |f j (y j)|
  suffices ∃ g, ∀ j, ¬ bad j g by
    obtain ⟨g, hg⟩ := this
    exact ⟨_, hx g, fun j _ hz => (hmax j hz).trans (le_of_not_gt (hg j))⟩
  apply union_bound N hN few
  intro j h
  -- Fix j, freeze other parameters; m and z are the fixed
  -- contributions to s and the numerator of x.
  let m := 1 + ∑ k, weight (h k)
  let z := ∑ k, weight (h k) • y k
  obtain ⟨a, b, he⟩ := (q j).homog z (y j) m
  refine fiber (hp j) a b (f j (y j)) _ ?_
  intro i hi
  let split := (Equiv.piSplitAt j (fun i => Fin (N i))).symm
  let g := split (i, h)
  have gj : g j = i := by simp [g, split, Equiv.piSplitAt_symm_apply]
  have gk (k : {k // k ≠ j}) : g k = h k := by simp [g, split, Equiv.piSplitAt_symm_apply, k.2]
  have hs : m + weight i = s g := by
    unfold s
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    simp only [m, gj, gk]
    abel
  have hz : (m + weight i)⁻¹ • (z + weight i • y j) = x g := by
    rw [hs]
    unfold x
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    simp only [z, gj, gk, add_comm]
  rw [← he _ (hs ▸ (spos g).ne'), hz, hs, abs_mul]
  apply lt_of_le_of_lt _ (mem_filter.mp hi).2
  change _ ≤ 16 * (N j : ℝ) ^ 4 * |f j (x g)|
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  price only [smax g, spos g]

end

/-! Specialize the tests to words (optionally paired with a slot).
Compactness handles all masses. -/

abbrev Tests (S : Finset Addr) (n : ℕ) := {w // w ∈ words S n} × Option {i // i ∈ S}

/-- The budget N: (test count bound) × (geometric factor). -/
def budget (k n : ℕ) := ((k * 2 + 1) ^ n * (k + 1)) * (2 * (2 * 2 ^ n))

private theorem few_tests (S : Finset Addr) (M : ℕ) :
    ∑ j : (n : Fin M) × Tests S n, (2 : ℝ) / budget S.card j.1 < 1 := by
  rw [Fintype.sum_sigma]
  apply lt_of_le_of_lt (b := ∑ n : Fin M, (1 : ℝ) / (2 * 2 ^ n.val))
  · refine sum_le_sum fun n _ => ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, Tests, Fintype.card_prod,
      Fintype.card_option, Fintype.card_coe]
    rw [← mul_div_assoc, div_le_div_iff₀ (by unfold budget; positivity) (by positivity)]
    norm_cast
    rw [mul_assoc, one_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_words S n))
  · simp only [one_div, mul_inv, ← inv_pow, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun n => (2⁻¹ : ℝ) ^ n), geom_sum_eq (by norm_num)]
    rw [← mul_div_assoc, div_lt_iff_of_neg (by norm_num)]
    linarith only [show 0 < (2⁻¹ : ℝ) ^ M by positivity]

abbrev Batch (ι : Type) := Word → Option Addr → Box ι → ℝ

def Hits (S : Finset Addr) (f : Batch ι) (x : Box ι) :=
  x ∈ cube ∧ ((∀ w i, Quad (f w i)) → ∀ n (t : Tests S n), ∀ y ∈ cube,
    |f t.1 (t.2.map Subtype.val) y| ≤
      16 * (budget S.card n : ℝ) ^ 4 * |f t.1 (t.2.map Subtype.val) x|)

/-- Sample simultaneously for **all** masses. -/
def pick (S : Finset Addr) (f : Batch ι) := Classical.epsilon (Hits S f)

theorem pick_hits (S : Finset Addr) (f : Batch ι) : Hits S f (pick S f) := by
  classical
  apply Classical.epsilon_spec
  by_cases h : ∀ w i, Quad (f w i)
  swap
  · exact ⟨_, zero_mem, fun q => (h q).elim⟩
  let F (n) (t : Tests S n) := f t.1 (t.2.map Subtype.val)
  let C (n) := ⋂ t : Tests S n, ⋂ y ∈ cube,
    {x | |F n t y| ≤ 16 * (budget S.card n : ℝ) ^ 4 * |F n t x|}
  suffices (cube ∩ ⋂ n, C n).Nonempty by
    obtain ⟨x, hx, hc⟩ := this
    simp only [C, Set.mem_iInter, Set.mem_ofPred] at hc
    exact ⟨x, hx, fun _ => hc⟩
  apply isCompact_Icc.inter_iInter_nonempty
  · exact fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul (h _ _).cont.abs)
  · intro s
    let M := s.sup id + 1
    obtain ⟨x, hx, hp⟩ := finite (fun j : (n : Fin M) × Tests S n => budget S.card j.1)
      (fun _ => by unfold budget; positivity) (few_tests S M) (fun j => F _ j.2) (fun _ => h _ _)
    refine ⟨x, hx, ?_⟩
    simp only [C, Set.mem_iInter, Set.mem_ofPred]
    intro n hn t
    exact hp ⟨⟨n, Nat.lt_succ_of_le (le_sup (f := id) hn)⟩, t⟩

theorem pick_mem (S : Finset Addr) (f : Batch ι) : pick S f ∈ cube :=
  (pick_hits S f).1

/-! ## All or nothing

A sampled tiny value forces the test tiny on the whole cube,
hence forces its leading coefficients (on cube directions) tiny.
-/

def Quiet (K : Scale) (f : ℋ (Box ι → ℝ)) :=
  ∀ y : ℋ (Box ι), Ev (y ∈ cube) → ¬ K.Lo 0 (f y)

theorem small {K : Scale} {S : ℋ (Finset Addr)} {f : ℋ (Batch ι)}
    (card : K.Bd 0 (Nat.cast (R := ℝ) S.card)) (q : Ev (∀ w i, Quad (f w i)))
    (n : ℕ) (w : ℋ Word) (hw : Ev (w.support ⊆ S ∧ mass w ≤ n))
    {i : ℋ (Option Addr)} (hi : Ev (∀ j ∈ i, j ∈ S))
    (h : ¬ K.Lo 0 (f w i (pick S f))) :
    Quiet K (f w i) := by
  intro y hy
  have bd : K.Bd 0 (Nat.cast (R := ℝ) (budget S.card n)) := by
    unfold budget
    push_cast
    est
    simp
  have le : Ev (|f w i y| ≤ 16 * (budget S.card n : ℝ) ^ 4 * |f w i (pick S f)|) := by
    evt [q, hw, hi, hy]
    let t : {z // z ∈ words S n} := ⟨w, mem_words hw.1 hw.2⟩
    cases e : i with
    | none => exact (pick_hits S f).2 q n (t, none) y hy
    | some j => exact (pick_hits S f).2 q n (t, some ⟨j, hi j e⟩) y hy
  dominance only [le, bd, h]

private lemma midpoint (y : Box ι) (h : y ∈ cube) : (1 / 2 : ℝ) • y ∈ cube := by
  constructor <;> intro i
  · exact mul_nonneg (by norm_num) (h.1 i)
  · exact (mul_le_of_le_one_left (h.1 i) (by norm_num)).trans (h.2 i)

variable {K : Scale} {f : ℋ (Box ι → ℝ)} {r : ℋ ℝ}

lemma Quiet.lead (h : Quiet K f) (hr : K.Lo 0 r) {y : ℋ (Box ι)} (hy : Ev (y ∈ cube))
    {z : ℋ ℝ} (hz : Ev (Leading f y (r ^ 2 * z))) :
    ¬ K.Lo 0 z := by
  have e : Ev (f 0 - 2 * f ((1 / 2 : ℝ) • y) + f y = r ^ 2 * z / 2) := by
    evt [hz]
    have e := hz 0 (1 / 2)
    rw [zero_add, one_smul, zero_add] at e
    rw [e]
    ring
  have hm : Ev ((1 / 2 : ℝ) • y ∈ cube) := by evt [hy]; exact midpoint _ hy
  dominance only [e, h y hy, h _ hm, h 0 (Ev.all zero_mem), hr]

/-- Exact vanishing test for the value at zero and second-order
coefficients (normalized at parameter range r). Applies to candidate
values z bounded away from zero (when nonzero). -/
def Muted (f : Box ι → ℝ) (r z : ℝ) :=
  (f 0 = z → z = 0) ∧ ∀ y ∈ cube, Leading f y (r ^ 2 * z) → z = 0

lemma Quiet.muted_gap (h : Quiet K f) (hr : K.Lo 0 r) {d : ℝ} (hd : 0 < d) :
    Ev (∀ z, z = 0 ∨ d ≤ |z| → Muted f r z) := by
  simp only [Muted, Ev.forall_iff, Ev.imp_iff, Ev.and_iff, Ev.or_iff]
  rintro z (e | g)
  · exact ⟨fun _ => e, fun _ _ _ => e⟩
  have lo : K.Lo 0 z := by dominance only [hd, g]
  refine ⟨fun e => ?_, fun y hy a => (h.lead hr hy a lo).elim⟩
  exfalso
  apply h 0 (Ev.all zero_mem)
  dominance only [e, lo]

lemma Quiet.muted (h : Quiet K f) (hr : K.Lo 0 r) (z : ℝ) : Ev (Muted f r z) := by
  by_cases e : z = 0
  · simp [Muted, e]
  evt [h.muted_gap hr (abs_pos.mpr e)] with g
  exact g z (.inr le_rfl)

/-! ## Negative unnormalized variance

Both grid and star tests lead to this quadratic form.
The weights need not be positive.
-/

def bit (U : Finset Addr) : Box Addr := fun i => if i ∈ U then 1 else 0

lemma bit_mem (U) : bit U ∈ cube := by
  constructor <;> intro i <;> simp only [bit] <;> split <;> simp

structure Weights where
  s : Finset Addr
  p : Addr → ℝ

namespace Weights
variable (w : Weights)

def total := ∑ i ∈ w.s, w.p i

def mean : Box Addr →ₗ[ℝ] ℝ where
  toFun x := ∑ i ∈ w.s, w.p i * x i
  map_add' := by simp [mul_add, sum_add_distrib]
  map_smul' := by simp [mul_sum, mul_left_comm]

lemma mean_one : w.mean 1 = w.total := by simp [mean, total]

lemma mean_bit {U} (h : U ⊆ w.s) : w.mean (bit U) = ∑ i ∈ U, w.p i := by
  simp [mean, bit, inter_eq_right.mpr h]

def score (x) := w.mean x ^ 2 - w.total * w.mean (x * x)

lemma score_bit {U} (h : U ⊆ w.s) :
    w.score (bit U) = (∑ i ∈ U, w.p i) * ((∑ i ∈ U, w.p i) - w.total) := by
  rw [score, show bit U * bit U = bit U by ext; simp [bit], mean_bit _ h]
  ring

/-- If all subset tests vanish, the weights concentrate at one slot. -/
lemma delta (hne : w.s.Nonempty) (h : ∀ U ⊆ w.s, w.score (bit U) = 0) :
    ∃ i ∈ w.s, w.p i = w.total ∧ ∀ j ∈ w.s, j ≠ i → w.p j = 0 := by
  by_cases z : ∀ i ∈ w.s, w.p i = 0
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, hi, (z i hi).trans (sum_eq_zero z).symm, fun j hj _ => z j hj⟩
  have test {U} (hu : U ⊆ w.s) :
      ∑ i ∈ U, w.p i = 0 ∨ ∑ i ∈ U, w.p i = w.total := by
    have := h U hu
    rwa [score_bit _ hu, mul_eq_zero, sub_eq_zero] at this
  have one (i) (hi : i ∈ w.s) : w.p i = 0 ∨ w.p i = w.total := by
    simpa using test (singleton_subset_iff.mpr hi)
  push Not at z
  obtain ⟨i, hi, ni⟩ := z
  have e := (one i hi).resolve_left ni
  refine ⟨i, hi, e, fun j hj ne => ?_⟩
  have pair := test (insert_subset hj (singleton_subset_iff.mpr hi))
  rw [sum_insert (by simpa using ne), sum_singleton] at pair
  price only [one j hj, e, pair]

end Weights
end Sampler
end

/-! ## Print tuning

Apply sampler to the null tests under independent frequency
perturbations. For any two slots in a word, polarization on
their bits detects their non-small pairing.
-/

theorem Recipe.Mixed.two {c : Recipe} {w : Word} (h : c.Mixed w) :
    ∃ a b, a ∈ w.support ∧ b ∈ w.support ∧ a ≠ b := by
  rw [← Finset.one_lt_card_iff, ← not_le, Finsupp.card_support_le_one']
  rintro ⟨a, b, rfl⟩
  exact h a b rfl

namespace Tuner

open Sampler

variable (g : Mat 4) (P : Addr → X 4) (r : ℝ) (w : Word)

def load (x : Box Addr) := eval (fun i => (1 + r * x i) • P i) w

def test : Batch Addr :=
  fun w _ x => g.bil (load P r w x) (load P r w x)

def pull (y : Box Addr) := eval (fun i => y i • P i) w

def form (y) := g.bil (pull P w y) (pull P w y)

lemma lead (i y) : Leading (test g P r w i) y (r ^ 2 * form g P w y) := by
  intro x t
  let A := load P r w x
  let B := pull P w y
  have h (t : ℝ) : load P r w (x + t • y) = A + (t * r) • B := by
    simp only [A, B, pull, load, eval, Finsupp.sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm (t * r), ← smul_add, smul_smul, ← add_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show r * (x k + t * y k) = r * x k + t * r * y k by ring, ← add_assoc]
  simp only [test, h, form, Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left,
    Mat.bil_smul_right, smul_eq_mul]
  ring

lemma quad (i) : Quad (test g P r w i) where
  cont := by
    unfold test load Mat.bil eval Finsupp.sum
    simp_rw [← Int.cast_smul_eq_zsmul ℝ]
    fun_prop
  line y := ⟨_, lead g P r w i y⟩

open Finset

lemma pull_bit (U : Finset Addr) : pull P w (bit U) = ∑ i ∈ U, (w i : ℝ) • P i := by
  rw [pull, eval_eq _ (subset_union_left (s₂ := U))]
  simp [bit, Int.cast_smul_eq_zsmul, ite_smul, smul_ite]

lemma cross (hs : g.Symm) {i j : Addr} (ne : i ≠ j) :
    form g P w (bit {i, j}) - form g P w (bit {i}) - form g P w (bit {j}) =
      2 * w i * w j * g.bil (P i) (P j) := by
  simp only [form, pull_bit, sum_insert (show i ∉ ({j} : Finset Addr) by simpa), sum_singleton,
    Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul,
    hs.bil (P j) (P i)]
  ring

theorem spec : TweakSpec tweak := by
  apply tweak_of_exists
  refine ⟨fun S g P r i => 1 + r * pick S (test g P r) i, ?_, ?_⟩
  · intro S g P r hr i
    obtain ⟨hl, hu⟩ := pick_mem S (test g P r)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hr (hl i)),
      add_le_add le_rfl (mul_le_of_le_one_right hr (hu i))⟩
  intro K S g P r _ rlo card hs gap n w hw
  by_contra h
  let f : ℋ (Batch Addr) := test g P r
  have all := small (f := f) card (by evt []; exact fun _ _ => quad ..)
    n w (by evt [hw]; exact ⟨hw.1, hw.2.2⟩) (i := none) (by evt []; simp) h
  have : Ev (∃ i j, i ∈ w.support ∧ j ∈ w.support ∧ i ≠ j) := by evt [hw]; exact hw.2.1.two
  simp only [Ev.exists_iff, Ev.and_iff] at this
  obtain ⟨i, j, hi, hj, ne⟩ := this
  have lo := gap i j (by evt [hw, hi, hj, ne]; exact ⟨hw.1 hi, hw.1 hj, ne⟩)
  have wz (a : ℋ Addr) (ha : Ev (a ∈ w.support)) : K.Lo 0 (Int.cast (R := ℝ) (w a)) := by
    refine (K.const_mag (one_ne_zero (α := ℝ))).lo.mono_left ?_
    evt [ha]
    have p : (1 : ℤ) ≤ |w a| := abs_pos.mpr (Finsupp.mem_support_iff.mp ha)
    simpa using (Int.cast_le (R := ℝ)).mpr p
  have c : Ev (form g P w (bit {i, j}) - form g P w (bit {i}) - form g P w (bit {j}) =
      2 * w i * w j * g.bil (P i) (P j)) := by
    evt [hs, ne]
    exact cross _ _ _ hs ne
  have q (U : ℋ (Finset Addr)) : ¬ K.Lo 0 (form g P w (bit U)) :=
    all.lead rlo (Ev.all (bit_mem U)) (Ev.all (lead g P r w none _))
  dominance only [q {i}, q {j}, q {i, j}, c, lo, wz i hi, wz j hj]

end Tuner

/-! ## Separation and perturbation criteria -/

/-- Test word for angular separation. One large coefficient to
force the slot of any putative harmonic; the other coefficient
then rules that out too. -/
theorem Recipe.WF.mixed_pair {c : Recipe} {ins outs : Finset Addr} (wf : c.WF ins outs)
    {a b : Addr} (ne : a ≠ b) : c.Mixed (single a 100 + single b 1) := by
  intro d n e
  rw [c.proj_add] at e
  by_cases eq : d = a
  · subst d
    have h : c.proj (single b 1) = c.proj (single a (n - 100)) := by
      rw [Finsupp.single_sub, c.proj_sub, ← e, add_sub_cancel_left]
    exact ne.symm ((wf.single_unique h).2 one_ne_zero)
  have h := wf.pair_le eq (m := n) (n := -100) (w := c.proj (single b 1))
    (by rw [c.proj_add, ← e, Finsupp.single_neg, c.proj_neg]; abel)
  have t := wf.mass_proj (single b 1)
  rw [mass_single] at t
  omega

private theorem null_pair {L : Addr → Label} {a b : Addr}
    (ha : (L a).Ok) (hb : (L b).Ok) :
    nullTest L (single a 100 + single b 1) =
      -100 * (L a).freq * (L b).freq * len ((L a).dir - (L b).dir) ^ 2 := by
  rw [nullTest, momentum, eval_add, eval_single, eval_single, one_smul,
    ← Int.cast_smul_eq_zsmul ℝ]
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
    ha.null_cov, hb.null_cov]
  rw [ha.bil_cov hb, hb.bil_cov ha, len_sub_rev (L b).dir]
  push_cast; ring

theorem clear_of_gap {K : Scale} {c : ℋ Recipe} {ins outs : ℋ (Finset Addr)}
    {L : ℋ (Addr → Label)} (u : Ev c.Uniform) (wf : Ev (c.WF ins outs))
    (ok : Ev (∀ a ∈ ins ∪ outs, (L a).Ok))
    (fr : ∀ a : ℋ Addr, Ev (a ∈ ins ∪ outs) → K.Mag 0 (L a).freq)
    (res : Ev (c.Resonant L)) (gap : NullGap K c (ins ∪ outs) L) :
    Clear K c ins outs L := by
  refine ⟨u, wf, ok, fr, ?_, res, gap⟩
  intro a b hab
  have h := gap 101 (single a 100 + single b 1) (by
    evt [wf, hab]
    exact ⟨support_add (support_single hab.1) (support_single hab.2.1), wf.mixed_pair hab.2.2,
      (mass_add ..).trans (by rw [mass_single, mass_single]; exact le_rfl)⟩)
  have e : Ev (nullTest L (single a 100 + single b 1) =
      -100 * (L a).freq * (L b).freq * len ((L a).dir - (L b).dir) ^ 2) := by
    evt [ok, hab]; exact null_pair (ok _ hab.1) (ok _ hab.2.1)
  apply Scale.Lo.of_len
  dominance only [h, e, fr a (by evt [hab]; exact hab.1), fr b (by evt [hab]; exact hab.2.1)]

def rad (d t : ℝ) := d * max 0 (min t 1)

lemma rad_bounds {d : ℝ} (hd : 0 < d) (t) : rad d t ∈ Set.Icc 0 d := by
  unfold rad
  constructor <;> price

lemma rad_mag {K : Scale} {d : ℝ} (hd : 0 < d) {t : ℋ ℝ}
    (ht : Ev (0 < t)) (h : K.Lo 0 t) : K.Mag 0 (rad d t) := by
  unfold rad; dominance

open Topology Filter

/-- Convert tolerance t in outputs to radius `rad d t` in inputs. -/
lemma perturb {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) {P : E → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ d, 0 < d ∧ ∀ t y, dist y x ≤ rad d t →
      P y ∧ dist (f y) (f x) ≤ max 0 t := by
  obtain ⟨c, hc, h⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨ε, he, g⟩ := Metric.eventually_nhds_iff.mp (hp.and h.bound)
  obtain ⟨d, hd, sm⟩ := exists_between (show 0 < min ε c⁻¹ by positivity)
  rw [lt_min_iff] at sm
  refine ⟨d, hd, fun t y hy => ?_⟩
  obtain ⟨u, v⟩ := g ((hy.trans (rad_bounds hd t).2).trans_lt sm.1)
  rw [← dist_eq_norm, ← dist_eq_norm] at v
  unfold rad at hy
  exact ⟨u, by price only [hy, v, hc, sm.2]⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far
