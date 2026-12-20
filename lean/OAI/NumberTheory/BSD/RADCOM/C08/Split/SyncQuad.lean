module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncAve
public import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter
open scoped Topology

variable {A : Type*} [NormedRing A]

theorem via {x y z : A} {a b : ℝ}
    (h : ‖x - y‖ ≤ a) (h' : ‖y - z‖ ≤ b) : ‖x - z‖ ≤ a + b :=
  (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add h h')

variable [StarRing A] [CStarRing A]

theorem norm_unit (u : unitary A) : ‖(u:A)‖ ≤ 1 := by
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (u:A) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

theorem norm_id : ‖(1:A)‖ ≤ 1 := norm_unit 1

variable [NormedAlgebra ℝ A] [StarModule ℝ A]
  {g : ℕ → Bool}

set_option linter.unusedSectionVars false

namespace HasAvgOn
variable {f : ℕ → A} {x : A}

theorem left (a : A) (h : HasAvgOn g f x) :
    HasAvgOn g (fun i => a * f i) (a * x) :=
  h.map (ContinuousLinearMap.mul ℝ A a)

theorem right (h : HasAvgOn g f x) (a : A) :
    HasAvgOn g (fun i => f i * a) (x * a) :=
  h.map ((ContinuousLinearMap.mul ℝ A).flip a)

theorem map_star (h : HasAvgOn g f x) :
    HasAvgOn g (fun i => star (f i)) (star x) :=
  h.map (starL' ℝ).toContinuousLinearMap
end HasAvgOn

structure Near (g : ℕ → Bool) (x : ℕ → ℕ → A) (d : ℝ) : Prop where
  pos : ∀ {i}, g i → 0 < density g
  nonneg : 0 ≤ d
  small : d ≤ 1/512
  herm : ∀ {i j}, g i → g j → star (x i j) = x j i
  diag : ∀ {i}, g i → ‖x i i - 1‖ ≤ d
  defect : ∀ {i j k}, g i → g j → g k → ‖x i k - x i j * x j k‖ ≤ d

def gram (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A :=
  avgOn g (fun p => x i p * x p j)

def whitening (a : A) : A := 1 - (1/2 : ℝ) • (a - 1)

def step (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A :=
  let y := gram g x
  if g i ∧ g j then whitening (y i i) * y i j * whitening (y j j) else 1

theorem whitening_sq (a : A) :
    whitening a * whitening a = (1 + 1 - a) + (whitening a - 1) * (whitening a - 1) := by
  let b := whitening a
  have he : b + b = 1 + 1 - (a - 1) := by
    dsimp [b, whitening]
    rw [sub_add_sub_comm, ← add_smul]
    norm_num
  change b*b = _ + (b-1)*(b-1)
  calc
    _ = (b+b-1)+(b-1)*(b-1) := by noncomm_ring
    _ = _ := by rw [he]; noncomm_ring

variable [FiniteDimensional ℝ A]

namespace Near
variable {x : ℕ → ℕ → A} {d : ℝ} (h : Near g x d) {i j k : ℕ}
include h

local notation "y" => gram g x
local notation "z" => step g x

theorem norm (hi : g i) (hj : g j) : ‖x i j‖ ≤ 2 := by
  have hdev : ‖x i j * x j i - 1‖ ≤ d + d :=
    via (by rw [norm_sub_rev]; exact h.defect hi hj hi) (h.diag hi)
  have hh := norm_le_norm_sub_add (x i j * x j i) 1
  rw [← h.herm hi hj, CStarRing.norm_self_mul_star, h.herm hi hj] at hh
  nlinarith only [hdev, hh, h.small, (norm_id (A := A))]

theorem has_gram (hi : g i) (hj : g j) :
    HasAvgOn g (fun p => x i p * x p j) (y i j) :=
  HasAvgOn.of_bound (r := 2*2) (by norm_num) (h.pos hi)
    (fun _ hp => norm_mul_le_of_le (h.norm hi hp) (h.norm hp hj))

theorem gram_close (hi : g i) (hj : g j) : ‖y i j - x i j‖ ≤ d := by
  rw [norm_sub_rev]
  exact ((HasAvgOn.const _).sub (h.has_gram hi hj)).norm_le_on
    (HasAvgOn.const d) (h.pos hi) (fun _ hp => h.defect hi hp hj)

theorem gram_norm (hi : g i) (hj : g j) : ‖y i j‖ ≤ 3 := by
  linarith only [norm_le_norm_sub_add (y i j) (x i j), h.norm hi hj,
    h.gram_close hi hj, h.small]

theorem gram_herm (hi : g i) (hj : g j) : star (y i j) = y j i := by
  refine HasAvgOn.uniq ((h.has_gram hi hj).map_star.congr ?_) (h.has_gram hj hi) (h.pos hi)
  intro p hp
  rw [star_mul, h.herm hi hp, h.herm hp hj]

theorem step_herm (hi : g i) (hj : g j) : star (z i j) = z j i := by
  simp only [step, ite_eq_left (And.intro hi hj), ite_eq_left (And.intro hj hi),
    whitening, star_mul, star_sub, star_one, star_smul, star_trivial,
    h.gram_herm hi hi, h.gram_herm hi hj, h.gram_herm hj hj, mul_assoc]

theorem white_close (hi : g i) : ‖whitening (y i i) - 1‖ ≤ d := by
  rw [whitening, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith only [via (h.gram_close hi hi) (h.diag hi)]

theorem white_norm (hi : g i) : ‖whitening (y i i)‖ ≤ 2 := by
  linarith only [norm_le_norm_sub_add (whitening (y i i)) 1, norm_id (A := A),
    h.white_close hi, h.small]

theorem movement (hi : g i) (hj : g j) : ‖z i j - x i j‖ ≤ 10*d := by
  let l := whitening (y i i)
  let r := whitening (y j j)
  have h₁ : ‖z i j - l * y i j‖ ≤ (2*3)*d := by
    have he : z i j - l * y i j = l * y i j * (r-1) := by
      simp only [step, ite_eq_left (And.intro hi hj), l, r, mul_sub, mul_one]
    rw [he]
    exact norm_mul_le_of_le (norm_mul_le_of_le (h.white_norm hi) (h.gram_norm hi hj))
      (h.white_close hj)
  have h₂ : ‖l * y i j - y i j‖ ≤ d*3 := by
    rw [show l * y i j - y i j = (l-1) * y i j by rw [sub_mul, one_mul]]
    exact norm_mul_le_of_le (h.white_close hi) (h.gram_norm hi hj)
  exact (via (via h₁ h₂) (h.gram_close hi hj)).trans_eq (by ring)

theorem resid_left (hi : g i) (hj : g j) (hk : g k) :
    ‖x i k - y i j * x j k‖ ≤ 3*d := by
  have hh : ‖x i j * x j k - y i j * x j k‖ ≤ d*2 := by
    rw [norm_sub_rev, ← sub_mul]
    exact norm_mul_le_of_le (h.gram_close hi hj) (h.norm hj hk)
  exact (via (h.defect hi hj hk) hh).trans_eq (by ring)

theorem resid_right (hi : g i) (hj : g j) (hk : g k) :
    ‖x i k - x i j * y j k‖ ≤ 3*d := by
  rw [← norm_star, star_sub, star_mul, h.herm hi hk, h.herm hi hj, h.gram_herm hj hk]
  exact h.resid_left hk hj hi

/-- Covariance/Schur complement calculation: the left-hand defect
is a mean of products of two small errors. -/
theorem schur (hi : g i) (hj : g j) (hk : g k) :
    ‖y i k - y i j * (1 + 1 - y j j) * y j k‖ ≤ 9*d^2 := by
  have ha : HasAvgOn g
      (fun p => (x i p - y i j * x j p) * (x p k - x p j * y j k))
      (y i k - y i j * (1 + 1 - y j j) * y j k) := by
    rw [mul_sub, mul_add, mul_one, sub_mul, add_mul, ← sub_add, ← sub_sub]
    refine ((((h.has_gram hi hk).sub ((h.has_gram hi hj).right (y j k))).sub
      ((h.has_gram hj hk).left (y i j))).add
      (((h.has_gram hj hj).left (y i j)).right (y j k))).congr ?_
    intro p _
    noncomm_ring
  exact ha.norm_le_on (HasAvgOn.const _) (h.pos hi) fun _ hp =>
    (norm_mul_le_of_le (h.resid_left hi hj hp) (h.resid_right hp hj hk)).trans_eq (by ring)

theorem step_defect (hi : g i) (hj : g j) (hk : g k) :
    ‖z i k - z i j * z j k‖ ≤ 72*d^2 := by
  let b l := whitening (y l l)
  have aux : ‖y i k - y i j * (b j * b j) * y j k‖ ≤ 18*d^2 := by
    rw [whitening_sq, mul_add, add_mul, ← sub_sub]
    exact (norm_sub_le ..).trans (add_le_add (h.schur hi hj hk)
      (norm_mul_le_of_le (norm_mul_le_of_le (h.gram_norm hi hj)
        (norm_mul_le_of_le (h.white_close hj) (h.white_close hj))) (h.gram_norm hj hk))
      |>.trans_eq (by ring))
  rw [show z i k - z i j * z j k =
      b i * (y i k - y i j * (b j * b j) * y j k) * b k by
    simp only [step, ite_eq_left (And.intro hi hk), ite_eq_left (And.intro hi hj),
      ite_eq_left (And.intro hj hk), b, mul_sub, sub_mul, mul_assoc]]
  exact (norm_mul_le_of_le (norm_mul_le_of_le (h.white_norm hi) aux)
    (h.white_norm hk)).trans_eq (by ring)

theorem next : Near g z (d/2) := by
  have hd2 : 72*d^2 ≤ d/4 := by
    nlinarith only [h.nonneg, h.small]
  refine ⟨h.pos, by linarith only [h.nonneg], by linarith only [h.small],
    fun hi hj => h.step_herm hi hj, ?_, fun hi hj hk =>
      (h.step_defect hi hj hk).trans (by linarith only [h.nonneg, hd2])⟩
  intro i hi
  have small : ‖z i i - 1‖ ≤ 1/2 :=
    (via (h.movement hi hi) (h.diag hi)).trans (by linarith only [h.small])
  have err : ‖z i i - 1‖ ≤ 72*d^2 + 1/2 * ‖z i i - 1‖ := by
    conv_lhs =>
      rw [norm_sub_rev, show 1 - z i i =
        (z i i - z i i * z i i) + (z i i - 1) * (z i i - 1) by noncomm_ring]
    exact (norm_add_le ..).trans
      (add_le_add (h.step_defect hi hi hi) (norm_mul_le_of_le small le_rfl))
  linarith only [hd2, err]

end Near

def iter (g : ℕ → Bool) (x : ℕ → ℕ → A) : ℕ → ℕ → ℕ → A
  | 0 => x
  | n+1 => step g (iter g x n)

def fixed (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A :=
  limUnder atTop fun n => iter g x n i j

variable {x : ℕ → ℕ → A} {i j k : ℕ}

theorem iter_out (h : ¬(g i ∧ g j)) (n : ℕ) :
    iter g x (n+1) i j = 1 := by
  rw [iter, step]
  exact ite_eq_right h

theorem tendsto_iter_out (h : ¬(g i ∧ g j)) :
    Tendsto (fun n => iter g x n i j) atTop (𝓝 1) :=
  (tendsto_add_atTop_iff_nat 1).mp (by simp [iter_out h])

namespace Near
variable {d : ℝ} (h : Near g x d)
include h

theorem iter_near (n : ℕ) : Near g (iter g x n) (d*(1/2)^n) := by
  induction n with
  | zero => simpa [iter]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_one_div, iter]
    exact ih.next

theorem iter_bound (hx : ‖x i j‖ ≤ 2) (n : ℕ) :
    ‖iter g x n i j‖ ≤ 2 := by
  by_cases hij : g i ∧ g j
  · exact (h.iter_near _).norm hij.1 hij.2
  cases n with
  | zero => exact hx
  | succ n =>
    rw [iter_out hij]
    exact norm_id.trans (by norm_num)

theorem moves (hi : g i) (hj : g j) (n : ℕ) :
    dist (iter g x n i j) (iter g x (n+1) i j) ≤ 10*d * (1/2)^n := by
  rw [dist_comm, dist_eq_norm, iter, mul_assoc]
  exact (h.iter_near n).movement hi hj

theorem tendsto_iter (i j : ℕ) : Tendsto (fun n => iter g x n i j) atTop
    (𝓝 (fixed g x i j)) := by
  have hc : ∃ a, Tendsto (fun n => iter g x n i j) atTop (𝓝 a) := by
    by_cases hij : g i ∧ g j
    · let := FiniteDimensional.proper ℝ A
      exact cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric _ _ (by norm_num) (h.moves hij.1 hij.2))
    · exact ⟨1,tendsto_iter_out hij⟩
  obtain ⟨a,ha⟩ := hc
  rw [fixed, ha.limUnder_eq]
  exact ha

theorem fixed_close (hi : g i) (hj : g j) :
    ‖fixed g x i j - x i j‖ ≤ 20*d := by
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num)
    (h.moves hi hj) (h.tendsto_iter i j)).trans_eq (by ring)

theorem fixed_star (hi : g i) (hj : g j) :
    star (fixed g x i j) = fixed g x j i :=
  tendsto_nhds_unique ((h.tendsto_iter i j).star.congr
    (fun n => (h.iter_near n).herm hi hj)) (h.tendsto_iter j i)

omit h in
private theorem tendsto_err :
    Tendsto (fun n : ℕ => d*(1/2)^n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul d

theorem fixed_diag (hi : g i) : fixed g x i i = 1 := by
  have hd := le_of_tendsto_of_tendsto'
    ((h.tendsto_iter i i).sub tendsto_const_nhds).norm tendsto_err
    (fun n => (h.iter_near n).diag hi)
  simpa [sub_eq_zero] using hd

theorem fixed_cocycle (hi : g i) (hj : g j) (hk : g k) :
    fixed g x i k = fixed g x i j * fixed g x j k := by
  have hd := le_of_tendsto_of_tendsto'
    ((h.tendsto_iter i k).sub ((h.tendsto_iter i j).mul (h.tendsto_iter j k))).norm
    tendsto_err (fun n => (h.iter_near n).defect hi hj hk)
  simpa [sub_eq_zero] using hd

theorem fixed_unitary (i j : ℕ) : fixed g x i j ∈ unitary A := by
  by_cases hij : g i ∧ g j
  · obtain ⟨hi,hj⟩ := hij
    constructor <;> rw [h.fixed_star hi hj]
    · rw [← h.fixed_cocycle hj hi hj, h.fixed_diag hj]
    · rw [← h.fixed_cocycle hi hj hi, h.fixed_diag hi]
  · rw [fixed, (tendsto_iter_out hij).limUnder_eq]
    exact (unitary A).one_mem

end Near

/-! ### Equivariance -/

variable {g' : ℕ → Bool} {x' : ℕ → ℕ → A} {π : ℕ → ℕ}

theorem gram_eq (hp : π =ᶠ[atTop] id)
    (hg : ∀ i, g' i = g (π i)) (hx : ∀ i j, x' i j = x (π i) (π j)) (i j : ℕ) :
    gram g' x' i j = gram g x (π i) (π j) := by
  have hd : density g' = density g :=
    avg_congr (by filter_upwards [hp] with p hp; rw [hg, hp]; rfl)
  unfold gram avgOn
  rw [hd]
  congr 1
  exact avg_congr (by filter_upwards [hp] with p hp; rw [hg, hx, hx, hp]; rfl)

theorem iter_eq (hp : π =ᶠ[atTop] id)
    (hg : ∀ i, g' i = g (π i)) (hx : ∀ i j, x' i j = x (π i) (π j)) (n i j : ℕ) :
    iter g' x' n i j = iter g x n (π i) (π j) := by
  induction n generalizing i j with
  | zero => exact hx i j
  | succ n ih =>
    rw [iter, iter]
    simp only [step, hg, gram_eq hp hg ih]

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
