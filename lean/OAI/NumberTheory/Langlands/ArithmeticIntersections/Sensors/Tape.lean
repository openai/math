module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Picard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Box
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Aggregate the cell observations into one register
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open _root_.Filter Topology

variable {F : GField} {γ : Additive (PicZero F)} {W : WorldF F}
open WorldLaw
open scoped BigOperators

structure Tape (W : WorldF F) where
  lab : Letter
  x : Z F → State W.gen lab

namespace Tape
variable (T : Tape W)

def norm (z) := dist (T.x z) 0 ^ 2
def gap (z z') := dist (T.x z) (T.x z') ^ 2
def step (z : Z F) (w : FinPlace F) (a : ℕ) :=
  (dist (flow w (time z w) (T.x z)) (flow w (time z w) (T.x (z+a • Δ w))) /
    time z w)^2
def price (z) := W.height (T.x z)

def product (U : Tape W) : Tape W where
  lab := T.lab.prod U.lab
  x z := T.x z ⊗ₑ U.x z

variable [Standard W]

set_option backward.isDefEq.respectTransparency.types false in
lemma assemble {ι : Type} (T : ι → Tape W) (s : Finset ι) :
    ∃ U : Tape W,
      (∀ z, U.norm z = ∑ i ∈ s, (T i).norm z) ∧
      (∀ z y, U.gap z y = ∑ i ∈ s, (T i).gap z y) ∧
      (∀ z w a, U.step z w a = ∑ i ∈ s, (T i).step z w a) ∧
      (∀ z (c : ι → ℝ), (∀ i ∈ s, (T i).price z ≤ c i) → U.price z ≤ ↑(∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    use ⟨.ofFinite Unit, fun _ => 0⟩
    simp [norm, gap, price, step, height_zero]
  | @insert i s hi ih =>
    obtain ⟨U,n,g,r,p⟩ := ih
    simp only [Finset.sum_insert hi, ← n, ← g, ← r]
    refine ⟨(T i).product U, ?_, ?_, ?_, ?_⟩
    · intro; exact dist_tens_zero_sq ..
    · intros; exact dist_tens_sq ..
    · intros; simp only [step,product,flow_tens,div_pow,← add_div]
      congr 1
      exact dist_tens_sq ..
    · intro z c h
      unfold price
      simp only [product,height_tens,EReal.coe_add]
      exact add_le_add (h i (by simp)) (p z c (fun i hi => h i (by simp [hi])))

end Tape


namespace Station
variable [Standard W] (S : Station F γ) (Q : Query W) (K : ℝ) (B : Box.Frame F)

def film (i : B.I) : Tape W where
  lab := S.sys.V.lab
  x z := dilate (B.factor i) (S.signal Q B.b (z+B.x i))

structure Reel (T : Tape W) : Prop where
  norm z : T.norm z = 𝔼 i, dist (S.signal Q B.b (z+B.x i)) 0 ^ 2
  gap z δ : T.gap z (z+δ) = 𝔼 i, dist (S.signal Q B.b (z+B.x i))
    (S.signal Q B.b (z+B.x i+δ)) ^ 2
  step z w a : T.step z w a = 𝔼 i, S.loss Q B.b (z+B.x i) w a ^ 2
  price z : (∀ i, S.Calm (z+B.x i)) → T.price z ≤ ↑(exp z.1 * S.feeScale K)

lemma film_step (i : B.I) (z w a) :
    (S.film Q B i).step z w a = B.factor i ^ 2 * S.loss Q B.b (z+B.x i) w a ^ 2 := by
  have e : tickAt B.b (z+B.x i) w = time z w * B.factor i := by
    simp only [tickAt,time, Box.Frame.factor, Prod.fst_add, exp_add]; ring
  have hn : B.factor i ≠ 0 := (B.factor_pos i).ne'
  have ht := tick_pos B.b (z+B.x i) w
  rw [e] at ht
  have ht' : 0 < time z w := pos_of_mul_pos_left ht (B.factor_pos i).le
  simp only [Tape.step, film, loss, e, flow, add_right_comm z (a • Δ w),
    ← dilate_dilate _ ht'.le (B.factor_pos i).le]
  field_simp
  rfl

variable {Q K}

lemma reel (k : Q.Good K) : ∃ T, S.Reel Q K B T := by
  obtain ⟨T,n,g,r,p⟩ := Tape.assemble (fun j : B.Copies => S.film Q B j.1) Finset.univ
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [n, ← B.mean]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_pow, ← dist_dilate_zero _ (B.factor_pos _).le]
    rfl
  · intro z δ
    rw [g, ← B.mean]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_pow, ← dist_dilate _ _ (B.factor_pos _).le, add_right_comm z (B.x _) δ]
    rfl
  · intros
    rw [r, ← B.mean]
    exact Finset.sum_congr rfl fun j _ => S.film_step ..
  · intro z hz
    conv_rhs => rw [← Finset.expect_const (s := Finset.univ (α := B.I)) Finset.univ_nonempty
      (exp z.1 * S.feeScale K), ← B.mean]
    apply p
    intro j _
    change W.height (dilate _ _) ≤ _
    erw [height_hom _ (B.factor_pos _)]
    refine (mul_le_mul_of_nonneg_left (S.height k (hz _) B.b)
      (EReal.coe_nonneg.mpr (B.factor_pos _).le)).trans ?_
    rw [← EReal.coe_mul]
    apply EReal.coe_le_coe
    simp only [Box.Frame.factor, Prod.fst_add, exp_add]
    exact le_of_eq (by ring)

end Station

lemma Box.Stable.both {G : Type} [AddCommGroup G] {B : Box G} {g : G} {ε : ℝ}
    (h : B.Stable g ε) {C : ℝ} (hc : 0 ≤ C) (f : G → ℝ)
    (hl : ∀ i, |f (B.x i)| ≤ C) (hu : ∀ i, |f (B.x i+g)| ≤ C) :
    |(𝔼 i, f (B.x i)) - (𝔼 i, f (B.x i+g))| ≤ ε * (2*C) := by
  let f' (x) := max (-C) (min C (f x)) + C
  have hf (x) : f' x ∈ Set.Icc 0 (2*C) := by
    have l := le_max_left (-C) (min C (f x))
    have u := max_le (neg_le_self hc) (min_le_left C (f x))
    constructor <;> unfold f' <;> linarith
  have e (x) (hx : |f x| ≤ C) : f' x = f x + C := by
    obtain ⟨l,u⟩ := abs_le.mp hx
    simp [f', u,l]
  simpa only [e _ (hl _), e _ (hu _), Finset.expect_add_distrib, add_sub_add_right_eq_sub]
    using h.abs hf

namespace Station

variable (S : Station F γ) (Q : Query W) (K : ℝ)

structure Balanced (T : ℕ → Tape W) : Prop where
  price (z) : ∀ᶠ n in atTop, (T n).price z ≤ ↑(exp z.1 * S.feeScale K)
  norm (z) : ∀ᶠ n in atTop, (T n).norm z ≤ S.amplitude^2
  away (z) : ∀ᶠ n in atTop, 1 ≤ (T n).gap z (z+S.shift)
  similar (z) : ∀ᶠ n in atTop, |(T n).norm z - (T n).norm (z+S.shift)| ≤ 1/4
  near {ε : ℝ} (he : 0 < ε) : ∀ᶠ δ in 𝓝 (0 : Z F), ∀ z, ∀ᶠ n in atTop,
      (T n).gap z (z+δ) ≤ ε^2
  power (z) {j : ℝ} (h : S.ShiftOK j)
      {s : Finset (FinPlace F)} (hs : ∀ w ∈ s, Octave j w) (a : FinPlace F → ℕ) :
      ∀ᶠ n in atTop, ∑ w ∈ s, ((T n).step z w (a w))^8 ≤ stepsBound (S.cap K)

variable {Q K}

open Finset

lemma small (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 / (n+1 : ℝ) * C ≤ ε := by
  exact (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C).eventually
    (ge_mem_nhds (show 0*C < ε by simpa))

lemma balanced [Standard W] [ReadingComparisonResults] (k : Q.Good K) :
    ∃ T : ℕ → Tape W, S.Balanced K T := by
  obtain ⟨X⟩ := frames_nonempty (S.sys.k • γ)
  choose T reel using fun n => S.reel (X.B n) k
  have cl (z) := X.eventually S.calm z
  have both (z δ) := X.eventually ((horizon_add δ).eventually S.calm) z
  refine ⟨T,?_,?_,?_,?_,?_,?_⟩
  · intro z; filter_upwards [cl z] with n using (reel n).price z
  · intro z
    filter_upwards [cl z] with n c
    rw [(reel n).norm]
    exact expect_le univ_nonempty fun i _ => pow_le_pow_left₀ dist_nonneg (S.size k (c i) _) 2
  · intro z
    filter_upwards [X.eventually (S.away k) z] with n hn
    rw [(reel n).gap]
    exact le_expect univ_nonempty fun i _ => one_le_pow₀ (hn i _)
  · intro z
    filter_upwards [X.sep, cl z, both z S.shift,
      small (2*S.amplitude^2) (show 0 < (1:ℝ)/4 by norm_num)] with n stab low high hn
    rw [(reel n).norm, (reel n).norm]
    simp only [add_right_comm z S.shift]

    refine ((stab.shift z).both (sq_nonneg S.amplitude)
      (fun u => dist (S.signal Q (X.B n).b u) 0 ^ 2) ?_ ?_).trans hn
    · intro i
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (S.size k (low i) _) 2
    · intro i
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (S.size k (high i) _) 2
  · intro ε he
    filter_upwards [S.near k he] with δ h z
    filter_upwards [X.eventually h z] with n hn
    rw [(reel n).gap]
    exact expect_le univ_nonempty fun i _ => pow_le_pow_left₀ dist_nonneg (hn i _) 2
  · intro z j h s hs a
    let ε := √(1 / ((s.card:ℝ)+1))
    have he : 0 < ε := by unfold ε; positivity
    filter_upwards [X.eventually (S.steps k h hs a he) z, cl z,
      small (2 * (2*S.amplitude^2)) he,
      (eventually_all_finset s).mpr (fun w _ => X.power w (a w)),
      (eventually_all_finset s).mpr (fun w _ => both z (a w • Δ w))]
      with n steps low hn stab high
    simp only [(reel n).step]
    refine steps_bound (fun i => steps i _) ?_ ?_
    · intro k' w hw
      rw [expect_sub_distrib]
      exact (le_abs_self _).trans ((((stab w hw).shift z).both (C := 2*S.amplitude^2)
        (by positivity) (fun u => S.weights Q (X.B n).b u k')
        (fun i => S.weights_le k (low i) _ _)
        (fun i => S.weights_le k (high w hw i) _ _)).trans hn)
    · rw [show ε^2 = _ from sq_sqrt (show 0 ≤ 1 / ((s.card:ℝ)+1) by positivity)]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
