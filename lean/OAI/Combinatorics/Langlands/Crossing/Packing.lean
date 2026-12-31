module

public import OAI.Combinatorics.Langlands.Crossing.OPlan
import OAI.Combinatorics.Langlands.Crossing.Pack.Bounds

/-!
# Choosing parameters and concluding
-/

noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing

open Pack Filter Real

theorem rounded (z : ℝ) :
    ∃ Z : ℤ, |Z * log 2 - z| ≤ 1 ∧ |(Z:ℝ)| ≤ 2*(|z|+1) := by
  let Z := ⌊z / log 2⌋
  have lp : 0 < log 2 := by linarith [half_log]
  have lo : Z * log 2 ≤ z := (le_div_iff₀ lp).mp (Int.floor_le _)
  have hi : z < (Z+1) * log 2 := (div_lt_iff₀ lp).mp (Int.lt_floor_add_one _)
  have h : |Z * log 2 - z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [log_le_one]
  have h' : |Z * log 2| ≤ 1 + |z| := by
    simpa only [sub_add_cancel] using
      (abs_add_le (Z * log 2 - z) z).trans (add_le_add h le_rfl)
  rw [abs_mul,abs_of_pos lp] at h'
  exact ⟨Z, h, by linarith [mul_le_mul_of_nonneg_left half_log (abs_nonneg (Z:ℝ))]⟩

structure Good (g : Grid) (n : ℕ) (z ε T D : ℝ) : Prop where
  close : |g.Z * log 2 - z| ≤ 1
  cases : 4*(2*(g.P : ℝ)+1) ≤ D
  size : 4+(g.need:ℝ) ≤ D*n
  slack : 4*(g.w : ℝ) ≤ ε*n
  err : 1 + 4*(g.w : ℝ) ≤ n
  loss : 2*(T*n) + 4 + g.w ≤ g.R

theorem grids (L ε T : ℝ) (hL : 0 < L) (hε : 0 < ε) (hT : 0 < T) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ z : ℝ, |z| ≤ L*n → ∃ g : Grid, Good g n z ε T D := by
  let δ := min ε 1 / 8
  have dp : 0 < δ := by unfold δ; positivity
  have dε : 8 * δ ≤ ε := by dsimp only [δ]; linarith [min_le_left ε 1]
  have d1 : 8 * δ ≤ 1 := by dsimp only [δ]; linarith [min_le_right ε 1]
  obtain ⟨P,hP⟩ := exists_nat_gt ((2*T+4)/δ)
  refine ⟨2*L + 8*P + 10, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10:ℝ))] with n nd n10
  have np : (0:ℝ) < n := by linarith
  let w := ⌈δ*n⌉₊
  have wl : δ*n ≤ w := Nat.le_ceil _
  have wu : (w:ℝ) ≤ δ*n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have err : 1+4*(w:ℝ) ≤ n := by
    linarith [mul_le_mul_of_nonneg_right d1 np.le]
  have wn : (w:ℝ) ≤ n := by linarith
  have wp : 0 < w := by exact_mod_cast (mul_pos dp np).trans_le wl
  let R := ⌈(2*T+2)*n⌉
  have rl : (2*T+2)*n ≤ R := Int.le_ceil _
  have ru : (R:ℝ) ≤ (2*T+2)*n+1 := (Int.ceil_lt_add_one _).le
  have rp : 0 ≤ R := by
    exact_mod_cast (show (0:ℝ) ≤ R from le_trans (by positivity) rl)
  have span : R + w ≤ (P:ℤ)*w := by
    have h1 := mul_le_mul_of_nonneg_right ((div_lt_iff₀ dp).mp hP).le np.le
    have h2 := mul_le_mul_of_nonneg_left wl (show (0:ℝ) ≤ P by positivity)
    exact_mod_cast (show (R:ℝ) + w ≤ (P:ℝ)*w by linarith)
  intro z hz
  obtain ⟨Z,zc,zu⟩ := rounded z
  let g : Grid := ⟨w,wp,R,rp,Z,P,span⟩
  refine ⟨g,zc,?_,?_,?_,err,?_⟩
  · dsimp only [g]; linarith
  · simp only [Grid.need,g]
    push_cast
    linarith [mul_le_mul_of_nonneg_left wn (show (0:ℝ) ≤ P by positivity),
      show 0 ≤ (P:ℝ)*n by positivity]
  · dsimp only [g]
    linarith [(div_le_iff₀ dp).mp nd,mul_le_mul_of_nonneg_right dε np.le]
  · dsimp only [g]; linarith

public theorem oPlanResult : OPlanResult := by
  intro L ε T hL hε hT
  obtain ⟨D,dpos,gs⟩ := grids L ε T hL hε hT
  obtain ⟨A,hA⟩ := exists_nat_gt (max D ((2*L/entropy)^2))
  have da : D < A := (le_max_left ..).trans_lt hA
  have ap : 0 < A := by exact_mod_cast dpos.trans da
  let C : ℝ := 10 + 384*A
  have cc : 10 ≤ C := le_add_of_nonneg_right (by positivity)
  have dc : D ≤ C := by unfold C; linarith
  refine ⟨C,by linarith,?_⟩
  have ht : Tendsto (fun n : ℕ => 2*L*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_ge_atTop 1, gs,
    ht.eventually (labels_eventually (by norm_num : (1:ℝ)/2 < 1))]
    with n np grids labels
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  have nn : (0:ℝ) ≤ n := by positivity
  have sq : (n:ℝ) ≤ n^2 := by nlinarith only [n1]
  obtain ⟨N,p,nle,hp⟩ := labels
  have boundN : N ≤ A*n^2 := by
    have : (N:ℝ) ≤ (2*L*n/entropy)^2 :=
      (Nat.le_floor_iff (sq_nonneg _)).mp nle
    rw [mul_div_right_comm,mul_pow] at this
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans hA.le) (sq_nonneg _))
  obtain ⟨s,hs,hk⟩ := stock (Nat.mul_pos ap (pow_pos np _)) boundN
  intro z hz
  obtain ⟨g,hg⟩ := grids z hz
  have fits : g.need ≤ s.H := by
    apply le_trans _ hs
    have : (g.need : ℝ) ≤ D*n := by linarith [hg.size]
    exact_mod_cast this.trans (mul_le_mul da.le sq nn (dpos.trans da).le)
  let l : Layout N := ⟨s,g,fits⟩
  intro W _ _ hW
  rw [show 1/2 * (2*L*n) = L*n by ring] at hp
  have J (i) : Nonempty (Junction ℚ (W i) N) :=
    p.junction ℚ (W i) (by exact_mod_cast (hW i).trans hp)
  refine l.make (fun i => Classical.choice (J i)) hT cc hg.close ?_
    (hg.cases.trans dc) hg.slack
    (hg.size.trans (mul_le_mul_of_nonneg_right dc nn)) hg.err hg.loss
  have k : (s.K:ℝ) ≤ 384*((A:ℝ)*n^2) := by exact_mod_cast hk
  dsimp only [l,C]
  linarith [hg.err]

end OAI.Combinatorics.Langlands.Crossing
