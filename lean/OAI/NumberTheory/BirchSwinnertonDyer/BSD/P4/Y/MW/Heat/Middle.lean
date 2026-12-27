module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Heat.Transfer
import Mathlib.Analysis.PSeries

/-!
# Potential estimate with Prouhet blocks on a square grid

Coordinates by period basis. Pack by assigning to each observer-centered block
origin its pair of integer pixel bins; split the inverse cubic between coordinates.
The Window lemma gives the crucial cubic bound.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Heat

private def bar (n : ℤ) : ℝ := 1 / |(n:ℝ) + 1/2| ^ (3/2:ℝ)

private def tally (p : ℤ × ℤ) : ℝ := bar p.1 * bar p.2

private theorem tally_nonneg (p) : 0 ≤ tally p := by unfold tally bar; positivity

private theorem tally_summable : Summable tally := by
  have h : Summable bar := (Real.summable_one_div_int_add_rpow ..).mpr (by norm_num)
  unfold tally
  exact h.mul_of_nonneg h (by intro; unfold bar; positivity) (by intro; unfold bar; positivity)

private theorem bump {x a : ℝ} (ha : |x| ≤ a) :
    1 / (1+a) ^ (3/2:ℝ) ≤ bar ⌊x⌋ := by
  have hpos : 0 < |(⌊x⌋:ℝ) + 1/2| := by
    rw [abs_pos]
    intro h
    have impossible : 2*(⌊x⌋:ℝ) = -1 := by linarith
    norm_cast at impossible
    omega
  unfold bar
  gcongr
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ha, Int.floor_le x, Int.lt_floor_add_one x]

private theorem pixel_eq {x y : ℝ} {n : ℤ} (he : ⌊x⌋ = ⌊y⌋) (hn : x - y = n) :
    x = y := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rw [he] at h1 h2
  have : (-1:ℝ) < n ∧ (n:ℝ) < 1 := by
    constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]
  norm_cast at this
  rw [show n = 0 by omega] at hn
  exact sub_eq_zero.mp (by simpa using hn)

private theorem pack {I : Type} [Fintype I] (m : ℕ) (hm : 0 < m)
    (f : I → T ℂ) (inj : Function.Injective f) (same : ∀ i j, m • f i = m • f j) :
    ∑ i, 1 / (1 + m*rad (f i))^3 ≤ ∑' p, tally p := by
  let b : Fin 2 ≃ κ := (Fintype.equivFinOfCardEq card_κ).symm
  choose x hx hn using fun i ↦ exists_min (f i)
  let label (i : I) := (⌊m*x i (b 0)⌋, ⌊m*x i (b 1)⌋)
  rw [show ∑ i, 1 / (1 + m*rad (f i))^3 =
    ∑' i, 1 / (1 + m*rad (f i))^3 from (tsum_fintype _).symm]
  refine Summable.tsum_le_tsum_of_inj label ?_ (fun p _ ↦ tally_nonneg p) (fun i ↦ ?_)
    (hasSum_fintype _).summable tally_summable
  · intro i j e
    apply inj
    rw [← hx, ← hx]
    congr 1
    funext k
    have hp : ⌊m*x i k⌋ = ⌊m*x j k⌋ := by
      obtain ⟨k, rfl⟩ := b.surjective k
      fin_cases k
      · exact congrArg Prod.fst e
      · exact congrArg Prod.snd e
    have : roll (m • x i - m • x j) = 0 := by
      rw [map_sub, map_nsmul, map_nsmul, hx, hx, same i j, sub_self]
    obtain ⟨n, hn⟩ := (roll_eq_zero _).mp this
    replace hn := congrFun hn k
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hn
    exact mul_left_cancel₀ (by positivity) (pixel_eq hp hn)
  · have := rad_nonneg (f i)
    have h (k) : |m*x i k| ≤ m*rad (f i) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← hn]
      gcongr
      exact norm_le_pi_norm (x i) k
    refine le_trans ?_ (mul_le_mul (bump (h (b 0))) (bump (h (b 1))) (by positivity)
      (by unfold bar; positivity))
    rw [div_mul_div_comm, ← Real.rpow_add (by positivity)]
    norm_num

variable {M : Dyad} {I : Type}

private abbrev Band (m : ℕ) := Fin (m/16) × Fin m

private theorem layout {B : ℝ} (hs : scale ≤ B)
    (R : Grid M ℂ I) :
    ∃ (e : Band M.m × Fin 16 ≃ I) (z : ℂ), ‖z‖ ≤ B/M.m ∧
      ∀ b (j : Fin 16), R.p (e (b, j)) = R.p (e (b, 0)) - expC (j.val * z) := by
  classical
  have hB := one_le_scale.trans hs
  let m := M.m
  have hm : 0 < m := M.m_pos
  obtain ⟨v, hv⟩ := roll_surjective R.q
  obtain ⟨d, hd⟩ := R.digits hv.symm
  have mn : m/16*16 = m := Nat.div_mul_cancel M.sixteen_dvd
  let coord : Fin 2 ≃ κ := (Fintype.equivFinOfCardEq card_κ).symm
  let k := coord 0
  let digit (x : Band m × Fin 16) (i : κ) : ℕ :=
    if i = k then 16*x.1.1.val + x.2.val else x.1.2.val
  have dlt (x) (i) : digit x i < m := by
    unfold digit
    split
    · have := x.1.1.isLt; have := x.2.isLt; omega
    · exact x.1.2.isLt
  let cell x : Cell m := fun i ↦ ⟨_, dlt x i⟩
  have bij : Function.Bijective cell := by
    rw [Nat.bijective_iff_injective_and_card, card_cell]
    constructor
    · intro x y h
      have eq (i) : digit x i = digit y i := congrArg Fin.val (congrFun h i)
      have ne : coord 1 ≠ k := fun he ↦ one_ne_zero (coord.injective he)
      have e0 := eq k
      have e1 := eq (coord 1)
      simp only [digit, _root_.ite_eq_left rfl, _root_.ite_eq_right ne] at e0 e1
      have := x.2.isLt; have := y.2.isLt
      exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext e1)) (Fin.ext (by omega))
    · simp only [Band, Nat.card_prod, Nat.card_fin]
      rw [mul_right_comm, mn, pow_two]
  let step (i : κ) := if i = k then 1 / (m:ℝ) else 0
  have zb : ‖-period step‖ ≤ B * ‖step‖ := by
    rw [norm_neg]
    exact (norm_period_le _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  refine ⟨(Equiv.ofBijective cell bij).trans d.symm, _, zb.trans ?_, fun b j ↦ ?_⟩
  · rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    unfold step
    split
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  · let loc x i := ((digit x i:ℝ) + v i) / m
    have e : loc (b, j) = loc (b, 0) + j.val • step := by
      funext i
      simp [loc, digit, step, nsmul_eq_mul]
      split <;> ring
    rw [hd, hd, Equiv.trans_apply, Equiv.trans_apply,
      d.apply_symm_apply, d.apply_symm_apply]
    change roll (loc _) = roll (loc _) - _
    rw [e, map_add, map_nsmul, mul_neg, map_neg, sub_neg_eq_add,
      ← nsmul_eq_mul, map_nsmul, ← roll_apply]

private structure Chart (B : ℝ) : Prop where
  sc : scale ≤ B
  upper (o : T ℂ) : g o ≤ B * (rad o)^2
  lower (o : T ℂ) : (rad o)^2 ≤ B * g o
  gauge (o) : ∃ h, |h| ≤ B ∧
    ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧
      ∀ z, ‖F z‖ = g (o + expC z) * Real.exp (h * ‖z‖^2)

private theorem chart (hp : Polar) (b : ℝ) : ∃ B, b ≤ B ∧ Chart B := by
  obtain ⟨P, -, h⟩ := hp
  obtain ⟨c, hc, -⟩ := tuned.sound
  let B := max (max b scale) (max P |c|)
  have hP : P ≤ B := (le_max_left ..).trans (le_max_right ..)
  refine ⟨B, (le_max_left ..).trans (le_max_left ..), {
    sc := (le_max_right ..).trans (le_max_left ..)
    upper := fun o ↦ (h o).2.1.trans (mul_le_mul_of_nonneg_right hP (sq_nonneg _))
    lower := fun o ↦ (h o).1.trans (mul_le_mul_of_nonneg_right hP (g_nonneg _))
    gauge := fun o ↦ ?_
  }⟩
  obtain ⟨F, hF, he⟩ := hc (θ ℂ) o
  refine ⟨c, (le_max_right ..).trans (le_max_right ..), F, hF, fun z ↦ ?_⟩
  rw [g, he, mul_assoc, ← Real.exp_add, Nat.cast_one, mul_one, neg_add_cancel, Real.exp_zero, mul_one]

private theorem Chart.slip {B : ℝ} (c : Chart B) (o z) :
    |rad (o + expC z) - rad o| ≤ B * ‖z‖ := by
  have h := rad_sub_le (o + expC z) (expC z)
  rw [add_sub_cancel_right] at h
  refine le_trans ?_ ((rad_expC_le _).trans
    (mul_le_mul_of_nonneg_right c.sc (norm_nonneg _)))
  rw [abs_le]
  constructor <;> linarith [rad_add_le o (expC z)]

variable {B : ℝ} {m : ℕ}

private theorem Chart.along (c : Chart B) (hB : 1 ≤ B) (hm : 0 < m)
    (o : T ℂ) (z : ℂ) (hz : ‖z‖ ≤ B / m)
    (cold : ∀ j : Fin 16, 1 ≤ B^3 * ((m:ℝ)^2 * g (o + expC (j.val * z)))) :
    ∃ w : Window (B^3), w.rad 0 = m * rad o ∧
      ∀ t, w.g t = (m:ℝ)^2 * g (o + expC (t * z)) := by
  have h3 : B ≤ B^3 := le_self_pow₀ hB (by decide)
  have hmz : m * ‖z‖ ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hz
  obtain ⟨h, hh, F, hF, he⟩ := c.gauge o
  let pt t := o + expC (t * z)
  have p0 : pt 0 = o := by simp [pt]
  refine ⟨{
    rad := fun t ↦ m * rad (pt t)
    g := fun t ↦ (m:ℝ)^2 * g (pt t)
    h := h * ‖z‖^2
    nn := fun t ↦ mul_nonneg (by positivity) (rad_nonneg _)
    slip := fun t ↦ ?_
    lower := fun t ↦ ?_
    upper := fun t ↦ ?_
    curve := ?_
    gauge := ?_
    cold := cold
  }, by simp only [p0], fun _ ↦ rfl⟩
  · rw [← mul_sub, p0, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (c.slip o (t*z)) (by positivity)).trans ?_
    rw [norm_mul]
    calc
      _ = (m * ‖z‖) * B * ‖t‖ := by ring
      _ ≤ B * B^2 * ‖t‖ := by
        gcongr
        exact le_self_pow₀ hB (by decide)
      _ = _ := by ring
  · rw [mul_pow, mul_left_comm (B^3)]
    have hlow := c.lower (pt t)
    have hnn : 0 ≤ g (pt t) := nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans hlow) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (hlow.trans (mul_le_mul_of_nonneg_right h3 hnn)) (by positivity)
  · rw [mul_pow, mul_left_comm (B^3)]
    exact mul_le_mul_of_nonneg_left
      ((c.upper _).trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))) (by positivity)
  · rw [p0, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)]
    have := rad_nonneg o
    calc
      _ = |h| * ((m*‖z‖)* rad o)^2 := by ring
      _ ≤ B * (B*1)^2 := by gcongr; exact (rad_bound _).trans (by norm_num)
      _ = _ := by ring
  · refine ⟨fun t ↦ m^2 * F (t*z), fun t ↦ ?_, fun t ↦ ?_⟩
    · exact analyticAt_const.mul ((hF _).comp (analyticAt_id.mul analyticAt_const))
    rw [norm_mul, norm_pow, Complex.norm_natCast, he, norm_mul]
    unfold pt; ring_nf

private theorem estimate (c : Chart B) :
    ∃ C ≥ (0 : ℝ), ∀ {M} {I : Type} [Fintype I] (R : Grid M ℂ I),
      ∃ e : Band M.m × Fin 16 ≃ I, ∀ (o : T ℂ),
        (∀ i, 1 ≤ B^3 * ((M.m:ℝ)^2 * g (o - R.p i))) →
        ∀ (D : I → ℝ), (∀ b, Prouhet (fun j ↦ D (e (b, j)))) →
        ∀ (S : ℝ), 0 ≤ S → (∀ i, |D i| ≤ 4 * S) →
        |∑ i, D i * Real.log (g (o - R.p i))| ≤ C * S := by
  have hB := one_le_scale.trans c.sc
  obtain ⟨C, hC, h⟩ := transfer (one_le_pow₀ hB (n := 3))
  refine ⟨C * ∑' p, tally p, mul_nonneg hC.le (tsum_nonneg tally_nonneg),
    fun {M I} _ R ↦ ?_⟩
  let m := M.m
  have hm : 0 < m := M.m_pos
  obtain ⟨e, z, hz, he⟩ := layout c.sc R
  refine ⟨e, fun o cold D hb S hS hd ↦ ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  let pt b := o - R.p (e (b, 0))
  have shape b j : o - R.p (e (b, j)) = pt b + expC (j.val * z) := by
    rw [he]
    unfold pt
    abel
  have same b : m • pt b = m • o - R.q := by
    unfold pt
    rw [smul_sub, R.mul]
  have hpack := pack m hm pt
    (fun x y eq ↦ congrArg Prod.fst (e.injective (R.inj (sub_right_inj.mp eq))))
    (fun i j ↦ (same i).trans (same j).symm)
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpack (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  obtain ⟨w, hr, hg⟩ := c.along hB hm (pt b) z hz (fun j ↦ by
    rw [← shape b j]
    apply cold)
  rw [mul_one_div, ← hr]
  have turn (j : Fin 16) :
      Real.log (w.g j.val) =
        Real.log ((m:ℝ)^2) + Real.log (g (o - R.p (e (b, j)))) := by
    have heq := hg j.val
    rw [← shape b j] at heq
    have hpos := heq ▸ w.g_pos (one_le_pow₀ hB) j
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hpos.ne'
    rw [heq, Real.log_mul h1 h2]
  have hbound := h w _ S (hb b) (fun j ↦ hd _)
  simp only [turn, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    (hb b).1, zero_mul, zero_add] at hbound
  exact hbound

private theorem isolates {J : Type} (e : J × Fin 16 ≃ I) :
    Separates {A | Digit e A} := by
  intro i
  obtain ⟨σ, h, he⟩ := dart e i
  let f : Fin 8 → Fin 6 := fun i ↦ ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩
  have hs : Function.Surjective f := by
    intro j
    exact ⟨⟨j.val, by have := j.isLt; omega⟩, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  exact ⟨fun i ↦ σ (f i), fun i ↦ h _, (hs.iInter_comp σ).trans he.symm⟩

open Real (log exp)

variable [Fintype I] {D : Bud ℂ} {R : Grid M ℂ I} {b : ℝ} {x : T ℂ}

private theorem log_cloud (hx : R.Far D b x) (w : I → ℕ) :
    log (R.cloud w x) = ∑ i, w i * log (g (x - R.p i)) := by
  rw [Grid.cloud, Real.log_prod (fun i _ ↦ pow_ne_zero _ (hx i).pos.ne')]
  simp_rw [Real.log_pow]

omit [Fintype I] in
private theorem cold (h : D.Draft M b) (hb : b ≤ B) (hx : R.Far D b x) (i) :
    1 ≤ B^3 * ((M.m:ℝ)^2 * g (x - R.p i)) := by
  have b0 := h.one_lt
  have h0 : 1 ≤ b * (M.m * ‖D.δ‖) := by
    rw [mul_comm b, ← div_le_iff₀ (by positivity), one_div]
    exact h.lower
  have h1 := one_le_pow₀ h0 (n := 2)
  rw [mul_pow, mul_pow] at h1
  apply h1.trans
  rw [pow_succ B 2, mul_assoc, mul_left_comm B]
  have : ‖D.δ‖^2 ≤ B * g (x - R.p i) := (hx i).mono hb
  gcongr

public theorem heated : Haloes → Polar → Heated := by
  intro halo hp b hb
  obtain ⟨B, bu, c⟩ := chart hp b
  obtain ⟨C, hC, h⟩ := estimate c
  have b1 : 1 ≤ b := by linarith
  refine ⟨b^64 * exp (2*C),
    (le_self_pow₀ b1 (by decide)).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity))), ?_⟩
  intro M D draft I _ R
  obtain ⟨e, price⟩ := h R
  refine ⟨_, isolates e, ?_⟩
  intro A (hA : Digit e A) S r t sd split rd td w hr ht
  let v (_ : I) := S
  let d i : ℝ := w i - (S:ℝ)
  have eq : (r:ℝ) + t = 2*S := by exact_mod_cast split
  have bound (i) : w i ≤ 4 * S := by
    by_cases hi : i ∈ A
    · rw [hr _ hi]; omega
    · rw [ht _ hi]; omega
  have dvd (i) : M.m^2 ∣ w i := by
    by_cases hi : i ∈ A
    · rwa [hr _ hi]
    · rwa [ht _ hi]
  have size (i) : |d i| ≤ 4*S := by
    have : (w i:ℝ) ≤ 4*S := by exact_mod_cast bound i
    unfold d
    rw [abs_le]
    constructor <;> linarith
  have balanced (p) : Prouhet (fun j ↦ d (e (p, j))) := by
    apply hA.moments p (a := r - (S:ℝ))
    · intro j hj
      unfold d
      rw [hr _ hj]
    · intro j hj
      unfold d
      rw [ht _ hj]
      linarith
  have heat (x) (hx : R.Far D b x) :
      |log (R.cloud w x) - log (R.cloud v x)| ≤ C*S := by
    rw [log_cloud hx, log_cloud hx, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact price _ (cold draft bu hx) d balanced _ (by positivity) size
  have even := (halo ℂ R).uniform D draft.toDisc S sd
  refine ⟨?_, bound, dvd, ?_⟩
  · rw [← even.total]
    suffices (∑ i, (w i:ℝ)) = ∑ _i : I, (S:ℝ) by exact_mod_cast this
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun p _ ↦ (balanced p).1
  · intro x hx i z hz
    let y := D.put z + R.p i
    have hy : R.Far D b y := R.far_edge draft.toDisc i z hz
    have h0 := Real.log_le_log (hx.pos v) (even.osc x hx i z hz)
    rw [Real.log_mul (by positivity) (hy.pos v).ne', Real.log_pow] at h0
    rw [← Real.log_le_log_iff (hx.pos _) (mul_pos (by positivity) (hy.pos w)),
      Real.log_mul (by positivity) (hy.pos w).ne', Real.log_pow,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [abs_le.mp (heat x hx), abs_le.mp (heat y hy)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Heat
