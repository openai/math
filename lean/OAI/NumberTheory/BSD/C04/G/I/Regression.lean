module
public import OAI.NumberTheory.BSD.C04.G.I.RoundFacts
public import OAI.NumberTheory.BSD.C04.G.S.Lift
public import OAI.NumberTheory.ShaFiniteness.Direct.Restr
import OAI.NumberTheory.BSD.C04.G.S.Plane

namespace OAI.NumberTheory.BSD.C04.G.Regression

open MeasureTheory Real
open ShaFiniteness HeckeWeil.AR HeckeWeil.M.Gauss
open scoped Round

variable {b : GRW} (r : Round b)

section
variable {ι : Type*} (S : Model ι) (X Y : RV ι)

/-- Put `T` times `X` plus `Y` into the exponential without estimating
either score separately. The mixed term in the variance, divided
by two, is precisely the prediction times `lam`. -/
private lemma exp_bound (z t : ℝ) {A : Set (Sample ι)}
    (hX : S.c X X = 1)
    (h : ∀ ω ∈ A, r.thresh z ≤ X ω ∧ t ≤ Y ω) :
    S.P.real A ≤ exp (-(r.T:ℝ)^2 / 2 - z + (S.c Y Y / 2 - (t - r.T * S.c X Y))) := by
  apply S.chernoff ((r.T:ℝ) • X + Y)
  intro ω hw
  obtain ⟨hx, hy⟩ := h ω hw
  have hx' : (r.T:ℝ)^2 + z ≤ r.T * X ω := by
    have ht : (0:ℝ) < r.T := by money
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx ht.le)
    unfold Round.thresh
    field_simp
  simp [hX, S.symm Y X]
  linarith

private lemma exp_small {z t w : ℝ} {A : Set (Sample ι)}
    (hX : S.c X X = 1)
    (hz : -(r.k:ℝ) ≤ z)
    (h : ∀ ω ∈ A, r.thresh z ≤ X ω ∧ t ≤ Y ω)
    (hs : S.c Y Y / 2 - (t - r.T * S.c X Y) ≤ -(r.n:ℝ)^3 + w) :
    S.P.real A ≤ r.q / r.U^1000 * exp w := by
  apply (exp_bound r S X Y z t hX h).trans
  calc
    _ ≤ exp (-(r.T:ℝ)^2 / 2 + (r.k - (r.n:ℝ)^3) + w) :=
      exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [exp_add, exp_add]
      unfold Round.q
      money only

/- Off-grid. -/
private lemma offgrid_aux {z : ℝ} {A : Set (Sample ι)}
    (hz : exp |z| ≤ r.k)
    (hx : S.c X X = 1) (hy : S.c Y Y = 1)
    (hc : 1 - r.eps ^ 6 / (r.T:ℝ)^2 ≤ S.c X Y)
    (h : ∀ ω ∈ A, r.thresh (z + r.eps) ≤ X ω ∧ Y ω ≤ r.thresh z) :
    S.P.real A ≤ r.q / r.U^1000 := by
  let c := (r.T:ℝ) * (r.n:ℝ)^5 / 10
  rw [← mul_one (r.q / _), ← exp_zero]
  apply exp_small r S X (c • (X-Y)) (z := z + r.eps) (t := c * (r.eps / r.T)) hx
  · money only [hz]
  · intro ω hw
    obtain ⟨h1,h2⟩ := h ω hw
    refine ⟨h1, ?_⟩
    rw [RV.smul_eval, RV.sub_eval]
    apply mul_le_mul_of_nonneg_left _ (by money only)
    rw [show r.eps / r.T = r.thresh (z + r.eps) - r.thresh z by
      unfold Round.thresh
      ring]
    exact sub_le_sub h1 h2
  simp [hx, hy, S.symm Y X]
  money only [hc]

private lemma one_sided {z : ℝ} {A : Set (Sample ι)} (j : r.J) (u v : ℝ)
    (hz : exp |z| ≤ r.k) (huv : u ≤ v)
    (hx : S.c X X = 1) (hy : S.c Y Y ≤ (r.k:ℝ)^2)
    (hc : r.T * S.c X Y ≤ r.lam j * (u - ((r.N:ℝ)^2)⁻¹))
    (h : ∀ ω ∈ A, r.thresh z ≤ X ω ∧ r.lam j * v ≤ Y ω) :
    S.P.real A ≤ r.q / r.U^1000 * exp (u - v) := by
  apply exp_small r S X Y hx (by money only [hz]) h
  rw [mul_sub] at hc
  have H : v - u ≤ r.lam j * (v - u) := by money only [huv]
  rw [mul_sub] at H
  have hbig : (r.k:ℝ)^2 + (r.n:ℝ)^3 ≤ r.lam j * ((r.N:ℝ)^2)⁻¹ := by money only
  linarith [sq_nonneg (r.k:ℝ)]

end

variable {L J : Type*} [RankLat L] [RankLat J]
variable (j : r.J) {G : F L → F J} {x y : F L} {z : ℝ}

public lemma size_sq_le (hL : total L = 1) {B : ℝ} (hy : InCap (-B) B y) :
    size y ^ 2 ≤ B ^ 2 := by
  have h := pair_mono_diff hy.1 hy.2
  rw [pair_self, pair_anchor_left, pair_anchor, pair_anchor, len_anchor, rate_F, hL] at h
  linarith


private lemma norm_var (hg : IsoGauss G)
    {q} (S : Plane G q) (mx : x ∈ q)
    (hx : size x = r.sigma j) :
    S.c ((r.sigma j)⁻¹ • coord x) ((r.sigma j)⁻¹ • coord x) = 1 := by
  rw [Model.c_smul_left, Model.c_smul_right, S.var_simple hg mx, hx]
  money

public lemma offgrid (hg : IsoGauss G)
    (hz : exp |z| ≤ r.k)
    (hx : size x = r.sigma j) (hy : size y = r.sigma j)
    (hc : (1 - r.eps ^ 6 / (r.T:ℝ)^2) * r.sigma j ^ 2 ≤ pair x y) :
    gap (cut (G x) (r.sigma j * r.thresh (z+r.eps)))
      (cut (G y) (r.sigma j * r.thresh z)) ≤ r.q / r.U^1000 := by
  obtain ⟨q, mx, my, S⟩ := hg.two x y
  obtain ⟨S⟩ := S
  rw [S.gap_mass (.cut mx _) (.cut my _)]
  apply offgrid_aux r S.toModel _ _ hz (norm_var r j hg S mx hx) (norm_var r j hg S my hy)
  · rw [Model.c_smul_left, Model.c_smul_right, S.cov_simple hg mx my]
    money only [hc]
  rintro ω ⟨hwx,hwy⟩
  change _ ≤ ω x at hwx
  change ¬ _ ≤ ω y at hwy
  simp only [RV.smul_eval, RV.coord_eval]
  rw [le_inv_mul_iff₀ (r.sigma_pos j), inv_mul_le_iff₀ (r.sigma_pos j)]
  exact ⟨hwx, le_of_not_ge hwy⟩

private lemma cov_prediction (hg : IsoGauss G)
    {q} (S : Plane G q) (mx : x ∈ q) (my : y ∈ q) :
    r.T * S.c ((r.sigma j)⁻¹ • coord x) (coord y) =
      r.lam j * (pair x y / r.m j) := by
  rw [Model.c_smul_left, S.cov_simple hg mx my]
  unfold Round.lam
  have := r.m_pos j
  field_simp

public lemma prediction_upper (hg : IsoGauss G) (hL : total L = 1)
    (hz : exp |z| ≤ r.k) (hx : size x = r.sigma j)
    (hy : InCap (-(r.k:ℝ)) r.k y)
    {t : ℝ} (hc : pair x y / r.m j + ((r.N:ℝ)^2)⁻¹ ≤ t) :
    len (cut (G x) (r.sigma j * r.thresh z) ⊓ cut (dil (r.lam j)⁻¹ (G y)) t)
      ≤ r.q / r.U^1000 := by
  obtain ⟨q, mx, my, ⟨S⟩⟩ := hg.two x y
  rw [cut_dil (by money), div_inv_eq_mul, mul_comm t,
    S.mass (.inf (.cut mx _) (.cut my _))]
  conv_rhs => rw [← mul_one (r.q / _), ← exp_zero, ← sub_self t]
  apply one_sided r S.toModel _ (coord y) j t t hz le_rfl (norm_var r j hg S mx hx)
  · rw [S.var_simple hg my]
    exact size_sq_le hL hy
  · rw [cov_prediction r j hg S mx my]
    exact mul_le_mul_of_nonneg_left (by linarith) (r.lam_pos j).le
  rintro ω ⟨h1,h2⟩
  exact ⟨(le_inv_mul_iff₀ (r.sigma_pos j)).2 h1, h2⟩

public lemma prediction_lower (hg : IsoGauss G) (hL : total L = 1)
    (hz : exp |z| ≤ r.k) (hx : size x = r.sigma j)
    (hy : InCap (-(r.k:ℝ)) r.k y)
    (u t : ℝ) (hc : u + ((r.N:ℝ)^2)⁻¹ ≤ pair x y / r.m j) (ht : t ≤ u) :
    gap (cut (G x) (r.sigma j * r.thresh z)) (cut (dil (r.lam j)⁻¹ (G y)) t)
      ≤ (r.q / r.U^1000) * exp (t - u) := by
  obtain ⟨q, mx, my, ⟨S⟩⟩ := hg.two x y
  rw [cut_dil (by money), div_inv_eq_mul, mul_comm t,
    S.gap_mass (.cut mx _) (.cut my _), ← neg_sub_neg u t]
  apply one_sided r S.toModel _ (-coord y) j _ _ hz (neg_le_neg ht) (norm_var r j hg S mx hx)
  · rw [Model.c_neg_left, Model.c_neg_right, neg_neg, S.var_simple hg my]
    exact size_sq_le hL hy
  · rw [Model.c_neg_right, mul_neg, cov_prediction r j hg S mx my, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (r.lam_pos j).le
  rintro ω ⟨h1,h2⟩
  refine ⟨(le_inv_mul_iff₀ (r.sigma_pos j)).2 h1, ?_⟩
  rw [mul_neg, RV.neg_eval, neg_le_neg_iff]
  exact le_of_not_ge h2


private lemma gap_anchor_le (w : F J) (C : J) (u d c : ℝ) (hd : 0 ≤ d)
    (h : ∀ t, t ≤ u → gap C (cut w t) ≤ c * exp (t-u)) :
    gap (anchor (u+d)) (restr C w) ≤ len C * d + c := by
  apply (gap_triangle _ (anchor u) _).trans
  apply add_le_add
  · rw [gap_of_ge (anchor_mono (by linarith : u ≤ u+d)),
      len_anchor, len_anchor, rate_F, total_Iic]
    apply le_of_eq
    ring
  rw [← integral_gap_cut]
  let f := fun t => c / exp u * exp t
  have int : IntegrableOn f (Set.Iic u) volume :=
    (integrableOn_exp_Iic u).const_mul _
  apply le_trans (b := ∫ t, (Set.Iic u).indicator f t)
  · apply integral_mono (integrable_gap_cut ..)
      ((integrable_indicator_iff measurableSet_Iic).2 int)
    intro t
    dsimp only
    rw [cut_anchor]
    split
    next ht =>
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), gap_Iic, coe_cut_restr]
      change gap C (C ⊓ _) ≤ _
      rw [gap_inf]
      simpa only [f, exp_sub, div_mul_eq_mul_div, mul_div_assoc] using h t ht
    next ht =>
      rw [Set.indicator_of_notMem (show t ∉ Set.Iic u from ht),
        gap_of_le bot_le]
  simp only [integral_indicator measurableSet_Iic, f, integral_const_mul, integral_exp_Iic,
    div_mul_cancel₀ _ (exp_ne_zero _)]
  exact le_rfl

private lemma gap_sup_est {α : Type*} (s : Finset α) (f : α → J) (b : J) {d : ℝ}
    (h : ∀ i ∈ s, gap (f i) b ≤ d) :
    gap (s.sup f) b ≤ s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, gap_of_le bot_le]
    simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    calc
      _ ≤ gap (f i) b + gap (s.sup f) b := by
        simpa only [sup_idem] using gap_sup_le (f i) (s.sup f) b b
      _ ≤ _ := add_le_add (h _ (by simp)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {α : Type*}

public lemma gap_sup_low (hg : IsoGauss G) (hL : total L = 1)
    (hz : exp |z| ≤ r.k)
    (s : Finset α) (f : α → F L)
    (hf : ∀ i ∈ s, size (f i) = r.sigma j)
    (hy : InCap (-(r.k:ℝ)) r.k y)
    (u : ℝ) (hc : ∀ i ∈ s, u ≤ pair (f i) y / r.m j) :
    let C := s.sup fun i => cut (G (f i)) (r.sigma j * r.thresh z)
    gap (anchor u) (restr C (dil (r.lam j)⁻¹ (G y))) ≤
      len C * ((r.N:ℝ)^2)⁻¹ + s.card * (r.q / r.U^1000) := by
  intro C
  rw [← sub_add_cancel u ((r.N:ℝ)^2)⁻¹]
  apply gap_anchor_le _ _ _ _ _ (by positivity)
  intro t ht
  rw [mul_assoc]
  apply gap_sup_est
  intro i hi
  exact prediction_lower r j hg hL hz (hf i hi) hy _ t
    (by rw [sub_add_cancel]; exact hc i hi) ht

end OAI.NumberTheory.BSD.C04.G.Regression
