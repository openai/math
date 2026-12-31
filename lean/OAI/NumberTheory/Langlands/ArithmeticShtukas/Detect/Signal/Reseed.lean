module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.ReseedAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Grid
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Reseeding lemma -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
open CategoryTheory Real

variable {C : TriCat.{0}} {P : Price C} {a : Bow C}
variable {δ c E φ p : ℝ} {k j : ℕ} {f : C → ℝ} {X Y Q : C}

/-- Transverse-charge calculation: project both pieces onto the middle
of a wide band starting just below the narrow phase.
-/
lemma reseed_mass (he : 0 < E) (he' : E ≤ 1/1000)
    (t : C.ext Y X Q) (hx : P.Icc (φ-E) (φ+E) X)
    (hy : P.Icc (φ-E) (φ+E) Y) (hq : P.Low (φ+3/4) Q) :
    P.mass Y + P.mass Q ≤ (1+128*E) * P.mass X := by
  let d : ℝ := 7/16
  let q := φ-2*E+d
  have band : ∀ Z, P.Ge (φ-E) Z → P.Low (φ+3/4) Z →
      cos (π*d) * P.mass Z ≤ turnRe q (P.Z Z) := by
    intro Z g l
    exact P.cos_mul_mass_le_narrow (by unfold d; norm_num) (by unfold d; norm_num)
      ⟨g (by unfold q; linarith), P.low_mono l (by unfold q d; linarith)⟩
  have hc : 1/8 ≤ cos (π*d) := by
    unfold d
    convert one_sub_mul_le_cos (by positivity : 0 ≤ π*(7/16)) (by linarith [pi_pos]) using 1
    field_simp; ring

  apply le_of_mul_le_mul_left _ (show 0 < cos (π*d) by linarith)
  rw [mul_add]
  apply le_trans (add_le_add (band Y hy.1 (P.low_mono hy.2 (by linarith)))
    (band Q (P.ge_right t hx.1 hy.1 (by linarith)) hq))
  rw [← turnRe_add, ← P.add t]
  by_cases hz : Limits.IsZero X
  · rw [P.Z_zero hz, turnRe_zero, P.mass_of_isZero hz, mul_zero, mul_zero]
  obtain ⟨u, ⟨_, _⟩, _, hu⟩ := P.sector_closed (by linarith) hx hz
  rw [hu.turnRe_eq, ← cos_neg, ← mul_assoc]
  have hi : cos (-(π*(u-q))) ≤ cos (π*d) + 16*E := by
    rw [add_comm _ (16*E), ← sub_le_iff_le_add]
    refine (le_abs_self _).trans ((abs_cos_sub_cos_le ..).trans ?_)
    rw [← mul_neg, ← mul_sub, abs_mul, abs_of_pos pi_pos, show 16*E = 4*(4*E) by ring]
    exact mul_le_mul pi_le_four (abs_le.mpr ⟨by unfold q; linarith, by unfold q; linarith⟩)
      (by positivity) (by norm_num)
  apply mul_le_mul _ (P.norm_Z_le_mass X) (by positivity)
    (mul_nonneg (by linarith) (by positivity))
  nlinarith

lemma Loss.iter_drift (h : Loss P a.T δ) (hd : 0 ≤ δ) (hj : j*δ ≤ 1/2)
    (drift : ∀ X, |f (a.T.obj X) - f X| ≤ δ * P.mass X) :
    |f ((a^j).T.obj X) - f X| ≤ 2*(j*δ) * P.mass X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at *
    have w : j*δ ≤ 1/2 := by linarith
    rw [pow_succ, Bow.mul_T, Functor.comp_obj]
    refine (abs_sub_le _ _ _).trans ((add_le_add (drift _) (ih w)).trans ?_)
    have m : P.mass ((a ^ j).T.obj X) ≤ 2*P.mass X :=
      ((h.iter hd w).2 X).trans (mul_le_mul_of_nonneg_right (by linarith) (P.mass_nonneg X))
    linarith only [mul_le_mul_of_nonneg_left m hd]

private lemma Quick.lower (hc : 16 ≤ c) (hj : j ≤ k) (q : Quick P a δ c k f)
    (b : P.Icc (p+1/8) (p+1-1/8) X) :
    f X ≤ c * P.rk p ((a^j).β.app X) := by
  apply (le_abs_self _).trans
  rcases j.eq_zero_or_pos with rfl|hj'
  · rw [pow_zero]
    change |f X| ≤ c * P.rk p (𝟙 X)
    rw [P.rk_id]
    exact (q.unit X).trans ((P.mass_le_r16 (b.widen (by linarith) (by linarith))).trans
      (mul_le_mul_of_nonneg_right hc (P.r_nonneg ..)))
  simpa using q.signal j hj' hj b

private lemma next_rank (p : ℝ) {e : (a^j).A.obj X ⟶ Y} {i : Y ⟶ (a^j).T.obj X}
    (h : e ≫ i = (a^j).β.app X) :
    P.rk p ((a^(j+1)).β.app X) ≤ P.rk p (a.β.app Y) := by
  rw [pow_succ, Bow.mul_beta, ← h, Functor.map_comp, Category.assoc, a.β.naturality]
  exact (P.rk_comp_le_right ..).trans (P.rk_comp_le_left ..)

private lemma prefix_one (hd : 0 ≤ δ) (hj : j*δ ≤ E/2) (hd' : δ ≤ E/2) (hj' : j ≤ k)
    (he : 0 < E) (he' : E ≤ 1/1000) (hc : 16 ≤ c) (hp : p+1/4 ≤ φ) (hp' : φ ≤ p+3/4)
    (ha : P.Sends P a.A 0) (t : Loss P a.T δ)
    (z : ∀ X, ‖P.Z (a.T.obj X) - P.Z X‖ ≤ δ * P.mass X)
    (q : Quick P a δ c k f) (b : P.Icc (φ-E/2) (φ+E/2) X) :
    ∃ Y, Good P a φ E p c j f X Y ∧
      P.r p (a.T.obj Y) - P.rk p (a.β.app Y) ≤
        P.rk p ((a^j).β.app X) - P.rk p ((a^(j+1)).β.app X) + 2*δ*P.mass X := by
  let D := (a^j).T.obj X
  have w : j*δ ≤ 1/2 := by linarith
  obtain ⟨d,m⟩ := t.iter hd w
  have bd : P.Icc (φ-E) (φ+E) D :=

    ⟨(d.ge b.1).weaken (by linarith), P.low_mono (d.low b.2) (by linarith)⟩
  obtain ⟨_, Y, Q, _, _, _, _, fact, t₀, u, g, l, r, v⟩ :=
    P.factor_band ((a^j).β.app X) (((sends_source ha j).ge b.1).weaken
      (by linarith : φ-E ≤ _)) bd.2 (by linarith : _ ≤ p+1) (by linarith)
  have sum : P.mass Y + P.mass Q ≤ (1+256*E)*P.mass X := by
    apply (reseed_mass he he' u.ext bd v (P.low_mono l (by linarith))).trans
    apply (mul_le_mul_of_nonneg_left (m X) (by positivity)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (P.mass_nonneg X)
    nlinarith only [hj,he,he']
  have m' : P.mass Y ≤ 2*P.mass X :=
    (le_add_of_nonneg_right (P.mass_nonneg Q)).trans
      (sum.trans (mul_le_mul_of_nonneg_right (by linarith) (P.mass_nonneg X)))
  refine ⟨Y, ⟨⟨_,Q,_,_,_,_,fact,t₀,u,g,l⟩,v,?_,m',?_⟩,?_⟩
  · apply (q.lower (p := p) hc hj' (b.widen (by linarith) (by linarith))).trans
    rw [← r]
    exact mul_le_mul_of_nonneg_left (P.r_le_mass_any ..) (by linarith)
  · have lo := (abs_le.mp (t.iter_drift (X := X) hd w q.drift)).1
    have hi := (le_abs_self _).trans (q.unit Q)
    linarith only [lo,hi,sum,q.charge u.ext,mul_le_mul_of_nonneg_right hj (P.mass_nonneg X),
      mul_nonneg he.le (P.mass_nonneg X)]

  · have diff : P.r p (a.T.obj Y) - P.r p Y ≤ δ*P.mass Y := by
      rw [P.r_of_icc, P.r_of_icc, ← turnIm_sub]
      · exact (le_abs_self _).trans ((abs_turnIm_le ..).trans (z Y))
      · exact v.widen (by linarith) (by linarith)
      · exact ⟨(t.phase.ge v.1).weaken (by linarith), P.low_mono (t.phase.low v.2) (by linarith)⟩
    linarith only [diff, r, next_rank (P := P) p fact, mul_le_mul_of_nonneg_left m' hd]

private lemma pick (hk : 0 < k) (r : ℕ → ℝ) {m : ℝ}
    (hr : r 0 ≤ m) (hl : 0 ≤ r k) :
    ∃ j < k, r j - r (j+1) ≤ (1/k)*m := by
  have kh : 0 < (k:ℝ) := by exact_mod_cast hk
  by_contra! h
  have t := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne')
    (fun j hj => h j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, one_div, mul_inv_cancel₀ kh.ne', one_mul] at t
  linarith

theorem reseed : Reseed := by
  intro C P a δ c E φ p k hd hk hkd he he' hc hp hp' ha t z ι _ f X q b
  have kh : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  let r j := ∑ i, P.rk p ((a^(j:ℕ)).β.app (X i))
  have hr : r 0 ≤ ∑ i, P.mass (X i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [pow_zero]
    exact (P.rk_le_target p (𝟙 (X i))).trans (P.r_le_mass_any ..)
  obtain ⟨j,hj,w⟩ := pick hk r hr (Finset.sum_nonneg fun i _ => P.rk_nonneg ..)

  have hδ : δ ≤ E/2 := by nlinarith only [hd,kh,hkd]
  have hjδ : j*δ ≤ E/2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le : (j:ℝ) ≤ k) hd).trans hkd
  choose Y g h using fun i => prefix_one hd hjδ hδ hj.le he he' hc hp hp' ha t z (q i) (b i)
  refine ⟨j,hj,Y,g,(Finset.sum_le_sum (fun i _ => h i)).trans ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  apply (add_le_add_left w _).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => P.mass_nonneg _)
  field_simp
  linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
