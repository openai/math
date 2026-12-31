module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Pack.Album
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
Results of touching the coupon; completing the pressure comparison.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri hiding shift

namespace Pack

variable {F S D R C I : Type} [Field F] [CharZero F]
    [Fintype D] [Nonempty D] [Fintype R] [Nonempty R]
    [Fintype C] [Fintype I] [Nonempty I]
variable (p : Pack F S D R C I)
variable {B : Ac.{0}} [Tensor B] [Rows B] [QLinear B]
variable {T : LMS B} {Z : Row B} (r : Reading p.u p.fmt T Z)

private theorem lower :
    shift 0 (-(p.s*p.M)) ≤ r.read p.core := by
  rw [← r.origin, ← r.shift (Full.base ..)]
  exact r.mono p.pad_full (.right ..)

private theorem ordered :
    r.read p.core ≤ r.read p.apex :=
  r.mono p.core_full (p.core_plate _)

private theorem upper :
    r.read p.apex ≤ 0 := by
  rw [← r.origin]
  exact r.mono p.apex_full (p.plate_base p.main_base)

private theorem fixed (g : MatIso R R) (h : (p.A.gate g).Free p.A) :
    T.gate g (r.read p.core) = r.read p.core := by
  apply eq_of_le_of_rk_ge
  · rw [← r.gate g p.core_full]
    exact r.mono (p.core_full.gate g) (p.core_gate g h)
  · rw [LMS.gate, T.rk_act]

private theorem cap (i : I) :
    T.gate (.ofEquiv (p.σ i)) (r.read p.apex) ≤ shift (r.read p.apex) (p.s*p.H) := by
  rw [← r.move p.apex_full, le_shift_iff, ← r.shift (p.apex_full.move _)]
  exact r.mono ((p.apex_full.move _).shift _) (p.apex_cap i)

/-- Each block is moved by at most the radius. -/
private theorem tray_sqd (i : p.Labels) (τ : Equiv.Perm R) :
    r.sqd (p.tray 0 i) ((p.tray 0 i).move τ) ≤ (p.s*p.M)^2 := by
  have hx : r.read (p.tray 0 i) ∈ Set.Icc (shift 0 (-(p.s*p.M))) 0 := by
    refine ⟨(p.lower r).trans (r.mono p.core_full (p.core_plate _)), ?_⟩
    rw [← r.origin]
    exact r.mono (p.tray_full ..) (p.plate_base (p.tail_base _))
  have hy : r.read ((p.tray 0 i).move τ) ∈ Set.Icc (shift 0 (-(p.s*p.M))) 0 := by
    rw [r.move (p.tray_full ..), LMS.gate]
    constructor
    · rw [← T.act_zero (Z.gate (.ofEquiv τ)), ← T.act_shift, T.act_le_act]
      exact hx.1
    · rw [← T.act_zero (Z.gate (.ofEquiv τ)), T.act_le_act]
      exact hx.2
  have h := BTMetric.dist_le_of_mem_Icc hx hy
  rw [BTMetric.dist_shift_self, T.mass, sqrt_one, one_mul, abs_neg, abs_of_pos p.radius] at h
  exact pow_le_pow_left₀ dist_nonneg h _

/-- Hence displacement on album is controlled by apex displacement. -/
private theorem displacement (τ : Equiv.Perm R) :
    dist (r.read (p.album 0)) (r.read ((p.album 0).move (p.lifted τ))) ≤
      dist (r.read p.apex) (r.read (p.apex.move τ)) + p.s*p.δ := by
  let a := dist (r.read p.apex) (r.read (p.apex.move τ))
  have ha : 0 ≤ a := dist_nonneg
  have hδ := mul_nonneg p.fits.scale.le p.size.delta.le
  refine le_of_sq_le_sq ?_ (add_nonneg ha hδ)
  change r.sqd (p.album 0) _ ≤ (a + _)^2
  rw [album, lifted, move_band, r.sqd_split (p.tray_full _) _ p.split]
  swap
  · exact fun _ ↦ (p.tray_full ..).move _
  calc
    _ ≤ share p.split * (p.s*p.M)^2 + (1 - share p.split) * a^2 := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (share.pos _).le
        apply r.sqd_band_le
        · exact fun _ ↦ p.tray_full ..
        · exact fun _ ↦ (p.tray_full ..).move _
        · exact fun _ ↦ p.tray_sqd r _ _
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (share.le_one _))
        apply r.sqd_band_le
        · exact fun _ ↦ p.tray_full ..
        · exact fun _ ↦ (p.tray_full ..).move _
        · exact fun _ ↦ le_rfl
    _ ≤ _ := by
      linarith only [p.rare_square, mul_nonneg ha hδ,
        mul_nonneg (share.pos p.split).le (sq_nonneg a)]

variable {ts : Set ℝ} {G : ℝ → ℝ → ℝ} {r}
variable (hr : r.Good p.s ts G (p.album 0))
include hr

private theorem ht_tray (i : p.Labels) :
    r.ht (p.tray 0 i) ≤ p.u.val p.fmt (p.tray 0 i) + p.tax := by
  have : Nontrivial p.Labels := ⟨.inl (none,0), .inr 0, by simp⟩
  exact r.ht_one p.desk (p.tray_full _) hr.hit i

private theorem gap_le :
    gap (r.read p.apex) (r.read p.core) ≤ 2*p.δ*p.s := by
  have ha : r.ht p.apex ≤ p.u.val p.fmt p.apex + p.tax :=
    p.ht_tray hr (.inr 0)
  have hc := p.core_nonneg.trans (r.dom p.core_full)
  rw [gap_eq, sup_eq_left.mpr (p.ordered r)]
  unfold Reading.ht at ha
  linarith only [ha, hc, p.tax_le, p.apex_price]

private theorem call (g : MatIso R R) (hg : g ∈ p.gates) (t : ℝ) (ht : 0 ≤ t) :
    gap (T.gate g (r.read p.core)) (shift (r.read p.core) t) ≤
      p.u.val p.fmt (p.A.cat ((p.A.gate g).shift (-t))) + p.μ*p.s := by
  rcases le_total (p.s*p.M) t with h|h
  · have hu : T.gate g (r.read p.core) ≤ 0 := by
      rw [LMS.gate, ← T.act_zero (Z.gate g), T.act_le_act]
      exact (p.ordered r).trans (p.upper r)
    have hl : 0 ≤ shift (r.read p.core) t :=
      (le_shift_iff.mpr (p.lower r)).trans (shift_mono_right _ h)
    rw [gap_eq_zero.mpr (hu.trans hl)]
    exact add_nonneg (p.fits.zero ▸ p.desk.left p.fits.sound _) (mul_pos p.size.mu p.fits.scale).le

  obtain ⟨j,hj,hj'⟩ := p.round ht h
  let X := p.plate (p.test g (p.strike j)) 0
  have hv : T.gate g (r.read p.core) ≤ shift (r.read X) (p.strike j) := by
    rw [le_shift_iff, ← r.gate g p.core_full, ← r.shift (p.core_full.gate g)]
    exact r.mono ((p.core_full.gate g).shift _) (p.visit_gate g (ht.trans hj))
  have hw : shift (r.read p.core) t ≤ shift (r.read X) (p.strike j) :=
    shift_mono (r.mono p.core_full (p.core_plate _)) hj
  have hx : r.ht X ≤ p.u.val p.fmt X + p.tax :=
    p.ht_tray hr (.inl (some ⟨g,hg⟩, j))
  have hc := r.dom p.core_full
  rw [gap_eq]
  refine (sub_le_sub (rk_mono (sup_le hv hw)) le_rfl).trans ?_
  · rw [rk_shift, rk_shift, T.mass]
    unfold Reading.ht X at hx
    unfold X
    have b := p.budget.trans (mul_le_mul_of_nonneg_left (min_le_right ..) p.fits.scale.le)
    linarith only [hx, hc, p.test_price g hj, hj', b]

private theorem hits (hG : Gentle G) :
    Hits p.u p.fmt p.A p.σ p.gates p.M p.s p.H p.δ p.μ ts G
      (r.read p.core) (r.read p.apex) := by
  refine ⟨p.lower r, p.ordered r, p.upper r, p.gap_le hr, p.fixed r, p.cap r, p.call hr, ?_⟩
  intro τ hτ t ht
  have hinv : Function.Involutive (p.lifted τ) := fun x ↦ Prod.ext rfl (hτ _)
  have hs := p.fits.scale
  have hd :
      dist (r.read (p.album 0)) (r.read ((p.album 0).move (p.lifted τ))) / p.s ≤
      dist (r.read p.apex) (T.gate (.ofEquiv τ) (r.read p.apex)) / p.s + p.δ := by
    rw [← r.move p.apex_full, div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne', mul_comm p.δ]
    exact p.displacement r τ
  have h := hG (by positivity) (by positivity) p.size.delta.le hd t
  filter_upwards [hr.dyad _ hinv _ ht _ p.size.delta] with j hj
  dsimp only
  have c := p.comparison (Fin (2^j)) τ (p.s * √(2^j) * t)
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    press, p.fits.zero, mul_zero, sub_zero] at c
  have hn : 0 ≤ p.s * √(2^j) := by positivity
  linarith only [c, hj, mul_le_mul_of_nonneg_left h hn, mul_nonneg hn p.size.delta.le]

omit hr in
/-- Coupon success theorem. -/
theorem wins : Wins p.u p.fmt p.A p.σ p.gates p.M p.s p.H p.δ p.μ := by
  refine ⟨_, _, inferInstance, inferInstance, _, _, p.album_full 0, ?_⟩
  intro _ _ _ _ _ _ r _ _ hG hr
  exact ⟨_, _, p.hits hr hG⟩

end Pack

theorem wins {F S D R C I : Type} [Field F] [CharZero F]
    [Fintype D] [Nonempty D] [Fintype R] [Nonempty R]
    [Fintype C] [Fintype I] [Nonempty I]
    {u : RawX F S} {fmt : Format S D} {A : Tri F R D C}
    {σ : I → Equiv.Perm R} {Gates : Finset (MatIso R R)}
    {M s H δ μ k : ℝ}
    (hm : Ample δ μ M) (hf : Fits u fmt A σ M s H δ)
    (hg : (Gates.card : ℝ) + 1 ≤ M)
    (d : Desk u fmt k) (hk : k ≤ s / √M) :
    Wins u fmt A σ Gates M s H δ μ :=
  Pack.wins ⟨_, _, _, _, _, _, _, _, _, _, _, d, hk, hf, hm, hg⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
