module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Drum.Drum

/-!
# Counting to estimate the heat kernel

The count gives a square-root error term for the tilted heat sum
`lamp`. At scale X ≥ 1 (logarithmic argument log X) and tilt r,
the error in `sunrise` is O((1 + |r|)³ √X).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

variable (s : Setup)

open MeasureTheory Set UpperHalfPlane
open ModularGroup (fd)
open scoped ComplexOrder

/-! ## Turning the unfolded integral into a quadrature -/

namespace Drum

variable {X : ℝ}

private lemma ellipse (z : ℍ) (p : ℤ × ℤ) (hX : 0 < X) :
    (p.1 / (√X/√z.im))^2 + ((p.2+p.1*z.re)/(√X*√z.im))^2 ∈ Ioc 0 1 ↔
      p ≠ 0 ∧ Disk X z p := by
  have hy := z.im_pos
  apply and_congr
  · constructor
    · rintro h rfl; simp at h
    · intro h
      by_cases hc : p.1 = 0
      · have hd : p.2 ≠ 0 := fun e => h (Prod.ext hc e)
        rw [hc, Int.cast_zero,zero_mul,add_zero]
        positivity
      positivity
  · simp [Disk,Complex.normSq_apply,div_pow,mul_pow,Real.sq_sqrt hy.le, Real.sq_sqrt hX.le]
    field_simp
    ring_nf

private lemma angle (z : ℍ) (p : ℤ × ℤ) (hX : 0 < X) :
    spark (knot (p.1 / (√X/√z.im)) ((p.2+p.1*z.re)/(√X*√z.im))) = ray z p := by
  have hy := z.im_pos
  rw [ray,← spark_scale (a := √X*√z.im) (by positivity)]
  congr 1
  apply Complex.ext
  · simp [knot, -Complex.ofReal_div]; field_simp; ring
  · simp [knot, -Complex.ofReal_div]; field_simp; rw [Real.sq_sqrt hy.le,mul_comm]

def loud (r X : ℝ) (z : ℍ) (k : s.Paint) :=
  drum (s.pigment r k z) (√X/√z.im) (√X*√z.im) (fun c => c*z.re) k.val

lemma sound (r) (hX : 0 < X) (z : ℍ) :
    s.mosaic r X z = ∑ k, loud s r X z k := by
  let A := √X/√z.im
  let B := √X*√z.im
  let w (c : ℤ) := c*z.re
  have hy := z.im_pos
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine s.plate_mosaic r hX z _ (fun k => ?_)
  let S := (fringe k.val.1 0 A).sigma (fun c => fringe k.val.2 (w c) B)
  let F (i : Σ _ : ℤ, ℤ) :=
    beat (s.pigment r k z) (i.1/A) ((i.2+w i.1)/B)
  have hs : HasSum (fun i : S => F i) (loud s r X z k) := by
    have h := S.hasSum F
    rw [Finset.sum_sigma] at h
    exact h
  have mem (p : s.plates X z k) : (⟨p.val.1,p.val.2⟩ : Σ _ : ℤ, ℤ) ∈ S := by
    obtain ⟨hp,e,he⟩ := p.property
    have u := ((ellipse z _ hX).mpr ⟨hp,e⟩).2
    have slab {x y : ℝ} (h : x^2+y^2 ≤ 1) : |x| ≤ 1 ∧ |y| ≤ 1 :=
      ⟨abs_le.mpr ⟨by nlinarith,by nlinarith⟩,abs_le.mpr ⟨by nlinarith,by nlinarith⟩⟩
    refine Finset.mem_sigma.mpr ⟨fringe_mem hA (congrArg Prod.fst he) ?_,
      fringe_mem hB (congrArg Prod.snd he) (slab u).2⟩
    rw [add_zero]; exact (slab u).1
  refine listFrom hs (fun p => ⟨_,mem p⟩) ?_ ?_ ?_
  · intro p q e
    exact Subtype.ext (congrArg (fun i => (i.val.1,i.val.2)) e)
  · rintro ⟨⟨c,d⟩,hi⟩ hn
    obtain ⟨hc,hd⟩ := Finset.mem_sigma.mp hi
    dsimp only [F] at hn
    rw [beat] at hn
    split at hn
    · rename_i h
      obtain ⟨ne,u⟩ := (ellipse z (c,d) hX).mp h
      exact ⟨⟨_,ne,u,Prod.ext (fringe_cast hc) (fringe_cast hd)⟩,rfl⟩
    · contradiction
  · intro p
    dsimp only [F,A,B,w]
    rw [beat,_root_.ite_eq_left ((ellipse _ _ hX).mpr ⟨p.prop.1,p.prop.2.1⟩),angle _ _ hX]

end Drum

open Drum

def basket (r : ℝ) (z : ℍ) : ℂ := (∑ k, area (s.pigment r k z)) / s.N^2

private lemma near :
    ∃ C ≥ (0:ℝ), ∀ r X : ℝ, 1 ≤ X → ∀ z ∈ fd,
      ‖s.mosaic r X z - X * s.basket r z‖ ≤ C*(1+|r|)^2 * √X * √z.im := by
  obtain ⟨B,hB,h⟩ := s.pigment_chime
  refine ⟨(Fintype.card s.Paint : ℝ) * (40*B*5),by positivity,fun r X hX z hz => ?_⟩
  let a := √X/√z.im
  let b := √X*√z.im
  have hy := z.im_pos
  have hx : 0 < X := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have e : a*b = X := by
    unfold a b; field_simp; exact Real.sq_sqrt hx.le
  have w : 1+a+b ≤ 5*b := by
    have h : a ≤ 2*b := by
      unfold a b; field_simp; nlinarith [Real.sq_sqrt hy.le,(box_fd z hz).2]
    nlinarith
  rw [sound s r hx, basket, ← mul_div_assoc, ← div_mul_eq_mul_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (g := fun _ => 40*(B*(1+|r|)^2)*(5*b)) (fun k _ => ?_)).trans_eq ?_)
  · rw [show (X : ℂ) = (a : ℂ)*b by exact_mod_cast e.symm]
    exact (quadrature (h k r z) ha hb (fun c => c*z.re) k.val).trans
      (mul_le_mul_of_nonneg_left w (by positivity))
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; unfold b; ring

private lemma dial_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ dial t :=
  one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) (Real.one_le_exp ht)

variable (r : ℝ)

private lemma basket_int : IntegrableOn (s.basket r) fd := by
  obtain ⟨C,-,h⟩ := s.near
  let g (t : ℝ) (z : ℍ) := s.mosaic r (dial t) z / dial t
  have hg (t) : IntegrableOn (g t) fd := (s.unfold_lamp r t).1.integrable.div_const _
  have close (z) (hz : z ∈ fd) (t : ℝ) (ht : 0 ≤ t) :
      ‖g t z - s.basket r z‖ ≤ C*(1+|r|)^2 * √z.im / √(dial t) := by
    have hp := dial_pos t
    dsimp only [g]
    rw [div_sub' (by exact_mod_cast hp.ne'),norm_div,Complex.norm_of_nonneg hp.le]
    grw [h _ _ (dial_one ht) z hz]
    exact le_of_eq (by field_simp; rw [Real.sq_sqrt hp.le])
  have m := ae_restrict_mem (μ := volume) ModularGroup.isClosed_fd.measurableSet
  have hm : AEStronglyMeasurable (s.basket r) (volume.restrict fd) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun t => (hg t).integrable.1) (m.mono fun z hz => ?_)
    have d : Tendsto dial atTop atTop :=
      Real.tendsto_exp_atTop.const_mul_atTop (by positivity)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono (close z hz))
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp d))
  refine ((hg 0).integrable.norm.add
    ((fd_sqrt.integrable.const_mul (C*(1+|r|)^2)).div_const √(dial 0))).mono' hm
      (m.mono fun z hz => ?_)
  simp only [Pi.add_apply]
  linarith [norm_sub_norm_le (s.basket r z) (g 0 z), norm_sub_rev (s.basket r z) (g 0 z), close z hz 0 le_rfl]

private lemma flat_area (k z) : area (s.pigment 0 k z) = mass * s.aura 0 (k.property.choose.2 • z) := by
  rw [funext (s.pigment_flat k z),area_const]

private lemma area_nn (k z) : 0 ≤ area (s.pigment 0 k z) := by
  rw [s.flat_area]
  exact mul_nonneg mass_pos.le (s.aura_nn _)

private lemma basket_nn z : 0 ≤ s.basket 0 z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => s.area_nn ..) (by positivity)

private lemma no_color (z) (hz : s.basket 0 z = 0) :
    s.mosaic 0 (dial 0) z = 0 := by
  have flat (k) : area (s.pigment 0 k z) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => s.area_nn ..)).mp
      ((div_eq_zero_iff.mp hz).resolve_right (by positivity)) k (Finset.mem_univ _)
  have e : s.mosaic 0 (dial 0) z = ∑ _ : s.Paint, (0 : ℂ) := by
    refine s.plate_mosaic _ (dial_pos _) z _ (fun k => ?_)
    have a := flat k
    rw [s.flat_area,mul_eq_zero] at a
    simp only [s.pigment_flat,a.resolve_left mass_pos.ne']
    exact hasSum_zero
  simpa using e

private lemma basket_pos : 0 < ∫ z in fd, s.basket 0 z := by
  have nz : ∫ z in fd, s.mosaic 0 (dial 0) z ≠ 0 := by
    rw [(s.unfold_lamp _ _).2,tilt_zero]
    exact div_ne_zero (s.lamp_pos _).ne' (by positivity)
  refine (integral_nonneg s.basket_nn).lt_of_ne fun e => nz ?_
  have hi := (s.basket_int 0).integrable
  have h : (fun z => (s.basket 0 z).re) =ᵐ[volume.restrict fd] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => (s.basket_nn z).1) hi.re).mp
      ((integral_re hi).trans (by rw [← e]; rfl))
  exact integral_eq_zero_of_ae (h.mono fun z ez =>
    s.no_color z (Complex.ext ez (s.basket_nn z).2.symm))

def flare : ℂ := (2*π*tilt r) * (4*π * ∫ z in fd, s.basket r z)

private lemma estimate :
    ∃ A, ∀ r t : ℝ, 0 ≤ t →
      ‖s.lamp r t - s.flare r * rexp t‖ ≤ A * (1+|r|)^3 * rexp (t/2) := by
  obtain ⟨C,hC,h⟩ := s.near
  refine ⟨‖(2*π : ℂ)‖ * C * √(4*π) * ∫ z in fd, √z.im, fun r t ht => ?_⟩
  obtain ⟨hi,he⟩ := s.unfold_lamp r t
  have e : s.lamp r t - s.flare r * rexp t =
      (2*π*tilt r) * ∫ z in fd, s.mosaic r (dial t) z - dial t * s.basket r z := by
    rw [integral_sub hi ((s.basket_int r).integrable.const_mul _),integral_const_mul,he,
      mul_sub,mul_div_cancel₀ _ (mul_ne_zero (by positivity) (tilt_ne r)),flare,dial]
    push_cast
    ring
  rw [e,norm_mul,norm_mul]
  have tr : ‖tilt r‖ ≤ 1+|r| := (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [tilt])
  have k := norm_integral_le_of_norm_le (f := fun z =>
    s.mosaic r (dial t) z - dial t * s.basket r z)
    (fd_sqrt.integrable.const_mul _)
    ((ae_restrict_mem ModularGroup.isClosed_fd.measurableSet).mono (h r _ (dial_one ht)))
  grw [tr,k]
  have rt : √(rexp t) = rexp (t/2) := by
    nth_rw 1 [← add_halves t]
    rw [Real.exp_add,← sq,Real.sqrt_sq (Real.exp_nonneg _)]
  rw [integral_const_mul,dial,Real.sqrt_mul (by positivity),rt]
  exact le_of_eq (by ring)

/-- The heat-kernel asymptotic, to input in `Radiance.rank`. -/
public def sunrise : s.Radiance where
  main := s.flare
  pos := by
    rw [flare,tilt_zero]
    exact mul_pos (by positivity) (mul_pos (by positivity) s.basket_pos)
  bound := by
    obtain ⟨A,h⟩ := s.estimate
    refine ⟨A,↑(3:ℕ),by positivity,fun r t ht => (h r t ht).trans ?_⟩
    rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,exp_wind]
    gcongr
    exact le_fee _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
