module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Integral
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Real MeasureTheory Set BSDSpec.Elliptic

private lemma halves_equal {a b c : ℝ} (ab : a < b) (bc : b < c) :
    ∫ x in Ioi c, 1 / √((x-a)*(x-b)*(x-c)) =
      ∫ x in Ioo a b, 1 / √((x-a)*(x-b)*(x-c)) := by
  let p := (b-a)*(c-a)
  let f (x) := a + p/(x-a)
  have ba : 0 < b-a := by linarith
  have ca : 0 < c-a := by linarith
  have hp : 0 < p := by unfold p; positivity
  have inv {x} : f (f x) = x := by
    simp [f,hp.ne']
  have inj : InjOn f (Ioo a b) := fun x _ y _ e => inv.symm.trans ((congrArg f e).trans inv)
  have im : f '' Ioo a b = Ioi c := by
    ext y
    constructor
    · rintro ⟨x,⟨l,u⟩,rfl⟩
      change c < a + p/(x-a)
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith : 0 < x-a)]
      unfold p
      nlinarith
    · rintro (l : c < y)
      have ya : 0 < y-a := by linarith
      refine ⟨f y, ⟨by unfold f; simpa using div_pos hp ya,?_⟩,inv⟩
      unfold f
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ ya]
      unfold p
      nlinarith
  have df : ∀ x ∈ Ioo a b, HasDerivWithinAt f (-(p/(x-a)^2)) (Ioo a b) x := by
    rintro x ⟨l,u⟩
    have : 0 < x-a := by linarith
    apply HasDerivAt.hasDerivWithinAt
    unfold f
    simpa [neg_div] using ((hasDerivAt_const x p).div ((hasDerivAt_id' x).sub_const a) this.ne').const_add a
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo df inj]
  apply setIntegral_congr_fun measurableSet_Ioo
  rintro x ⟨l,u⟩
  have : 0 < x-a := by linarith
  have t : 0 < p/(x-a)^2 := by positivity
  have e : (f x-a)*(f x-b)*(f x-c) =
      (p/(x-a)^2)^2 * ((x-a)*(x-b)*(x-c)) := by
    have v (y z) (h : p = (y-a)*(z-a)) : f x - y = -(y-a)*(x-z)/(x-a) := by
      unfold f; rw [h]; field_simp; ring
    rw [v b c rfl, v c b (mul_comm ..)]
    unfold f p
    rw [add_sub_cancel_left]
    field_simp
  dsimp only
  rw [smul_eq_mul,abs_neg,abs_of_pos t, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq t.le]
  field_simp

open Common.Cubic

lemma halves {a b c : ℝ} (ab : a < b) (bc : b < c)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (m : BSDSpec.Elliptic.Minimal W)
    {R : ℝ → ℝ} (r : ∀ x, radicand W x = 4 * R x)
    (fac : ∀ x, R x = (x-a)*(x-b)*(x-c)) :
    (IntegrableOn (fun x => 1 / √(R x)) (Ioo a b) ∧
      (ec W).period = 2 * ∫ x in Ioo a b, 1 / √(R x)) ∧
    (IntegrableOn (fun x => 1 / √(R x)) (Ioi c) ∧
      (ec W).period = 2 * ∫ x in Ioi c, 1 / √(R x)) := by
  obtain ⟨int,h⟩ := Comparator.Elliptic.period_integral W ‹_› m
  have e := (h _).mp ((Comparator.Elliptic.period_iff m _).mpr rfl)
  have f : (fun x => 2 / √(radicand W x)) = (fun x => 1 / √(R x)) := by
    ext x; rw [r,Real.sqrt_mul (by positivity)]
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp
  have s : {x | 0 < radicand W x} = Ioo a b ∪ Ioi c := by
    ext x
    simp only [_root_.Set.mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioi, r, fac]
    rw [mul_pos_iff_of_pos_left (by positivity),mul_pos_iff,mul_pos_iff,mul_neg_iff]
    grind
  have eq : ∫ x in Ioi c, 1 / √(R x) = ∫ x in Ioo a b, 1 / √(R x) := by
    simp_rw [fac]
    exact halves_equal ab bc
  have dis : Disjoint (Ioo a b) (Ioi c) :=
    disjoint_left.mpr fun x l r => (l.2.trans bc).not_gt r
  rw [s,f] at int e
  have i := int.mono_set subset_union_left
  have j := int.mono_set subset_union_right
  rw [setIntegral_union dis measurableSet_Ioi i j, eq, ← two_mul] at e
  exact ⟨⟨i,e⟩,j,by rwa [eq]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
