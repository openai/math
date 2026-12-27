module
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Algebra.Ultra


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.H

open Filter Topology

/-- Nice uniform Banach ring as used for a projection algebra in H. -/
class WNice (A : Type*) [NormedCommRing A] : Prop
    extends NormOneClass A, IsUltrametricDist A, CompleteSpace A where
  power_norm (x : A) (n : ℕ) : ‖x ^ n‖ = ‖x‖ ^ n

/-- p-adic norm normalization and division by p (automatic over our scalar field). -/
class WPrime (p : Nat.Primes) (A : Type*) [NormedCommRing A] : Prop where
  norm_mul_p (x : A) : ‖((p : ℕ) : A) * x‖ = (p : ℝ)⁻¹ * ‖x‖
  isUnit_p : IsUnit ((p : ℕ) : A)

variable (A : Type*) [NormedCommRing A] [WNice A]

def ballRing : Subring A where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := (norm_neg x).trans_le hx
  one_mem' := by simp
  mul_mem' {x y} hx hy := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

abbrev BallRing := ↥(ballRing A)

instance : CompleteSpace (BallRing A) :=
  (isClosed_le continuous_norm continuous_const).completeSpace_coe

variable {A} (p : Nat.Primes) [WPrime p A]

lemma BallRing.norm_le_one (x : BallRing A) : ‖x‖ ≤ 1 := x.prop

omit [WNice A] in
lemma WPrime.norm_p_pow_mul (x : A) (n : ℕ) :
    ‖((p : ℕ) : A)^n * x‖ = (p : ℝ)⁻¹ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, WPrime.norm_mul_p, ih, pow_succ', mul_assoc]

lemma BallRing.p_pow_dvd (x : BallRing A) (n : ℕ) :
    ((p : ℕ) : BallRing A)^n ∣ x ↔ ‖x‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.2.pos
  constructor
  · rintro ⟨y, rfl⟩
    change ‖((p : ℕ) : A)^n * (y : A)‖ ≤ _
    rw [WPrime.norm_p_pow_mul]
    exact mul_le_of_le_one_right (by positivity) y.norm_le_one
  · intro h
    have hu : IsUnit (((p : ℕ) : A)^n) := WPrime.isUnit_p.pow n
    obtain ⟨y, hy⟩ := hu.dvd (a := (x : A))
    have hy' : ‖y‖ ≤ 1 := by
      change ‖(x : A)‖ ≤ _ at h
      rw [hy, WPrime.norm_p_pow_mul] at h
      exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (by positivity)
    exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩

lemma WPrime.inv_lt_one : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)

lemma WPrime.tendsto_pow : Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one p)

instance BallRing.p_not_unit : Fact (¬ IsUnit ((p : ℕ) : BallRing A)) :=
  ⟨by simpa [isUnit_iff_dvd_one] using
    mt (p_pow_dvd p (1 : BallRing A) 1).mp (by simpa using (WPrime.inv_lt_one p).not_ge)⟩

instance BallRing.isAdicComplete :
    IsAdicComplete (Ideal.span {((p : ℕ) : BallRing A)}) (BallRing A) where
  haus' x h := by
    simp only [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, p_pow_dvd] at h
    exact norm_le_zero_iff.mp (ge_of_tendsto' (WPrime.tendsto_pow p) h)
  prec' f h := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, p_pow_dvd, ← dist_eq_norm_sub] at *
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (u := f) (Metric.cauchySeq_iff'.mpr (by
      intro ε hε
      obtain ⟨n, hn⟩ := ((WPrime.tendsto_pow p).eventually_lt_const hε).exists
      exact ⟨n, fun _ hm => (dist_comm ..).trans_lt ((h hm).trans_lt hn)⟩))
    exact ⟨x, fun n => le_of_tendsto (tendsto_const_nhds.dist hx) ((eventually_ge_atTop n).mono (fun _ hm => h hm))⟩

end BSD.H
end

@[expose] public noncomputable section

namespace BSD.H

universe u

variable (p : Nat.Primes) (A : Type u) [NormedCommRing A] [WNice A]

variable [WPrime p A]
open WittVector

structure TiltModel where
  R : Type u
  [ring : CommRing R]
  [char : CharP R p]
  [perfect : PerfectRing R p]
  stage : ℕ → R →+* ModP (BallRing A) p
  stage_pow : ∀ x n, (stage (n+1) x)^(p : ℕ) = stage n x
  stage_surj : ∀ f : ℕ → ModP (BallRing A) p, (∀ n, (f (n+1))^(p : ℕ) = f n) →
    ∃ x, ∀ n, stage n x = f n
  ext : ∀ {x y}, (∀ n, stage n x = stage n y) → x = y
  eval : WittVector p R →+* BallRing A
  eval_approx : ∀ x n,
    Ideal.Quotient.mk _ (eval x) = ghostComponentModPPow n (map (stage n) x)
  mk_eval : ∀ x, Ideal.Quotient.mk _ (eval x) = stage 0 (x.coeff 0)

opaque tiltModel : TiltModel p A := {
  R := PreTilt (BallRing A) p
  stage := PreTilt.coeff
  stage_pow := PreTilt.coeff_pow_p
  stage_surj f hf := ⟨⟨f,hf⟩,fun _ => rfl⟩
  ext h := Perfection.ext h
  eval := fontaineTheta _ p
  eval_approx x n := by
    rw [mk_pow_fontaineTheta, fontaineThetaModPPow,
      RingHom.comp_apply, RingHom.comp_apply]
    congr 1
    ext i
    simp
  mk_eval := mk_fontaineTheta
}

/-- The tilt of the unit ball. An element records a compatible
system modulo p, or equivalently compatible sharp values. -/
def Tilt : Type u := (tiltModel p A).R

namespace Tilt

instance : CommRing (Tilt p A) := (tiltModel p A).ring
instance : CharP (Tilt p A) p := (tiltModel p A).char
instance : PerfectRing (Tilt p A) p := (tiltModel p A).perfect

variable {p A}

def stage (n : ℕ) : Tilt p A →+* ModP (BallRing A) p := (tiltModel p A).stage n

lemma stage_pow (x : Tilt p A) (n : ℕ) : (stage (n + 1) x)^(p : ℕ) = stage n x :=
  (tiltModel p A).stage_pow x n

lemma stage_surj (f : ℕ → ModP (BallRing A) p) (hf : ∀ n, (f (n+1))^(p : ℕ) = f n) :
    ∃ x : Tilt p A, ∀ n, stage n x = f n :=
  (tiltModel p A).stage_surj f hf

@[ext] lemma ext {x y : Tilt p A} (h : ∀ n, stage n x = stage n y) : x = y :=
  (tiltModel p A).ext h

def phi (i : ℤ) : Tilt p A ≃+* Tilt p A := (frobeniusEquiv _ p)^i

lemma phi_add (i j : ℤ) (x : Tilt p A) : phi (i+j) x = phi i (phi j x) := by
  rw [phi, zpow_add]
  rfl

@[simp] lemma phi_zero (x : Tilt p A) : phi 0 x = x := by rw [phi, zpow_zero]; rfl
lemma phi_one (x : Tilt p A) : phi 1 x = x^(p : ℕ) := by rw [phi, zpow_one]; rfl

lemma phi_symm (i : ℤ) : (phi i : Tilt p A ≃+* _).symm = phi (-i) := by
  unfold phi; rw [zpow_neg]; rfl

lemma phi_nat (x : Tilt p A) (n : ℕ) : phi n x = x^((p : ℕ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, phi_add, phi_one, ih, ← pow_mul, pow_succ]

lemma pow_phi_neg (x : Tilt p A) (n : ℕ) :
    (phi (-n) x)^((p : ℕ)^n) = x := by rw [← phi_nat, ← phi_add]; simp

lemma stage_phi_neg (x : Tilt p A) (m n : ℕ) :
    stage m (phi (-n) x) = stage (m+n) x := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [← stage_pow, ← map_pow, ← phi_one, ← phi_add, show 1 + -(n+1 : ℕ) = -(n:ℤ) by omega, ih]
    congr 2
    omega

open WittVector

/-- Fontaine untilting in Witt coordinates; used to construct `Font.ghost`. -/
def eval : WittVector p (Tilt p A) →+* BallRing A := (tiltModel p A).eval

lemma eval_approx (x : WittVector p (Tilt p A)) (n : ℕ) :
    Ideal.Quotient.mk _ (eval x) = ghostComponentModPPow n (map (stage n) x) :=
  (tiltModel p A).eval_approx x n

def sharpPlus : Tilt p A →*₀ BallRing A :=
  (eval.toMonoidWithZeroHom).comp
    { teichmuller p with map_zero' := teichmuller_zero _ }

def sharp : Tilt p A →*₀ A :=
  ((ballRing A).subtype.toMonoidWithZeroHom).comp sharpPlus

lemma coe_sharpPlus (x : Tilt p A) : (sharpPlus x : A) = sharp x := by rfl

lemma eval_teichmuller (x : Tilt p A) : eval (teichmuller p x) = sharpPlus x := by rfl

lemma mk_eval (x : WittVector p (Tilt p A)) :
    Ideal.Quotient.mk _ (eval x) = stage 0 (x.coeff 0) :=
  (tiltModel p A).mk_eval x

lemma mk_sharpPlus (x : Tilt p A) :
    Ideal.Quotient.mk _ (sharpPlus x) = stage 0 x := mk_eval (teichmuller p x)

lemma mk_sharpPlus_phi_neg (x : Tilt p A) (n : ℕ) :
    Ideal.Quotient.mk _ (sharpPlus (phi (-n) x)) = stage n x := by
  rw [mk_sharpPlus, stage_phi_neg, zero_add]

lemma sharpPlus_of_stage (x : Tilt p A) (f : ℕ → BallRing A)
    (hf : ∀ n, f (n+1)^(p : ℕ) = f n)
    (h : ∀ n, stage n x = Ideal.Quotient.mk _ (f n)) :
    ∀ n : ℕ, sharpPlus (phi (-n) x) = f n := by
  intro n
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {((p : ℕ) : BallRing A)})]
  rintro (_|m)
  · simp
  have hm : f (m+n)^((p : ℕ)^m) = f n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, Nat.succ_add, hf, ih]
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    ← eval_teichmuller, eval_approx, map_teichmuller, stage_phi_neg, h,
    ← map_teichmuller, ghostComponentModPPow_map_mk, ghostComponent_teichmuller, hm]

lemma sharp_surj (f : ℕ → A) (hf : ∀ n, f (n+1)^(p : ℕ) = f n)
    (h : ∀ n, ‖f n‖ ≤ 1) :
    ∃ x : Tilt p A, ∀ n : ℕ, sharp (phi (-n) x) = f n := by
  let g n : BallRing A := ⟨f n, h n⟩
  have hg (n) : g (n+1)^(p : ℕ) = g n := Subtype.ext (hf n)
  obtain ⟨x, hx⟩ := stage_surj (p := p) (fun n => Ideal.Quotient.mk _ (g n))
    (fun n => by rw [← map_pow, hg])
  exact ⟨x, fun n => congrArg Subtype.val (sharpPlus_of_stage x g hg hx n)⟩

private lemma pow_norm_sharpPlus (x : Tilt p A) (n : ℕ) :
    ‖sharpPlus (phi (-n) x)‖ ^ ((p : ℕ)^n) = ‖sharp x‖ := by
  change ‖sharp (phi (-n) x)‖ ^ _ = _
  rw [← WNice.power_norm, ← map_pow, pow_phi_neg]

lemma stage_zero_iff (x : Tilt p A) (n : ℕ) :
    stage n x = 0 ↔ ‖sharpPlus (phi (-n) x)‖ ≤ (p : ℝ)⁻¹ := by
  rw [← mk_sharpPlus_phi_neg, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  simpa using BallRing.p_pow_dvd p (sharpPlus (phi (-n) x)) 1

lemma norm_sharp_add (x y : Tilt p A) :
    ‖sharp (x+y)‖ ≤ max ‖sharp x‖ ‖sharp y‖ := by
  by_cases h : ∀ n, stage n (x+y) = 0
  · rw [show x+y = 0 from ext fun n => by simp [h], map_zero, norm_zero]
    positivity
  obtain ⟨n, hn⟩ := not_forall.mp h
  let t (x : Tilt p A) := sharpPlus (phi (-n) x)
  have hd : ‖t (x+y) - (t x + t y)‖ ≤ (p : ℝ)⁻¹ := by
    simpa only [pow_one] using (BallRing.p_pow_dvd p (t (x+y) - (t x+t y)) 1).mp (by
      rw [pow_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_add]
      simp only [t, mk_sharpPlus_phi_neg]; exact map_add _ _ _)
  have hz : ‖t (x+y)‖ ≤ ‖t x + t y‖ :=
    (le_max_iff.mp (by
      simpa using IsUltrametricDist.norm_add_le_max
        (t (x+y)-(t x+t y)) (t x+t y))).resolve_left
        (fun hle => hn ((stage_zero_iff _ _).mpr (hle.trans hd)))
  rcases le_max_iff.mp (hz.trans (IsUltrametricDist.norm_add_le_max _ _)) with hz | hz
  · apply le_max_of_le_left
    rw [← pow_norm_sharpPlus _ n, ← pow_norm_sharpPlus x n]
    exact pow_le_pow_left₀ (by positivity) hz _
  · apply le_max_of_le_right
    rw [← pow_norm_sharpPlus _ n, ← pow_norm_sharpPlus y n]
    exact pow_le_pow_left₀ (by positivity) hz _

lemma sharp_norm_le_one (x : Tilt p A) : ‖sharp x‖ ≤ 1 := (sharpPlus x).prop

lemma norm_sharp_neg_le (x : Tilt p A) :
    ‖sharp (-x)‖ ≤ ‖sharp x‖ := by
  rw [← neg_one_mul x, map_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (by positivity) (sharp_norm_le_one _))

def ringNorm : RingNorm (Tilt p A) where
  toFun x := ‖sharp x‖
  map_zero' := by simp
  add_le' x y := (norm_sharp_add x y).trans
    (max_le (by simp) (by simp))
  neg' x := le_antisymm (norm_sharp_neg_le _) (by simpa using norm_sharp_neg_le (-x))
  mul_le' x y := by rw [map_mul]; exact norm_mul_le _ _
  eq_zero_of_map_eq_zero' x h := by
    ext n
    have hp := pow_norm_sharpPlus x n
    rw [h, pow_eq_zero_iff (pow_ne_zero _ p.2.ne_zero)] at hp
    rw [map_zero, stage_zero_iff, hp]
    positivity

instance : NormedCommRing (Tilt p A) :=
  { ringNorm.toNormedRing, (inferInstance : CommRing (Tilt p A)) with }

lemma norm_sharp (x : Tilt p A) : ‖sharp x‖ = ‖x‖ := by rfl

lemma norm_le_one (x : Tilt p A) : ‖x‖ ≤ 1 := sharp_norm_le_one x

lemma norm_pow (x : Tilt p A) (n : ℕ) : ‖x ^ n‖ = ‖x‖ ^ n := by
  simp only [← norm_sharp, map_pow, WNice.power_norm]

instance : NormOneClass (Tilt p A) := ⟨by rw [← norm_sharp, map_one, norm_one]⟩

instance : IsUltrametricDist (Tilt p A) :=
  .isUltrametricDist_of_forall_norm_add_le_max_norm norm_sharp_add

lemma sharp_ext {x y : Tilt p A}
    (h : ∀ n : ℕ, sharp (phi (-n) x) = sharp (phi (-n) y)) : x = y := by
  ext n
  rw [← mk_sharpPlus_phi_neg, ← mk_sharpPlus_phi_neg,
    Subtype.ext (h n) (a1 := sharpPlus (phi (-n) x)) (a2 := sharpPlus (phi (-n) y))]

end Tilt
end BSD.H

end
end OAI.NumberTheory.BirchSwinnertonDyer
