module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.JetModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Gauge

/-!
# Banach structure on truncated de Rham periods
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open BDRPlus

/-- Identify a truncation with a ring obtained by inverting p. -/
structure Presentation (p : Nat.Primes) (n : ℕ) where
  R : Type
  [ring : CommRing R]
  r : AInf p →+* R
  surj_r : Function.Surjective r
  ker_r (x : AInf p) : r x = 0 ↔ AInf.xi p 0 ^ n ∣ x
  f : BDRPlus p →+* InvertP p R
  surj_f : Function.Surjective f
  ker_f (x : BDRPlus p) : f x = 0 ↔ (algebraMap _ (BDRPlus p) (AInf.xi p 0)) ^ n ∣ x
  f_algebraMap (x : AInf p) : f (algebraMap _ _ x) = algebraMap _ _ (r x)

attribute [instance] Presentation.ring

namespace Presentation

instance (p : Nat.Primes) (n : ℕ) : Nonempty (Presentation p n) := by
  let ξ := algebraMap _ (BDRPlus p) (AInf.xi p 0)
  let I := Ideal.span {ξ^n}
  let B := BDRPlus p ⧸ I
  let q : BDRPlus p →+* B := Ideal.Quotient.mk I
  have k (x) : q x = 0 ↔ ξ^n ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hp : IsUnit (p : B) := by
    rw [← map_natCast (algebraMap ℚ_[p] B)]
    exact (Nat.cast_ne_zero.mpr p.2.ne_zero).isUnit.map _
  let i := q.comp (algebraMap (AInf p) _)
  let R := i.range
  let r : AInf p →+* R := i.rangeRestrict
  let b := InvertP.lift p R.subtype hp
  have hb (x) : b (algebraMap _ _ (r x)) = q (algebraMap _ _ x) := InvertP.lift_algebraMap ..
  have bi : Function.Bijective b := by
    refine ⟨InvertP.lift_injective _ _ _ Subtype.val_injective, ?_⟩
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨m,y,hy⟩ := BDRPlus.approx x n
    obtain ⟨z,hz⟩ := ((InvertP.isUnit_p p R).pow m).dvd (a := algebraMap _ _ (r y))
    refine ⟨z, (hp.pow m).mul_left_cancel ?_⟩
    have h := (k _).mpr hy
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_natCast, ← hb, hz, map_mul,
      map_pow, map_natCast] at h
    exact h.symm
  let e := RingEquiv.ofBijective b bi
  refine ⟨{
    R := R
    r := r
    surj_r := i.rangeRestrict_surjective
    ker_r := fun x => ?_
    f := e.symm.toRingHom.comp q
    surj_f := e.symm.surjective.comp Ideal.Quotient.mk_surjective
    ker_f := fun x => (map_eq_zero_iff _ e.symm.injective).trans (k x)
    f_algebraMap := fun x => e.symm_apply_eq.mpr (hb x).symm }⟩
  rw [← xi_pow_dvd, ← k]
  exact Subtype.ext_iff

variable {p : Nat.Primes} {n : ℕ} (P : Presentation p n)

abbrev J := InvertP p P.R

local instance : Algebra ℤ_[p] P.R := (P.r.comp (algebraMap _ _)).toAlgebra

lemma f_qp : ∀ x : ℚ_[p], P.f (algebraMap _ _ x) = algebraMap _ _ x := by
  refine commutes_qp p P.f (fun x => ?_)
  rw [IsScalarTower.algebraMap_apply _ (AInf p), P.f_algebraMap,
    IsScalarTower.algebraMap_apply _ P.R]
  rfl

lemma pair (p : Nat.Primes) (n : ℕ) : Pair (p : AInf p) (AInf.xi p 0 ^ n) :=
  (AInf.pair (AInf.red_xi_ne_zero p 0)).pow_right n

local instance : IsAdicComplete (Ideal.span {(p : P.R)}) P.R := by
  rw [← map_natCast P.r]
  exact (pair p n).isAdicComplete P.r P.surj_r P.ker_r

local instance : T2Space P.J := by
  refine InvertP.t2Space _ ?_
  rw [← map_natCast P.r]
  exact (pair p n).regular_quotient P.r P.surj_r P.ker_r

def i : AInf p →+* P.J := P.f.comp (algebraMap _ _)

lemma i_apply (x : AInf p) : P.i x = algebraMap _ _ (P.r x) :=
  P.f_algebraMap x

lemma ball (x : P.J) : ‖x‖ ≤ 1 ↔ ∃ y : AInf p, P.i y = x := by
  rw [InvertP.norm_le_one, P.surj_r.exists]
  simp only [i_apply]

lemma continuous_i : Continuous P.i := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, Metric.nhds_basis_closedBall.tendsto_right_iff]
  intro ε hε
  obtain ⟨m,hm⟩ := ((tendsto_rad_natCast p).eventually (ge_mem_nhds hε)).exists
  let I := (Ideal.span {(p : P.R)^m}).comap P.r
  have ho : IsOpen (I : Set (AInf p)) := by
    refine AInf.isOpen_of_red I (a := AInf.xi p 0 ^ n) ?_ ?_ (n := m) ?_
    · rw [map_pow]
      exact pow_ne_zero _ (AInf.red_xi_ne_zero _ _)
    · rw [Ideal.mem_comap, (P.ker_r _).mpr (dvd_refl _)]
      exact Ideal.zero_mem _
    · rw [Ideal.mem_comap, map_pow, map_natCast]
      exact Ideal.mem_span_singleton_self _
  filter_upwards [ho.mem_nhds I.zero_mem] with x hx
  rw [Metric.mem_closedBall, dist_zero_right, i_apply]
  exact (InvertP.norm_algebraMap_le_rad p (Ideal.mem_span_singleton.mp hx)).trans hm

lemma act_exists (g : Gp p) : ∃ a : P.J →+* P.J, ∀ x, a (P.f x) = P.f (g • x) := by
  let s := MulSemiringAction.toRingHom _ (BDRPlus p) g
  let b := P.f.comp s
  have h : RingHom.ker P.f ≤ RingHom.ker b := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, P.ker_f]
    have d := map_dvd s ((P.ker_f _).mp (RingHom.mem_ker.mp hx))
    rw [map_pow] at d
    refine (pow_dvd_pow_of_dvd ?_ _).trans d
    change _ ∣ g • algebraMap (AInf p) (BDRPlus p) _
    rw [smul_ainf]
    exact map_dvd _ (AInf.smul_xi_associated p g 0).dvd'
  exact ⟨P.f.liftOfSurjective P.surj_f ⟨b,h⟩,
    DFunLike.congr_fun (P.f.liftOfSurjective_comp P.surj_f ⟨b,h⟩)⟩

def act (g : Gp p) := (P.act_exists g).choose

lemma act_f (g : Gp p) (x) : P.act g (P.f x) = P.f (g • x) :=
  (P.act_exists g).choose_spec x

local instance : MulSemiringAction (Gp p) P.J where
  smul g := P.act g
  smul_zero g := map_zero (P.act g)
  smul_one g := map_one (P.act g)
  smul_mul g := map_mul (P.act g)
  smul_add g := map_add (P.act g)
  one_smul x := by
    obtain ⟨x,rfl⟩ := P.surj_f x
    exact (P.act_f 1 x).trans (by rw [one_smul])
  mul_smul g h x := by
    obtain ⟨x,rfl⟩ := P.surj_f x
    change P.act _ _ = P.act g (P.act h _)
    rw [act_f, act_f, act_f, mul_smul]

lemma smul_i (g : Gp p) (x : AInf p) : g • P.i x = P.i (g • x) := by
  change P.act _ (P.f _) = P.f _
  rw [P.act_f, smul_ainf]

lemma smul_smul (g : Gp p) (c : ℚ_[p]) (x : P.J) :
    g • c • x = c • g • x := by
  obtain ⟨x,rfl⟩ := P.surj_f x
  change P.act g _ = _ • P.act g _
  rw [Algebra.smul_def, Algebra.smul_def, ← P.f_qp, ← map_mul, P.act_f, P.act_f,
    ← map_mul, ← Algebra.smul_def, smul_comm, Algebra.smul_def]

local instance : NormedCommRing P.J := InvertP.normedCommRing p

lemma scale (x : P.J) : ∃ (c : ℚ_[p]) (y : AInf p), x = c • P.i y ∧ ‖x‖ = ‖c‖ := by
  by_cases hx : x = 0
  · exact ⟨0,0,by simp [hx],by simp [hx]⟩
  obtain ⟨c,hc⟩ := InvertP.norm_mem x
  have hp : 0 < ‖c‖ := hc ▸ norm_pos_iff.mpr hx
  obtain ⟨y,hy⟩ := (P.ball (c⁻¹ • x)).mp (by rw [norm_smul, hc, norm_inv, inv_mul_cancel₀ hp.ne'])
  exact ⟨c,y,by rw [hy, smul_inv_smul₀ (norm_pos_iff.mp hp)],hc⟩

lemma norm_le (g : Gp p) (x : P.J) : ‖g • x‖ ≤ ‖x‖ := by
  obtain ⟨c,y,h,hc⟩ := P.scale x
  rw [hc, h, P.smul_smul, P.smul_i, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((P.ball _).mpr ⟨_,rfl⟩)

local instance : IsIsometricSMul (Gp p) P.J := by
  refine ⟨fun g => Isometry.of_dist_eq fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact le_antisymm (P.norm_le g _) (by simpa using P.norm_le g⁻¹ (g • (x-y)))

lemma continuous_orbit (x : P.J) : Continuous (fun g : Gp p => g • x) := by
  obtain ⟨c,y,rfl,_⟩ := P.scale x
  simp only [P.smul_smul, P.smul_i]
  exact Continuous.const_smul (P.continuous_i.comp (continuous_id.smul continuous_const)) c

local instance : ContinuousSMul (Gp p) P.J where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h : Continuous (fun y : Gp p × P.J => y.1 • x.2) :=
      (P.continuous_orbit _).comp continuous_fst
    refine (h.tendsto x).congr_dist ?_
    simp only [dist_smul]
    simpa using ((continuous_const (y := x.2)).dist continuous_snd).tendsto x

include P in
lemma exists_model : Nonempty (JetModel p n) := by
  let := P.f.toAlgebra
  refine ⟨{
    J := P.J
    surj := P.surj_f
    eq_zero := fun x => ?_
    norm_scalar := fun x y => ?_
    unitBall := P.ball
    norm_mem := InvertP.norm_mem
    continuous_ainf := P.continuous_i
    algebraMap_smul := fun g x => (P.act_f g x).symm }⟩
  · rw [(t_associated_xi p).pow_pow.dvd_iff_dvd_left]
    exact P.ker_f x
  · change ‖P.f _ * y‖ = _
    rw [P.f_qp, ← Algebra.smul_def, norm_smul]

end Presentation

public theorem JetModel.nonempty_impl (p : Nat.Primes) (n : ℕ) :
    Nonempty (JetModel p n) :=
  Presentation.exists_model Classical.ofNonempty

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
