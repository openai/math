module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.InvertP
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Etale.Field

/-!
# Construction of a de Rham model
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

/-! ### Principal completions -/

universe u

/-- Specification of the completion of a ring at a principal ideal. -/
structure Completion {R : Type u} [CommRing R] (t : R) where
  B : Type u
  [ring : CommRing B]
  i : R →+* B
  [complete : IsAdicComplete (Ideal.span {i t}) B]
  reflect (x : R) (n : ℕ) : i t ^ n ∣ i x ↔ t ^ n ∣ x
  approx (x : B) (n : ℕ) : ∃ y : R, i t ^ n ∣ x - i y

attribute [instance] Completion.ring Completion.complete

namespace Completion

variable {R : Type*} [CommRing R]
open AdicCompletion in
instance (t : R) : Nonempty (Completion t) := by
  let I := Ideal.span {t}
  have fg : I.FG := Submodule.fg_span_singleton _
  let i := algebraMap R (AdicCompletion I R)
  have hi : Ideal.map i I = Ideal.span {i t} := by
    rw [Ideal.map_span, Set.image_singleton]
  refine ⟨{
    B := AdicCompletion I R
    i := i
    complete := hi ▸ isAdicComplete_self I fg
    reflect := fun x n => ?_
    approx := fun x n => ?_ }⟩
  · rw [← map_pow]
    refine ⟨fun h => ?_, map_dvd i⟩
    have e y : evalₐ I n (i y) = Ideal.Quotient.mk (I^n) y := evalₐ_of ..
    have hd := map_dvd (evalₐ I n) h
    have z : Ideal.Quotient.mk (I^n) (t^n) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rwa [e, e, z, zero_dvd_iff, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd
  · induction n generalizing x with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (evalOneₐ I x)
      have d : i t ∣ x - i y := by
        rw [← Ideal.mem_span_singleton, ← hi, ← ker_evalOneₐ_eq_map I fg, RingHom.mem_ker]
        change evalOneₐ I (x - of I R y) = 0
        rw [map_sub, evalOneₐ_of, hy, sub_self]
      obtain ⟨z,hz⟩ := d
      obtain ⟨w,hw⟩ := ih z
      refine ⟨y + t*w, ?_⟩
      rw [map_add, map_mul, ← sub_sub, hz, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hw

variable {t : R} (C : Completion t) {S : Type*} [CommRing S]

lemma lift_pow (f : R →+* S) (n : ℕ) (hf : f t ^ n = 0) :
    ∃ g : C.B →+* S, ∀ x, g (C.i x) = f x := by
  let q := Ideal.Quotient.mk (Ideal.span {C.i t ^ n})
  let r := q.comp C.i
  have hr : Function.Surjective r := by
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,hy⟩ := C.approx x n
    exact ⟨y,(Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)).symm⟩
  have hk : RingHom.ker r ≤ RingHom.ker f := by
    intro x hx
    have hd : t ^ n ∣ x := (C.reflect x n).mp (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)))
    rw [RingHom.mem_ker, ← zero_dvd_iff, ← hf, ← map_pow]
    exact map_dvd f hd
  exact ⟨(r.liftOfSurjective hr ⟨f,hk⟩).comp q,
    DFunLike.congr_fun (r.liftOfSurjective_comp hr ⟨f,hk⟩)⟩

lemma hom_congr (f g : C.B →+* S) (h : ∀ x, f (C.i x) = g (C.i x)) (x : C.B) (n : ℕ) :
    f (C.i t) ^ n ∣ f x - g x := by
  obtain ⟨y,hy⟩ := C.approx x n
  rw [← sub_sub_sub_cancel_right (f x) (g x) (f (C.i y))]
  refine dvd_sub ?_ ?_
  · rw [← map_pow, ← map_sub]
    exact map_dvd f hy
  · rw [h, h, ← map_pow, ← map_sub]
    exact map_dvd g hy

lemma hom_ext_pow (f g : C.B →+* S) (h : ∀ x, f (C.i x) = g (C.i x))
    (n : ℕ) (hf : f (C.i t) ^ n = 0) : f = g := by
  refine RingHom.ext fun x => ?_
  rw [← sub_eq_zero, ← zero_dvd_iff, ← hf]
  exact C.hom_congr f g h x n

lemma hom_ext (f g : C.B →+* S) (h : ∀ x, f (C.i x) = g (C.i x))
    (s : S) [IsHausdorff (Ideal.span {s}) S] (hf : s ∣ f (C.i t)) : f = g :=
  RingHom.ext fun x => adic_eq s fun n =>
    (pow_dvd_pow_of_dvd hf _).trans (C.hom_congr f g h x n)

lemma lift (f : R →+* S) (s : S) [IsAdicComplete (Ideal.span {s}) S] (hf : s ∣ f t) :
    ∃ g : C.B →+* S, ∀ x, g (C.i x) = f x := by
  let I := Ideal.span {s}
  let q (n : ℕ) := Ideal.Quotient.mk (I ^ n)
  have z (n : ℕ) : ((q n).comp f) t ^ n = 0 := by
    rw [RingHom.comp_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd hf _
  choose g hg using fun n => C.lift_pow _ n (z n)
  have hc {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (g n) = g m := by
    refine (C.hom_ext_pow (g m) _ ?_ m (by rw [hg]; exact z m)).symm
    intro x
    rw [RingHom.comp_apply, hg, hg]
    rfl
  refine ⟨IsAdicComplete.liftRingHom I g hc, fun x => adic_eq s fun n => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq,
    IsAdicComplete.mk_liftRingHom, hg]
  rfl

open IsLocalRing in
lemma dvr (t : R) [IsAdicComplete (Ideal.span {t}) R]
    (hm : (Ideal.span {t}).IsMaximal) (ht : ∀ n : ℕ, t^n ≠ 0) :
    ∃ _ : IsDomain R, IsDiscreteValuationRing R := by
  have := isLocalRing_of_isAdicComplete_maximal (Ideal.span {t})
  have fact {x : R} (hx : x ≠ 0) : ∃ n : ℕ, Associated (t^n) x := by
    by_contra! h
    refine hx (adic_zero t fun n => ?_)
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨a, rfl⟩ := ih
      rw [pow_succ]
      refine mul_dvd_mul_left _ ?_
      by_contra ha
      rw [← Ideal.mem_span_singleton, eq_maximalIdeal hm, notMem_maximalIdeal] at ha
      exact h n ⟨ha.unit, rfl⟩
  have : NoZeroDivisors R := by
    refine ⟨fun {x y} h => ?_⟩
    by_contra! hn
    obtain ⟨m,hx⟩ := fact hn.1
    obtain ⟨n,hy⟩ := fact hn.2
    exact ht (m+n) (by rw [pow_add, (hx.mul_mul hy).eq_zero_iff, h])
  have := NoZeroDivisors.to_isDomain R
  exact ⟨this, .ofHasUnitMulPowIrreducibleFactorization
    ⟨t, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal t (by simpa using ht 1)
      (eq_maximalIdeal hm).symm, fact⟩⟩

end Completion

/-! ### Application to A_inf[1/p] -/

namespace Completion

abbrev A (p : Nat.Primes) := InvertP p (AInf p)

abbrev ξ (p : Nat.Primes) := AInf.xi p 0
abbrev ξ' (p : Nat.Primes) := algebraMap _ (A p) (ξ p)

variable {p : Nat.Primes} (C : Completion (ξ' p))

abbrev j : AInf p →+* C.B := C.i.comp (algebraMap _ (A p))

lemma isUnit_p : IsUnit (p : C.B) := by
  rw [← map_natCast C.i]
  exact (InvertP.isUnit_p ..).map _

lemma reflect_j (x : AInf p) (n : ℕ) :
    C.j (ξ p) ^ n ∣ C.j x ↔ ξ p ^ n ∣ x := by
  rw [j, RingHom.comp_apply, RingHom.comp_apply, C.reflect, ← map_pow]
  refine ⟨?_, map_dvd _⟩
  rintro ⟨y,hy⟩
  obtain ⟨m,a,ha⟩ := InvertP.clear p y
  have h := AInf.pair (AInf.red_xi_ne_zero p 0)
  refine (((h.pow_left m).pow_right n).cancel' x).mp ⟨a, InvertP.injective p h.regular ?_⟩
  rw [map_mul, map_mul, map_pow, map_natCast, hy, ← ha, mul_left_comm]

lemma approx_j (x : C.B) (n : ℕ) :
    ∃ (m : ℕ) (y : AInf p), C.j (ξ p) ^ n ∣ (p : C.B)^m * x - C.j y := by
  obtain ⟨z,hz⟩ := C.approx x n
  obtain ⟨m,y,hy⟩ := InvertP.clear p z
  refine ⟨m,y,?_⟩
  rw [j, RingHom.comp_apply, RingHom.comp_apply, ← hy, map_mul, map_pow, map_natCast,
    ← mul_sub]
  exact dvd_mul_of_dvd_right hz _

lemma j_injective : Function.Injective C.j := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let I := Ideal.span {(p : AInf p), AInf.z p}
  have hI : ξ p ∈ I :=
    Ideal.mem_of_dvd I (AInf.associated_xi_zero p).dvd'
      (I.sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  refine IsHausdorff.haus' (I := I) x fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, sub_zero]
  exact Ideal.mem_of_dvd _
    ((C.reflect_j x n).mp (by rw [hx]; exact dvd_zero _)) (Ideal.pow_mem_pow hI n)

lemma comp_eq {S : Type*} [CommRing S] {f g : C.B →+* S}
    (h : ∀ x, f (C.j x) = g (C.j x)) (y : A p) : f (C.i y) = g (C.i y) :=
  DFunLike.congr_fun (InvertP.ext p (f.comp C.i) (g.comp C.i) h) y

local instance : Algebra ℚ_[p] C.B := (C.i.comp (algebraMap _ (A p))).toAlgebra

lemma j_algebraMap (x : ℤ_[p]) :
    C.j (algebraMap _ _ x) = algebraMap _ C.B (algebraMap _ ℚ_[p] x) := by
  change C.i (algebraMap _ _ _) = C.i (algebraMap _ _ _)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

lemma act_exists (g : Gp p) :
    ∃ f : C.B →+* C.B, ∀ x, f (C.j x) = C.j (g • x) := by
  let r := InvertP.lift p (C.j.comp (MulSemiringAction.toRingHom _ _ g)) C.isUnit_p
  have hr (x : AInf p) : r (algebraMap _ _ x) = C.j (g • x) := InvertP.lift_algebraMap ..
  obtain ⟨f,hf⟩ := C.lift r (C.i (ξ' p)) (by
    rw [show r (ξ' p) = _ from hr (ξ p)]
    exact map_dvd C.j (AInf.smul_xi_associated p g 0).dvd')
  exact ⟨f, fun x => (hf _).trans (hr x)⟩

def act (g : Gp p) := (C.act_exists g).choose

lemma act_j (g : Gp p) (x : AInf p) :
    C.act g (C.j x) = C.j (g • x) :=
  (C.act_exists g).choose_spec x

lemma act_ext (g : Gp p) (f : C.B →+* C.B) (h : ∀ x, f (C.j x) = C.j (g • x)) :
    C.act g = f := by
  refine C.hom_ext _ _ (C.comp_eq fun x => by rw [C.act_j, h]) (C.i (ξ' p)) ?_
  change C.j (ξ p) ∣ C.act g (C.j (ξ p))
  rw [C.act_j]
  exact map_dvd _ (AInf.smul_xi_associated p g 0).dvd'

local instance : MulSemiringAction (Gp p) C.B where
  smul g := C.act g
  one_smul x := DFunLike.congr_fun (C.act_ext 1 (RingHom.id _) (by simp)) x
  mul_smul g h x := DFunLike.congr_fun (C.act_ext _ ((C.act g).comp (C.act h)) (by
    intro a; rw [RingHom.comp_apply, act_j, act_j, mul_smul])) x
  smul_zero g := map_zero (C.act g)
  smul_one g := map_one (C.act g)
  smul_add g := map_add (C.act g)
  smul_mul g := map_mul (C.act g)

def actAlg (g : Gp p) : C.B →ₐ[ℚ_[p]] C.B :=
  ⟨C.act g, fun x => DFunLike.congr_fun
    (qp_ext p ((C.act g).comp (algebraMap _ _)) _ (by
      intro a; rw [RingHom.comp_apply, ← j_algebraMap, act_j, AInf.smul_algebraMap])) x⟩

lemma unitCp : IsUnit (p : Cp p) := (Nat.cast_ne_zero.mpr p.2.ne_zero).isUnit

lemma θ_exists :
    ∃ f : C.B →ₐ[ℚ_[p]] Cp p, ∀ x, f (C.j x) = AInf.θ x := by
  let r := InvertP.lift p ((algebraMap (CpInt p) (Cp p)).comp AInf.θ) unitCp
  have hr (x : AInf p) : r (algebraMap _ _ x) = algebraMap _ _ (AInf.θ x) :=
    InvertP.lift_algebraMap ..
  obtain ⟨f,hf⟩ := C.lift_pow r 1 (by rw [pow_one, hr, AInf.θ_xi, map_zero])
  have e x : f (C.j x) = algebraMap _ _ (AInf.θ x) := (hf _).trans (hr x)
  refine ⟨⟨f,fun x => DFunLike.congr_fun (qp_ext p (f.comp (algebraMap _ _)) _ ?_) x⟩, e⟩
  intro a
  rw [RingHom.comp_apply, ← j_algebraMap, e, AInf.θ_algebraMap,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

def θ := C.θ_exists.choose

lemma θ_j (x : AInf p) : C.θ (C.j x) = AInf.θ x := C.θ_exists.choose_spec x

lemma θ_xi : C.θ (C.i (ξ' p)) = 0 := by
  change C.θ (C.j (ξ p)) = 0
  rw [θ_j, AInf.θ_xi]
  rfl

lemma smul_θ (g : Gp p) (x : C.B) : g • C.θ x = C.θ (g • x) := by
  refine DFunLike.congr_fun (C.hom_ext_pow
    ((MulSemiringAction.toRingHom _ _ g).comp C.θ.toRingHom)
    (C.θ.toRingHom.comp (C.act g)) (C.comp_eq ?_) 1 ?_) x
  · intro a
    change g • C.θ (C.j a) = C.θ (C.act g (C.j a))
    rw [act_j, θ_j, θ_j, AInf.θ_smul]
    rfl
  · rw [pow_one]
    change g • C.θ (C.i _) = 0
    rw [θ_xi, smul_zero]

lemma θ_surjective : Function.Surjective C.θ := by
  intro x
  have hp : ‖(p : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const x).norm
  obtain ⟨n,hn⟩ := (h.eventually (ge_mem_nhds (show ‖0 * x‖ < 1 by simp))).exists
  obtain ⟨y,hy⟩ := AInf.θ_surjective p ⟨(p : Cp p)^n * x, hn⟩
  obtain ⟨z,hz⟩ := (C.isUnit_p.pow n).dvd (a := C.j y)
  refine ⟨z, (unitCp.pow n).mul_left_cancel ?_⟩
  rw [← map_natCast C.θ, ← map_pow, ← map_mul, ← hz, θ_j, hy, map_pow, map_natCast]

lemma ker_θ : RingHom.ker C.θ = Ideal.span {C.i (ξ' p)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨m,y,hy⟩ := C.approx_j x 1
    rw [pow_one] at hy
    have hz : AInf.θ y = 0 := by
      have h := map_dvd C.θ hy
      rw [show C.θ (C.j (ξ p)) = 0 from C.θ_xi, zero_dvd_iff,
        map_sub, map_mul, hx, mul_zero, sub_eq_zero, θ_j] at h
      exact Subtype.ext h.symm
    rw [← (C.isUnit_p.pow m).dvd_mul_left]
    exact (dvd_iff_dvd_of_dvd_sub hy).mpr (map_dvd C.j ((AInf.θ_eq_zero _).mp hz))
  · rintro ⟨y,rfl⟩
    rw [map_mul, θ_xi, zero_mul]

lemma isMaximal : (Ideal.span {C.i (ξ' p)}).IsMaximal :=
  C.ker_θ ▸ RingHom.ker_isMaximal_of_surjective C.θ C.θ_surjective

lemma domain : ∃ _ : IsDomain C.B, IsDiscreteValuationRing C.B := by
  refine dvr (C.i (ξ' p)) C.isMaximal fun n => ?_
  change C.j (ξ p) ^ n ≠ 0
  rw [← map_pow, map_ne_zero_iff _ C.j_injective]
  exact pow_ne_zero n (AInf.xi_ne_zero p 0)

lemma coeff_exists :
    ∃ f : PadicAlgCl p →ₐ[ℚ_[p]] C.B,
      (∀ x, C.θ (f x) = algebraMap _ _ x) ∧
      ∀ (g : Gp p) x, g • f x = f (g x) := by
  have := Algebra.FormallyEtale.of_isSeparable ℚ_[p] (PadicAlgCl p)
  have : IsAdicComplete (RingHom.ker C.θ) C.B := by rw [C.ker_θ]; infer_instance
  let e := Ideal.quotientKerAlgEquivOfSurjective C.θ_surjective
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom _ (PadicAlgCl p) _))
  have h x : C.θ (f x) = algebraMap _ _ x :=
    e.eq_symm_apply.mp (DFunLike.congr_fun hf x)
  refine ⟨f,h,fun g x => ?_⟩
  suffices (C.actAlg g).comp f = f.comp g.toAlgHom from DFunLike.congr_fun this x
  refine Algebra.FormallyUnramified.ext_of_iInf (RingHom.ker C.θ) ?_ fun y => e.injective ?_
  · simpa only [smul_eq_mul, Ideal.mul_top] using IsHausdorff.iInf_pow_smul
      (inferInstance : IsHausdorff (RingHom.ker C.θ) C.B)
  · change C.θ (g • f y) = C.θ (f (g y))
    rw [← C.smul_θ, h, h, Cp.smul_algebraMap]

include C in
lemma exists_model : Nonempty (DRModel p) := by
  obtain ⟨_,_⟩ := C.domain
  have hm := IsLocalRing.eq_maximalIdeal C.isMaximal
  obtain ⟨f,hf,hg⟩ := C.coeff_exists
  let := f.toAlgebra
  let F := FractionRing C.B
  let := IsFractionRing.mulSemiringAction (Gp p) C.B F
  refine ⟨{
    F := F
    smul_algebraMap := fun g x => ?_
    P := { R := C.B, inj := IsFractionRing.injective _ _ }
    galP := inferInstanceAs (MulSemiringAction (Gp p) C.B)
    algP := f.toAlgebra
    tower := inferInstanceAs (IsScalarTower (PadicAlgCl p) C.B F)
    dvr := ‹IsDiscreteValuationRing C.B›
    frac := inferInstanceAs (IsFractionRing C.B F)
    complete := hm ▸ C.complete
    algebraMap_smul := fun g x => algebraMap.smul' g (show C.B from x) F
    i := C.j
    i_injective := C.j_injective
    smul_i := C.act_j
    i_algebraMap := fun x => ?_
    uniformizer_eq := hm
    xi_pow_dvd_i := fun n x => C.reflect_j x n
    approx := C.approx_j
    θ := ⟨C.θ.toRingHom, hf⟩
    θ_surjective := C.θ_surjective
    ker_θ := C.ker_θ.trans hm
    smul_θ := C.smul_θ
    norm_θ_i := fun x => by
      change ‖C.θ (C.j x)‖ ≤ 1
      rw [θ_j]
      exact (AInf.θ x).property
    θ_i_teich := fun x => by
      change C.θ (C.j _) = _
      rw [θ_j, AInf.θ_teich] }⟩
  · rw [IsScalarTower.algebraMap_apply _ C.B F,
      IsScalarTower.algebraMap_apply (PadicAlgCl p) C.B F, ← algebraMap.smul']
    exact congrArg _ (hg g x)
  · change C.j (algebraMap _ _ x) = f (algebraMap _ _ x)
    rw [j_algebraMap, IsScalarTower.algebraMap_apply _ ℚ_[p] (PadicAlgCl p), f.commutes]

end Completion

public theorem DRModel.nonempty_impl (p : Nat.Primes) : Nonempty (DRModel p) :=
  Completion.exists_model (Classical.ofNonempty)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
