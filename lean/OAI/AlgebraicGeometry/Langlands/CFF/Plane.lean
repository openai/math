module

public import OAI.AlgebraicGeometry.Langlands.CFF.Sep
public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Plane model for a function field -/

@[expose] public section

noncomputable section
open IntermediateField Set Polynomial

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem plane_nat {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (t u : A) (p : R[X][X]) :
    aevalAeval (f t) (f u) p = f (aevalAeval t u p) := by
  suffices aevalAeval (f t) (f u) = f.comp (aevalAeval t u) by rw [this]; rfl
  ext <;> simp

open scoped Algebra

private theorem integral_poly {A : Type*} [CommRing A] [Algebra k A] (t : A)
    (hf : Module.Finite k[t] A) :
    letI := (aeval (R := k) t).toAlgebra
    Module.Finite k[X] A := by
  let := (aeval (R := k) t).toAlgebra
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  let f := aeval (R := k) t
  let := f.rangeRestrict.toAlgebra
  have : IsScalarTower k[X] f.range A := .of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite k[X] f.range := .of_surjective (Algebra.linearMap k[X] f.range)
    f.rangeRestrict_surjective
  exact Module.Finite.trans f.range _

private theorem frac (t : F)
    [h : letI := (aeval (R := k) t).toAlgebra; Module.IsTorsionFree k[X] F] :
    let a : k⟮t⟯ := ⟨_,mem_adjoin_simple_self k t⟩
    letI := (aeval (R := k) a).toAlgebra
    IsFractionRing k[X] k⟮t⟯ := by
  let L := k⟮(t:F)⟯
  let := (aeval (R := k) (t:F)).toAlgebra
  let a : L := ⟨_,mem_adjoin_simple_self k (t:F)⟩
  let := (aeval (R := k) a).toAlgebra
  let e := aeval_algHom_apply L.val a
  have : IsScalarTower k[X] L F := .of_algebraMap_eq e
  have j : Function.Injective (aeval (R := k) (L.val a)) :=
    Module.isTorsionFree_iff_algebraMap_injective.mp h
  have : FaithfulSMul k[X] L := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun x y hh => j ((e x).trans ((congrArg L.val hh).trans (e y).symm)))
  have : IsFractionRing k[X] L := .of_field _ _ fun z => by
    obtain ⟨r,s,h⟩ := (mem_adjoin_simple_iff k _).mp z.2
    refine ⟨r,s,Subtype.ext ?_⟩
    rw [h]
    exact congrArg₂ (· / ·) (e r) (e s)
  exact this

private theorem plane_poly {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L] [Algebra R F] [Algebra L F]
    [IsScalarTower R L F] [Module.IsTorsionFree R F] [Algebra.IsSeparable L F]
    {u : F} (hi : IsIntegral R u) :
    ∃ p : R[X], p.Monic ∧ 0 < p.natDegree ∧ aeval u p = 0 ∧ aeval u (derivative p) ≠ 0 ∧
      ∀ q, aeval u q = 0 → p ∣ q := by
  refine ⟨_,minpoly.monic hi,minpoly.natDegree_pos hi,minpoly.aeval _ _,?_,
    fun q => minpoly.isIntegrallyClosed_dvd hi⟩
  have h : (minpoly L (u:F)).Separable := Algebra.IsSeparable.isSeparable _ _
  have hh := h.aeval_derivative_ne_zero (minpoly.aeval L u)
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' L hi, derivative_map,
    aeval_map_algebraMap] at hh

private theorem plane_monic (A : Subalgebra k F) (t u : A) (hf : Module.Finite k[t] A)
    (ht : Transcendental k (t : F)) (hs : Algebra.IsSeparable k⟮(t : F)⟯ F) :
    ∃ p : k[X][X], p.Monic ∧ 0 < p.natDegree ∧
      aevalAeval (t:F) (u:F) p = 0 ∧ aevalAeval (t:F) (u:F) (derivative p) ≠ 0 ∧
      ∀ q, aevalAeval (t:F) (u:F) q = 0 → p ∣ q := by
  let L := k⟮(t:F)⟯
  let := (aeval (R := k) (t:F)).toAlgebra
  let := (aeval (R := k) t).toAlgebra
  have := integral_poly t hf
  have : IsScalarTower k[X] A F :=
    .of_algebraMap_eq fun q => aeval_algHom_apply A.val t q
  have hi : IsIntegral k[X] (u:F) := (IsIntegral.of_finite k[X] u).map (IsScalarTower.toAlgHom k[X] A F)
  have hj : Module.IsTorsionFree k[X] F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((injective_iff_map_eq_zero _).mpr (fun x h => Classical.byContradiction fun hh => ht ⟨x,hh,h⟩))
  let a : L := ⟨_,mem_adjoin_simple_self k (t:F)⟩
  let := (aeval (R := k) a).toAlgebra
  let e := aeval_algHom_apply L.val a
  have : IsScalarTower k[X] L F := .of_algebraMap_eq e
  have : IsFractionRing k[X] L := frac (t:F)
  have eq : (aevalAeval (R := k) (t:F) (u:F)).toRingHom =
      (aeval (R := k[X]) (u:F)).toRingHom :=
    ringHom_ext (fun p => by simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aevalAeval_C, aeval_C]; rfl) (by simp)
  have eq' : ∀ p, aevalAeval (R := k) (t:F) (u:F) p = aeval (u:F) p :=
    fun p => DFunLike.congr_fun eq p
  simp_rw [eq']
  exact plane_poly L hi

structure Plane (S : Finset (Place k F)) where
  nonempty : S.Nonempty
  t : affine (S : Set (Place k F))
  u : affine (S : Set (Place k F))
  poles (w) : w ∈ S ↔ (t : F) ∉ w.ring
  tr : Transcendental k (t : F)
  eqn : k[X][X]
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  root : aevalAeval t u eqn = 0
  divides {q} : aevalAeval t u q = 0 → eqn ∣ q
  denom : k[X]
  ne_zero : denom ≠ 0
  dvd : aevalAeval t u (derivative eqn) ∣ aeval t denom
  rep (x) : ∃ q : k[X][X], aeval t denom * x = aevalAeval t u q

section
variable [Curve k F] [IsAlgClosed k]

private theorem plane_denom (A : Subalgebra k F) (t u : A) (hf : Module.Finite k[t] A)
    (h : adjoin k {(t:F),(u:F)} = ⊤) (d : A) (hd : (d:F) ≠ 0) :
    ∃ p : k[X], p ≠ 0 ∧ d ∣ aeval t p ∧
      ∀ x, ∃ q : k[X][X], aeval t p * x = aevalAeval t u q := by
  let B := (aevalAeval (R := k) (t:F) (u:F)).range
  have bt : (t:F) ∈ B := ⟨_,aevalAeval_X ..⟩
  have he : adjoin k (B : Set F) = ⊤ :=
    top_unique (h.ge.trans (adjoin.mono _ _ _ (insert_subset bt
      (singleton_subset_iff.mpr ⟨_,aevalAeval_Y ..⟩))))
  obtain ⟨p,hp,hpa⟩ := common_denom A B t bt he hf
  obtain ⟨l,hl,q,hq⟩ := exists_denom bt (x := (d:F)⁻¹) (by rw [he]; trivial)
  refine ⟨p*l,mul_ne_zero hp hl,?_,?_⟩
  · rw [map_mul]; apply dvd_mul_of_dvd_right
    refine ⟨aevalAeval t u q, (show Function.Injective A.val from Subtype.val_injective) ?_⟩
    rw [map_mul, ← aeval_algHom_apply, ← plane_nat]
    change _ = (d:F) * aevalAeval (t:F) (u:F) q
    change aevalAeval (t:F) (u:F) q = _ at hq
    rw [hq, mul_left_comm, mul_inv_cancel₀ hd, mul_one]; rfl
  · intro x
    obtain ⟨r,hr⟩ := hpa (aeval t l * x)
    refine ⟨r, (show Function.Injective A.val from Subtype.val_injective) ?_⟩
    rw [map_mul (aeval t), mul_assoc, map_mul, ← aeval_algHom_apply, ← plane_nat]
    exact hr.symm

variable (k F) in
theorem exists_plane : ∃ S : Finset (Place k F), Nonempty (Plane S) := by
  obtain ⟨x, hx, hs⟩ := exists_sep k F
  let S := (Place.finite_value hx none).toFinset
  have hp (w) : w ∈ S ↔ x ∉ w.ring := Set.Finite.mem_toFinset _ |>.trans w.value_none
  obtain ⟨w,hw⟩ := Place.exists_pole hx
  have hn : S.Nonempty := ⟨w,(hp w).mpr hw⟩
  let A := affine (S : Set (Place k F))
  let t : A := ⟨x,mem_affine.mpr (fun v hv => not_not.mp ((hp v).not.mp hv))⟩
  have hf := finite_affine t (fun e => hw ((show x = 0 from congrArg Subtype.val e) ▸ w.ring.zero_mem))
    (fun v hv => not_le.mp (v.mem.not.mp ((hp v).mp hv)))
  have := fraction_affine hn.to_set
  obtain ⟨y,hy,he⟩ := exists_primitive hx t.2 hs
  let u : A := ⟨y,hy⟩
  obtain ⟨p,pm,pd,pr,pn,pv⟩ := plane_monic A t u hf hx hs
  have e := plane_nat A.val t u
  obtain ⟨d,hd,dd,rep⟩ := plane_denom A t u hf he _ (e (derivative p) ▸ pn)
  refine ⟨S,⟨hn,t,u,hp,hx,p,pm,pd,Subtype.ext ((e p).symm.trans pr),
    fun {q} h => pv q ((e q).trans (by rw [h,map_zero])),d,hd,dd,rep⟩⟩

end

private theorem conductor {B A R : Type*} [CommRing B] [CommRing A] [CommRing R]
    [Algebra k B] [Algebra k A] [Algebra k R] (f : B →ₐ[k] A) (g : B →ₐ[k] R)
    (h : ∀ b, f b = 0 → g b = 0) (d : B) (hd : IsUnit (g d))
    (hs : ∀ a, ∃ b, f d * a = f b) :
    ∃ e : A →ₐ[k] R, ∀ b, e (f b) = g b := by
  have rel {b c} (hh : f b = f c) : g b = g c := sub_eq_zero.mp
    ((map_sub ..).symm.trans (h _ (by rw [map_sub,hh,sub_self])))
  choose b hb using hs
  obtain ⟨u,hu⟩ := hd.exists_right_inv
  let e a := g (b a) * u
  have ee c : e (f c) = g c := by
    unfold e
    rw [rel (c := c*d) (by rw [← hb,map_mul,mul_comm]),map_mul,mul_assoc,hu,mul_one]
  refine ⟨{
    toFun := e, map_one' := by simpa using ee 1, map_zero' := by simpa using ee 0
    map_add' := ?_, map_mul' := ?_, commutes' := fun a => by simpa using ee (algebraMap k B a)
    }, ee⟩
  · intro x y
    unfold e
    have he : f (b x * b y) = f (b (x*y) * d) := by
      rw [map_mul,map_mul, ← hb, ← hb, ← hb]
      ac_rfl
    rw [mul_mul_mul_comm, ← map_mul, rel he, map_mul,mul_assoc, ← mul_assoc (g d), hu, one_mul]
  · intro x y
    unfold e
    rw [← add_mul, ← map_add, rel (b := b (x+y)) (c := b x + b y) (by rw [map_add, ← hb, ← hb, ← hb, mul_add])]

variable {S : Finset (Place k F)} (P : Plane S) {R : Type*} [CommRing R] [Algebra k R]

theorem Plane.lift {x y : R} (h : aevalAeval x y P.eqn = 0) (hd : IsUnit (aeval x P.denom)) :
    ∃ e : _ →ₐ[k] R, e P.t = x ∧ e P.u = y := by
  obtain ⟨e,he⟩ := conductor (aevalAeval P.t P.u) (aevalAeval x y)
    (fun _ hh => zero_dvd_iff.mp (h ▸ map_dvd _ (P.divides hh)))
    (C P.denom) (by rwa [aevalAeval_C]) (by rw [aevalAeval_C]; exact P.rep)
  exact ⟨e,by simpa using he (C X),by simpa using he X⟩

theorem Plane.unique {f g : affine (S : Set (Place k F)) →ₐ[k] R}
    (hd : IsUnit (aeval (f P.t) P.denom)) (ht : f P.t = g P.t) (hu : f P.u = g P.u) : f = g := by
  ext x
  obtain ⟨p,hp⟩ := P.rep x
  apply hd.mul_left_cancel
  conv_rhs => rw [ht]
  rw [aeval_algHom_apply, aeval_algHom_apply, ← map_mul, ← map_mul, hp, ← plane_nat,
    ← plane_nat, ht,hu]

end OAI.AlgebraicGeometry.Langlands.CFF
