module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Semistable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Induced
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Taste of inertia

The condition `Plain`, its relation to semistability, and two consequences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Bearings

open Common Polynomial
open scoped ComplexConjugate

variable (A : AV ℚ) (q : Nat.Primes)

attribute [local instance] padicComplex acAlg

abbrev ell := auxPrime (ratPlace q)
abbrev V := A.VpC (ell q)
abbrev rep : Representation ℂ (GalAbs ℚ) (V A q) := A.ρVC (ell q)
abbrev inert := inertiaSpace (rep A q) (ratPlace q).inertia

/-- Inertia acts trivially modulo the fixed part. In particular, the Weil part
at q is unramified. -/
def Plain := ∀ g ∈ (ratPlace q).inertia, ∀ x, rep A q g x - x ∈ inert A q

lemma Semistable.plain (h : Semistable A q) : Plain A q :=
  fun _ hg => h.monoC (auxPrime_ne (ratPlace q)) hg

def fro := rep A q ((ratPlace q).frob true)

def phase (z : ℂ) : ℂ := z / ‖z‖

variable {q}

def H (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ x : ZMod q, χ x * ZMod.stdAddChar (-x)

/-- Inertia acts nontrivially on each twisted unramified line, so the
monodromy correction is 1. -/
def Ram (χ : DirichletCharacter ℂ q) := ∃ g ∈ (ratPlace q).inertia, χ.geo g ≠ 1

variable (q)

lemma dim : Module.finrank ℂ (V A q) = 2 * A.dim := A.finrank_VpC _

lemma inert_degree :
    (A.euler (ratPlace q)).natDegree = Module.finrank ℂ (inert A q) := by
  change (frobPoly true (rep A q) _).natDegree = _
  rw [frobPoly_eq,LinearMap.charpoly_natDegree]

lemma plain_of_degree (h : (A.euler (ratPlace q)).natDegree = 2 * A.dim) : Plain A q := by
  rw [inert_degree, ←dim A q] at h
  intro g hg x
  rw [Submodule.eq_top_of_finrank_eq h]
  trivial

lemma Plain.inert_nonzero {A q} (h : Plain A q) (pos : 0 < A.dim) :
    ∃ x ∈ inert A q, x ≠ 0 := by
  by_contra! hh
  have : Nontrivial (V A q) :=
    Module.finrank_pos_iff.mp (by rw [dim]; omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : V A q)
  exact hx (hh x fun g => sub_eq_zero.mp (hh _ (h g g.property x)))

lemma Plain.degree_pos {A q} (h : Plain A q) (pos : 0 < A.dim) :
    0 < (A.euler (ratPlace q)).natDegree := by
  obtain ⟨x,hx,nx⟩ := h.inert_nonzero pos
  rw [inert_degree, Module.finrank_pos_iff]
  exact ⟨⟨⟨x,hx⟩,0, fun e => nx (congrArg Subtype.val e)⟩⟩

variable {q} {χ : DirichletCharacter ℂ q}

lemma primitive (h : χ ≠ 1) : χ.IsPrimitive :=
  ((Nat.dvd_prime q.2).mp χ.conductor_dvd_level).resolve_left
    (fun e => h (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr e))

lemma ram_iff : Ram χ ↔ χ ≠ 1 := by
  refine ⟨?_, fun h => χ.exists_geo_inertia_ne_one _ (primitive h) dvd_rfl⟩
  rintro ⟨g,-,ne⟩ rfl
  exact ne (MulChar.one_apply_coe _)

lemma minus (χ : DirichletCharacter ℂ q) : H χ = χ (-1) * G χ := by
  rw [H,G,gaussSum,Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun x => ?_).symm
  simp [←mul_assoc, ←map_mul]

variable (q)

lemma full : LinearMap.det (-(fro A q)) = ((q.val : ℂ)^A.dim)⁻¹ := by
  have d : LinearMap.det (fro A q) = _ :=
    determinant_geo A (auxPrime_ne (ratPlace q))
  rw [← neg_one_smul ℂ, LinearMap.det_smul, dim,pow_mul,neg_one_sq,one_pow,one_mul,d]

def sign := phase ((A.euler (ratPlace q)).coeff 0)

lemma sign_angle : ang (sign A q) = 0 := by
  have h : conj (sign A q) = sign A q := by
    have c := congrArg (·.coeff 0) (A.eulerCompatible.isReal (ratPlace q))
    rw [coeff_map] at c
    rw [sign,phase,map_div₀,c,Complex.conj_ofReal]
  rw [← Complex.conj_eq_iff_re.mp h, ang_real]

end BSD.P8.Bearings

/-!
# Two inertia consequences

* Inertia eigenvalues on trace kernels.
* Euler factors of primitive twists (cf. Quintic twist calculation).
-/

namespace BSD.P8.Bearings

open Common _root_.Representation Representation
open scoped RepNotation

attribute [local instance] acAlg padicComplex

variable {q : Nat.Primes} {A : AV ℚ}

lemma Plain.eigen {q A} (h : Plain A q) {g} (hg : g ∈ (ratPlace q).inertia)
    {z : ℂ} (nz : z ≠ 1) {y} (e : rep A q g y = z • y) : y = 0 := by
  have mem : (z - 1) • y ∈ inert A q := by rw [sub_smul,one_smul,←e]; exact h g hg y
  have ymem := (Submodule.smul_mem_iff _ (sub_ne_zero.mpr nz)).mp mem
  have fixed : rep A q g y = y := ymem ⟨g,hg⟩
  exact (smul_eq_zero.mp (show (z-1) • y = 0 by rw [sub_smul,one_smul,←e,fixed,sub_self])).resolve_left
    (sub_ne_zero.mpr nz)

open scoped TensorProduct

private lemma in_regular {G : Type} [Group G] [Finite G] (η : G →* ℂ) :
    ∃ y, y ≠ 0 ∧ ∀ g, leftRegular ℂ G g y = η g • y := by
  let y : MonoidAlgebra ℂ G := ⟨Finsupp.equivFunOnFinite.symm fun g => η g⁻¹⟩
  have e g : y.coeff g = η g⁻¹ := by simp [y]
  refine ⟨y,fun h => ?_,fun g => ?_⟩
  · simpa [h] using e 1
  ext a
  simp [leftRegular,coeff_ofMulAction,e,mul_comm]

private lemma eigen_aux {G V X Y : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G X} {τ : Representation ℂ G Y}
    (e : ρ.tprod σ ≃ᵣ τ.prod ρ) {g : G} {c : ℂ} {x y}
    (nx : x ≠ 0) (ny : y ≠ 0) (hx : ρ g x = x) (hy : σ g y = c • y)
    (h : ∀ s, ρ g s = c • s → s = 0) :
    ∃ z, z ≠ 0 ∧ τ g z = c • z := by
  let z := e (x ⊗ₜ[ℂ] y)
  have ez : (τ.prod ρ) g z = c • z := by
    unfold z
    rw [←e.comm,Representation.tprod_apply,TensorProduct.map_tmul,hx,hy,
      TensorProduct.tmul_smul,map_smul]
  have snd : z.2 = 0 := h _ (congrArg Prod.snd ez)
  refine ⟨z.1, fun h' => ?_, congrArg Prod.fst ez⟩
  have t : x ⊗ₜ[ℂ] y = 0 :=
    (map_eq_zero_iff e e.toLinearEquiv.injective).mp (Prod.ext h' snd)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ ny
  apply_fun TensorProduct.map LinearMap.id f at t
  rw [TensorProduct.map_tmul,hf,map_zero] at t
  apply_fun TensorProduct.rid ℂ _ at t
  rw [TensorProduct.rid_tmul,map_zero,one_smul] at t
  exact nx t

namespace Dial

variable {m : ℕ} [NeZero m] {D : Dial q m}
  {F : Type} [Field F] [NumberField F] [Algebra ℚ F] [IsGalois ℚ F]
  {i : F →ₐ[ℚ] AlgebraicClosure ℚ}

theorem trace_eigen (c : D.Cut i) (h : Plain A q) (pos : 0 < A.dim) :
    ∃ g ∈ (ratPlace q).inertia, IsPrimitiveRoot (D.ψ.geo g) m ∧
      ∃ z, z ≠ 0 ∧ rep (A.traceKernel F) q g z = D.ψ.geo g • z := by
  obtain ⟨g,hg,p⟩ := D.inertial_primitive
  refine ⟨g,hg,p,?_⟩
  obtain ⟨x,hx,nx⟩ := h.inert_nonzero pos
  obtain ⟨η,-,lift⟩ := D.descend c
  obtain ⟨y,ny,hy⟩ := in_regular η
  obtain ⟨r⟩ := Rational.equiv_regular A i (ell q)
  obtain ⟨_,s⟩ := A.traceKernel_isogenous F
  let R := (leftRegular ℂ Gal(F/ℚ)).pull (GalAbs.quotient i).toMonoidHom
  let e : (rep A q).tprod R ≃ᵣ (rep (A.traceKernel F) q).prod (rep A q) :=
    r.trans ((s.equivVpC (ell q)).symm.trans (GS.prodVpC _ _ _))
  exact eigen_aux e nx ny (hx ⟨g,hg⟩) (by rw [lift]; exact hy _)
    (fun _ => h.eigen hg (p.ne_one (by have := D.large; omega)))

theorem not_semi (c : D.Cut i) (h : Plain A q) (pos : 0 < A.dim) :
    ¬ Semistable (A.traceKernel F) q := by
  obtain ⟨g,hg,p,z,nz,e⟩ := trace_eigen c h pos
  exact fun s => nz (s.plain.eigen hg (p.ne_one (by have := D.large; omega)) e)

end Dial

variable {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (p : Nat.Primes)

lemma factor_rep (A : AV ℚ) : twisted A χ (ratPlace p) =
    frobPoly true ((rep A p).twist χ.geo) (ratPlace p) := by
  rw [twisted,A.twistEuler_one_eq_frobPoly (open_ker _) _ (ell p) (auxPrime_ne _)]
  obtain ⟨_,e⟩ := A.isogenous_dual
  exact frobPoly_equiv true ((tprodLine _ _).trans ((e.equivVpC _).symm.twistEquiv _)) _

lemma vanish (hp : Plain A p) (hr : p.val ∣ χ.conductor) :
    inertiaSpace ((rep A p).twist χ.geo) (ratPlace p).inertia = ⊥ := by
  obtain ⟨g,hg,ne⟩ : ∃ g ∈ (ratPlace p).inertia, χ.geo g ≠ 1 := by
    by_contra! h
    exact (χ.geo_inertia_iff _).mp h hr
  refine le_bot_iff.mp fun y hy => hp.eigen hg (z := (χ.geo g)⁻¹) ?_ ?_
  · exact fun e : (χ.geo g)⁻¹ = 1 => ne (inv_eq_one.mp e)
  · exact (eq_inv_smul_iff₀ (IsUnit.ne_zero ((Group.isUnit g).map χ.geo))).mpr (hy ⟨g,hg⟩)

lemma omit_factor (hp : Plain A p) (hr : p.val ∣ χ.conductor) :
    twisted A χ (ratPlace p) = 1 := by
  rw [factor_rep]
  apply (frobPoly_monic ..).natDegree_eq_zero.mp
  rw [frobPoly_eq,LinearMap.charpoly_natDegree,vanish χ p hp hr,finrank_bot]

open Polynomial

section substitution

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private lemma revMatrix {n : Type} [DecidableEq n] [Fintype n] (A : Matrix n n ℂ) (x : ℂ) :
    A.charpoly.reverse.eval x = (1-x • A).det := by
  rw [Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  rw [map_sub,map_one]
  congr 1
  ext
  simp
  exact mul_comm ..

private lemma rev (u : Module.End ℂ W) (c x : ℂ) :
    (c • u).charpoly.reverse.eval x = u.charpoly.reverse.eval (c*x) := by
  let b := Module.finBasis ℂ W
  rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix u b]
  rw [map_smul, revMatrix, revMatrix, smul_smul, mul_comm x]

variable (v : FPlace ℚ)
    (ρ σ : Representation ℂ (GalAbs ℚ) W)

private lemma unram (hn : ¬ v.p.val ∣ n)
    (h : ∀ g w, σ g w = χ.geo g • ρ g w) (x : ℂ) :
    (frobPoly true σ v).reverse.eval x =
      (frobPoly true ρ v).reverse.eval (χ v.p.val * x) := by
  have hi : inertiaSpace σ v.inertia = inertiaSpace ρ v.inertia := by
    ext w
    change (∀ g : v.inertia, σ g.val w = w) ↔ (∀ g : v.inertia, ρ g.val w = w)
    simp only [h, fun g : v.inertia => χ.geo_inertia v hn g.property, one_smul]
  let e := LinearEquiv.ofEq _ _ hi
  have f : e.conj (frobOp true σ v) = χ v.p.val • frobOp true ρ v := by
    ext w
    change σ v.arithFrob⁻¹ w = χ v.p.val • ρ v.arithFrob⁻¹ w
    rw [h, χ.geo_geomFrob v hn]
  rw [frobPoly_eq,frobPoly_eq,← e.charpoly_conj,f,rev]

end substitution

lemma rev_twist (hp : χ.IsPrimitive) (h : p.val ∣ n → Plain A p) (x : ℂ) :
    (twisted A χ (ratPlace p)).reverse.eval x =
      (A.euler (ratPlace p)).reverse.eval (χ p.val * x) := by
  by_cases d : p.val ∣ n
  · have van : χ p.val = 0 := by
      refine χ.map_nonunit ?_
      rw [ZMod.isUnit_iff_coprime]
      exact p.property.coprime_iff_not_dvd.not.mpr (not_not.mpr d)
    have r : reverse (1 : ℂ[X]) = 1 := by rw [← C_1,reverse_C]
    rw [omit_factor χ p (h d) (by rw [hp];exact d),r,eval_one,van,zero_mul,
      ← coeff_zero_eq_eval_zero,coeff_zero_reverse,(A.eulerCompatible.good.monic _).leadingCoeff]
  · rw [factor_rep]
    exact unram χ (ratPlace p) (rep A p) _ d (fun _ _ => rfl) x

variable (E : EC ℚ)

private lemma factor (hp : χ.IsPrimitive) (h : p.val ∣ n → Plain E.toAV p) (s : ℂ) :
    (twisted E.toAV χ).D (ratPlace p) (s-1) =
      aeval (χ p.val / (p.val:ℂ)^s) (E.eulerPoly p) := by
  rw [Euler.D, rev_twist χ p hp h, aeval_def, ← eval_map, E.map_eulerPoly,
    eval_comp, eval_mul, eval_C, eval_X]
  congr 1
  change χ p.val * ((p.val:ℂ) ^ (-(s-1))) = _
  rw [neg_sub, Complex.cpow_sub _ _ (by exact_mod_cast p.property.ne_zero), Complex.cpow_one]
  ring

theorem hasSum_twist (hp : χ.IsPrimitive) (h : ∀ p : Nat.Primes, p.val ∣ n → Plain E.toAV p)
    (s : ℂ) (hs : 3/2 < s.re) :
    HasSum (fun m : ℕ => χ m * E.an m / (m:ℂ)^s) ((twisted E.toAV χ).L (s-1)) := by
  obtain ⟨x,hx,ex⟩ := E.euler_tw χ hs
  convert hx using 1
  refine HasProd.tprod_eq ?_
  exact HasProd.congr_fun ex (fun p => congrArg Inv.inv (factor χ p E hp (h p) s))

end BSD.P8.Bearings

end OAI.NumberTheory.BirchSwinnertonDyer
