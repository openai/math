module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Equivariance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CoreArrow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DenseFixed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Generation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ScalarFixed
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Specializing to the semisimple orbit

`cyc:orbit`. Write W for `t.image σ`, the family of values on the
orbit (at a chosen point σ) of equivariant matrix-valued functions
which moreover respect the kernel of T. W contains arrows and
constant intertwiners, and is stable by tensor and composition.

Choose σ in normal form (diagonal spikes). Then even the symmetric
core W' (largest transpose and conjugate stable part) contains
fundamental arrows: interpolation on the cycle spectrum. Thus the
centralizer of W' lies in the twisted centralizer Z of that normal
form. The tensor generation lemma applies to W': any Z-fixed vector
therefore belongs to W' (hence lifts to an equivariant vector).

If T kills the lift, the vector must moreover vanish: its dagger
belongs to W, hence the squared norm can be computed by a scalar
equivariant killed by T. Scalar equivariants are constant, by linear
reductivity. This gives the reading map, and the isomorphism conclusion
when the scheme fiber is just the orbit is immediate from equivariance.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications Step
open scoped Matrix ComplexConjugate
universe u

variable {n : ℕ} {E : Type} {O : Coordinate n E} {θ : Equiv.Perm E}
  {s : D n E ℂ} {S : Cycles.{u} n E θ} {Φ : S.space []}

/-- Orbit products are semisimple. -/
@[expose] public def FiberSemisimple (θ : Equiv.Perm E) (s : D n E ℂ) : Prop :=
  ∀ i, ∃ (p : InvMat n ℂ), ∃ d, (p * around θ s i * p⁻¹).val = Matrix.diagonal d

private lemma spike_form [Finite E] (hs : FiberSemisimple θ s) :
    ∃ g c, (∀ i, ∃ d, (c i : InvMat n ℂ).val = Matrix.diagonal d) ∧ twist θ g s = spikes θ c := by
  choose p d h using hs
  let c i := p i * around θ s i * (p i)⁻¹
  obtain ⟨g,e⟩ := twist_of_around θ s (spikes θ c) p (fun i l => by
    rw [around_spikes,l]
    exact inv_mul_cancel_right ..)
  exact ⟨g,c,fun i => ⟨_,h i⟩,e⟩

variable {A : Word n E}

private lemma fixed_twist {v} (hv : v ∈ fixedSpace θ s A) (g : D n E ℂ) :
    rho A g * v ∈ fixedSpace θ (twist θ g s) A := by
  intro h e
  have p : twist θ (g⁻¹ * h * g) s = s := by
    funext i
    have w := congrArg (fun x => (g (θ i))⁻¹ * x * g i) (congrFun e i)
    simpa only [twist, Pi.mul_apply,Pi.inv_apply,mul_inv_rev,inv_inv,
      mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using w
  calc
    _ = rho A (h * g) * v := by rw [rho_mul,Matrix.mul_assoc]
    _ = rho A g * v := by
      conv_lhs => rw [show h * g = g * (g⁻¹ * h * g) from by
        rw [mul_assoc g⁻¹,mul_inv_cancel_left],rho_mul,Matrix.mul_assoc,hv _ p]

variable {z : D n E ℂ}
private def readAt (p : SameFiber O θ s z) (g) :=
  p.value.comp (O.move θ s g)

private lemma map_readAt (p : SameFiber O θ s z) (g) :
    mapD (readAt p g).toRingHom (O.point θ s) = twist θ g z := by
  have e : (readAt p g).comp (O.specialize θ s) = O.eval (twist θ g z) := by
    ext a
    change O.eval z (changeArg O θ g⁻¹ a) = _
    rw [eval_changeArg,inv_inv]
    rfl
  rw [← O.eval_x (twist θ g z),← e]
  rfl

private lemma readAt_vec (p : SameFiber O θ s z) {v : Vec A _} (hv : Equivariant O θ s v) (g) :
    v.map (readAt p g) = rho A g * v.map p.value := by
  change (v.map (O.move θ s g)).map p.value = _
  rw [(equivariantVec_iff ..).mp hv, Matrix.map_mul,map_extend,extend_self]

private lemma cancel_read {u v : Vec A ℂ} (g : D n E ℂ)
    (e : rho A g * u = rho A g * v) : u = v := by
  have := congrArg (fun x : Vec A ℂ => rho A g⁻¹ * x) e
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← rho_mul,inv_mul_cancel,rho_one,
    Matrix.one_mul, Matrix.one_mul] at this

variable [NeZero n] [Finite E] (t : States S Φ (O.point θ s))

private lemma core_contains (p : SameFiber O θ s z) {g c} (hc : ∀ i, ∃ d, (c i : InvMat n ℂ).val = Matrix.diagonal d)
    (h : twist θ g z = spikes θ c) {v} (hv : v ∈ fixedSpace θ z A) :
    rho A g * v ∈ coreMaps (t.image (readAt p g)) [] A := by
  have mem i : arrow θ [thin n i true] (twist θ g z) ∈ coreMaps (t.image (readAt p g)) _ _ := by
    rw [h]
    refine core_arrow (t.envelops_image _) _ hc (fun j => ?_) i
    rw [← h, ← map_readAt p]
    exact t.arrow_image _
  apply mem_of_commutesCentralizer (t.envelops_image _).kit
  intro R _ _ x hx
  rw [rho_nil,Matrix.mul_one]
  apply fixedSpace_universal θ (twist θ g z) (fixed_twist hv g)
  refine twisted_fixed_of_commutes _ _ (fun i => ?_)
  have e := hx _ (mem i)
  rwa [map_arrow] at e

omit [Finite E] in
private lemma killed_scalar (hΦ : Φ ≠ 0) (f : Vec [] _) (he : Equivariant O θ s f)
    (hf : t.T [] f = 0) : f = 0 := by
  let a := f .empty .empty
  let z := O.value θ s a
  have k : a = algebraMap ℂ _ z :=
    O.constant θ s a (fun g => by
      have e := (equivariantVec_iff ..).mp he g
      rw [rho_nil,extend_one,Matrix.one_mul] at e
      exact Matrix.ext_iff.mpr e _ _)

  have eq : f = z • 1 := Matrix.ext fun i j => by
    rw [i.eq_empty,j.eq_empty,Matrix.smul_apply,Matrix.one_apply_eq,Algebra.smul_def,mul_one]
    exact k
  rw [eq,map_smul,t.T_one] at hf
  rw [eq,(smul_eq_zero.mp hf).resolve_right hΦ,zero_smul]

open scoped ComplexOrder in
public theorem States.readsOrbit (hΦ : Φ ≠ 0) (p : SameFiber O θ s z)
    (hs : FiberSemisimple θ z) : t.ReadsOrbit p := by
  obtain ⟨g,c,hc,h⟩ := spike_form hs
  apply t.readsOrbit_of
  · intro A v
    obtain ⟨f,hf,e⟩ := (core_contains t p hc h v.prop).1.1
    refine ⟨⟨f,hf.equi⟩,Subtype.ext ?_⟩
    change f.map p.value = _
    apply cancel_read g
    rw [← readAt_vec p hf.equi]
    exact e
  · intro A v hv k
    have k' := core_contains t p hc h (hv.value_fixed p)
    rw [← readAt_vec p hv] at k'
    obtain ⟨w,hw,e⟩ := k'.2.2
    change w.map (readAt p g) = (v.map _)ᴴ at e
    have z := killed_scalar t hΦ _ (hw.equi.mul hv) (hw.preserves _ k)
    apply cancel_read g
    rw [← readAt_vec p hv,Matrix.mul_zero]
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [← e, ← Matrix.map_mul,z]
    exact Matrix.map_zero _ (map_zero _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
