module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Supertrace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.FrRaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-! Eigenvalues after base change. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

variable {K : Type} [Field K] [Algebra K ℂ]
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]

open Classical in
/-- Eigenvalues after extension to ℂ. Zero multiset if not finite-dimensional. -/
def evals (f : Module.End K A) : Multiset ℂ :=
  if _ : Module.Finite K A then (f.baseChange ℂ).charpoly.roots else 0

namespace evals

theorem eq [Module.Finite K A] (f : Module.End K A) :
    evals f = (f.baseChange ℂ).charpoly.roots := _root_.dite_eq_left ‹_›

theorem trace [Module.Finite K A] (f : Module.End K A) (n : ℕ) :
    algebraMap K ℂ (LinearMap.trace K A (f ^ n)) =
      ((evals f).map (· ^ n)).sum := by
  rw [← LinearMap.trace_baseChange,LinearMap.baseChange_pow,trace_pow,eq]

theorem pow (f : Module.End K A) (n : ℕ) :
    evals (f ^ n) = (evals f).map (· ^ n) := by
  by_cases h : Module.Finite K A
  · rw [eq,eq,LinearMap.baseChange_pow,roots_charpoly_pow]
  · simp [evals,h]

theorem subsingleton [Subsingleton A] (f : Module.End K A) : evals f = 0 := by
  apply eq_of_power_sums; intro n
  rw [← trace, show f^n = 0 from Subsingleton.elim ..]
  simp

theorem inter {f : Module.End K A} {g : Module.End K B}
    (e : A ≃ₗ[K] B) (h : ∀ x, e (f x) = g (e x)) : evals f = evals g := by
  by_cases hf : Module.Finite K A
  · have : Module.Finite K B := Module.Finite.equiv e
    apply eq_of_power_sums; intro n
    rw [← trace,← trace,DG.trace_inter e (g := g^n)]
    intro x
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,h,ih]; rfl
  · have : ¬ Module.Finite K B := fun _ => hf (Module.Finite.equiv e.symm)
    simp [evals,hf,this]

theorem mem_spec [Module.Finite K A] (f : Module.End K A) (z) :
    z ∈ evals f ↔ z ∈ spectrum ℂ (f.baseChange ℂ : Module.End ℂ _) := by
  rw [eq,Module.End.mem_spectrum_iff_isRoot_charpoly]
  exact Polynomial.mem_roots ((f.baseChange ℂ).charpoly_monic.ne_zero)

theorem zero_not_mem {f : Module.End K A} (h : Injective f) : 0 ∉ evals f := by
  by_cases t : Module.Finite K A
  · rw [mem_spec,spectrum.notMem_iff,map_zero,zero_sub]
    refine IsUnit.neg (a := f.baseChange ℂ) ?_
    rw [LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
    exact Module.Flat.lTensor_preserves_injective_linearMap f h
  · simp [evals,t]

end evals

variable {D : DG} [Module K D] [D.Linear K] [Module.Finite K D]
variable {f : Module.End K D}

theorem supertrace_pow (d : D.Graded D f) (n : ℕ) :
    algebraMap K ℂ (D.supertrace K (f ^ n)) =
      ∑ᶠ i, tw i (((evals (d.slice i)).map (· ^ n)).sum) := by
  have h : D.Graded D (f ^ n : Module.End K D) := by
    induction n with
    | zero => rw [pow_zero]; exact fun _ _ h => h
    | succ n ih => rw [pow_succ']; exact fun _ _ h => d (ih h)
  rw [DG.supertrace_slice h,map_finsum]
  · refine finsum_congr fun i => ?_
    have : Module.Finite K (D.slice i) := inferInstanceAs (Module.Finite K (D.sliceSubmodule K i))
    have eq : h.slice i = (d.slice i : Module.End K _) ^ n :=
      DFunLike.ext _ _ fun x => Subtype.ext (d.coe_slice_pow i n x).symm
    rw [map_tw,eq,evals.trace]
  · refine (D.finite_active K).subset fun i hi hv => hi ?_
    dsimp only
    have := hv.subsingleton
    rw [show h.slice i = 0 from Subsingleton.elim ..,map_zero,tw_zero]

theorem evals_support (d : D.Graded D f) :
    Set.Finite {i | evals (d.slice i) ≠ 0} :=
  (D.finite_active K).subset fun _ hi hv =>
    have := hv.subsingleton
    hi (evals.subsingleton _)

theorem sign_complex (i : ℤ) (z : ℂ) :
    tw i z = (-1 : ℂ)^i * z := by
  by_cases h : Even i
  · rw [h.neg_one_zpow]; simp [tw,h]
  · rw [(Int.not_even_iff_odd.mp h).neg_one_zpow]; simp [tw,h]

end BSD.Moon

namespace BSD.Moon.Box

open Plate CategoryTheory

variable {k L : Type} [Field k] [Finite k] [Field L] [Finite L]
variable (p : Nat.Primes) (x : (spec k).Pt) (A : Box (spec k))

/-- Geometric Frobenius. Also `vm` of `frEnd`, see `phi_eq`. -/
def phi : Module.End ℚ_[p] (V p x A) :=
  vgal p (Pin.onPt x) A (fr k)

theorem phi_gal (s : Pin k) :
    phi p s.pt A = vgal p s A (fr k) := by
  have g : A.gal (Pin.onPt s.pt) (fr k) = A.gal s (fr k) :=
    DFunLike.ext _ _ fun a =>
      (frEndRaw_apply A (Pin.onPt s.pt) a).symm.trans (frEndRaw_apply A s a)
  change Vdg.mh p (A.gal _ _).H = _
  rw [g]; rfl

theorem phi_bijective : Bijective (phi p x A) :=
  vfly_pin_bijective ..

theorem phi_graded : DG.Graded _ _ (phi p x A) :=
  vgal_graded p (Pin.onPt x) A (fr k)

theorem phi_pull (f : spec L ⟶ spec k) (y : (spec L).Pt)
    (n : ℕ) (h : Nat.card L = Nat.card k ^ n) :
    phi p y (pull f A) = phi p (f y) A ^ n := by
  obtain ⟨s,rfl⟩ := Pin.pt_surj y
  obtain ⟨j,hj⟩ := Pin.extends_ac ((algebraMap L (AlgebraicClosure L)).comp f.ring)
  rw [phi_gal,vgal_pull p A f j hj s _ _ (fr_map k L n h j),
    map_pow,← phi_gal]; rfl

/-- Frobenius on each grade. -/
def phiN (i : ℤ) : Module.End ℚ_[p] ((V p x A).slice i) :=
  (phi_graded p x A).slice i

@[simp] theorem coe_phiN (i a) : (phiN p x A i a : V p x A) = phi p x A a := rfl

theorem coe_phiN_pow (i n a) :
    ((phiN p x A i ^ (n : ℕ)) a : V p x A) = (phi p x A ^ n) a :=
  DG.Graded.coe_slice_pow ..

theorem phiN_bijective (i) : Bijective (phiN p x A i) :=
  DG.Graded.slice_bijective _ _ (phi_bijective ..)

theorem phiN_gal (s : Pin k) (i) :
    phiN p s.pt A i = vgalN p s A i (fr k) :=
  DFunLike.ext _ _ fun _ => Subtype.ext (DFunLike.congr_fun (phi_gal ..) _)

theorem phiN_pull (f : spec L ⟶ spec k) (y : (spec L).Pt) (i)
    (n : ℕ) (h : Nat.card L = Nat.card k ^ n) :
    phiN p y (pull f A) i = phiN p (f y) A i ^ n :=
  DFunLike.ext _ _ fun _ => Subtype.ext (by
    rw [coe_phiN, phi_pull p A f y n h]
    exact (coe_phiN_pow p (f y) A i n _).symm)

theorem phi_vunit :
    phi p x (U p _) (vunit p x) = vunit p x :=
  vgal_vunit ..

theorem phi_unit : phi p x (U p _) = 1 :=
  vgal_unit ..

variable [Algebra ℚ_[p] ℂ]

/-- Eigenvalues on grade i of the stalk realization after extension to ℂ.
Only intended for finite-dimensional slices. -/
def roots (i : ℤ) : Multiset ℂ := evals (phiN p x A i)

theorem roots_support (h : Cofin p (A.stalk x).H) :
    Set.Finite {i | roots p x A i ≠ 0} :=
  have := h.v_finite
  evals_support (phi_graded ..)

theorem roots_eq (h : Cofin p (A.stalk x).H) (i) :
    letI := h.v_slice_finite i
    roots p x A i = ((phiN p x A i).baseChange ℂ).charpoly.roots := by
  have := h.v_slice_finite i
  exact evals.eq _

theorem zero_not_mem_roots (i) : 0 ∉ roots p x A i :=
  evals.zero_not_mem (phiN_bijective p x A i).1

theorem roots_supertrace_pow (h : Cofin p (A.stalk x).H) (n : ℕ) :
    algebraMap ℚ_[p] ℂ ((V p x A).supertrace ℚ_[p] (phi p x A ^ n)) =
      ∑ᶠ i : ℤ, (-1 : ℂ)^i * ((roots p x A i).map (· ^ n)).sum := by
  have := h.v_finite
  rw [supertrace_pow (phi_graded p x A)]
  exact finsum_congr (fun i => sign_complex i _)

theorem roots_pt (y) (i) : roots p x A i = roots p y A i := by
  obtain ⟨s,rfl⟩ := Pin.pt_surj x
  obtain ⟨t,rfl⟩ := Pin.pt_surj y
  have h := vfly_graded p (s.jet t 1) A
  apply evals.inter (LinearEquiv.ofBijective _ (h.slice_bijective i (vfly_pin_bijective ..)))
  intro a
  apply Subtype.ext
  change vfly _ _ _ (phi _ _ _ _) = phi _ _ _ (vfly _ _ _ _)
  rw [phi_gal,phi_gal,vgal_pin]

theorem roots_pull (f : spec L ⟶ spec k) (y : (spec L).Pt) (i)
    (n : ℕ) (h : Nat.card L = Nat.card k ^ n) :
    roots p y (pull f A) i = (roots p x A i).map (· ^ n) := by
  rw [roots_pt p x A (f y),roots,roots,phiN_pull p A f y i n h,evals.pow]

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
