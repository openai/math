module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BaseChange
import Mathlib.RingTheory.Polynomial.IsIntegral


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial
open scoped TensorProduct

namespace BSD.Common.GS

section

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) {f g : Module.End k V} {f' g' : Module.End k W}

lemma transfer_charpoly [FiniteDimensional k V] [FiniteDimensional k W]
    (h : ∀ x, e (f x) = f' (e x)) :
    f'.charpoly = f.charpoly := by
  rw [← e.charpoly_conj f]
  congr 1
  ext y
  simp [LinearEquiv.conj_apply, h]

lemma transfer_trace_mul_pow (hf : ∀ x, e (f x) = f' (e x))
    (hg : ∀ x, e (g x) = g' (e x)) (n : ℕ) :
    LinearMap.trace k W (f' * g' ^ n) = LinearMap.trace k V (f * g ^ n) := by
  have hn (x) : e ((g ^ n) x) = (g' ^ n) (e x) := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', hg, ih]
  rw [← LinearMap.trace_conj' (f * _) e]
  congr 1
  ext y
  simp [LinearEquiv.conj_apply, hf, hn]

end

section

variable {K : Type} [Field K] [NumberField K] [Places K]
    (G : GS K) [G.FiniteType] [G.IsSmooth]
    (v : FPlace K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

lemma traceVpCI_base (n : ℕ) (f : End G) :
    G.traceVpCI p v n ((1 : ℂ) ⊗ₜ f) =
      algebraMap ℚ_[p] ℂ (G.traceVpI p v n ((1 : ℚ_[p]) ⊗ₜ f)) := by
  let e := inertiaBaseChange ℂ (G.ρV p) v.inertia
  rw [traceVpCI_apply, traceVpI_apply, ← LinearMap.trace_baseChange,
    LinearMap.baseChange_mul, LinearMap.baseChange_pow]
  let e' : ℂ ⊗[ℚ_[p]] inertiaSpace (G.ρV p) v.inertia ≃ₗ[ℂ]
      inertiaSpace (G.ρVC p) v.inertia := e.toLinearEquiv
  refine transfer_trace_mul_pow e' ?_ (fun x => e.comm (v.frob true) x) n
  intro x
  induction x with
  | tmul s x =>
    apply Subtype.ext
    change s ⊗ₜ[ℚ_[p]] (G.actVp p (1 ⊗ₜ f) x.val) = G.actVpC p (1 ⊗ₜ f) (s ⊗ₜ x.val)
    rw [actVp_tmul, one_smul, actVpC_tmul, one_smul]
    rfl
  | add _ _ hx hy => simp [hx, hy]


variable {G} {e : ℂ ⊗[ℤ] End G}

lemma proj_trace_general {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ (GalAbs K) U) (f : Module.End ℂ U)
    (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (he : IsIdempotentElem f)
    (a : Module.End ℂ (inertiaSpace ρ v.inertia)) (ha : ∀ x, (a x).val = f x.val)
    (n : ℕ) :
    ((frobPoly true (rangeRep ρ f hf) v).roots.map (· ^ n)).sum =
      LinearMap.trace ℂ _ (a * frobOp true ρ v ^ n) := by
  rw [frobPoly_eq, ← trace_pow]
  let V := inertiaSpace ρ v.inertia
  let W := inertiaSpace (rangeRep ρ f hf) v.inertia
  let i : W →ₗ[ℂ] V :=
    { toFun := fun x => ⟨x.val.val, fun g => congrArg Subtype.val (x.property g)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let r : V →ₗ[ℂ] W :=
    { toFun := fun x => ⟨⟨(a x).val, x.val, (ha x).symm⟩, fun g => Subtype.ext ((a x).property g)⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (congrArg (fun z : V => z.val) (map_add a x y)))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (congrArg (fun z : V => z.val) (map_smul a c x))) }
  have h (x) : r (i x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    change (a (i x)).val = x.val.val
    rw [ha]
    change f x.val.val = x.val.val
    obtain ⟨y,hy⟩ := x.val.property
    rw [← hy, ← Module.End.mul_apply, he.eq]
  let F := frobOp true ρ v
  let F' := frobOp true (rangeRep ρ f hf) v
  have commute (x) : (F ^ n) (i x) = i ((F' ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih]
      rfl
  change LinearMap.trace ℂ W (F' ^ n) =
    LinearMap.trace ℂ V (i ∘ₗ (r ∘ₗ (F ^ n)))
  rw [LinearMap.trace_comp_comm']
  congr 1
  exact LinearMap.ext fun x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, commute, h]

lemma proj_trace (he : IsIdempotentElem e) (n : ℕ) :
    ((frobPoly true (G.projρVC p e) v).roots.map (· ^ n)).sum =
      G.traceVpCI p v n e := by
  exact proj_trace_general v _ (G.actVpC p e) _ (he.map _) (G.actVpCI p v.inertia e) (fun _ => rfl) n

lemma projEuler_one (G : GS K) [G.FiniteType] [G.IsSmooth] :
    G.projEuler 1 = G.euler := by
  funext v
  let := padicComplex (auxPrime v)
  exact frobPoly_equiv true (rangeRep.equivFull (map_one _)) v

lemma projEuler_monic (e : ℂ ⊗[ℤ] End G) : (G.projEuler e v).Monic :=
  letI := padicComplex (auxPrime v)
  frobPoly_monic _ _ _

lemma projEuler_tr (he : IsIdempotentElem e) (n : ℕ) :
    (G.projEuler e).tr v n = G.mixedTrace v n e :=
  letI := padicComplex (auxPrime v)
  proj_trace v _ he n

lemma projEuler_dvd (he : IsIdempotentElem e) : G.projEuler e v ∣ G.euler v := by
  rw [← projEuler_one]
  refine ⟨G.projEuler (1-e) v,
    polynomial_eq_of_power_sums (projEuler_monic ..)
      ((projEuler_monic ..).mul (projEuler_monic ..)) (fun n => ?_)⟩
  change (G.projEuler 1).tr v n = (G.projEuler e * G.projEuler (1-e)).tr v n
  rw [Euler.tr_mul (projEuler_monic ..).ne_zero (projEuler_monic ..).ne_zero,
    projEuler_tr v .one, projEuler_tr v he, projEuler_tr v he.one_sub, map_sub, add_sub_cancel]

end

variable {K : Type} [Field K] [NumberField K] [Places K]
    (G : GS K) (v : FPlace K)

/-- Data for the compatibility criterion at a finite place. -/
structure HasEuler (b : ℝ) (P : ℚ[X]) : Prop where
  frob (p : Nat.Primes) (hp : p ≠ v.p) :
    frobPoly true (G.ρV p) v = P.map (algebraMap ℚ ℚ_[p])
  weight {z : ℂ} (hz : aeval z P = 0) :
    (‖z‖ = (Real.sqrt v.q)⁻¹ ∨ ‖z‖ = (v.q : ℝ)⁻¹) ∧
    IsIntegral ℤ ((v.q : ℂ) * z) ∧ ‖z‖ ≤ (v.q : ℝ) ^ b
  mixed (n : ℕ) (f : End G) :
    ∃ q : ℚ, ∀ p : Nat.Primes, p ≠ v.p →
      G.traceVpI p v n ((1 : ℚ_[p]) ⊗ₜ f) = algebraMap ℚ ℚ_[p] q

variable [G.FiniteType] [G.IsSmooth]

lemma frob_c (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    frobPoly true (G.ρVC p) v = (frobPoly true (G.ρV p) v).map (algebraMap ℚ_[p] ℂ) :=
  frobPoly_baseChange ..

lemma euler_monic : (G.euler v).Monic := by
  rw [← projEuler_one]
  exact projEuler_monic ..

lemma euler_deg_bound :
    (G.euler v).natDegree ≤ Module.finrank ℚ_[auxPrime v] (G.Vp (auxPrime v)) := by
  let := padicComplex (auxPrime v)
  exact (frobPoly_natDegree_le ..).trans Module.finrank_baseChange.le

namespace HasEuler

variable {G v} {b : ℝ} {P : ℚ[X]} (h : G.HasEuler v b P)

include h

lemma poly (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (hp : p ≠ v.p) :
    frobPoly true (G.ρVC p) v = P.map (algebraMap ℚ ℂ) := by
  rw [frob_c, h.frob p hp, Polynomial.map_map]
  exact congrArg (fun σ => P.map σ) (Subsingleton.elim _ _)

lemma euler : G.euler v = P.map (algebraMap ℚ ℂ) :=
  letI := padicComplex (auxPrime v)
  h.poly _ (auxPrime_ne v)

lemma monic : P.Monic := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_one, ← leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective, ← h.euler]
  exact euler_monic ..

lemma real : (G.euler v).map (starRingEnd ℂ) = G.euler v := by
  rw [h.euler, Polynomial.map_map]
  exact congrArg (fun σ => P.map σ) (Subsingleton.elim _ _)

lemma aeval_of_mem {z : ℂ} (hz : z ∈ (G.euler v).roots) :
    aeval z P = 0 := by
  rw [mem_roots (euler_monic ..).ne_zero, h.euler, IsRoot, eval_map] at hz
  exact hz

lemma traces (n : ℕ) (f : End G) :
    ∃ q : ℚ, ∀ (p : Nat.Primes) [Algebra ℚ_[p] ℂ], p ≠ v.p →
      G.traceVpCI p v n (1 ⊗ₜ f) = q := by
  obtain ⟨q,hq⟩ := h.mixed n f
  exact ⟨q, fun p _ hp => by rw [traceVpCI_base,hq p hp]; simp⟩

lemma mixed_rat (n : ℕ) (f : End G) :
    ∃ q : ℚ, G.mixedTrace v n (1 ⊗ₜ f) = q := by
  obtain ⟨q,hq⟩ := h.traces n f
  let := padicComplex (auxPrime v)
  exact ⟨q,hq _ (auxPrime_ne v)⟩

lemma mixed_eq (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (hp : p ≠ v.p) (n : ℕ) :
    G.mixedTrace v n = G.traceVpCI p v n := by
  refine LinearMap.ext fun x => ?_
  induction x with
  | add _ _ h k => simp [h,k]
  | tmul c f =>
    obtain ⟨q,hq⟩ := h.traces n f
    rw [show c ⊗ₜ[ℤ] f = c • ((1 : ℂ) ⊗ₜ f) by simp [TensorProduct.smul_tmul'], map_smul,
        map_smul, hq p hp]
    let := padicComplex (auxPrime v)
    exact congrArg (c • ·) (hq _ (auxPrime_ne v))

lemma mixed_map (n : ℕ) (σ : ℂ →+* ℂ) (x : ℂ ⊗[ℤ] End G) :
    σ (G.mixedTrace v n x) =
      G.mixedTrace v n (TensorProduct.map σ.toIntAlgHom.toLinearMap LinearMap.id x) := by
  induction x with
  | add _ _ h k => simp [h,k]
  | tmul c f =>
    obtain ⟨q,hq⟩ := h.mixed_rat n f
    have H (x : ℂ) : G.mixedTrace v n (x ⊗ₜ f) = x * q := by
      simpa [TensorProduct.smul_tmul', hq] using map_smul (G.mixedTrace v n) x (1 ⊗ₜ f)
    rw [TensorProduct.map_tmul, LinearMap.id_apply, H, H, map_mul, map_ratCast]
    rfl

variable {e : ℂ ⊗[ℤ] End G} (he : IsIdempotentElem e)

include he

lemma proj_map (σ : ℂ →+* ℂ) :
    (G.projEuler e v).map σ =
      G.projEuler (TensorProduct.map σ.toIntAlgHom.toLinearMap LinearMap.id e) v := by
  let e' := Algebra.TensorProduct.map σ.toIntAlgHom (AlgHom.id ℤ (End G)) e
  apply polynomial_eq_of_power_sums ((projEuler_monic ..).map _) (projEuler_monic ..)
  intro n
  have eqn : σ ((G.projEuler e).tr v n) = (G.projEuler e').tr v n := by
    rw [projEuler_tr v he, projEuler_tr v (he.map _)]
    exact h.mixed_map n σ e
  rw [(IsAlgClosed.splits _).roots_map, Multiset.map_map]
  simpa [Euler.tr, map_multiset_sum, Function.comp_def] using! eqn

lemma proj_eq (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (hp : p ≠ v.p) :
    G.projEuler e v = frobPoly true (G.projρVC p e) v := by
  apply polynomial_eq_of_power_sums (projEuler_monic ..) (frobPoly_monic ..)
  intro n
  rw [proj_trace v p he, ← h.mixed_eq p hp]
  exact projEuler_tr v he n

lemma proj_alg (i : ℕ) : IsAlgebraic ℚ ((G.projEuler e v).coeff i) :=
  (isIntegral_coeff_of_dvd P _ h.monic (projEuler_monic ..)
    (h.euler ▸ projEuler_dvd v he) i).isAlgebraic

end HasEuler

theorem compatible_of_local {b : ℝ} (h : ∀ v, ∃ P, G.HasEuler v b P)
    (bd : ∃ d, ∀ v, (G.euler v).natDegree ≤ d) :
    G.EulerCompatible b := by
  choose P h using h
  have good : G.euler.Good b :=
    ⟨fun v => G.euler_monic v, fun v _ hx => ((h v).weight ((h v).aeval_of_mem hx)).2.2, bd⟩
  exact {
    eq_frobPoly := fun v p _ hp => by rw [(h v).euler, (h v).poly p hp]
    eq_map_frobPoly := fun v p _ hp => by rw [← frob_c, (h v).euler, (h v).poly p hp]
    rational := fun v => ⟨_,(h v).euler⟩
    isReal := fun v => (h v).real
    root_integral := fun v _ hx => ((h v).weight ((h v).aeval_of_mem hx)).2.1
    weight := fun v _ hx => ((h v).weight ((h v).aeval_of_mem hx)).1
    good := good
    mixed_eq := fun v p _ hp => (h v).mixed_eq p hp
    mixed_eq_map := fun v p _ hp n u => by rw [(h v).mixed_eq p hp, traceVpCI_base]
    mixed_rat := fun v => (h v).mixed_rat
    proj_one := G.projEuler_one
    proj_eq_frobPoly := fun he v p _ hp => (h v).proj_eq he p hp
    proj_tr := fun he v => projEuler_tr v he
    proj_dvd := fun he v => projEuler_dvd v he
    proj_good := fun he => good.of_dvd (fun v => projEuler_monic v _) (fun v => projEuler_dvd v he)
    proj_algebraic := fun he v => (h v).proj_alg he
    proj_map := fun he v => (h v).proj_map he
  }

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
