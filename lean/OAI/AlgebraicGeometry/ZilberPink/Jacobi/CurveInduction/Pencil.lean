module

public import Mathlib.RingTheory.RingHom.Etale
public import OAI.NumberTheory.Transcendence.Curves.Algebra
import all OAI.NumberTheory.Transcendence.Curves.Shrink
public import OAI.NumberTheory.Transcendence.Curves.Shrink
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Projection on a curve, interpolating first order

Adaptation including verbatim parts from Curves.Shrink.
We reuse many results from there and here adapt the code particularly
for pencil (now the scalar may be prescribed in a given infinite set);
also compare normalization_zero and projection.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence Curves ProjectionProof
open KaehlerDifferential Polynomial TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

section

variable (k) [SmoothCurve k A] [CharZero k]
attribute [local instance] Ideal.Quotient.field

/-- Generic pencil away from base points. -/
lemma pencil_set {S : Set k} (hS : S.Infinite) (r g : A) :
    ∃ c : k, c ∈ S ∧ ∀ m : Ideal A, m.IsMaximal → r + c • g ∈ m →
      g ∉ m → Good k (r + c • g) m := by
  by_contra! H
  choose m hm hr hg bad using fun c : S => H c.val c.property
  let R := (c : S) → A ⧸ m c
  let f : A →ₐ[k] R := AlgHom.pi (fun c => Ideal.Quotient.mkₐ k _)
  let z : R := fun c => algebraMap _ _ c.val
  have rel (a b : A) (h : ∀ c : S, a + c.val • b ∈ m c) : f a + z * f b = 0 := by
    funext c
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (h c)
    change Ideal.Quotient.mkₐ k _ (_ + _ • _) = 0 at this
    rw [map_add, map_smul, Algebra.smul_def] at this
    exact this
  obtain ⟨n, w, d, hd⟩ := dual_family k A
  have lin : D k R (f r) + z • D k R (f g) = 0 := by
    rw [← omegaMap_D, ← omegaMap_D, hd r, hd g, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omegaMap_smul, omegaMap_smul, ← mul_smul, ← add_smul, rel, zero_smul]
    intro c
    rw [← Derivation.map_smul, ← map_add]
    exact not_not.mp fun hn => bad c ⟨d i, hn⟩
  have add := congrArg (D k R) (rel _ _ hr)
  rw [map_add, Derivation.leibniz, ← add_assoc, lin, zero_add, map_zero] at add
  let inv : R := fun c => (f g c)⁻¹
  have inv_mul : inv * f g = 1 :=
    funext fun c => inv_mul_cancel₀ (show f g c ≠ 0 from
      fun h => hg c (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have dz : D k R z = 0 := by rw [← one_smul R (D k R z), ← inv_mul, mul_smul, add, smul_zero]
  obtain ⟨p, hp, hp'⟩ := algebraic_of_D_zero dz
  refine hp (p.eq_zero_of_infinite_isRoot (hS.mono ?_))
  intro x hx
  let c : S := ⟨x, hx⟩
  have hz := congrArg (Pi.evalAlgHom k _ c) hp'
  rw [map_zero, ← aeval_algHom_apply, show Pi.evalAlgHom k _ c z = algebraMap _ _ x from rfl,
    aeval_algebraMap_apply] at hz
  exact (map_eq_zero _).mp hz

end

lemma finite_smul {s : A} (h : (aeval (R := k) s).Finite) {c : k} (hc : c ≠ 0) :
    (aeval (R := k) (c • s)).Finite := by
  let p := c • (X : k[X])
  have eq : c • s = aeval s p := by simp [p]
  rw [eq, aeval_algHom]
  apply h.comp
  apply AlgHom.Finite.of_surjective
  refine Function.RightInverse.surjective (g := aeval (c⁻¹ • X)) ?_
  suffices (aeval p).comp (aeval (c⁻¹ • X)) = AlgHom.id k _ from DFunLike.congr_fun this
  ext
  simp [p,hc]

section

variable (k) [CharZero k]

omit [CharZero k] in
lemma chart_data {t : A} (h : (aeval (R := k) t).toRingHom.Etale) :
    SmoothCurve k A ∧ Module.Finite k (A ⧸ Ideal.span {t}) ∧
    ∃ d : Derivation k A A, d t = 1 := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun x => ((aeval t).commutes x).symm
  have ht : algebraMap k[X] A X = t := aeval_X t
  have : Algebra.Etale k[X] A := h
  refine ⟨.of_etale k k[X] _, ?_, ?_⟩
  · let := (aeval (R := k) (0 : k)).toRingHom.toAlgebra
    let Q := A ⧸ Ideal.span {t}
    have : IsScalarTower k[X] k Q := by
      apply IsScalarTower.of_algebraMap_eq'
      rw [IsScalarTower.algebraMap_eq k[X] A Q]
      apply ringHom_ext'
      · ext x
        change Ideal.Quotient.mk _ (aeval t (C x)) = algebraMap k Q (aeval 0 (C x))
        rw [aeval_C, aeval_C]; rfl
      · change Ideal.Quotient.mk _ _ = algebraMap k Q (aeval (R := k) 0 X)
        rw [aeval_X, ht, map_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
    have : Algebra.QuasiFinite k Q := .of_restrictScalars k[X] _ _
    exact Module.Finite.of_quasiFinite
  · let f := ((Algebra.linearMap k[X] A).comp (polynomialEquiv k).toLinearMap).liftBaseChange A
    refine ⟨(f.comp (tensorKaehlerEquivOfFormallyEtale k k[X] A).symm.toLinearMap).compDer
      (D k A), ?_⟩
    change f ((tensorKaehlerEquivOfFormallyEtale k k[X] A).symm (D k A t)) = 1
    rw [← ht]
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
    simp [f]
open Submodule in
lemma find_start [SmoothCurve k A] (t : A) [Module.Finite k (A ⧸ Ideal.span {t})] :
    ∃ r : A, (aeval (R := k) (t * r)).Finite := by
  let f := (Ideal.Quotient.mkₐ k (Ideal.span {t})).toLinearMap
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
  obtain ⟨s, hs⟩ := normalization k A
  obtain ⟨N, -, h⟩ := power_finite hs (Module.Finite.fg_top.map g)
  let y := f (s^N)
  have hz : f (s^N + -g y) = 0 := by
    rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact (DFunLike.congr_fun hg y).symm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact ⟨r, hr ▸ h (-g y) (neg_mem (mem_map_of_mem mem_top))⟩

variable (t : A) (S : Subring A)
  (et : (aeval (R := k) t).toRingHom.Etale)
  (ht : t ∈ S)
  (clear : ∀ a : A, ∃ c : k, c ≠ 0 ∧ c • a ∈ S)

include et ht clear

lemma find_good :
    ∃ b ∈ S, (aeval (R := k) (t * (1 + t * b))).Finite ∧
    ∀ m : Ideal A, m.IsPrime → t * (1 + t * b) ∈ m → Good k (t * (1 + t * b)) m := by
  obtain ⟨hc, hf, d, hd⟩ := chart_data k et
  have start : ∃ r ∈ S, (aeval (R := k) (t * r)).Finite := by
    obtain ⟨r,h⟩ := find_start k t
    obtain ⟨c,hc,hcr⟩ := clear r
    refine ⟨_, hcr, ?_⟩
    rw [mul_smul_comm]
    exact finite_smul h hc
  obtain ⟨r, hr, h⟩ := start
  obtain ⟨N, hN, h⟩ := power_finite h (Submodule.fg_span
    ((Set.finite_singleton (t^2)).insert t))
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2, by omega⟩
  obtain ⟨_, ⟨c,rfl⟩, hgood⟩ := pencil_set k
    (Set.infinite_range_of_injective (Nat.cast_injective (R := k)))
    ((t*r)^(n+2)+t) (t^2)
  let b : A := (t*r)^n * r^2 + c
  have eq : t * (1 + t * b) = (t*r)^(n+2) + t + (c : k) • t^2 := by
    rw [Algebra.smul_def,map_natCast,pow_add]; unfold b; ring
  have fin : (aeval (R := k) (t * (1 + t * b))).Finite := by
    rw [eq, add_assoc]
    exact h _ (add_mem (Submodule.subset_span (.inl rfl)) (Submodule.smul_mem _ _
      (Submodule.subset_span (.inr rfl))))
  refine ⟨b, add_mem (mul_mem (pow_mem (mul_mem ht hr) n) (pow_mem hr 2))
    (natCast_mem _ _), fin, fun m hm hm0 => ?_⟩
  by_cases mt : t ∈ m
  · exact ⟨d, fun h => by
      have e := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, hd, mul_one, map_add, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr mt, zero_mul, zero_add, map_add, map_one,
        map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr mt, zero_mul, add_zero] at e
      exact one_ne_zero e⟩
  · rw [eq]
    exact hgood m ((fiber_zero fin).2 m hm hm0) (eq ▸ hm0)
      (fun p => mt (hm.mem_of_pow_mem _ p))
open scoped TensorProduct

@[expose] public def FE (R A T : Type) [CommRing R] [CommRing A] [CommRing T]
    [Algebra R A] [Algebra R T] : Prop :=
  Module.Finite T (T ⊗[R] A) ∧ Algebra.Etale T (T ⊗[R] A)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

public lemma find_pencil :
    ∃ b ∈ S, ∃ f : k[X], f.eval 0 ≠ 0 ∧
      letI := (aeval (R := k) (t * (1 + t * b))).toRingHom.toAlgebra
      FE k[X] A (Localization.Away f) := by
  have := (chart_data k et).1
  obtain ⟨b,hb,fin,good⟩ := find_good k t S et ht clear
  let z := t * (1 + t * b)
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun r => ((aeval z).commutes r).symm
  have : Module.Finite k[X] A := fin
  have hz : algebraMap k[X] A X = z := aeval_X ..
  obtain ⟨L, h0, -, -, het⟩ := open_etale (by rw [hz]; exact good)
    (k := k) (A := A)
  let B := L.R ⊗[k[X]] A
  let s := algebraMap k[X] A L.d
  have : IsLocalization.Away s B := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      IsLocalization.tensorRight (S := A) L.R (Submonoid.powers L.d)
  have : Algebra.Etale k[X] B := .of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) B).restrictScalars k[X])
  have : Algebra.Etale k[X] L.R := .of_isLocalizationAway L.d
  exact ⟨b, hb, L.d, h0, inferInstanceAs (Module.Finite L.R B),
    Algebra.Etale.of_restrictScalars k[X] L.R B⟩

end

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
