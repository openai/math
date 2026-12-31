module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Finite
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Semilinear
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.UpperWeights.UpperStatement
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Finite field consequences

Reciprocity and alternating trace as needed for the global bridge,
from the semilinear Lefschetz theorem. And upper bound from UpperWeights.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open NumberTheory.Langlands

open _root_.CategoryTheory Filter Cohomology

set_option autoImplicit false

section

variable (k : Type) [Field k] [Finite k]
  (Ω : Type) [Field Ω] [Algebra k Ω]

public lemma ff_power : ∃ (p n : ℕ), Fact p.Prime ∧ CharP Ω p ∧ 0 < n ∧ Nat.card k = p^n := by
  let := Fintype.ofFinite k
  obtain ⟨p,_,n,h,e⟩ := FiniteField.card' k
  exact ⟨p,n,⟨h⟩,CharP.of_ringHom_of_ne_zero (algebraMap k Ω) _ h.ne_zero,
    n.pos,Nat.card_eq_fintype_card.trans e⟩

end

private lemma galMap_comp {R : Type} [CommRing R] (X : Var R)
    {K : Type} [Field K] [Algebra R K] (σ τ : K ≃ₐ[R] K) :
    X.galMap σ ≫ X.galMap τ = X.galMap (σ * τ) := rfl

private lemma galMap_iso {R : Type} [CommRing R] (X : Var R)
    {K : Type} [Field K] [Algebra R K] (σ : K ≃ₐ[R] K) :
    IsIso (X.galMap σ) :=
  ⟨X.galMap σ⁻¹, by rw [galMap_comp,mul_inv_cancel]; rfl,
    by rw [galMap_comp,inv_mul_cancel]; rfl⟩

variable [Cohomology] [FiniteDimensionality]

attribute [local instance] FiniteDimensionality.finite

public lemma roots_iff {R : Type} [CommRing R] (X : Var R)
    (l : ℕ) [Fact l.Prime] (i : ℕ)
    {Ω : Type} [Field Ω] [Algebra R Ω] [IsAlgClosed Ω] [NeZero (l : Ω)]
    (σ : Ω ≃ₐ[R] Ω) (z : QpBar l) :
    z ∈ (X.bar l i Ω).roots σ ↔
    Module.End.HasEigenvalue ((act l i (X.galMap σ)).baseChange (QpBar l)) z := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← (X.barActual_gal l i Ω σ).charpoly]
  exact Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero

omit [Cohomology] [FiniteDimensionality] in
private lemma mem_spectrum {K L : Type} [Field K] [Field L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (ι : L →+* ℂ) (z : L)
    (hz : Module.End.HasEigenvalue (f.baseChange L) z) :
    ι z ∈ Upper.spectrum (ι.comp (algebraMap K L)) f := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly] at hz
  rw [Upper.spectrum_def,
    Polynomial.mem_roots ((LinearMap.charpoly_monic _).map _).ne_zero,
    ← Polynomial.map_map, ← LinearMap.charpoly_baseChange]
  exact Polynomial.IsRoot.map hz

public theorem weilUpper [UpperWeights] : WeilUpper where
  bound {k} _ _ X l _ i Ω _ _ _ _ _ ι {z} hz := by
    obtain ⟨p,n,_,_,hn,e⟩ := ff_power k Ω
    let σ := (finiteFrob k Ω)⁻¹
    have s : spGF Ω p n = sp (σ : Ω →+* Ω) := by
      refine congrArg sp (RingHom.ext fun x => ?_)
      change gFrob Ω p n x = σ x
      apply (gFrob Ω p n).symm.injective
      rw [RingEquiv.symm_apply_apply,gFrob_symm,← e,
        ← finiteFrob_apply,← AlgEquiv.mul_apply,mul_inv_cancel]
      rfl
    have y : GFFixed p n (sp (algebraMap k Ω)) := by
      rw [GFFixed,s,← sp_comp]; exact congrArg sp (RingHom.ext σ.commutes)
    rw [magnitude,e,Nat.cast_pow]
    obtain ⟨fd,b⟩ := UpperWeights.bound l (ι.toRingHom.comp (algebraMap _ _)) hn X.proper y
      (X.changeOver _).sq (X.galMap σ) rfl (by rw [s]; rfl) i
    exact b _ (mem_spectrum _ _ _ ((X.roots_iff ..).mp hz))

variable [SemilinearLefschetz]

public theorem weilDual : WeilDual where
  pair {k} _ _ X l _ i Ω _ _ _ _ _ {z} hz := by
    obtain ⟨p,n,_,_,hn,e⟩ := ff_power k Ω
    let σ := (finiteFrob k Ω)⁻¹
    have hσ (x) : (σ x) ^ (p^n) = x := by
      rw [← e, ← finiteFrob_apply, ← AlgEquiv.mul_apply, mul_inv_cancel]
      rfl
    obtain ⟨d,j,w,e',hw,t⟩ :=
      (SemilinearLefschetz.formula l p n hn σ hσ (X.change (algebraMap k Ω)) (X.galMap σ) rfl).pair
        (X.galMap_iso σ) i z ((X.roots_iff ..).mp hz)
    exact ⟨d,j,e',w,(X.roots_iff l j σ w).mpr hw, by rw [t,e,Nat.cast_pow]⟩

private lemma alternating_trace
    {k : Type} [Field k] [Finite k] (X : Var k) (g : End X.obj)
    (l : ℕ) [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [IsAlgClosure k Ω] [NeZero (l : Ω)]
    {s} (hs : (X.change (algebraMap k Ω)).Enough l s)
    (n : ℕ) (hn : 0 < n) :
    let σ := (finiteFrob k Ω)⁻¹ ^ n
    (∑ i ∈ s, (-1)^i * X.twistTrace l i Ω g σ) =
      Nat.card ((X.change (algebraMap k Ω)).Semifixed σ (fiberMap Ω g ≫ X.galMap σ)) := by
  intro σ
  obtain ⟨p,m,_,_,hm,e⟩ := ff_power k Ω
  have hσ (x) : (σ x) ^ (p^(m*n)) = x := by
    rw [pow_mul, ← e, ← finiteFrob_pow_apply, ← AlgEquiv.mul_apply]
    unfold σ
    rw [inv_pow, mul_inv_cancel]
    rfl
  have t := (SemilinearLefschetz.formula l p _ (mul_pos hm hn)
    σ hσ (X.change (algebraMap k Ω)) (fiberMap Ω g ≫ X.galMap σ) rfl).trace s hs
  simp only [twistTrace_eq]
  simpa only [map_sum,map_mul,map_pow,map_neg,map_one,map_natCast] using!
     congrArg (algebraMap ℚ_[l] (QpBar l)) t

public theorem weilAlternating : WeilAlternating where
  compatible {k} _ _ X g l _ l' _ Ω _ _ _ _ _ _ := by
    let Y := X.change (algebraMap k Ω)
    filter_upwards [SemilinearLefschetz.eventually_enough l Y,
      SemilinearLefschetz.eventually_enough l' Y] with s hs hs' n hn
    rw [X.alternating_trace g l hs n hn, X.alternating_trace g l' hs' n hn]
    exact ⟨_,(Rat.cast_natCast _).symm,(Rat.cast_natCast _).symm⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
