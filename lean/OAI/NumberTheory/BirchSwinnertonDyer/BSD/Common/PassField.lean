module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Warp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# Local splitting fields and compatible embeddings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common


open Filter Topology
open scoped LocalNorm

abbrev Port (p : Nat.Primes) :=
  FiniteGaloisIntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])

variable {p : Nat.Primes}

namespace Port

variable (K : Port p)

def prolong : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure ℚ_[p] :=
  have : IsAlgClosure K (AlgebraicClosure ℚ_[p]) :=
    ⟨inferInstance, inferInstance⟩
  IsAlgClosure.equiv K _ _

def enter : AlgebraicClosure ℚ_[p] →ₐ[ℚ_[p]] AlgebraicClosure K :=
  K.prolong.symm.toAlgHom.restrictScalars ℚ_[p]

def emb : AlgebraicClosure ℚ →+* AlgebraicClosure K :=
  K.enter.toRingHom.comp (ratPlace p).prolong.toRingHom

lemma prolong_emb (x) : K.prolong (K.emb x) = (ratPlace p).prolong x :=
  K.prolong.apply_symm_apply _

abbrev res : GalAbs K →ₜ* GalAbs ℚ :=
  GalAbs.restrict (K := ℚ) K.emb.toRatAlgHom

lemma res_apply (σ : GalAbs K) (x) : K.emb (K.res σ x) = σ (K.emb x) :=
  GalAbs.restrict_apply K.emb.toRatAlgHom σ x

lemma res_eq (σ : GalAbs K) :
    K.res σ = (ratPlace p).loc (GalAbs.restrict K.enter σ) := by
  ext x
  apply K.emb.injective
  rw [res_apply]
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := (ratPlace p).prolong
  have h := GalAbs.restrict_apply i (GalAbs.restrict K.enter σ) x
  exact ((congrArg K.enter h).trans (GalAbs.restrict_apply K.enter σ (i x))).symm

lemma enter_val (x : K) :
    K.enter x = algebraMap K _ x := K.prolong.symm.commutes x

lemma fix (σ : GalAbs K) (x : K) :
    GalAbs.restrict K.enter σ x = x := by
  apply K.enter.injective
  change K.enter _ = K.enter _
  rw [GalAbs.restrict_apply,enter_val, AlgEquiv.commutes]

lemma eventually_res (p : Nat.Primes) {P : GalAbs ℚ → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ K : Port p in atTop, ∀ σ, P (K.res σ) := by
  have h' : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ_[p]), P ((ratPlace p).loc g) :=
    (ratPlace p).loc.continuous.continuousAt.eventually (by simpa)
  obtain ⟨L,hl⟩ := GalAbs.exists_quotient_ker_subset h'
  filter_upwards [eventually_ge_atTop (L : Port p)] with K hk σ
  rw [K.res_eq]
  apply hl
  exact (GalAbs.mem_quotient_ker _ _).mpr fun x => K.fix σ ⟨x,hk x.2⟩

def up (g : Gal(K/ℚ_[p])) : GalAbs ℚ_[p] :=
  (GalAbs.quotient_surjective K.val g).choose

lemma up_apply (g) (x : K) : K.up g x = g x := by
  have e : GalAbs.quotient K.val (K.up g) = g :=
    (GalAbs.quotient_surjective K.val g).choose_spec
  exact (GalAbs.quotient_apply K.val (K.up g) x).symm.trans (by rw [e]; rfl)


end Port

/-! A linear algebra fact for extending the invariant pairing. -/

open Module

private lemma factor {k V W : Type} [Field k]
    [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (g : V →ₗ[k] k)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ u : W →ₗ[k] k, ∀ x, u (f x) = g x := by
  obtain ⟨s,e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨u,d⟩ := (g.comp s).exists_extend
  refine ⟨u, fun x => (DFunLike.congr_fun d (f.rangeRestrict x)).trans ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  apply h
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun e (f.rangeRestrict x))

/-- Given an injective family of readings and an output form over the small
field, there is some form reading the same output over the big field. -/
lemma Port.extend_linear {ι κ k L V : Type}
    [Field k] [Field L] [AddCommGroup V] [Module k V]
    (i : k →+* L) (f : V →ₗ[k] ι → κ → k) (hf : Function.Injective f)
    (g : V →ₗ[k] k) :
    ∃ u : (ι → κ → L) →ₗ[L] L, ∀ v, u (fun a b => i (f v a b)) = i (g v) := by
  let := i.toAlgebra
  obtain ⟨u,e⟩ := factor
    (Finsupp.linearCombination L (fun v a b => i (f v a b)))
    (Finsupp.linearCombination L (fun v => i (g v))) (by
      intro c h
      rw [Finsupp.linearCombination_apply,Finsupp.sum] at *
      apply (forall_dual_apply_eq_zero_iff k _).mp
      intro φ
      have ap (x : L) (t : k) : φ (x * i t) = φ x * t := by
        rw [mul_comm, mul_comm _ t]
        exact φ.map_smul t x
      have z : ∑ v ∈ c.support, φ (c v) • v = 0 := by
        apply hf
        rw [map_zero]
        ext a b
        simpa [map_sum, Finset.sum_apply,ap] using
          congrArg (fun y : ι → κ → L => φ (y a b)) h
      simpa [map_sum,ap] using congrArg g z)
  exact ⟨u, fun x => by simpa using e (Finsupp.single x 1)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
