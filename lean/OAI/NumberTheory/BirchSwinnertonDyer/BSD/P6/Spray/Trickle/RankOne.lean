module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree

/-! # Factoring transition functions over a PID -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common

set_option autoImplicit false

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {X : Sch R} {ρ : R →+* K}

/-- Test via field-valued points over ρ. -/
structure Tester (X : Sch R) (ρ : R →+* K) : Prop where
  injective : Function.Injective ρ
  inhab : Nonempty (X.pt ρ)
  detect (f : (X.bc ρ).Func)
      (h : ∀ x : (X.bc ρ).pt (.id K), (X.bc ρ).eval x f = 0) : f = 0

namespace Tester

open scoped TensorProduct
open Module

variable [X.FiniteFree] (H : Tester X ρ) {ι : Type} [Fintype ι]
variable (b : Basis ι R X.Func)

omit [X.FiniteFree] in
lemma expand {σ : R →+* S} (x : X.pt σ) (f : X.Func) :
    ∑ i, σ (b.repr f i) * X.eval x (b i) = X.eval x f := by
  simpa [Algebra.smul_def] using congrArg (X.eval x) (b.sum_repr f)

include H

lemma vanish (a : ι → K)
    (h : ∀ x : X.pt ρ, ∑ i, a i * X.eval x (b i) = 0) :
    ∀ i, a i = 0 := by
  let := ρ.toAlgebra
  apply Fintype.linearIndependent_iff.mp (b.baseChange K).linearIndependent a
  apply (X.tensorFuncBc K).injective
  simp only [map_sum, map_smul, Basis.baseChange_apply, Sch.tensorFuncBc_tmul,
    one_smul, map_zero]
  change ∑ i, a i • X.funcBc ρ (b i) = 0
  refine H.detect _ (fun x => ?_)
  simp only [Algebra.smul_def, map_sum, map_mul, Sch.eval_algebraMap,
    Sch.eval_funcBc]
  exact h x

lemma proportional {a d : K} {f g : X.Func}
    (h : ∀ x : X.pt ρ, a * X.eval x f = d * X.eval x g) (i : ι) :
    a * ρ (b.repr f i) = d * ρ (b.repr g i) := by
  apply sub_eq_zero.mp
  refine H.vanish b (fun i => a * ρ (b.repr f i) - d * ρ (b.repr g i))
    (fun x => ?_) i
  simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, expand, h]
  exact sub_self _

lemma eq {f g : X.Func} (h : ∀ x : X.pt ρ, X.eval x f = X.eval x g) : f = g := by
  have := ρ.domain_nontrivial
  let b := finBasis R X.Func
  apply b.repr.injective
  ext i
  apply H.injective
  simpa using H.proportional b (a := 1) (d := 1) (f := f) (g := g)
    (fun x => by rw [h]) i

lemma constant {f : X.Func} {a : K} (h : ∀ x : X.pt ρ, X.eval x f = a) :
    ∃ r : R, ρ r = a ∧ f = algebraMap R X.Func r := by
  have := ρ.domain_nontrivial
  let b := finBasis R X.Func
  obtain ⟨x⟩ := H.inhab
  have := (X.eval x).domain_nontrivial
  obtain ⟨i⟩ := b.index_nonempty
  have hr : ρ (b.repr (f * b i) i) = a := by
    simpa using H.proportional b (a := 1) (d := a) (f := f * b i) (g := b i)
      (fun x => by rw [one_mul, map_mul, h]) i
  exact ⟨_,hr,H.eq (fun x => by rw [h, Sch.eval_algebraMap, hr])⟩

lemma constantUnit {f : X.Funcˣ} (h : ∀ x y : X.pt ρ,
    X.eval x (f : X.Func) = X.eval y f) :
    ∃ u : Rˣ, (f : X.Func) = algebraMap R X.Func u := by
  obtain ⟨x⟩ := H.inhab
  obtain ⟨r,hr,er⟩ := H.constant (fun y => h y x)
  obtain ⟨s,hs,-⟩ := H.constant (f := ↑(f⁻¹)) (a := (X.eval x f)⁻¹) fun y => by
    apply eq_inv_of_mul_eq_one_left
    rw [← h y x, ← map_mul, Units.inv_mul, map_one]
  have : r*s = 1 := H.injective <| by
    rw [map_mul, hr, hs, map_one]
    exact mul_inv_cancel₀ (f.isUnit.map _).ne_zero
  exact ⟨Units.mkOfMulEqOne r s this,er⟩

omit H

def line (c : X.pt ρ → X.pt ρ → K) : Submodule R X.Func where
  carrier := {f | ∀ x y : X.pt ρ, X.eval y f = c x y * X.eval x f}
  zero_mem' x y := by simp
  add_mem' hf hg x y := by rw [map_add, map_add, mul_add, hf x y, hg x y]
  smul_mem' r _ hf x y := by
    rw [Algebra.smul_def, map_mul, map_mul, Sch.eval_algebraMap,
      Sch.eval_algebraMap, hf x y, mul_left_comm]

include H

lemma line_inj {c : X.pt ρ → X.pt ρ → K}
    {f : X.Func} (hf : f ∈ line c) (i) (nz : b.coord i f ≠ 0)
    {g : X.Func} (hg : g ∈ line c) (z : b.coord i g = 0) : g = 0 := by
  apply H.eq
  intro x
  rw [map_zero]
  have u := H.proportional b (a := X.eval x g) (f := f) (d := X.eval x f) (g := g)
    (fun y => by rw [hf x y, hg x y]; ring) i
  rw [show b.repr g i = 0 from z, map_zero, mul_zero] at u
  exact (mul_eq_zero.mp u).resolve_right
    (fun e => nz <| H.injective <| e.trans (map_zero _).symm)

lemma principal [IsPrincipalIdealRing R] (c : X.pt ρ → X.pt ρ → K) :
    ∃ f, ∀ g ∈ line c, ∃ r : R, g = r • f := by
  by_cases e : line c = ⊥
  · rw [e]
    exact ⟨0,fun g hg => ⟨1, by rw [smul_zero]; exact hg⟩⟩
  obtain ⟨f,hf,nz⟩ := (Submodule.ne_bot_iff _).mp e
  have := ρ.domain_nontrivial
  let b := finBasis R X.Func
  obtain ⟨i,hi⟩ : ∃ i, b.coord i f ≠ 0 := by
    by_contra! hz
    apply nz
    apply b.repr.injective
    ext i
    rw [map_zero]
    exact hz i
  let p := b.coord i
  obtain ⟨r,he⟩ := Submodule.IsPrincipal.principal ((line c).map p)
  obtain ⟨u,hu,rfl⟩ : r ∈ (line c).map p := he.symm ▸ Submodule.mem_span_singleton_self r
  refine ⟨u, fun g hg => ?_⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (he ▸ (show p g ∈ (line c).map p from ⟨_,hg,rfl⟩) : p g ∈ R ∙ p u)
  exact ⟨a, sub_eq_zero.mp <| H.line_inj b hf i hi
    ((line c).sub_mem hg ((line c).smul_mem a hu)) (by
      change p (g - a • u) = 0
      rw [map_sub, map_smul, ha, sub_self])⟩

omit H in
lemma slices (c : (X.prod X).Func) :
    ∃ f : ι → X.Func, ∀ {S : Type} [CommRing S] {σ : R →+* S}
      (x y : X.pt σ), (X.prod X).eval (x,y) c =
        ∑ i, X.eval y (f i) * X.eval x (b i) := by
  obtain ⟨w,rfl⟩ := (X.prodFuncEquiv X).symm.surjective c
  obtain ⟨k,u,v,rfl⟩ := TensorProduct.exists_sum_tmul_eq w
  let f i := ∑ j, b.repr (u j) i • v j
  have : (∑ j, u j ⊗ₜ[R] v j) = ∑ i, b i ⊗ₜ[R] f i := by
    simp only [f, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
    rw [Finset.sum_comm]
    simp_rw [← TensorProduct.sum_tmul, b.sum_repr]
  refine ⟨f, fun x y => ?_⟩
  rw [this, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Sch.prodFuncEquiv_symm_tmul, map_mul, Sch.eval_pullFun, Sch.eval_pullFun, mul_comm]
  rfl

/-- For finite free X with tester, a transition function factors as skew ratio
of some unit. The transition law need only be checked over ρ. -/
lemma factor [IsPrincipalIdealRing R] (c : (X.prod X).Func)
    (diag : ∀ x : X.pt ρ, (X.prod X).eval (x,x) c = 1)
    (coc : ∀ x y z : X.pt ρ, (X.prod X).eval (x,z) c =
      (X.prod X).eval (y,z) c * (X.prod X).eval (x,y) c) :
    ∃ u : X.Funcˣ, ∀ {S : Type} [CommRing S] {σ : R →+* S}
      (x y : X.pt σ), X.eval y u = (X.prod X).eval (x,y) c * X.eval x u := by
  have := ρ.domain_nontrivial
  let b := finBasis R X.Func
  obtain ⟨f,hf⟩ := slices b c
  obtain ⟨u,hu⟩ := H.principal (fun y z => (X.prod X).eval (y,z) c)
  have step (i) : ∃ r : R, f i = r • u := by
    refine hu _ (fun y z => sub_eq_zero.mp ?_)
    refine H.vanish b (fun i =>
      X.eval z (f i) - (X.prod X).eval (y,z) c * X.eval y (f i))
      (fun x => ?_) i
    simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← hf, coc x y z]
    exact sub_self _
  choose r hr using step
  let v := ∑ i, r i • b i
  have fact {S : Type} [CommRing S] {σ : R →+* S} (x y : X.pt σ) :
      (X.prod X).eval (x,y) c = X.eval y u * X.eval x v := by
    simp only [hf, hr, v, Algebra.smul_def, map_mul, Sch.eval_algebraMap,
      map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have uv : u * v = 1 :=
    H.eq (fun x => by rw [map_mul, ← fact, diag, map_one])
  refine ⟨Units.mkOfMulEqOne u v uv, ?_⟩
  intro S _ σ x y
  change X.eval y u = _ * X.eval x u
  rw [fact, mul_assoc, ← map_mul, mul_comm v u, uv, map_one, mul_one]

end Tester
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
