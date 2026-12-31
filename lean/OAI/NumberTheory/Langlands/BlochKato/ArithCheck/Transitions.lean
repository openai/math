module

public import OAI.NumberTheory.Langlands.FRep.Level
import all OAI.NumberTheory.Langlands.FRep.Level

/-!
# Cocycle formulas for the level maps

Supplement to `FRep.Level`. In particular, under any choice of
coset representatives, there is a continuous *cocycle* given by
the transfer formula and it represents exactly the downward map.
We use also internal definitions from `FRep.Level` in the proofs.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArithCheck

open FRep

section NumberField
open FinPlace

variable [PeriodRings] (p : ℕ) [Fact p.Prime]
  {F K L E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field L] [NumberField L] [Field E] [TopologicalSpace E]
  [IsTopologicalRing E] [Algebra ℚ_[p] E]
  (X : FRep E (AbsGal F)) (T : Finset (FinPlace F))
  (i : ClosureHom F K) (j : ClosureHom K L)

theorem up (c : (X.galRes i).Z1)
    (hc : (X.galRes i).mkH1 c ∈ (X.galRes i).selmerOver p (above i.base T)) :
    ∃ d : (X.galRes (j.comp i)).Z1,
      (∀ g, d g = c (j.galMap g)) ∧
      (X.selmerUp p T i j ⟨_, hc⟩).val = (X.galRes (j.comp i)).mkH1 d :=
  ⟨(X.galComposite i j).congrZ1 ((X.galRes i).galResZ1 j c),
    fun _ => X.galComposite_apply i j _, rfl⟩

omit [PeriodRings] [NumberField F] [NumberField K] in
theorem conjLevel_def (s : AbsGal F) : conjLevel i s = i.comp (.auto s⁻¹) := rfl

theorem conj (s : AbsGal F) (c : (X.galRes i).Z1)
    (hc : (X.galRes i).mkH1 c ∈ (X.galRes i).selmerOver p (above i.base T)) :
    ∃ d : (X.galRes (conjLevel i s)).Z1,
      (∀ g, d g = X.ρ s (c g)) ∧
      (X.selmerConj p T i s ⟨_, hc⟩).val = (X.galRes (conjLevel i s)).mkH1 d :=
  ⟨(X.conjLevelEquiv i s).congrZ1 c, fun _ => rfl, rfl⟩

end NumberField

section ChangeRepresentative

open Topology

variable {G H E : Type} [Group G] [Group H] [Field E]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  [TopologicalSpace E] [IsTopologicalRing E]
  (i : H →* G) (hi : IsOpenEmbedding i) (X : FRep E G)

include hi

-- As in `Transfer.continuous_corTerm` but with other representatives r.
private lemma continuous_term (r : G ⧸ i.range → G)
    (u : G → G ⧸ i.range → H)
    (hu : ∀ g a, r (g • a) * i (u g a) = g * r a)
    (c : (X.comp i).Z1) (f : X →ₗ[E] E) (a) :
    Continuous (fun g => f (X.ρ (r (g • a)) (c (u g a)))) := by
  have h : Continuous (fun g => u g a) := by
    apply hi.isInducing.continuous_iff.mpr
    change Continuous (fun g => i (u g a))
    simp_rw [fun g => (eq_inv_mul_iff_mul_eq).mpr (hu g a)]
    have : DiscreteTopology (G ⧸ i.range) :=
      QuotientGroup.discreteTopology_iff.mpr hi.isOpen_range
    have hr : Continuous (fun g : G => r (g • a)) :=
      continuous_of_discreteTopology.comp (continuous_id.smul continuous_const)
    exact hr.inv.mul (continuous_id.mul continuous_const)
  rw [continuous_iff_continuousAt]
  intro g
  refine ((c.continuous (f ∘ₗ X.ρ (r (g • a)))).comp h).continuousAt.congr ?_
  filter_upwards [eventually_smul_coset i hi a g] with g' hg'
  rw [hg']
  rfl

variable [Fintype (G ⧸ i.range)] [i.range.FiniteIndex]

-- Compare two transfers on cocycles directly: changing representatives by s
-- as below adds the boundary of x. The continuity check above means we
-- don't even need a hypothesis of continuous coefficient action here.
private lemma transfer_other (r : G ⧸ i.range → G)
    (hr : ∀ a, (r a : G ⧸ i.range) = a)
    (c : (X.comp i).Z1) :
    ∃ (u : G → G ⧸ i.range → H) (d : X.Z1),
      (∀ g a, r (g • a) * i (u g a) = g * r a) ∧
      (∀ g, d g = ∑ a, X.ρ (r (g • a)) (c (u g a))) ∧
      X.mkH1 d = X.mkH1 (X.corZ1 i hi c) := by
  choose s hs using show ∀ a : G ⧸ i.range, ∃ t, a.out * i t = r a from fun a => by
    obtain ⟨t, ht⟩ := QuotientGroup.eq.mp ((Quotient.out_eq a).trans (hr a).symm)
    exact ⟨t, eq_inv_mul_iff_mul_eq.mp ht⟩
  let u (g : G) (a : G ⧸ i.range) := (s (g • a))⁻¹ * (step i g a * s a)
  have he (g a) : s (g • a) * u g a = step i g a * s a := mul_inv_cancel_left ..
  have hu (g a) : r (g • a) * i (u g a) = g * r a := by
    rw [← hs (g • a), mul_assoc, ← map_mul, he, map_mul,
      ← mul_assoc, step_spec', mul_assoc, hs]
  let e (a : G ⧸ i.range) : X := X.ρ a.out (c (s a))
  let x := ∑ a, e a
  let f (g : G) : X := ∑ a, X.ρ (r (g • a)) (c (u g a))
  have term (g a) : e (g • a) + X.ρ (r (g • a)) (c (u g a)) =
      corTerm i X c g a + X.ρ g (e a) := by
    have pair (v w : H) (t : G) : X.ρ t (c (v * w)) =
        X.ρ t (c v) + X.ρ (t * i v) (c w) := by
      rw [c.map_mul, map_add, map_mul, Module.End.mul_apply]
      rfl
    have h := pair (s (g • a)) (u g a) (g • a).out
    rw [hs, he, pair, step_spec', map_mul, Module.End.mul_apply] at h
    exact h.symm
  have hf (g) : f g = X.corZ1 i hi c g + X.ρ g x - x := by
    rw [eq_sub_iff_add_eq', corZ1_apply, finsum_eq_sum_of_fintype]
    unfold f x
    rw [map_sum]
    conv_lhs => lhs; rw [← Equiv.sum_comp (MulAction.toPerm g) e]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => term g a)
  let d : X.Z1 := .mk f
    (by
      intro g k
      rw [hf, hf, hf, (X.corZ1 i hi c).map_mul, map_mul, Module.End.mul_apply,
        map_sub, map_add]
      abel)
    (by
      intro l
      simp_rw [f, map_sum]
      exact continuous_finsetSum _ (fun a _ => continuous_term i hi X r u hu c l a))
  refine ⟨u, d, hu, fun _ => rfl, (mkH1_eq_mkH1 ..).mpr ⟨x, fun g => ?_⟩⟩
  rw [show d g = _ from hf g]
  abel

end ChangeRepresentative

open FinPlace

variable {F K L E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field L] [NumberField L] [Field E]

theorem down [PeriodRings] (p : ℕ) [Fact p.Prime] [TopologicalSpace E]
    [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F))
    (i : ClosureHom F K) (j : ClosureHom K L)
    [Fintype (AbsGal K ⧸ j.range)]
    (r : AbsGal K ⧸ j.range → AbsGal K)
    (hr : ∀ a, (r a : AbsGal K ⧸ j.range) = a)
    (c : (X.galRes (j.comp i)).Z1)
    (hc : (X.galRes (j.comp i)).mkH1 c ∈
      (X.galRes (j.comp i)).selmerOver p (above (j.comp i).base T)) :
    ∃ (u : AbsGal K → AbsGal K ⧸ j.range → AbsGal L) (d : (X.galRes i).Z1),
      (∀ g a, r (g • a) * j.galMap (u g a) = g * r a) ∧
      (∀ g, d g = ∑ a, X.ρ (i.galMap (r (g • a))) (c (u g a))) ∧
      (X.selmerDown p T i j ⟨_, hc⟩).val = (X.galRes i).mkH1 d := by
  let b := (X.galComposite i j).congrZ1.symm c
  have hb (g) : b g = c g := by
    have h : (X.galComposite i j).congrZ1 b = c := LinearEquiv.apply_symm_apply ..
    exact (X.galComposite_apply i j _).symm.trans (congrArg (fun z => z g) h)
  obtain ⟨u, d, hu, hd, hd'⟩ := transfer_other j.galMap.toMonoidHom
    (j.isOpenEmbedding_galMap j.finite) (X.galRes i) r hr b
  refine ⟨u, d, hu, fun g => (hd g).trans ?_, hd'.symm⟩
  exact Finset.sum_congr rfl (fun a _ => congrArg _ (hb _))

/- Degree zero: trace lands in the invariants. Use Quotient.out;
as usual changing representatives doesn't affect any term. -/
omit [NumberField F] [NumberField K] [NumberField L] in
theorem trace_mem
    (X : FRep E (AbsGal F)) (i : ClosureHom F K) (j : ClosureHom K L)
    [Fintype (AbsGal K ⧸ j.range)]
    (x : X) (hx : x ∈ (X.galRes (j.comp i)).ρ.invariants) :
    (∑ a : AbsGal K ⧸ j.range, X.ρ (i.galMap a.out) x) ∈ (X.galRes i).ρ.invariants := by
  intro g
  change X.ρ (i.galMap g) _ = _
  have h (a : AbsGal K ⧸ j.range) :
      X.ρ (i.galMap g) (X.ρ (i.galMap a.out) x) = X.ρ (i.galMap (g • a).out) x := by
    have hstep :
        (g • a).out * j.galMap (step j.galMap.toMonoidHom g a) = g * a.out :=
      step_spec' _ _ _
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← hstep,
      map_mul, ← ClosureHom.comp_galMap_apply, map_mul, Module.End.mul_apply]
    exact congrArg _ (hx _)
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun a _ => h a)).trans
    (Equiv.sum_comp (MulAction.toPerm g)
      (fun a : AbsGal K ⧸ j.range => X.ρ (i.galMap a.out) x))

/- Also pin down the coefficient identification in art:descent. -/

open scoped TensorProduct

theorem exists_decompose {G : Type} [Group G] (X τ : FRep E G) :
    ∃ e : (X.tensor τ.dual).Equiv (τ.linHom X),
      ∀ (x : X) (f : τ →ₗ[E] E) (t : τ),
        (show τ →ₗ[E] X from e (x ⊗ₜ[E] f)) t = f t • x :=
  ⟨(Representation.TensorProduct.comm X.ρ τ.ρ.dual).trans
    (.dualTensorHom τ.ρ X.ρ), fun _ _ _ => rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.ArithCheck
