module

public import OAI.NumberTheory.Langlands.Representation.Evaluation
public import OAI.NumberTheory.Langlands.ArtinSmooth
public import OAI.NumberTheory.Langlands.FRep.ClassDefs
public import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple

/-!
# Evaluation decomposition for smooth representations of profinite groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

abbrev SmoothIrr (k G : Type) [Field k] [Group G] [TopologicalSpace G] :=
  {a : Class k G // a.out.Simple ∧ a.out.OpenKer}

abbrev SmoothIrr.out {k G : Type} [Field k] [Group G] [TopologicalSpace G]
    (a : SmoothIrr k G) := a.val.out

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

open Langlands Langlands.FRep
open scoped MonoidAlgebra

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}


open Classical
open scoped _root_.TensorProduct

private lemma simple_mem (X : FRep k G) (h : X.Simple) (ho : X.OpenKer)
    (f : X.ρ.IntertwiningMap ρ) (x) :
    f x ∈ LinearMap.range (ρ.modesEval SmoothIrr.out) := by
  let i : SmoothIrr k G :=
    ⟨X.cl, X.out_cl.simple.mpr h, X.out_cl.openKer.mpr ho⟩
  obtain ⟨e⟩ : i.out.Iso X := X.out_cl
  obtain ⟨y,rfl⟩ := e.surjective x
  exact ⟨DirectSum.of _ i (y ⊗ₜ[k] (f.comp e.toIntertwiningMap)),
    modesEval_of _ _ _ _⟩

private lemma semisimple_mem (X : FRep k G) (h : X.Semisimple) (ho : X.OpenKer)
    (f : X.ρ.IntertwiningMap ρ) (x) :
    f x ∈ LinearMap.range (ρ.modesEval SmoothIrr.out) := by
  revert ho f x
  apply h.induction
  · intro X Y i ih ho f x
    replace ih := ih (i.openKer.mpr ho)
    obtain ⟨e⟩ := i
    obtain ⟨x,rfl⟩ := e.surjective x
    exact ih (f.comp e.toIntertwiningMap) x
  · intro _ f x
    rw [Subsingleton.elim x 0, map_zero]
    exact Submodule.zero_mem _
  · rintro X Y hs _ ih ho f ⟨x,y⟩
    have hl := ho.of_injective (X.inl Y) (fun _ _ h => congrArg Prod.fst h)
    have hr := ho.of_injective (X.inr Y) (fun _ _ h => congrArg Prod.snd h)
    have eq : X.inl Y x + X.inr Y y = (x,y) := Prod.ext (add_zero _) (zero_add _)
    rw [← eq, map_add]
    exact Submodule.add_mem _ (simple_mem X hs hl (f.comp (X.inl Y)) x)
      (ih hr (f.comp (X.inr Y)) y)

private lemma viaRegular {H : Type} [Group H] [Finite H] (r : Representation k H V) :
    ∃ (Y : FRep k H) (y : Y), ∀ v, ∃ f : Y.ρ.IntertwiningMap r, f y = v := by
  let Y := FRep.of ((Algebra.lmul k k[H]).toMonoidHom.comp (MonoidAlgebra.of _ _))
  refine ⟨Y, (1 : k[H]), fun v =>
    ⟨⟨LinearMap.applyₗ v ∘ₗ r.asAlgebraHom.toLinearMap,
      fun g => LinearMap.ext fun (a : k[H]) => ?_⟩, ?_⟩⟩
  · change r.asAlgebraHom (MonoidAlgebra.of k H g * a) v = _
    rw [map_mul, asAlgebraHom_of]; rfl
  · change r.asAlgebraHom 1 v = _
    rw [map_one]; rfl

variable [CompactSpace G] [CharZero k]

private lemma regular (S : OpenNormalSubgroup G) :
    ∃ X : FRep k G, X.Semisimple ∧ X.OpenKer ∧
      ∃ x : X, ∀ v ∈ ρ.fixed S, ∃ f : X.ρ.IntertwiningMap ρ, f x = v := by
  let q := QuotientGroup.mk' S.toSubgroup
  obtain ⟨Y,y,hy⟩ := viaRegular (ρ.quotientToInvariants S.toSubgroup)
  refine ⟨Y.comp q, Y.semisimple_of_finite.comp_of_surjective (QuotientGroup.mk'_surjective _),
    Subgroup.isOpen_mono ?_ S.isOpen, y, fun v hv => ?_⟩
  · intro g hg
    change Y.ρ (q g) = 1
    rw [show q g = 1 from (QuotientGroup.eq_one_iff _).mpr hg, map_one]
  · obtain ⟨f,hf⟩ := hy ⟨v,hv⟩
    refine ⟨⟨(ρ.fixed S).subtype ∘ₗ f.toLinearMap, fun g => LinearMap.ext fun a => ?_⟩,
      congrArg Subtype.val hf⟩
    exact congrArg Subtype.val (f.isIntertwining _ _ (q g) a)

variable [TotallyDisconnectedSpace G]

/-- Admissibility from finiteness of the multiplicity spaces for all Artin tests. -/
lemma admissible_of_artin
    (h : ∀ X : FRep k G, X.OpenKer → FiniteDimensional k (X.ρ.IntertwiningMap ρ)) :
    ρ.Admissible := by
  intro S hS
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hS S.one_mem
  obtain ⟨X,-,ho,x,hx⟩ := regular (ρ := ρ) N
  have := h X ho
  let l := LinearMap.applyₗ x ∘ₗ IntertwiningMap.toLinearMapl X.ρ ρ
  exact Submodule.finiteDimensional_of_le (show ρ.fixed S ≤ LinearMap.range l from
    fun v hv => hx v (fun g => hv ⟨g,hN g.property⟩))

variable [IsAlgClosed k]

/-- Evaluation decomposition for smooth representations of profinite groups. -/
theorem Smooth.modes (h : ρ.Smooth) : ρ.Modes SmoothIrr.out := by
  refine ⟨ρ.modesEval_injective _ (fun i => i.2.1)
    (fun _ _ hn he => hn (Subtype.ext (Class.iso_out.mp he))), fun v => ?_⟩
  obtain ⟨_,hu,ho,h1⟩ := mem_nhds_iff.mp (h v)
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  obtain ⟨X,hs,ho,x,hx⟩ := regular (ρ := ρ) N
  obtain ⟨f,rfl⟩ := hx v fun g => hu (hN g.property)
  exact semisimple_mem X hs ho f x

theorem Smooth.equiv_of_mult (h : ρ.Smooth) (ha : ρ.Admissible)
    (s : σ.Smooth) (sa : σ.Admissible)
    (he : ∀ X : FRep k G, X.Simple → X.OpenKer → X.multIn ρ = X.multIn σ) :
    Nonempty (ρ.Equiv σ) := by
  refine (h.modes.exists_equiv s.modes ?_).nonempty
  intro i
  haveI := i.2.2.intertwining_finite ha
  haveI := i.2.2.intertwining_finite sa
  exact LinearEquiv.ofFinrankEq _ _ (he i.out i.2.1 i.2.2)

end OAI.NumberTheory.Langlands.Representation

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

open Classical Langlands Langlands.FRep
open scoped DirectSum _root_.TensorProduct

lemma Modes.finite_support {k : Type} [Field k] {G I V : Type*} [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k G V} {A : I → FRep k G} (h : ρ.Modes A) :
    {i | (A i).multIn ρ ≠ 0}.Finite := by
  let M (i : I) := (A i) ⊗[k] (A i).ρ.IntertwiningMap ρ
  have : FiniteDimensional k (⨁ i, M i) := FiniteDimensional.of_injective _ h.1
  let b := Module.finBasis k (⨁ i, M i)
  refine (Set.finite_iUnion (fun j => (b j).support.finite_toSet)).subset ?_
  intro i hi
  by_contra hn
  have hz : DirectSum.component k I M i = 0 :=
    b.ext fun j => by
      by_contra he
      exact hn (Set.mem_iUnion.mpr ⟨j, DFinsupp.mem_support_iff.mpr he⟩)
  have ht (z : M i) : z = 0 :=
    (DirectSum.of_eq_same i z).symm.trans (DFunLike.congr_fun hz (DirectSum.of M i z))
  have hf (f : (A i).ρ.IntertwiningMap ρ) : f = 0 :=
    DFunLike.ext _ _ fun x =>
      show f x = 0 by rw [← modeEval_tmul, ht (x ⊗ₜ[k] f), map_zero]
  have : Subsingleton ((A i).ρ.IntertwiningMap ρ) := ⟨fun x y => (hf x).trans (hf y).symm⟩
  exact hi Module.finrank_zero_of_subsingleton

end OAI.NumberTheory.Langlands.Representation
