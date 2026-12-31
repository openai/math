module
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Clock.Compact
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
Localization a point at a time.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {k : Type} [Field k]

lemma finiteSpec {A : CommAlgCat.{0} ℤ} [IsDomain A] [Finite (Spec A).Pt]
    (f : Spec A ⟶ spec k) (hf : LocallyFiniteType f) :
    Subsingleton (Spec A).Pt ∧ FiniteMap f := by
  obtain ⟨f,rfl⟩ : ∃ φ : aff k ⟶ A, Spec.map φ = f := ⟨_,ofPoint_app_id _⟩
  let r : k →+* A := f.hom.toRingHom
  have ft : r.FiniteType := hf.spec
  have := ft.isJacobsonRing
  have := Finite.of_equiv _ (ptSpec A).toEquiv
  have field : IsField A := by
    by_contra h
    exact Ring.ne_bot_of_isMaximal_of_not_isField
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (⊥ : PrimeSpectrum A)).mp
        isClosed_singleton) h rfl
  let := field.toField
  exact ⟨(ptSpec A).injective.subsingleton, (finiteMap_spec f).mpr
    (show r.Finite from RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr ft)⟩

variable {X U : Spc}

lemma finite_boundary_point {g : X ⟶ spec k} (hg : Proper g)
    {Z : Set X.Pt} (hZ : IsClosed Z) (fin : Z.Finite) (x : X.Pt) (hx : x ∈ Z) :
    ∃ (V : Spc) (i : V ⟶ X),
      ClosedImm i ∧ Set.range (ptMap i) = {x} ∧ FiniteMap (i ≫ g) := by
  have := hg.finiteType.locallyFiniteType.locNoetherian
  obtain ⟨A,_,_,i,hi,rfl⟩ := immersion_through x
  have : Finite (Spec A).Pt := by
    have sub : Set.range (ptMap i) ⊆ Z := by
      rintro _ ⟨y,rfl⟩
      exact ((origin_generic A).mem_closed_set_iff (hZ.preimage (continuous_ptMap i))).mp hx
        (Set.mem_univ y)
    exact (Set.finite_range_iff hi.pt.injective).mp (fin.subset sub)
  obtain ⟨_,h⟩ := finiteSpec (i ≫ g)
    ((lft_immersion hi).comp hg.finiteType.locallyFiniteType)
  let fc := (h.of_comp hg.separated).proper
  refine ⟨_,i,hi.closedImm fc.universallyClosed.isClosedMap.isClosed_range,
    Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_,rfl⟩),h⟩
  rintro _ ⟨y,rfl⟩
  exact congrArg (ptMap i) (Subsingleton.elim y _)

namespace Clock

variable {ℓ : ℕ} [Fact ℓ.Prime] [ProperAdic] [IntegralBC]
  {g : X ⟶ spec k} {j : U ⟶ X}

lemma finite_localize (c : Clock etale (spec k))
    [Finite (c.Fixed g)] [IsIso c.turn.σ] (hg : Proper g)
    (inv : InvertibleOn (spec k) ℓ) (low : Low ℓ c g)
    (hj : OpenImm j) (fin : ((Set.range (ptMap j))ᶜ).Finite)
    {B : Adic ℓ etale X} (gb : B.Good) (b : B.Hom B) :
    c.Equation g B b ↔ c.OpenEquation g (open_border hj) (B.pull j) (b.pull j) := by
  classical
  let Z := (Set.range (ptMap j))ᶜ
  have hZ : IsClosed Z := hj.pt.isOpen_range.isClosed_compl
  suffices ∀ t : Finset X.Pt, (t : Set X.Pt) ⊆ Z →
    ∀ (A : Adic ℓ etale X), A.Good →
    (∀ n (p : etale.Pt X), ¬ p.Hit j → p.loc ∉ t → Subsingleton ((A.obj n).pt p)) →
    ∀ (a : A.Hom A) (u : (A.pull j).Hom (B.pull j)), u.Bijective →
    u.comp (a.pull j) = (b.pull j).comp u →
      (c.Equation g A a ↔ c.OpenEquation g (open_border hj) (B.pull j) (b.pull j)) by
    refine this fin.toFinset (by simp [Z]) B gb ?_ b _ ((B.pull j).bijective_id) rfl
    intro n p np nl
    rw [hit_immersion hj.immersion] at np
    exact (nl (fin.mem_toFinset.mpr np)).elim

  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ A _ s a u hu e
    exact c.equation_extension g (open_border hj) (fun n p h => s n p h (by simp)) hu e
  | @insert x t _ ih =>
    intro ht A ga s a u hu e
    have hx : x ∈ Z := ht (Finset.mem_insert_self ..)
    obtain ⟨_,i,hi,ri,hf⟩ := finite_boundary_point hg hZ fin x hx
    have ho : IsOpen ({x} : Set X.Pt)ᶜ := ri ▸ hi.pt.isClosed_range.isOpen_compl
    let v := (X.onSet ({x} : Set X.Pt)ᶜ).ι
    have hv : OpenImm v := openImm_onSet ho
    have rv : Set.range (ptMap v) = ({x} : Set X.Pt)ᶜ := range_ptMap_onSet _
    have ch := etChart hv.etale
    rw [c.localize g hg inv hv hi (by rw [rv,ri,compl_compl]) hf low ga,
      ← c.cut_equation g _ ch]
    refine ih (fun y h => ht (Finset.mem_insert_of_mem h)) _ (ga.cut hv.immersion ch)
      ?_ _ (u.comp ((A.uncut ch).pull j)) (hu.comp ?_) ?_
    · intro n p np nl
      by_cases he : p.loc = x
      · refine A.supported_cut ch n p ?_
        rw [hit_immersion hv.immersion,rv,he]; simp
      · have := s n p np (by simpa [he] using nl)
        exact (A.injective_uncut ch n p).subsingleton
    · intro n q
      have hit : (q.map j).Hit v := by
        rw [hit_immersion hv.immersion,rv]
        intro he
        have hy : (q.map j).Hit j := ⟨q,rfl⟩
        rw [hit_immersion hj.immersion, (show (q.map j).loc = x from he)] at hy
        exact hx hy
      obtain ⟨p,hp⟩ := hit
      change Function.Bijective (((A.uncut ch).app n).pt (q.map j))
      rw [← hp]
      exact A.pull_uncut ch n p
    · rw [assoc, ← Adic.Hom.pull_comp, a.uncut, Adic.Hom.pull_comp, ← assoc, e, assoc]

end Clock
end OAI.AlgebraicGeometry.Langlands.TrCurve
