module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev

/-!
# A place of focus

Find a place where local classes are freely prescribable:
split coefficients and roots of unity, use Kummer approximation,
then transfer. We can impose additional splitting, e.g. for
a finite set of cocycles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep

open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

private lemma deg_one_descent (h : ∃ᶠ w : FPlace L in cofinite, w.localDegree = 1) :
    ∃ᶠ v : FPlace K in cofinite, v.localDegree = 1 := by
  intro h'
  obtain ⟨w,hw,hne⟩ := (h.and_eventually ((FPlace.tendsto_below K).eventually h')).exists
  rw [w.localDegree_tower K] at hw
  exact hne (mul_eq_one.mp hw).1

omit [Places K] [Places L] in
private lemma exists_galois :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra L E)
      (_ : Algebra K E), IsGalois K E := by
  let E := IntermediateField.normalClosure K L (AlgebraicClosure L)
  have := NumberField.of_module_finite K E
  exact ⟨E, _, this, inferInstance, inferInstance, ⟨⟩⟩

private lemma deg_one (K : Type) [Field K] [NumberField K] [Places K] :
    ∃ᶠ v : FPlace K in cofinite, v.localDegree = 1 := by
  obtain ⟨E,_,_,_,a,h⟩ := exists_galois (K := ℚ) (L := K)
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  let := Classical.choice (Places.nonempty E)
  exact deg_one_descent (P1.frequently_localDegree_one E)

private lemma loc_small {v : Place K} {w : Place L}
    (h : w.below K = v) (hw : w.relDegree K = 1)
    {U : Subgroup (GalAbs K)} [U.Normal]
    (hi : ∀ σ, GalAbs.restrict i σ ∈ U) (τ) :
    v.loc τ ∈ U := by
  let := w.completionAlg h
  have := (w.isCompletionTower h).finiteDimensional
  have he : (localRestrict h).range = ⊤ :=
    Subgroup.index_eq_one.mp ((GalAbs.index_range_restrict (localLift h)).trans
      ((w.isCompletionTower h).finrank.trans hw))
  obtain ⟨σ,rfl⟩ : τ ∈ (localRestrict h).range := he.symm ▸ Subgroup.mem_top _
  have t := Ref.translator_comm i (.canon K) (.canon L) h σ
  rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc] at t
  exact t ▸ Subgroup.Normal.conj_mem' inferInstance _ (hi _) _

/-- A coefficient on which the Galois group acts trivially. -/
def Plain {G : Type} [Group G] [TopologicalSpace G] (M : CRep ℤ G) : Prop :=
  ∀ σ, M.ρ σ = 1

section Plain
variable {G : Type} [Group G] [TopologicalSpace G]
    {M N : CRep ℤ G}

lemma Plain.ap (h : Plain M) (σ) (x : M) : M.ρ σ x = x := by rw [h]; rfl

lemma Plain.of_surj (h : Plain M) (f : M ⟶ N) (hf : Function.Surjective f) :
    Plain N := by
  refine fun σ => LinearMap.ext fun y => ?_
  obtain ⟨x,rfl⟩ := hf y
  rw [← f.comm, h.ap]
  rfl

lemma Plain.res {H : Type} [Group H] [TopologicalSpace H] (h : Plain M) (φ : H →ₜ* G) :
    Plain (M.res φ) := fun σ => h (φ σ)

def Plain.hom [DiscreteTopology M] (h : Plain M) (h' : Plain N) (f : M →+ N) :
    M ⟶ N := Hom.ofAdd f (fun σ x => by rw [h.ap,h'.ap]) continuous_of_discreteTopology

end Plain

def rootIso (F : Type) [Field F] [CharZero F] (n : ℕ) [NeZero n] :
    ZMod n ≃+ muRep F n :=
  (ZMod.ringEquivCongr (muRep.card F n).symm).toAddEquiv.trans
    (zmodAddCyclicAddEquiv inferInstance)

variable {n : ℕ} [NeZero n]

lemma focus_mu (v : Place K) : Focus v (muRep K n) := by
  classical
  intro y S hS
  let Y := Pi.single (M := fun u => (here u (muRep K n)).H1) v y
  let e (u : Place K) : (here u (muRep K n)).H1 ≃ₗ[ℤ] (muRep u.Completion n).H1 :=
    let i := asIso (muRep.along n u.prolong)
    h1Congr i
  let s := insert v S
  have : Finite s := hS.insert v
  obtain ⟨x,hx⟩ := muRep.locAbsH1_surjective (fun u : s => u.val) Subtype.val_injective
    (.canon K) (fun u => e u.val (Y u.val))
  have hh (u : Place K) (hu : u ∈ s) : loc u (muRep K n) x = Y u := by
    apply (e u).injective
    have hu := congrFun hx ⟨u,hu⟩
    unfold muRep.locAbsH1 muRep.alongH1 at hu
    beta_reduce at hu
    rw [mapH1_eq] at hu
    exact hu
  exact ⟨x, (hh v (Or.inl rfl)).trans (Pi.single_eq_same _ _),
    fun u hu hne => (hh u (Or.inr hu)).trans (Pi.single_eq_of_ne hne _)⟩

variable {ι : Type} [Finite ι]
    {M : CRep ℤ (GalAbs K)} [DiscreteTopology M] (e : M ≃+ (ι → ZMod n))

include e in
lemma focus_free (hM : Plain M) (hμ : Plain (muRep K n)) (v : Place K) : Focus v M := by
  classical
  let := Fintype.ofFinite ι
  let r := rootIso K n
  refine focus_of_sum (focus_mu (n := n) v)
    (fun j : ι => hM.hom hμ (r.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ j).comp e.toAddMonoidHom)))
    (fun j => hμ.hom hM
      (e.symm.toAddMonoidHom.comp ((AddMonoidHom.single _ j).comp r.symm.toAddMonoidHom))) ?_
  intro x
  apply e.injective
  rw [map_sum]
  change (∑ j : ι, e (e.symm (Pi.single j (r.symm (r (e x j)))))) = _
  simp only [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  ext k
  rw [Finset.sum_apply, Fintype.sum_eq_single k, Pi.single_eq_same]
  exact fun j h => Pi.single_eq_of_ne h.symm _

include e in
omit [Places L] in
private lemma frequently_of_quotient [Normal K L] {P : GalAbs K → Prop}
    (a : L →ₐ[K] AlgebraicClosure K)
    (h : ∀ σ ∈ (GalAbs.quotient a).ker, P σ ∧ M.ρ σ = 1 ∧ (muRep K n).ρ σ = 1) :
    ∃ᶠ v : FPlace K in cofinite, (∀ τ, P (v.loc τ)) ∧ Focus (.finite v) M := by
  let := Classical.choice (Places.nonempty L)
  obtain ⟨i,rfl⟩ := GalAbs.embedding_surjective a
  have hi (σ) : GalAbs.restrict i σ ∈ (GalAbs.quotient (GalAbs.embedding i)).ker :=
    (GalAbs.mem_quotient_ker ..).mpr (GalAbs.restrict_embedding i σ)
  have hM : Plain (over i M) := fun σ => (h _ (hi σ)).2.1
  have hμ : Plain (over i (muRep K n)) := fun σ => (h _ (hi σ)).2.2
  have hμ' := hμ.of_surj (muRep.along n i) (muRep.map_bijective n i.toRingHom).2
  intro h'
  obtain ⟨w,hw,hne⟩ :=
    ((deg_one L).and_eventually ((FPlace.tendsto_below K).eventually h')).exists
  have hw1 : (Place.finite w).relDegree K = 1 :=
    (mul_eq_one.mp ((w.localDegree_tower K).symm.trans hw)).2
  refine hne ⟨fun τ => (h _ (loc_small i rfl hw1 hi τ)).1,
    Focus.descend i rfl hw1 (focus_free (M := over i M) e hM hμ' _)⟩

omit [Places K] [NumberField K] in
lemma eventually_rho (M : CRep ℤ (GalAbs K)) [Finite M] [DiscreteTopology M] :
    ∀ᶠ σ in 𝓝 1, M.ρ σ = 1 := by
  suffices ∀ᶠ σ in 𝓝 1, ∀ x, M.ρ σ x = x from this.mono fun _ h => LinearMap.ext h
  refine eventually_all.mpr fun x => ?_
  have h : Continuous (fun σ => M.ρ σ x) := continuous_ρ continuous_id continuous_const
  exact (h.tendsto 1).eventually (p := fun y => y = x) (by simp [nhds_discrete])

include e in
lemma frequently_focus {P : GalAbs K → Prop} (hP : ∀ᶠ σ in 𝓝 1, P σ) :
    ∃ᶠ v : FPlace K in cofinite, (∀ τ, P (v.loc τ)) ∧ Focus (.finite v) M := by
  have : Finite M := .of_equiv _ e.symm.toEquiv
  obtain ⟨L,h⟩ := GalAbs.exists_quotient_ker_subset
    (hP.and ((eventually_rho M).and (eventually_rho (muRep K n))))
  have := NumberField.of_module_finite K L
  exact frequently_of_quotient e L.val (fun _ hx => h hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
