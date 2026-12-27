module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Divisorial

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Sch

open AlgebraicGeometry Filter Topology

variable {R : Type} [CommRing R] {X : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]

private lemma pole_test (p : X.scheme.left) (f d : X.ffˣ)
    (hd : pole p f.val d) (z : Equation p) :
    eqn p d ≤ z ↔ 0 ≤ z ∧ -eqn p f ≤ z := by
  rw [neg_le_iff_add_nonneg]
  obtain ⟨e,rfl⟩ := eqn_surjective p z
  constructor
  · intro h
    exact ⟨(eqn_nonneg.mpr hd.1).trans h,
      (eqn_nonneg (f := d*f) |>.mpr hd.2.1).trans (add_le_add_left h _)⟩
  · rw [← eqn_mul,eqn_nonneg,eqn_nonneg]
    rintro ⟨hf,h⟩
    exact pole_le hd hf h

variable [IsNoetherianRing R] [LocallyOfFiniteType X.scheme.hom]
variable [∀ p, UniqueFactorizationMonoid (X.stalk p)]

private lemma positive_part (D : X.Cartier) :
    ∃ E : X.Cartier, ∀ p z, E p ≤ z ↔ 0 ≤ z ∧ D p ≤ z := by
  have key (p) : ∃ d, ∀ᶠ q in 𝓝 p, ∀ z, eqn q d ≤ z ↔ 0 ≤ z ∧ D q ≤ z := by
    obtain ⟨f,h⟩ := (-D).locally p
    obtain ⟨d,hd⟩ := PoleDen.exists (X.stalk p) f.val
    refine ⟨d,?_⟩
    filter_upwards [h,eventually_pole hd] with q hq eq z
    rw [pole_test q f d eq,hq,Cartier.neg_apply,neg_neg]
  choose d hd using key
  refine ⟨Cartier.mk (fun p => eqn p (d p)) ?_, fun p => (hd p).self_of_nhds⟩
  refine fun p => ⟨d p,?_⟩
  filter_upwards [hd p] with q h
  rw [le_antisymm_iff,h,← (hd q).self_of_nhds]
  exact ⟨le_rfl, ((hd q).self_of_nhds _).mpr ((h _).mp le_rfl)⟩

lemma exists_cartier_sup (D E : X.Cartier) :
    ∃ F : X.Cartier, ∀ p z, F p ≤ z ↔ D p ≤ z ∧ E p ≤ z := by
  obtain ⟨F,h⟩ := positive_part (E-D)
  refine ⟨F+D, fun p z => ?_⟩
  rw [Cartier.add_apply, ← le_sub_iff_add_le, h, sub_nonneg,
    Cartier.sub_apply,sub_le_sub_iff_right]

lemma exists_cartier_sup_family {I : Type*} [Finite I] [Nonempty I] (D : I → X.Cartier) :
    ∃ F : X.Cartier, ∀ p z, F p ≤ z ↔ ∀ i, D i p ≤ z := by
  classical
  let i₀ : I := Classical.ofNonempty
  have key (s : Finset I) :
      ∃ F : X.Cartier, ∀ p z, F p ≤ z ↔ D i₀ p ≤ z ∧ ∀ i ∈ s, D i p ≤ z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨D i₀,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨F,h⟩ := ih
      obtain ⟨E,k⟩ := exists_cartier_sup (D i) F
      exact ⟨E, fun p z => by rw [k,h,Finset.forall_mem_insert]; tauto⟩
  let := Fintype.ofFinite I
  obtain ⟨F,h⟩ := key Finset.univ
  refine ⟨F, fun p z => ?_⟩
  rw [h]
  simp only [Finset.mem_univ, forall_true_left]
  exact ⟨And.right,fun h => ⟨h i₀,h⟩⟩

open LineBundle

/-- Clearing simultaneous rational functions to sections. At each point
where all ratios to one coordinate are regular, that section generates. -/
lemma optimal_sections {I : Type*} [Finite I] (x : I → X.ff) (hx : ∃ i, x i ≠ 0) :
    ∃ (L : LineBundle X) (s : I → L.Section) (e : L.RFrame),
      (∀ i, x i = e.coord ((s i).app X.eta)) ∧
      ∀ p i, x i ≠ 0 → (∀ j, RegularFnAt (x j / x i) p) →
        p ∈ (s i).basicOpen.opens := by
  let U := {i // x i ≠ 0}
  have : Nonempty U := ⟨⟨_, hx.choose_spec⟩⟩
  let f (i : U) := Units.mk0 (x i) i.property
  obtain ⟨D,hD⟩ := exists_cartier_sup_family (fun i => -Cartier.principal (f i))
  obtain ⟨L,e,rfl⟩ := D.exists_div
  have le (i : U) (p) : -eqn p (f i) ≤ L.div e p := (hD p _).mp le_rfl i
  have sec (i) : ∃ s : L.Section, x i • e.val = s.app X.eta := by
    by_cases h : x i = 0
    · exact ⟨0,by simp [h]⟩
    let k : U := ⟨i,h⟩
    have d : 0 ≤ L.div (f k • e) := by
      rw [div_smul]
      exact fun p => neg_le_iff_add_nonneg'.mp (le k p)
    obtain ⟨s,hs⟩ := (LineBundle.div_nonneg _).mp d
    exact ⟨s,hs.symm⟩
  choose s hs using sec
  refine ⟨L, s, e, fun i => (e.eq_coord_iff ..).mpr (hs i), fun p i hi hr => ?_⟩
  let k : U := ⟨i,hi⟩
  rw [← Section.basisAt_iff,← hs]
  change BasisAt (f k • e).val _
  rw [← div_apply_zero, div_smul, Cartier.add_apply, Cartier.principal_apply]
  suffices eq : -eqn p (f k) = L.div e p by rw [←eq,add_neg_cancel]
  refine (le k p).antisymm ((hD p _).mpr fun j => ?_)
  change -eqn p (f j) ≤ _
  rw [neg_le_neg_iff,← sub_nonneg,← eqn_div,eqn_nonneg]
  rw [Units.val_div_eq_div_val]
  exact hr j

end Sch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
