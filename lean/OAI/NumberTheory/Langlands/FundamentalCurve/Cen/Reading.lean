module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Effective
import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Scenes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

private lemma test_iff (P : LProfile G) (A B : Profile G) :
    Test P A B ↔ ∃ t, (P.trunc t).Rect A B := by
  constructor
  · intro h
    let f (z : TimeGroup G × TimeGroup G) := |(z.1 * z.2⁻¹).1.toAdd|
    have hc : Continuous f := by unfold f; fun_prop
    obtain ⟨t,ht⟩ := ((A.hasCompactSupport.prod B.hasCompactSupport).image hc).bddAbove
    refine ⟨t+1,?_⟩
    intro v u hv hu
    have hlt : f (v,u) < t+1 := lt_of_le_of_lt
      (ht ⟨(v,u), ⟨subset_tsupport _ hv.ne', subset_tsupport _ hu.ne'⟩, rfl⟩)
      (lt_add_one t)
    rw [LProfile.trunc_coe, Set.indicator_of_mem (by exact hlt)]
    exact h _ _ hv hu
  · rintro ⟨t,ht⟩ v u hv hu
    exact (ht hv hu).trans (P.trunc_le t _)

lemma record_proof [T2Space G] [SecondCountableTopology G] [KernelAPI] : Reading s where
  slot x := ⟨x.neutral, x.mu_pos, x.rank⟩
  reversal P Q := ⟨P.mass_rev, P.rev_rev, P.rev_add Q⟩
  box := box_cyl
  empty_edge g h := bond_zero g h
  rectangles y x P := by
    rw [diag_eq_iInf]
    apply eq_of_forall_le_iff; intro X
    simp only [(x.M.good.pair y.M.good).rectangles x.paid_nn y.paid_nn (P.trunc_lower _),
      le_iInf_iff, test_iff]
    constructor
    · rintro h A B ⟨t,ht⟩; exact h t A B ht
    · intro h t A B ht; exact h A B ⟨t,ht⟩
  flip g h P := bond_rev g h P
  ae g h _ _ hPQ := Same.bond hPQ g h
  lift L a := rational_cyl a L.rat
  cyl_trans := cyl_cyl
  cofinite := by
    intro k t hk hs he
    refine { hk with sample := hs, contact := ?_ }
    intro γ hg
    have ha := γ.tendsto_prime.eventually he
    have ht : γ.Selected t := (hg.and ha).mono fun _ h => h.2.1 h.1
    have hu : s.theta =ᶠ[γ.filter] t.theta :=
      ha.mono fun _ h => Prod.ext rfl (congrFun h.2 _)
    have hv : γ.theta s = γ.theta t := tendsto_nhds_unique_of_eventuallyEq
      (γ.tendsto_theta s) (γ.tendsto_theta t) hu
    rw [hv]; intro w; exact hk.contact γ ht
  scene := Scene.nonempty
  read := Venue.rank_scene
  zero := Venue.rank_zero

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
