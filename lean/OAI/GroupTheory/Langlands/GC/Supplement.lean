module

public import OAI.GroupTheory.Langlands.GC.Echo.Peak
public import OAI.GroupTheory.Langlands.GC.Visit.ArithCore
public import OAI.GroupTheory.Langlands.GC.DevDetector
import OAI.NumberTheory.Langlands.LocalFieldUnram

/-!
# Compact detection supplement
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open CFT

variable [LocalFormation]

private theorem local_card {E : Type} [NontriviallyNormedField E] [LocalFld E]
    [IsUltrametricDist E] {M : GMod (AbsGal E)} {n : ℕ} [NeZero n] (c : KSeq n M) :
    Nat.card (M.H 2) = n := by
  let r := ClosureHom.of (algebraMap E (unram E n))
  have fin : r.base.Finite :=
    RingHom.finite_algebraMap.mpr (by infer_instance)
  have d : r.base.degree = n := by simp [r,finrank_unram]
  have k : IsInvariant n c.val.toMultiplicative := by
    refine ⟨c.val_injective,fun x ↦ ?_⟩
    change x.toAdd ∈ c.val.range ↔ n • x.toAdd = 0
    rw [c.val_range]
    exact and_iff_right_of_imp fun h ↦ invariant_range r fin (by rw [d]; exact h)
  exact k.card (NeZero.ne _)

variable {p : ℕ} [hp : Fact p.Prime] {S : Finset (Place ℚ)} (F : Frame S p)

variable [BrauerInjection]

private theorem bd [BrauerSum] (h : Rich p S) :
    Nat.card ((GS.locs S).bd F.μ 2).range = p := by
  have := F.dual.discrete
  let c := Trace.tor F.d
  have ready : Spot.Ready (GS.locs S) p (Echo.inv F) (Echo.star h.toAmple) := by
    refine ⟨F.dual,h.two (show p ∣ p^1 by simp) c,fun v x y e ↦ ?_,
      Trace.sum F.d h.toAmple,?_⟩
    · apply (c.res v.val.loc).val_injective
      rw [← Trace.val_tor _ (show p ∣ p^1 by simp),← Trace.val_tor _ (show p ∣ p^1 by simp)]
      exact e
    · exact local_card (c.res (Echo.center p).loc)
  exact Spot.card ready (fun v hv _ ↦ Echo.peak F h.toAmple v hv)

omit [BrauerInjection] [LocalFormation] in
private theorem hzero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : GMod G) (h : A.Triv) :
    Nat.card (A.H 0) = Nat.card A :=
  Nat.card_congr (A.h0Equiv.toEquiv.trans (Equiv.subtypeUnivEquiv (fun x g ↦ h g x)))

omit [BrauerInjection] [LocalFormation] in
private theorem binary {G : Type} [Group G] [TopologicalSpace G]
    (A : GMod G) [DiscreteTopology A] (h : Nat.card A = 2) : Nonempty (Line 2 A) := by
  obtain ⟨b⟩ : Nonempty (A ≃+ ZMod 2) := by
    apply Eq.mp (congrArg (fun n ↦ Nonempty (A ≃+ ZMod n)) h)
    exact ⟨(zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card h)).symm⟩
  refine ⟨⟨fun g x ↦ ?_,inferInstance,b⟩⟩
  by_cases hx : x = 0
  · rw [hx,map_zero]
  have ne : A.ρ g x ≠ 0 := by
    intro k
    apply hx
    rw [← A.act_one x,← inv_mul_cancel g,A.act_mul,k,map_zero]
  apply b.injective
  exact (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y)
    _ _ ((map_ne_zero_iff _ b.injective).mpr ne) ((map_ne_zero_iff _ b.injective).mpr hx)

private theorem dyadic (h : Mark p S) (e : p = 2) :
    Nat.card ((GS.locs S).Hc F.μ 1) = 2 ^ (S.card - 1) := by
  subst p
  let L := GS.locs S
  have := F.dual.discrete
  obtain ⟨l⟩ := binary F.μ F.dual.card_tor
  have d := h.detect l (Trace.tor F.d)
  have := F.nonempty.to_subtype
  have z : Nat.card (L.P F.μ 0) = Nat.card (F.μ.H 0) * Nat.card (L.Hc F.μ 1) :=
    SES.card ⟨L.injective_locH_zero _, L.exact_bd _ 0, L.surjective_bd _ 0 d.one⟩
  rw [hzero _ l.triv,l.card,Nat.card_pi] at z
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 from by decide)
  rw [← z,← pow_succ',Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr F.nonempty))]
  have hc : Fintype.card L.I = S.card := Fintype.card_coe _
  rw [← hc,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_congr rfl fun v _ ↦ (hzero (F.μ.res (L.r v)) (fun _ ↦ l.triv _)).trans l.card

theorem supplement [Sampling] [BrauerSum] [Duality.ProjectiveDevissage] [Duality.LocalEuler] :
    Detector.Theory := by
  constructor
  intro p hp N
  obtain ⟨L,_,_,E,_,_,f,r,P,le,h⟩ := setup p N
  refine ⟨f.kernel,le,?_⟩
  filter_upwards [h] with S ⟨a,⟨u⟩,_⟩
  exact ⟨a.F.d,Detector.level_mu a.F a.align a.s,a.F.dual.card_tor,bd a.F a.mark.toRich,
    dyadic a.F a.mark,
    Detector.devissage a.F a.align le u.o a.s (u.detect_base P.2) u.core⟩

end OAI.GroupTheory.Langlands.GC
