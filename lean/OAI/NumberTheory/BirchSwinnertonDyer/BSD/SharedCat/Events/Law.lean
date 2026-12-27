module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Screen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Instances
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Joint
import Mathlib.MeasureTheory.Measure.Support

/-!
# Finite compatibility → event resolution
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

open Set TopologicalSpace MeasureTheory
open scoped RankMetric
variable [Length.Complete C]
variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
  [CompactSpace P] [MetrizableSpace P]
variable {ι : Type*} [Countable ι] {z : ι → End X} {u : ι → Set P}

/-- Countably many mutually commuting tests. If the survival (positive stable rank) of a
product implies the compatibility of avoiding the indicated open sets, we have a resolution. -/
theorem exists_screens
    (hu : ∀ i, IsOpen (u i))
    (sep : ∀ p q : P, p ≠ q → ∃ i j, p ∈ u i ∧ q ∈ u j ∧ z j = 1 - z i)
    (hc : ∀ i j, Commute (z i) (z j))
    (compat : ∀ l : List ι, stableRank (l.map z).prod ≠ 0 → ∃ p, ∀ i ∈ l, p ∉ u i) :
    ∃ E : Events P (End X), E.IsCountablyAdditive ∧ ∀ i, E.Screens (u i) (z i) := by
  let r (i : ι) : Set (ι → Bool) := {w | w i = true}
  have hr (i : ι) : IsClopen (r i) := (isClopen_discrete {true}).preimage (continuous_apply i)
  obtain ⟨E, hE, ev⟩ := HasCube.exists_indexed (fun i ↦ live (z i)) (fun _ ↦ live_idempotent _)
    (fun i j ↦ live_commute (live_commute (hc j i)).symm)
  change ∀ i, E (r i) = _ at ev
  let K := E.measure.support
  have hK : IsClosed K := Measure.isClosed_support
  have mass {w} (hw : w ∈ K) {s} (hs : IsOpen s) (h : w ∈ s) : E s ≠ 0 := by
    rw [Ne, ← E.compl_mem_ae_iff hs.measurableSet, ← hE.ae_measure,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact ((Measure.mem_support_iff_forall _).mp hw s (hs.mem_nhds h)).ne'
  have surv {w} (hw : w ∈ K) (l : List ι) (h : ∀ i ∈ l, w ∈ r i) :
      stableRank (l.map z).prod ≠ 0 := by
    obtain ⟨s,hs,hws,es⟩ : ∃ s, IsOpen s ∧ w ∈ s ∧ E s = live (l.map z).prod := by
      induction l with
      | nil => exact ⟨_, isOpen_univ, mem_univ _, by simp⟩
      | cons i l ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at h
        obtain ⟨s,hs,hws,es⟩ := ih h.2
        refine ⟨_, (hr i).isOpen.inter hs, ⟨h.1, hws⟩, ?_⟩
        rw [E.inter (hr i).isOpen.measurableSet hs.measurableSet, ev, es,
          List.map_cons, List.prod_cons, live_mul]
        refine Commute.list_prod_right _ _ ?_
        simpa using (fun j (_ : j ∈ l) ↦ hc i j)
    rw [Ne, ← live_eq_zero, ← es]
    exact mass hw hs hws
  let Good (w : ι → Bool) (p : P) := ∀ i, w ∈ r i → p ∉ u i
  have ex {w} (hw : w ∈ K) : ∃ p, Good w p := by
    by_contra! h
    have hc : Set.univ ⊆ ⋃ i : {i // w ∈ r i}, u i := by
      intro p _
      obtain ⟨i,hi⟩ := not_forall.mp (h p)
      push Not at hi
      exact mem_iUnion.mpr ⟨⟨i,hi.1⟩,hi.2⟩
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ ↦ hu _) hc
    obtain ⟨p,hp⟩ := compat (s.toList.map Subtype.val)
      (surv hw _ (by
        intro i hi
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        exact j.2))
    obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hs (mem_univ p))
    exact hp i (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi,rfl⟩) hpi
  have uniq {w} (hw : w ∈ K) {p q} (hp : Good w p) (hq : Good w q) : p = q := by
    by_contra ne
    obtain ⟨i,j,hpi,hqj,e⟩ := sep p q ne
    apply mass hw ((hr j).compl.isOpen.inter (hr i).compl.isOpen)
      ⟨fun h ↦ hq _ h hqj, fun h ↦ hp _ h hpi⟩
    have ei := (hr i).isOpen.measurableSet
    have ej := (hr j).isOpen.measurableSet
    rw [E.inter ej.compl ei.compl, E.compl ej, E.compl ei, ev, ev, e,
      sub_mul, one_mul, live_one_sub, sub_self]
  let G : Set ((ι → Bool) × P) := {b | b.1 ∈ K ∧ Good b.1 b.2}
  have hg : IsClosed G := by
    refine (hK.preimage continuous_fst).inter ?_
    change IsClosed {b : (ι → Bool) × P | ∀ i, b.1 ∈ r i → b.2 ∉ u i}
    rw [_root_.Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    convert ((hr i).isOpen.prod (hu i)).isClosed_compl using 1
    ext; simp
  have := isCompact_iff_compactSpace.mp hg.isCompact
  let fst (b : G) := b.val.1
  have emb : MeasurableEmbedding fst := by
    refine (continuous_subtype_val.fst.isClosedEmbedding ?_).measurableEmbedding
    rintro ⟨⟨w,p⟩,hw,hp⟩ ⟨⟨w',q⟩,_,hq⟩ (e : w = w')
    subst w'
    cases uniq hw hp hq
    rfl
  have full : E (range fst) = 1 := by
    rw [← mem_ae_iff E emb.measurableSet_range, ← hE.ae_measure]
    apply mem_of_superset Measure.support_mem_ae
    intro w hw
    obtain ⟨p,hp⟩ := ex hw
    exact ⟨⟨(w,p),hw,hp⟩,rfl⟩
  refine ⟨_, (hE.pull emb full).push _ measurable_subtype_coe.snd, fun i ↦ ?_⟩
  rw [screens_iff (hu i).measurableSet, push_apply _ _ _ (hu i).measurableSet, pull_apply,
    ← ev i]
  suffices Disjoint _ _ from ⟨E.mul_of_disjoint this, E.mul_of_disjoint this.symm⟩
  rw [Set.disjoint_left]
  rintro w hw ⟨b,hb,rfl⟩
  exact b.2.2 i hw hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events
