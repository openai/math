module

public import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Fare
import OAI.NumberTheory.Langlands.GeoTransversalPi
import Mathlib.MeasureTheory.Group.Prod

/-!
# Cutting a transversal by tickets

Coordinates on a transversal for joint labels are pairs: a transversal
coordinate in the ordinary label space, and a relative offset. Restrict
them to a footprint, a mask of allowed relative offsets, and a pattern
of tests on both labels. This gives a Jordan mask; its area calibrates
exactly the meter on the corresponding tube of joint labels.
-/

@[expose] public section
open Set Filter Topology MeasureTheory MulOpposite

namespace OAI.NumberTheory.Langlands

lemma RegularSet.preimage {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    {s} (hs : RegularSet ν s) (hf : Continuous f) (h : Measure.QuasiMeasurePreserving f μ ν) :
    RegularSet μ (f ⁻¹' s) :=
  ⟨hs.measurableSet.preimage h.measurable,
    measure_mono_null (hf.frontier_preimage_subset _) (h.preimage_null hs.null)⟩

namespace Plaque.Geo

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace H] (G : Geo J D H) {Ω : Set H}

def clip (a : G.Foot) (k : Jordan G.ν) (s : Set (G.Track Ω)) : Set (H × H) :=
  {x | x.1 ∈ a.mask ∧ (G.shift a.base x.1,x.2) ∈ G.chargeSet k s}

namespace OK

open Topology.Langlands

variable {G} [Group J] [Group H] [MulAction Jᵐᵒᵖ D]
  [TopologicalSpace J] [TopologicalSpace D]
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [Nonempty D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  (ok : G.OK) {K : Subgroup J}
  {k : Jordan G.ν} {s : Set (G.Track Ω)}

set_option linter.unusedSectionVars false
include ok

lemma slice_ticket (hs : G.Ticket s) {g} (hg : g ∈ Ω) :
    G.Large ((fun d => ⟨d,g,hg⟩) ⁻¹' s) := by
  induction hs with
  | @leg b u hu =>
    have h := (ok.matches.large _).mp hu
    cases b
    · exact h
    · change G.Large ((G.shift · g) ⁻¹' u)
      simpa only [ok.as_shift] using ok.large_move h (g,1,1)
  | compl _ ih => exact ih.compl
  | union _ _ ih ih' => exact ih.union ih'


lemma regular_charge (hK : IsCO K) (hs : G.Ticket s) (hk : ↑k ⊆ Ω) (d : D) :
    RegularSet (G.ν.prod G.ν)
      ((fun x : H × H => (G.shift d x.1,x.2)) ⁻¹' G.chargeSet k s) := by
  let := ok.isHaarMeasure
  have reg : RegularSet (G.ν.prod G.ν) (Prod.snd ⁻¹' k) :=
    k.isJordan.1.preimage continuous_snd Measure.quasiMeasurePreserving_snd
  induction hs with
  | @leg b u hu =>
    have r := ok.regular_shift hK ((ok.matches.large _).mp hu) d
    rw [ok.charge_leg hk,preimage_inter]
    refine RegularSet.inter ?_ ?_
    · convert reg using 1; ext; simp
    cases b
    · exact r.preimage continuous_fst Measure.quasiMeasurePreserving_fst
    · convert r.preimage (continuous_fst.mul continuous_snd)
        (Measure.quasiMeasurePreserving_snd.comp
          (measurePreserving_prod_mul G.ν G.ν).quasiMeasurePreserving) using 1
      ext; simp [Function.uncurry, ok.shift_shift]
  | union _ _ ih ih' => rw [ok.charge_union,preimage_union]; exact ih.union ih'
  | compl _ ih =>
    convert reg.sdiff ih using 1
    ext ⟨x,y⟩
    simp only [mem_preimage, Set.mem_sdiff]
    by_cases h : y ∈ k
    · rw [ok.charge_mem hk _ h,ok.charge_mem hk _ h]
      simp [h]
    · exact iff_of_false (fun g => h g.1) (fun g => h g.1)

lemma clip_isJordan (hK : IsCO K) (hs : G.Ticket s) (hk : ↑k ⊆ Ω) (a : G.Foot) :
    IsJordan (G.ν.prod G.ν) (G.clip a k s) := by
  let := ok.isHaarMeasure
  refine ⟨(a.mask.isJordan.1.preimage continuous_fst Measure.quasiMeasurePreserving_fst).inter
    (ok.regular_charge hK hs hk a.base), ?_⟩
  exact (a.mask.isJordan.compact.prod k.isJordan.compact).of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ h => ⟨subset_closure h.1,subset_closure h.2.1⟩)
      (isClosed_closure.prod isClosed_closure))

private lemma cut_mass (hK : IsCO K) {t : Set D} (ht : G.Large t)
    (fix : Plaques.Fixed K t) {a : G.Foot} (ha : a.Reads K) :
    G.μ (a.tube K ∩ t) = G.ν (↑a.mask ∩ G.shift a.base ⁻¹' t) * G.vol K := by
  obtain ⟨m,le,hm,eq⟩ := ok.cut_tube hK ht fix a
  rw [← hm, ← eq]
  rw [← ok.frame_box]
  exact ok.calibration a.base
    (m.measurableSet.prod (hK.isOpen.measurableSet.prod MeasurableSet.univ))
    (InjOn.mono (prod_mono (fun _ h => subset_closure (le h)) Subset.rfl) ha)

lemma clip_mass (hK : IsCO K) (hs : G.Ticket s) (fix : Plaques.Fixed K s)
    (hk : ↑k ⊆ Ω) {a : G.Foot} (ha : a.Reads K) :
    (G.μ.prod G.ν).real (Prod.fst ⁻¹' a.tube K ∩ G.chargeSet k s)
      = (G.ν.prod G.ν).real (G.clip a k s) * G.vol.real K := by
  let := ok.prob; let := ok.isHaarMeasure; let := ok.vol_isHaarMeasure
  rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
  refine congrArg _ ?_
  rw [Measure.prod_apply_symm (((ok.small_tube hK a).measurableSet.preimage measurable_fst).inter
    (ok.charge_meas hk hs)), Measure.prod_apply_symm (ok.clip_isJordan hK hs hk a).measurableSet,
    ← lintegral_mul_const' (G.vol K) _ hK.isCompact.measure_lt_top.ne]
  refine lintegral_congr fun g => ?_
  let t := (fun x => (x,g)) ⁻¹' G.chargeSet k s
  suffices h : G.Large t ∧ Plaques.Fixed K t from ok.cut_mass hK h.1 h.2 ha
  by_cases hg : g ∈ k
  · rw [show t = (fun d => ⟨d,g,hk hg⟩) ⁻¹' s from Set.ext fun d => ok.charge_mem hk d hg]
    exact ⟨ok.slice_ticket hs _, fun j hj => Set.ext fun d =>
      Set.ext_iff.mp (fix j hj) ⟨d,g,hk hg⟩⟩
  · rw [show t = ∅ from subset_empty_iff.mp fun _ h => hg h.1]
    exact ⟨.empty, fun _ _ => rfl⟩

lemma sum_clip_le (hK : IsCO K) (hs : G.Ticket s) (fix : Plaques.Fixed K s)
    (hk : ↑k ⊆ Ω) {ι : Type*} {a : ι → G.Foot} (ha : ∀ i, (a i).Reads K)
    (d : Pairwise fun i j => Disjoint ((a i).tube K) ((a j).tube K)) (q : Finset ι) :
    ∑ i ∈ q, (G.ν.prod G.ν).real (G.clip (a i) k s) ≤ G.fare k s / G.vol.real K := by
  rw [le_div_iff₀ (ok.vol_pos hK),Finset.sum_mul]
  simp_rw [← ok.clip_mass hK hs fix hk (ha _)]
  have := ok.isHaarMeasure
  rw [fare_eq, ← measureReal_biUnion_finset _ _ _]
  · exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right) ok.charge_fin
  · exact fun i _ j _ h => ((d h).preimage Prod.fst).mono inter_subset_left inter_subset_left
  · exact fun i _ => ((ok.small_tube hK _).measurableSet.preimage measurable_fst).inter
      (ok.charge_meas hk hs)
  · exact fun i _ => (lt_of_le_of_lt (measure_mono inter_subset_right)
      (lt_top_iff_ne_top.mpr ok.charge_fin)).ne

lemma clip_iff (hs : G.Ticket s) {a : G.Foot} {z : G.Track Ω} {x : H × H}
    (hx : x.1 ∈ a.mask) (hg : x.2 ∈ k) (he : z.g = x.2)
    (hb : G.Blur z.left (G.shift a.base x.1)) :
    x ∈ G.clip a k s ↔ z ∈ s := by
  obtain ⟨u,g⟩ := x
  obtain ⟨d,_,hz⟩ := z
  dsimp at *
  subst g
  obtain ⟨v,hv⟩ := hb
  have e := (ok.slice_ticket hs hz).mem_blur d v
  rw [hv] at e
  exact ⟨fun h => e.mp h.2.2.choose_spec,fun h => ⟨hx,hg,hz,e.mpr h⟩⟩

end OK
end Plaque.Geo
end OAI.NumberTheory.Langlands
