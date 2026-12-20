module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Joint

/-!
# Real label from prescribed tails
Use Boolean cube joint realization. In fact we handle an arbitrary
generating intersection system with a given expected law.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

open scoped RankedRing symmDiff

namespace Label
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]



def ofTail (p : ℝ → R) : Label R ℝ :=
  pick (fun L ↦ ∀ t, L.event (Ioi t) = p t) (fun _ ↦ inferInstance)

open MeasurableSpace

lemma exists_map_of_comap (μ : Measure α) (L : Label R β) (f : α → β)
    (hc : MeasurableSpace.comap f ‹_› = ‹_›) (hm : L.law = μ.map f) :
    ∃ J : Label R α, J.law = μ ∧ J.map f = L := by
  have hf : Measurable f := measurable_iff_comap_le.mpr hc.le
  choose! g hg hg' using (show ∀ s, MeasurableSet s →
    ∃ t, MeasurableSet t ∧ f ⁻¹' t = s from fun s hs ↦ hc.ge _ hs)
  let e := fun s ↦ L.event (g s)
  have he {s t} (ht : MeasurableSet t) (hst : f ⁻¹' t = s) : e s = L.event t := by
    subst s
    have hs := hf ht
    apply (L.event_eq_event (hg _ hs) ht).mpr
    rw [hm]
    rw [← measure_symmDiff_eq_zero_iff,
      Measure.map_apply hf ((hg _ hs).symmDiff ht), preimage_symmDiff, hg' _ hs,
      symmDiff_self]; exact measure_empty
  have h1 : e univ = 1 := (he .univ rfl).trans L.event_univ
  have h2 {s} (hs : MeasurableSet s) : e sᶜ = 1 - e s :=
    (he (hg _ hs).compl (by rw [preimage_compl, hg' _ hs])).trans
      (L.event_compl (hg _ hs))
  have h3 {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      e (s ∩ t) = e s * e t :=
    (he ((hg _ hs).inter (hg _ ht)) (by rw [preimage_inter, hg' _ hs, hg' _ ht])).trans
      (L.event_inter (hg _ hs) (hg _ ht))
  have h4 {s} (hs : MeasurableSet s) :
      μ s = ENNReal.ofReal (rr (e s)) := by
    have h := L.law_apply (hg _ hs)
    rwa [hm, Measure.map_apply hf (hg _ hs), hg' _ hs] at h
  refine ⟨ofEvent e μ h1 h2 h3 h4, rfl, ext fun s hs ↦ ?_⟩
  rw [event_map _ hf hs, event_ofEvent (hf hs)]
  exact he hs rfl

variable [RankedRing R] {ι : Type*}

/-- Extend from a generating π-system (closed under all intersections of pairs),
with an expected law. The generating sets needn't be distinct. -/
lemma exists_of_pi [CompleteSpace R]
    (g : ι → Set α) (hg : generateFrom (range g) = ‹_›)
    (p : ι → R) (hi : ∀ i, IsIdempotentElem (p i))
    (hc : Pairwise (fun i j ↦ Commute (p i) (p j)))
    (hmul : ∀ i j, ∃ k, g k = g i ∩ g j ∧ p k = p i * p j)
    (μ : Measure α) (htop : μ univ = ENNReal.ofReal (rr (1 : R)))
    (hr : ∀ i, μ (g i) = ENNReal.ofReal (rr (p i))) :
    ∃ L : Label R α, L.law = μ ∧ ∀ i, L.event (g i) = p i := by
  let f (x : α) (i : ι) := decide (x ∈ g i)
  have hf' i : f ⁻¹' bit i = g i := by ext; simp [f, bit]
  have hf : Measurable f := by
    rw [measurable_iff_le_map, ← gen_bit]
    refine generateFrom_le ?_
    rintro _ ⟨i,rfl⟩
    change MeasurableSet (f ⁻¹' bit i)
    rw [hf', ← hg]
    exact GenerateMeasurable.basic _ (mem_range_self i)
  have hcm : MeasurableSpace.comap f inferInstance = ‹_› := by
    refine le_antisymm (measurable_iff_comap_le.mp hf) ?_
    rw [← hg]
    exact generateFrom_le (by rintro _ ⟨i,rfl⟩; exact ⟨_, measurableSet_bit i, hf' i⟩)
  obtain ⟨B,hB⟩ := exists_bit p hi hc
  let C := {s | MeasurableSet s ∧ ∃ i, g i = f ⁻¹' s ∧ p i = B.event s}
  have hgen : generateFrom C = .pi :=
    le_antisymm (generateFrom_le fun _ h ↦ h.1)
      (gen_bit.symm.trans_le (generateFrom_mono (range_subset_iff.mpr fun i ↦
        ⟨measurableSet_bit i, i, (hf' i).symm, (hB i).symm⟩)))
  have hp : IsPiSystem C := by
    rintro s ⟨hs,i,hg,hp⟩ t ⟨ht,j,hg',hp'⟩ -
    obtain ⟨k,hgk,hpk⟩ := hmul i j
    rw [hg,hg'] at hgk
    rw [hp,hp'] at hpk
    exact ⟨hs.inter ht, k, hgk, hpk.trans (B.event_inter hs ht).symm⟩
  have hm : B.law = μ.map f := by
    refine ext_of_generate_finite C hgen.symm hp ?_ ?_
    · rintro s ⟨hs,i,hg,hp⟩
      rw [B.law_apply hs, Measure.map_apply hf hs, ← hg, hr, hp]
    rw [B.law_univ, Measure.map_apply hf .univ, preimage_univ, htop]
  obtain ⟨J,hl,hj⟩ := exists_map_of_comap μ B f hcm hm
  exact ⟨J, hl, fun i ↦ by rw [← hf', ← event_map _ hf (measurableSet_bit _), hj, hB]⟩

lemma gen_Ioi : generateFrom (range (Ioi (α := ℝ))) = (inferInstance : MeasurableSpace ℝ) :=
  (borel_eq_generateFrom_Ioi ℝ).symm

lemma ext_Ioi {L M : Label R ℝ}
    (h : ∀ t, L.event (Ioi t) = M.event (Ioi t)) : L = M :=
  ext_of_generateFrom gen_Ioi (by rintro _ ⟨t,rfl⟩; exact h t)

lemma ofTail_eq {p : ℝ → R} {L : Label R ℝ}
    (h : ∀ t, L.event (Ioi t) = p t) : ofTail p = L := by
  have h' : ∀ t, (ofTail p).event (Ioi t) = p t :=
    pick_spec (p := fun J ↦ ∀ t, J.event (Ioi t) = p t) ⟨L,h⟩
  exact ext_Ioi fun t ↦ (h' t).trans (h t).symm

lemma spec_ofTail_of_law [CompleteSpace R]
    (p : ℝ → R) (hmul : ∀ s t, p s * p t = p (max s t))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (htop : μ.real univ = rr (1 : R))
    (hr : ∀ t, μ.real (Ioi t) = rr (p t)) :
    (ofTail p).law = μ ∧ ∀ t, (ofTail p).event (Ioi t) = p t := by
  obtain ⟨L,hl,h⟩ := exists_of_pi Ioi gen_Ioi p
    (fun t ↦ by unfold IsIdempotentElem; rw [hmul, max_self])
    (fun s t _ ↦ by change p s * p t = p t * p s; rw [hmul, hmul, max_comm])
    (fun s t ↦ ⟨_, Ioi_inter_Ioi.symm, (hmul s t).symm⟩) μ
    (by rw [← htop, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)])
    (fun t ↦ by rw [← hr, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  rw [ofTail_eq h]
  exact ⟨hl,h⟩

end Label
end OAI.NumberTheory.BSD.RADCOM
