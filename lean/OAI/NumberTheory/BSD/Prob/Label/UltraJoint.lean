module

public import OAI.NumberTheory.BSD.Prob.Label.Joint
public import OAI.NumberTheory.BSD.Prob.Label.UltraExist

/-! Weak limits of joint labels; tests on subbases. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*} {L : ι → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
variable {cut : (∀ i, L i) → M} {F : Filter ι} {U : Ultrafilter ι} {s : ι → ℝ}

namespace Label
open TopologicalSpace

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

lemma relUltra_of_subbasis [SecondCountableTopology α] [OpensMeasurableSpace α]
    {x : ∀ i, Label (L i) α} {y : Label M α}
    (hc : CutTransfer cut) {B : Set (Set α)}
    (hB : ‹TopologicalSpace α› = generateFrom B)
    (h : ∀ s ∈ B, y.cell s ≤ Cell.transfer cut (fun i => (x i).cell s)) :
    RelUltra cut x y := by
  refine (relUltra_iff_basis hc (isTopologicalBasis_of_subbasis hB)).mpr ?_
  rintro _ ⟨t,⟨ht,hsub⟩,rfl⟩
  dsimp only
  induction t, ht using Set.Finite.induction_on with
  | empty => simp [hc.transfer_top]
  | @insert s t _ ht ih =>
    obtain ⟨hs, htB⟩ := insert_subset_iff.mp hsub
    have hs' : IsOpen s := by rw [hB]; exact isOpen_generateFrom_of_mem hs
    rw [sInter_insert, inter_comm]
    simp only [cell_inter _ hs'.measurableSet]
    have hcomm (i : ι) := (x i).cell_comm (⋂₀ t) s
    rw [hc.transfer_meet hcomm, (hc.transfer_comm hcomm).le_meet]
    exact ⟨(y.cell_comm ..).meet_le_left.trans (ih htB),
      (y.cell_comm ..).meet_le_right.trans (h s hs)⟩

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β]

omit [TopologicalSpace α] [MeasurableSpace α] [MeasurableSpace β] in
private lemma induced_gen (f : α → β) :
    induced f inferInstance = generateFrom {s | ∃ t, IsOpen t ∧ f ⁻¹' t = s} :=
  (generateFrom_setOfPred_isOpen (induced f inferInstance)).symm

omit [TopologicalSpace α] in
private lemma test_of_map [OpensMeasurableSpace β] {f : α → β}
    {x : ∀ i, Label (L i) α} {y : Label M α}
    (hc : CutTransfer cut) (hf : Measurable f)
    (h : RelUltra cut (fun i => (x i).map f) (y.map f))
    {s : Set β} (hs : IsOpen s) :
    y.cell (f ⁻¹' s) ≤ Cell.transfer cut (fun i => (x i).cell (f ⁻¹' s)) := by
  simpa only [cell_map _ hf hs.measurableSet] using h.cell_open hc hs

section Pair
variable [BorelSpace α] [BorelSpace β] {z : ∀ i, Label (L i) (α × β)}
  {w : Label M (α × β)}

lemma relUltra_iff_prod [SecondCountableTopology α] [SecondCountableTopology β]
    (hc : CutTransfer cut) :
    RelUltra cut z w ↔
      RelUltra cut (fun i => (z i).map Prod.fst) (w.map Prod.fst) ∧
      RelUltra cut (fun i => (z i).map Prod.snd) (w.map Prod.snd) := by
  refine ⟨fun h => ⟨h.map continuous_fst, h.map continuous_snd⟩, fun ⟨hf,hs⟩ => ?_⟩
  have e := congrArg₂ (· ⊓ ·)
    (induced_gen (Prod.fst : α × β → α)) (induced_gen (Prod.snd : α × β → β))
  refine relUltra_of_subbasis hc (e.trans (generateFrom_union ..).symm) ?_
  rintro _ (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
  · exact test_of_map hc measurable_fst hf ht
  · exact test_of_map hc measurable_snd hs ht

variable {x : ∀ i, Label (L i) α} {y : ∀ i, Label (L i) β}
  {x' : Label M α} {y' : Label M β}

lemma IsPair.relUltra₀ [SecondCountableTopology α] [SecondCountableTopology β]
    (hw : w.IsPair x' y') (hc : CutAlong F cut)
    (hx : RelUltra cut x x') (hy : RelUltra cut y y')
    (hz : ∀ᶠ i in F, (z i).IsPair (x i) (y i)) :
    RelUltra cut z w := by
  rw [relUltra_iff_prod hc.toCutTransfer, hw.fst, hw.snd]
  exact ⟨hx.congr hc (hz.mono fun _ h => h.fst.symm),
    hy.congr hc (hz.mono fun _ h => h.snd.symm)⟩

lemma IsPair.relUltra [SecondCountableTopology α] [SecondCountableTopology β]
    (hw : w.IsPair x' y') (hc : CutTransfer cut)
    (hx : RelUltra cut x x') (hy : RelUltra cut y y')
    (hz : ∀ i, (z i).IsPair (x i) (y i)) :
    RelUltra cut z w :=
  hw.relUltra₀ hc.along_top hx hy (Eventually.of_forall hz)

variable [PolishSpace α] [PolishSpace β]

lemma RelUltra.pair₀ (hx : RelUltra cut x x') (hy : RelUltra cut y y')
    (hc : CutAlong F cut) (h : ∀ᶠ i in F, (x i).Comm (y i)) :
    RelUltra cut (fun i => (x i).pair (y i)) (x'.pair y') :=
  (hx.comm₀ hy hc h).isPair.relUltra₀ hc hx hy (h.mono fun _ h => h.isPair)

lemma RelUltra.pair (hx : RelUltra cut x x') (hy : RelUltra cut y y')
    (hc : CutTransfer cut) (h : ∀ i, (x i).Comm (y i)) :
    RelUltra cut (fun i => (x i).pair (y i)) (x'.pair y') :=
  hx.pair₀ hy hc.along_top (Eventually.of_forall h)

lemma Tight.pair₀ (hx : Tight cut x) (hy : Tight cut y)
    (hc : CutAlong F cut) (h : ∀ᶠ i in F, (x i).Comm (y i)) :
    Tight cut (fun i => (x i).pair (y i)) :=
  ((hx.ultra'_spec hc.toCutTransfer).pair₀ (hy.ultra'_spec hc.toCutTransfer) hc h).tight

lemma Tight.pair (hx : Tight cut x) (hy : Tight cut y)
    (hc : CutTransfer cut) (h : ∀ i, (x i).Comm (y i)) :
    Tight cut (fun i => (x i).pair (y i)) :=
  hx.pair₀ hy hc.along_top (Eventually.of_forall h)

lemma tight_iff_prod (hc : CutTransfer cut) :
    Tight cut z ↔
      Tight cut (fun i => (z i).map Prod.fst) ∧ Tight cut (fun i => (z i).map Prod.snd) := by
  refine ⟨fun h => ⟨h.map continuous_fst, h.map continuous_snd⟩, fun ⟨hf,hs⟩ => ?_⟩
  simpa using hf.pair hs hc fun i => (z i).isPair_map.comm

end Pair

/-! ### Initial topologies -/

section Family

variable {κ : Type*} {A : κ → Type*} [∀ j, TopologicalSpace (A j)]
    [∀ j, MeasurableSpace (A j)] [∀ j, BorelSpace (A j)]

lemma relUltra_iff_induced [OpensMeasurableSpace α] [SecondCountableTopology α]
    {x : ∀ i, Label (L i) α} {y : Label M α} (hc : CutTransfer cut)
    (f : ∀ j, α → A j) (hf : ‹TopologicalSpace α› = ⨅ j, induced (f j) inferInstance) :
    RelUltra cut x y ↔
      ∀ j, RelUltra cut (fun i => (x i).map (f j)) (y.map (f j)) := by
  have cont (j : κ) : Continuous (f j) := by
    rw [continuous_iff_le_induced, hf]
    exact iInf_le _ j
  refine ⟨fun h j => h.map (cont j), fun h => ?_⟩
  have e := hf.trans (iInf_congr fun j => induced_gen (f j))
  refine relUltra_of_subbasis hc (e.trans generateFrom_iUnion.symm) ?_
  intro _ hs
  obtain ⟨j,s,ho,rfl⟩ := mem_iUnion.mp hs
  exact test_of_map hc (cont j).measurable (h j) ho

variable [Countable κ]
variable {z : ∀ i, Label (L i) (∀ j, A j)} {w : Label M (∀ j, A j)}

lemma relUltra_iff_pi [∀ j, SecondCountableTopology (A j)] (hc : CutTransfer cut) :
    RelUltra cut z w ↔ ∀ j,
      RelUltra cut (fun i => (z i).map (fun a => a j)) (w.map (fun a => a j)) :=
  relUltra_iff_induced (x := z) (y := w) (A := A) hc (fun j a => a j) (by rfl)

variable {x : ∀ i j, Label (L i) (A j)} {y : ∀ j, Label M (A j)}

lemma IsJoint.relUltra₀ [∀ j, SecondCountableTopology (A j)]
    (hw : w.IsJoint y) (hc : CutAlong F cut)
    (h : ∀ j, RelUltra cut (fun i => x i j) (y j))
    (hz : ∀ᶠ i in F, (z i).IsJoint (x i)) :
    RelUltra cut z w := by
  refine (relUltra_iff_pi hc.toCutTransfer).mpr fun j => ?_
  rw [hw.eval]
  exact (h j).congr hc (hz.mono fun _ h => (h.eval j).symm)

lemma IsJoint.relUltra [∀ j, SecondCountableTopology (A j)]
    (hw : w.IsJoint y) (hc : CutTransfer cut)
    (h : ∀ j, RelUltra cut (fun i => x i j) (y j))
    (hz : ∀ i, (z i).IsJoint (x i)) :
    RelUltra cut z w :=
  hw.relUltra₀ hc.along_top h (Eventually.of_forall hz)

variable [∀ j, PolishSpace (A j)]

lemma relUltra_joint₀ (hc : CutAlong F cut) (hx : ∀ᶠ i in F, Compatible (x i))
    (h : ∀ j, RelUltra cut (fun i => x i j) (y j)) :
    RelUltra cut (fun i => joint (x i)) (joint y) :=
  (show Compatible y from fun j k =>
    (h j).comm₀ (h k) hc (hx.mono fun _ hi => hi j k)).isJoint.relUltra₀ hc h
      (hx.mono fun _ hi => hi.isJoint)

lemma relUltra_joint (hc : CutTransfer cut) (hx : ∀ i, Compatible (x i))
    (h : ∀ j, RelUltra cut (fun i => x i j) (y j)) :
    RelUltra cut (fun i => joint (x i)) (joint y) :=
  relUltra_joint₀ hc.along_top (Eventually.of_forall hx) h

lemma tight_joint₀ (hc : CutAlong F cut) (hx : ∀ᶠ i in F, Compatible (x i))
    (h : ∀ j, Tight cut (fun i => x i j)) :
    Tight cut (fun i => joint (x i)) :=
  (relUltra_joint₀ hc hx (fun j => (h j).ultra'_spec hc.toCutTransfer)).tight

lemma tight_joint (hc : CutTransfer cut) (hx : ∀ i, Compatible (x i))
    (h : ∀ j, Tight cut (fun i => x i j)) :
    Tight cut (fun i => joint (x i)) :=
  tight_joint₀ hc.along_top (Eventually.of_forall hx) h

lemma tight_iff_pi (hc : CutTransfer cut) :
    Tight cut z ↔ ∀ j, Tight cut (fun i => (z i).map (fun a => a j)) := by
  refine ⟨fun h j => h.map (continuous_apply j), fun h => ?_⟩
  simpa using tight_joint hc (fun i => (z i).isJoint_map.compatible) h

end Family

end Label

end OAI.NumberTheory.BSD
