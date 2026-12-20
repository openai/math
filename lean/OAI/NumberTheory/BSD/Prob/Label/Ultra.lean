module

public import OAI.NumberTheory.BSD.Prob.Label.Transfer
public import OAI.NumberTheory.BSD.Prob.Label.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak cut limits

Basic API: tests on bases or continuity sets, uniqueness, transfer
of closed predicates including commutation, continuous mapping.
See also UltraExist, UltraJoint, UltraStage, UltraMass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*} {L : ι → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
variable {cut : (∀ i, L i) → M} {F : Filter ι} {U : Ultrafilter ι} {scale : ι → ℝ}

open TopologicalSpace

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-! ### Continuity sets generate -/

section
variable [PseudoMetrizableSpace α]

lemma closed_iInter_null_frontier [OpensMeasurableSpace α] (μ : Measure α) [SFinite μ]
    {s : Set α} (hs : IsClosed s) :
    ∃ t : ℕ → Set α, (∀ n, IsOpen (t n) ∧ μ (frontier (t n)) = 0) ∧ s = ⋂ n, t n := by
  let := pseudoMetrizableSpacePseudoMetric α
  obtain ⟨r,hr,h⟩ := exists_null_frontiers_thickening μ s
  refine ⟨_,fun n => ⟨Metric.isOpen_thickening,(h n).2⟩,hs.closure_eq.symm.trans ?_⟩
  rw [Metric.closure_eq_iInter_thickening' s (range r)]
  · simp
  · rintro _ ⟨n,rfl⟩; exact (h n).1
  · intro ε hε
    obtain ⟨n,hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨r n, mem_range_self _, (h n).1, hn⟩

lemma generateFrom_null_frontier [BorelSpace α] (μ : Measure α) [SFinite μ] :
    (inferInstance : MeasurableSpace α) =
      MeasurableSpace.generateFrom {s | IsOpen s ∧ μ (frontier s) = 0} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs => hs.1.measurableSet)
  refine le_trans (le_of_eq (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed))
    (MeasurableSpace.generateFrom_le fun s hs => ?_)
  obtain ⟨t,ht,rfl⟩ := closed_iInter_null_frontier μ hs
  exact MeasurableSet.iInter fun n => MeasurableSpace.measurableSet_generateFrom (ht n)

lemma exists_basis_null_frontier [OpensMeasurableSpace α] [SecondCountableTopology α]
    (μ : Measure α) [SFinite μ] :
    ∃ B : Set (Set α), B.Countable ∧ IsTopologicalBasis B ∧ ∀ s ∈ B, μ (frontier s) = 0 := by
  let := pseudoMetrizableSpacePseudoMetric α
  have hb : IsTopologicalBasis {s | IsOpen s ∧ μ (frontier s) = 0} := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun s h => h.1) ?_
    intro x u hx hu
    obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hu x hx
    obtain ⟨r,hr,hr'⟩ := exists_null_frontier_thickening μ {x} hε
    rw [Metric.thickening_singleton] at hr'
    exact ⟨_, ⟨Metric.isOpen_ball, hr'⟩, Metric.mem_ball_self hr.1,
      (Metric.ball_subset_ball hr.2.le).trans hs⟩
  obtain ⟨B,hB,hc,hb⟩ := hb.exists_countable
  exact ⟨B,hc,hb,fun _ hs => (hB hs).2⟩

end

namespace Label

variable {x : ∀ i, Label (L i) α} {y : Label M α}

lemma RelUltra.congr (h : RelUltra cut x y) (hf : CutAlong F cut)
    {x' : ∀ i, Label (L i) α} (he : ∀ᶠ i in F, x i = x' i) :
    RelUltra cut x' y where
  closed_le s hs := (hf.le (he.mono fun _ e => (congrArg (·.ev s) e.symm).le)).trans
    (h.closed_le s hs)
  open_le s hs := (h.open_le s hs).trans (hf.le (he.mono fun _ e => (congrArg (·.ev s) e).le))

lemma RelUltra.tight (h : RelUltra cut x y) : Tight cut x := by
  intro s hs e
  apply top_unique
  rw [← y.ev_univ, ← e, ev_iUnion]
  exact iSup_mono fun n => h.open_le _ (hs n)

section
variable [OpensMeasurableSpace α]

lemma relUltra_iff_open (hc : CutTransfer cut) :
    RelUltra cut x y ↔
      ∀ s, IsOpen s → y.cell s ≤ Cell.transfer cut (fun i => (x i).cell s) := by
  constructor
  · intro h s hs
    constructor
    · rw [hc.transfer_yes]; exact h.open_le s hs
    · simp only [hc.transfer_no, no_cell _ hs.measurableSet]
      exact h.closed_le _ hs.isClosed_compl
  · intro h
    constructor
    · intro s hs
      simpa only [hc.transfer_no, no_cell _ hs.isOpen_compl.measurableSet, compl_compl] using
        (h _ hs.isOpen_compl).2
    · intro s hs
      have he := (h s hs).1
      rw [hc.transfer_yes] at he; exact he

lemma relUltra_iff_closed (hc : CutTransfer cut) :
    RelUltra cut x y ↔
      ∀ s, IsClosed s → Cell.transfer cut (fun i => (x i).cell s) ≤ y.cell s := by
  constructor
  · intro h s hs
    constructor
    · rw [hc.transfer_yes]; exact h.closed_le s hs
    · simp only [hc.transfer_no, no_cell _ hs.measurableSet]
      exact h.open_le _ hs.isOpen_compl
  · intro h
    constructor
    · intro s hs
      have he := (h s hs).1
      rw [hc.transfer_yes] at he; exact he
    · intro s hs
      simpa only [hc.transfer_no, no_cell _ hs.isClosed_compl.measurableSet, compl_compl] using
        (h _ hs.isClosed_compl).2

lemma RelUltra.cell_open (h : RelUltra cut x y) (hc : CutTransfer cut) {s : Set α}
    (hs : IsOpen s) : y.cell s ≤ Cell.transfer cut (fun i => (x i).cell s) :=
  (relUltra_iff_open hc).mp h s hs

lemma RelUltra.cell_closed (h : RelUltra cut x y) (hc : CutTransfer cut) {s : Set α}
    (hs : IsClosed s) : Cell.transfer cut (fun i => (x i).cell s) ≤ y.cell s :=
  (relUltra_iff_closed hc).mp h s hs

lemma RelUltra.cell (h : RelUltra cut x y) (hc : CutTransfer cut) {s : Set α}
    (hs : y.mass (frontier s) = 0) :
    Cell.transfer cut (fun i => (x i).cell s) = y.cell s := by
  apply le_antisymm
  · rw [← y.cell_congr (closure_ae_eq_of_null_frontier hs)]
    exact (hc.transfer_mono (fun i => (x i).cell_mono subset_closure)).trans
      (h.cell_closed hc isClosed_closure)
  · rw [← y.cell_congr (interior_ae_eq_of_null_frontier hs)]
    exact (h.cell_open hc isOpen_interior).trans
      (hc.transfer_mono (fun i => (x i).cell_mono interior_subset))

omit [OpensMeasurableSpace α] in
lemma RelUltra.ev (h : RelUltra cut x y) (hc : Monotone cut) {s : Set α}
    (hs : y.mass (frontier s) = 0) : cut (fun i => (x i).ev s) = y.ev s := by
  apply le_antisymm
  · rw [← y.ev_congr (closure_ae_eq_of_null_frontier hs)]
    exact (hc (fun i => (x i).ev_mono subset_closure)).trans (h.closed_le _ isClosed_closure)
  · rw [← y.ev_congr (interior_ae_eq_of_null_frontier hs)]
    exact (h.open_le _ isOpen_interior).trans (hc (fun i => (x i).ev_mono interior_subset))

lemma relUltra_of_open_union (hc : CutTransfer cut) {B : Set (Set α)}
    (hB : ∀ s, IsOpen s → ∃ S ⊆ B, S.Countable ∧ s = ⋃₀ S)
    (h : ∀ s ∈ B, y.cell s ≤ Cell.transfer cut (fun i => (x i).cell s)) :
    RelUltra cut x y := by
  refine (relUltra_iff_open hc).mpr fun s hs => ?_
  obtain ⟨S,hS,hcS,rfl⟩ := hB s hs
  have := hcS.to_subtype
  have e : ⋃₀ S = ⋃ s : S, (s : Set α) := by ext; simp
  rw [e, cell_iUnion_le]
  exact fun s => (h s (hS s.property)).trans
    (hc.transfer_mono (fun i => (x i).cell_mono (subset_iUnion _ s)))

lemma relUltra_iff_basis [SecondCountableTopology α] (hc : CutTransfer cut)
    {B : Set (Set α)} (hB : IsTopologicalBasis B) :
    RelUltra cut x y ↔
      ∀ s ∈ B, y.cell s ≤ Cell.transfer cut (fun i => (x i).cell s) := by
  refine ⟨fun h s hs => h.cell_open hc (hB.isOpen hs), relUltra_of_open_union hc ?_⟩
  obtain ⟨B',hsub,hc',hB'⟩ := hB.exists_countable
  intro s hs
  obtain ⟨S,hS,rfl⟩ := hB'.open_eq_sUnion hs
  exact ⟨_,hS.trans hsub,hc'.mono hS,rfl⟩

end

section
variable [PseudoMetrizableSpace α]

lemma relUltra_iff_null_frontier [OpensMeasurableSpace α] (hc : Monotone cut) :
    RelUltra cut x y ↔
      ∀ s, MeasurableSet s → y.mass (frontier s) = 0 → cut (fun i => (x i).ev s) = y.ev s := by
  refine ⟨fun h _ _ hs => h.ev hc hs, fun h => ⟨?_,?_⟩⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := closed_iInter_null_frontier y.mass hs
    rw [ev_iInter _ (fun n => (ht n).1.measurableSet)]
    refine le_iInf fun n => ?_
    rw [← h _ (ht n).1.measurableSet (ht n).2]
    exact hc fun i => (x i).ev_mono (iInter_subset _ n)
  · intro s hs
    obtain ⟨t,ht,he⟩ := closed_iInter_null_frontier y.mass hs.isClosed_compl
    rw [← compl_compl s, he, compl_iInter, ev_iUnion]
    refine iSup_le fun n => ?_
    rw [← h _ (ht n).1.measurableSet.compl (by rw [frontier_compl]; exact (ht n).2)]
    exact hc fun i => (x i).ev_mono (subset_iUnion (fun j => (t j)ᶜ) n)

variable [BorelSpace α]

lemma RelUltra.unique (h : RelUltra cut x y) (hc : Monotone cut) {y' : Label M α}
    (h' : RelUltra cut x y') : y = y' := by
  refine ext_generateFrom (generateFrom_null_frontier (y.mass + y'.mass)) ?_
  rintro s ⟨hs,e⟩
  rw [Measure.add_apply, add_eq_zero] at e
  apply Cell.ext
  · exact (h.ev hc e.1).symm.trans (h'.ev hc e.2)
  · rw [no_cell _ hs.measurableSet, no_cell _ hs.measurableSet,
      ← h.ev hc (by rw [frontier_compl]; exact e.1),
      ← h'.ev hc (by rw [frontier_compl]; exact e.2)]

lemma RelUltra.eq_ultra [Nonempty α] (h : RelUltra cut x y) (hc : Monotone cut) :
    y = ultra cut x :=
  h.unique hc (choose_spec (p := RelUltra cut x) ⟨y,h⟩)

end

/-! ### Transferring closed predicates and relations -/

section
variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma RelUltra.all (h : RelUltra cut x y) (hc : CutTransfer cut)
    {P : Cell M → Prop} (hP : Cell.Closed P)
    (hx : ∀ s, IsOpen s → P (Cell.transfer cut (fun i => (x i).cell s))) :
    y.All P := by
  refine all_of_generateFrom (generateFrom_null_frontier y.mass) hP ?_
  rintro s ⟨hs,e⟩
  rw [← h.cell hc e]; exact hx s hs

lemma RelUltra.rel {L' : ι → Type*} {M' : Type*} [∀ i, RankLat (L' i)] [RankLat M']
    {cut' : (∀ i, L' i) → M'} {x' : ∀ i, Label (L' i) α} {y' : Label M' α}
    (h : RelUltra cut x y) (h' : RelUltra cut' x' y')
    (hc : CutTransfer cut) (hc' : CutTransfer cut')
    {R : Cell M → Cell M' → Prop} (hR : Cell.ClosedRel R)
    (hx : ∀ s, IsOpen s → R (Cell.transfer cut (fun i => (x i).cell s))
      (Cell.transfer cut' (fun i => (x' i).cell s))) :
    y.Rel R y' := by
  refine rel_of_generateFrom (generateFrom_null_frontier (y.mass + y'.mass)) hR ?_
  rintro s ⟨hs,e⟩
  rw [Measure.add_apply, add_eq_zero] at e
  rw [← h.cell hc e.1, ← h'.cell hc' e.2]; exact hx s hs

lemma RelUltra.preserves₀ (h : RelUltra cut x y) (hc : CutAlong F cut)
    {u : ∀ i, L i} (hp : ∀ᶠ i in F, (x i).Preserves (u i)) :
    y.Preserves (cut u) :=
  h.all hc.toCutTransfer (Cell.closed_preserves _) fun s _ =>
    hc.transfer_preserves₀ (hp.mono fun _ hh => hh s)

lemma RelUltra.preserves (h : RelUltra cut x y) (hc : CutTransfer cut)
    {u : ∀ i, L i} (hp : ∀ i, (x i).Preserves (u i)) :
    y.Preserves (cut u) :=
  h.preserves₀ hc.along_top (Eventually.of_forall hp)

lemma RelUltra.comm_transfer₀ (h : RelUltra cut x y) (hc : CutAlong F cut)
    {p : ∀ i, Cell (L i)} (hp : ∀ᶠ i in F, (x i).All (fun q => q.Comm (p i))) :
    y.All (fun q => q.Comm (Cell.transfer cut p)) :=
  h.all hc.toCutTransfer (Cell.closed_comm _) fun s _ =>
    hc.transfer_comm₀ (hp.mono fun _ hh => hh s)

variable {β : Type*} [TopologicalSpace β] [PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {x' : ∀ i, Label (L i) β} {y' : Label M β}

lemma RelUltra.comm₀ (h : RelUltra cut x y) (h' : RelUltra cut x' y') (hc : CutAlong F cut)
    (hp : ∀ᶠ i in F, (x i).Comm (x' i)) :
    y.Comm y' :=
  h.all hc.toCutTransfer y'.closed_comm fun s _ t =>
    (h'.comm_transfer₀ hc (hp.mono fun _ hh t => (hh s t).symm) t).symm

lemma RelUltra.comm (h : RelUltra cut x y) (h' : RelUltra cut x' y') (hc : CutTransfer cut)
    (hp : ∀ i, (x i).Comm (x' i)) : y.Comm y' :=
  h.comm₀ h' hc.along_top (Eventually.of_forall hp)

end

/-! ### Functoriality -/

lemma RelUltra.map {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [OpensMeasurableSpace α] (h : RelUltra cut x y) {f : α → β} (hf : Continuous f) :
    RelUltra cut (fun i => (x i).map f) (y.map f) where
  closed_le s hs := by
    simp only [ev_map _ hf.measurable hs.measurableSet]
    exact h.closed_le _ (hs.preimage hf)
  open_le s hs := by
    simp only [ev_map _ hf.measurable hs.measurableSet]
    exact h.open_le _ (hs.preimage hf)

/-- Along `F`, a closed condition at the sources holds at the target. -/
lemma RelUltra.ae_closed₀ [OpensMeasurableSpace α] (h : RelUltra cut x y)
    (hc : CutAlong F cut) {s : Set α} (hs : IsClosed s)
    (hx : ∀ᶠ i in F, ∀ᵐ a ∂(x i).mass, a ∈ s) :
    ∀ᵐ a ∂y.mass, a ∈ s := by
  rw [← y.ev_eq_top hs.measurableSet]
  apply top_unique
  rw [← hc.top]
  refine (hc.le (hx.mono fun i hi => ?_)).trans (h.closed_le s hs)
  exact (((x i).ev_eq_top hs.measurableSet).mpr hi).ge

lemma RelUltra.ae_closed [OpensMeasurableSpace α] (h : RelUltra cut x y)
    (hc : CutTransfer cut) {s : Set α} (hs : IsClosed s)
    (hx : ∀ i, ∀ᵐ a ∂(x i).mass, a ∈ s) :
    ∀ᵐ a ∂y.mass, a ∈ s :=
  h.ae_closed₀ hc.along_top hs (Eventually.of_forall hx)

section
variable [OpensMeasurableSpace α] {β : Type*} [TopologicalSpace β]
  [MeasurableSpace β] [OpensMeasurableSpace β]

lemma RelUltra.map_of_ae_continuous (h : RelUltra cut x y) (hc : CutTransfer cut)
    {f : α → β} (hf : AEMeasurable f y.mass) (hx : ∀ i, AEMeasurable f (x i).mass)
    (ha : ∀ᵐ a ∂y.mass, ContinuousAt f a) :
    RelUltra cut (fun i => (x i).map f) (y.map f) := by
  refine (relUltra_iff_open hc).mpr fun s hs => ?_
  simp only [cell_map' _ hf hs.measurableSet, cell_map' _ (hx _) hs.measurableSet]
  have he : f ⁻¹' s ≤ᵐ[y.mass] interior (f ⁻¹' s) :=
    ha.mono fun _ hh hx => mem_interior_iff_mem_nhds.mpr (hh (hs.mem_nhds hx))
  exact ((y.cell_mono_ae he).trans (h.cell_open hc isOpen_interior)).trans
    (hc.transfer_mono (fun i => (x i).cell_mono interior_subset))

lemma RelUltra.map_of_local [SecondCountableTopology α] (h : RelUltra cut x y)
    (hc : CutAlong F cut) {f : α → β} {g : ι → α → β}
    (hf : AEMeasurable f y.mass) (hx : ∀ᶠ i in F, AEMeasurable (g i) (x i).mass)
    (ha : ∀ s : Set β, IsOpen s → ∀ᵐ a ∂y.mass, f a ∈ s → ∃ t ∈ 𝓝 a,
      ∀ᶠ i in F, ∀ᵐ a' ∂(x i).mass, a' ∈ t → g i a' ∈ s) :
    RelUltra cut (fun i => (x i).map (g i)) (y.map f) := by
  refine (relUltra_iff_open hc.toCutTransfer).mpr fun s hs => ?_
  rw [cell_map' _ hf hs.measurableSet]
  let B : Set (Set α) := {t ∈ countableBasis α | ∀ᶠ i in F,
    t ≤ᵐ[(x i).mass] (g i ⁻¹' s)}
  have : Countable B := ((countable_countableBasis α).mono
    (show B ⊆ countableBasis α from fun _ ht => ht.1)).to_subtype
  have hb := isBasis_countableBasis α
  have he : f ⁻¹' s ≤ᵐ[y.mass] (⋃ t : B, (t : Set α)) := by
    filter_upwards [ha s hs] with a hh
    intro ha
    obtain ⟨t,ht,hg⟩ := hh ha
    obtain ⟨b,hb,hab,hbt⟩ := hb.mem_nhds_iff.mp ht
    exact mem_iUnion.mpr ⟨⟨b,hb,hg.mono fun _ hi =>
      hi.mono fun _ him hx => him (hbt hx)⟩,hab⟩
  refine (y.cell_mono_ae he).trans ((y.cell_iUnion_le _).mpr ?_)
  rintro ⟨t,ht,hg⟩
  change y.cell t ≤ _
  refine (h.cell_open hc.toCutTransfer (hb.isOpen ht)).trans (hc.transfer_le ?_)
  filter_upwards [hx, hg] with i hxi hi
  rw [cell_map' _ hxi hs.measurableSet]
  exact (x i).cell_mono_ae hi

end

lemma RelUltra.comp {κ : Type*} {N : κ → Type*} [∀ j, RankLat (N j)]
    {z : ∀ j, Label (N j) α} (h : RelUltra cut x y) (hc : Monotone cut)
    {f : ∀ i, (∀ j, N j) → L i} (hx : ∀ i, RelUltra (f i) z (x i)) :
    RelUltra (fun u => cut (fun i => f i u)) z y where
  closed_le s hs := (hc (fun i => (hx i).closed_le s hs)).trans (h.closed_le s hs)
  open_le s hs := (h.open_le s hs).trans (hc (fun i => (hx i).open_le s hs))

lemma RelUltra.reindex {κ : Type*} {x : ∀ i, Label (L i) α} {f : κ → ι}
    {cut : (∀ j, L (f j)) → M}
    (h : RelUltra cut (fun j => x (f j)) y) :
    RelUltra (fun u => cut (fun j => u (f j))) x y :=
  ⟨h.closed_le, h.open_le⟩

lemma Push.relUltra {z : Label M α} {i : ι} {f : L i → M} (hp : (x i).Push f z) :
    RelUltra (fun u => f (u i)) x z where
  closed_le s _ := (hp.ev s).ge
  open_le s _ := (hp.ev s).le

section
variable {L' : ι → Type*} {M' : Type*} [∀ i, RankLat (L' i)] [RankLat M']
    {x' : ∀ i, Label (L' i) α} {y' : Label M' α} {cut' : (∀ i, L' i) → M'}
    {f : ∀ i, L i → L' i} {g : M → M'}

lemma RelUltra.push (h : RelUltra cut x y) (hg : Monotone g)
    (hx : ∀ i, (x i).Push (f i) (x' i)) (hy : y.Push g y')
    (he : ∀ u, cut' (fun i => f i (u i)) = g (cut u)) :
    RelUltra cut' x' y' where
  closed_le s hs := by
    simp only [(hx _).ev s, hy.ev s]
    rw [he]
    exact hg (h.closed_le s hs)
  open_le s hs := by
    simp only [(hx _).ev s, hy.ev s]
    rw [he]
    exact hg (h.open_le s hs)

lemma RelUltra.push₀ (h : RelUltra cut x y) (hc : CutAlong F cut') (hg : Monotone g)
    (hx : ∀ᶠ i in F, (x i).Push (f i) (x' i)) (hy : y.Push g y')
    (he : ∀ u, cut' (fun i => f i (u i)) = g (cut u)) :
    RelUltra cut' x' y' where
  closed_le s hs := by
    rw [hc.congr (hx.mono fun _ h => h.ev s), he, hy.ev s]
    exact hg (h.closed_le s hs)
  open_le s hs := by
    rw [hc.congr (hx.mono fun _ h => h.ev s), he, hy.ev s]
    exact hg (h.open_le s hs)

end

lemma relUltra_const_of_tendsto [OpensMeasurableSpace α]
    (hc : CutAlong F cut) {a : ι → α} {b : α} (h : Tendsto a F (𝓝 b)) :
    RelUltra cut (fun i => const (a i)) (const b) := by
  classical
  refine (relUltra_iff_open hc.toCutTransfer).mpr fun s hs => ?_
  simp only [cell_const hs.measurableSet]
  split
  · rename_i hb
    rw [← hc.transfer_top]
    exact hc.transfer_le ((h.eventually (hs.mem_nhds hb)).mono fun _ hi => (ite_eq_left hi).ge)
  · exact bot_le

lemma relUltra_const [OpensMeasurableSpace α] (hc : CutTransfer cut) (a : α) :
    RelUltra cut (fun _ => const a) (const a) :=
  relUltra_const_of_tendsto hc.along_top tendsto_const_nhds

/-! ### Tightness -/

lemma Tight.map [OpensMeasurableSpace α] (h : Tight cut x)
    {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} (hf : Continuous f) : Tight cut (fun i => (x i).map f) := by
  intro s hs e
  simp only [ev_map _ hf.measurable (hs _).measurableSet]
  exact h _ (fun i => (hs i).preimage hf) (by rw [← preimage_iUnion, e, preimage_univ])

lemma Tight.congr (h : Tight cut x) (hc : CutAlong F cut)
    {x' : ∀ i, Label (L i) α} (he : ∀ᶠ i in F, x i = x' i) :
    Tight cut x' := by
  intro s hs e
  rw [← h s hs e]
  exact iSup_congr fun n => hc.congr (he.mono fun _ h => congrArg (·.ev (s n)) h.symm)

lemma tight_compact [CompactSpace α] (hc : CutTransfer cut) (x : ∀ i, Label (L i) α) :
    Tight cut x := by
  intro s hs e
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover s hs e.ge
  have he : (fun i => t.sup (fun j => (x i).ev (s j))) = (fun _ => ⊤) := by
    funext i
    rw [Finset.sup_eq_iSup, ← ev_finset_iUnion, univ_subset_iff.mp ht, ev_univ]
  apply top_unique
  rw [← hc.top, ← he, hc.finset_sup t (fun j i => (x i).ev (s j))]
  exact Finset.sup_le fun j _ => le_iSup (fun k => cut (fun i => (x i).ev (s k))) j

lemma Tight.iSup (h : Tight cut x) (hc : CutTransfer cut)
    {κ : Type*} [Countable κ] (s : κ → Set α) (hs : ∀ j, IsOpen (s j)) (he : (⋃ j, s j) = univ) :
    (⨆ j, cut (fun i => (x i).ev (s j))) = ⊤ := by
  apply top_unique
  rcases isEmpty_or_nonempty κ with hh|hh
  · rw [← h (fun _ => ∅) (fun _ => isOpen_empty) (by simpa using he)]
    simp [hc.bot]
  obtain ⟨f,hf⟩ := exists_surjective_nat κ
  rw [← h (fun n => s (f n)) (fun n => hs _) ((hf.iUnion_comp s).trans he)]
  exact iSup_le fun n => le_iSup (fun j => cut (fun i => (x i).ev (s j))) (f n)

end Label

end OAI.NumberTheory.BSD
