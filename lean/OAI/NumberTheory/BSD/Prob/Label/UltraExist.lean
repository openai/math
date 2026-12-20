module

public import OAI.NumberTheory.BSD.Prob.Label.Ultra
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import OAI.NumberTheory.BSD.Prob.Label.World

/-!
# Existence of weak cut limits

For lattice transfers and Polish labels, a weak limit exists iff
`Tight`. Realize finite-operation transfers on a prime-filter world.
Pick balls containing the outcome according to the transferred events;
tightness ensures availability a.e.; centers converge since disjoint
balls have disjoint events. This realizes a limiting label on the
same world.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*} {L : ι → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
variable {cut : (∀ i, L i) → M} {F : Filter ι} {U : Ultrafilter ι} {s : ι → ℝ}

namespace Label
open TopologicalSpace

variable {α : Type*}

private lemma realize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [MetricSpace α] [CompleteSpace α] [Nonempty α] [SeparableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    (E : Set α → Set Ω)
    (hm : ∀ s, MeasurableSet (E s))
    (hmono : Monotone E)
    (hd : ∀ s t, IsOpen s → IsOpen t → Disjoint s t → Disjoint (E s) (E t))
    (hc : ∀ s : ℕ → Set α, (∀ n, IsOpen (s n)) → (⋃ n, s n) = univ →
      ∀ᵐ a ∂μ, ∃ n, a ∈ E (s n)) :
    ∃ f : Ω → α, AEMeasurable f μ ∧ ∀ s, IsOpen s → f ⁻¹' s ≤ᵐ[μ] E s := by
  classical
  have step (r : ℝ) (hr : 0 < r) :
      ∃ g : Ω → α, Measurable g ∧ ∀ᵐ a ∂μ, a ∈ E (Metric.ball (g a) r) := by
    let B (n : ℕ) := Metric.ball (denseSeq α n) r
    have he : (⋃ n, B n) = univ := eq_univ_of_forall fun a =>
      mem_iUnion.mpr ((denseRange_denseSeq α).exists_dist_lt a hr)
    have hp (a : Ω) : ∃ n, a ∈ E (B n) ∨ a ∉ ⋃ n, E (B n) := by
      by_cases ha : ∃ n, a ∈ E (B n)
      · obtain ⟨n,hn⟩ := ha; exact ⟨_,.inl hn⟩
      · exact ⟨0,.inr (mt mem_iUnion.mp ha)⟩
    have hi := measurable_find hp (fun n => (hm _).union (MeasurableSet.iUnion (fun n => hm (B n))).compl)
    refine ⟨fun a => denseSeq α (Nat.find (hp a)), (measurable_of_countable _).comp hi, ?_⟩
    filter_upwards [hc B (fun _ => Metric.isOpen_ball) he] with a ha
    exact (Nat.find_spec (hp a)).resolve_right (not_not.mpr (mem_iUnion.mpr ha))
  obtain ⟨r,_,hr,hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hm hg using fun n => step (r n) (hr n)
  have hae := eventually_countable_forall.mpr hg
  let f (a : Ω) := limUnder atTop fun n => g n a
  have ht : ∀ᵐ a ∂μ, Tendsto (fun n => g n a) atTop (𝓝 (f a)) := by
    filter_upwards [hae] with a ha
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_))
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hr0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨b,hbm,hbn⟩ := Set.not_disjoint_iff.mp (mt
      (hd _ _ Metric.isOpen_ball Metric.isOpen_ball)
      (Set.not_disjoint_iff.mpr ⟨a,ha m,ha n⟩))
    rw [Metric.mem_ball, dist_comm] at hbm
    rw [Metric.mem_ball] at hbn
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (hbm.trans (hN m hm)) (hbn.trans (hN n hn))).trans_eq (add_halves ε))
  refine ⟨f, aemeasurable_of_tendsto_metrizable_ae _ (fun n => (hm n).aemeasurable) ht, ?_⟩
  intro s hs
  filter_upwards [hae, ht] with a ha ht'
  intro hfa
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hs _ hfa
  have hu : Tendsto (fun n => r n + dist (g n a) (f a)) atTop (𝓝 0) := by
    simpa using hr0.add (ht'.dist (tendsto_const_nhds (x := f a)))
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  have hb : Metric.ball (g n a) (r n) ⊆ s :=
    fun b hb => he ((dist_triangle b (g n a) (f a)).trans_lt
      ((add_lt_add_left (Metric.mem_ball.mp hb) _).trans hn))
  exact hmono hb (ha n)

variable [TopologicalSpace α] [MeasurableSpace α]
variable {x : ∀ i, Label (L i) α}

omit [TopologicalSpace α] in
lemma transfer_nonempty (hc : CutTransfer cut) (x : ∀ i, Label (L i) α)
    [Nontrivial M] : Nonempty α := by
  by_contra! he
  have eq (i : ι) : (⊥ : L i) = ⊤ := by
    rw [← (x i).ev_empty, ← (x i).ev_univ, eq_empty_of_isEmpty (univ : Set α)]
  exact bot_ne_top (hc.bot.symm.trans ((congrArg cut (funext eq)).trans hc.top))

/-- Like `ultra`, with a proof argument instead of `[Nonempty α]`. -/
def ultra' (hc : CutTransfer cut) (x : ∀ i, Label (L i) α) : Label M α :=
  choose (RelUltra cut x) (fun _ => transfer_nonempty hc x)

variable [PolishSpace α] [BorelSpace α]

lemma Tight.exists_relUltra (h : Tight cut x) (hc : CutTransfer cut) :
    ∃ y, RelUltra cut x y := by
  rcases subsingleton_or_nontrivial M with _|_
  · exact ⟨trivial, fun _ _ => (Subsingleton.elim ..).le,
      fun _ _ => (Subsingleton.elim ..).le⟩
  have := transfer_nonempty hc x
  let := upgradeIsCompletelyMetrizable α
  let p (s : Set α) := Cell.transfer cut (fun i => (x i).cell s)
  have hp : Cell.Compatible (range p) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    exact hc.transfer_comm fun i => (x i).cell_comm s t
  let D := hp.stone
  let E (s : Set α) := D.truth (p s).yes
  let w : Label M D.Ω := hp.isBoolean.world
  have mem (s : Set α) : (p s).yes ∈ D := hp.yes_mem (mem_range_self s)
  have measurable (s : Set α) : MeasurableSet (E s) := D.truth_meas _
  have cell (s : Set α) : w.cell (E s) = p s := hp.cell_truth (mem_range_self s)
  have yes (s : Set α) : (p s).yes = cut (fun i => (x i).ev s) := hc.transfer_yes _
  have mono : Monotone E := by
    intro s t hst
    refine D.truth_mono (mem t) ?_
    rw [yes, yes]
    exact hc.mono (fun i => (x i).ev_mono hst)
  have dis (s t : Set α) (_ : IsOpen s) (ht : IsOpen t) (hd : Disjoint s t) :
      Disjoint (E s) (E t) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    unfold E
    rw [← D.truth_inf (mem s) (mem t), yes, yes, ← hc.inf]
    simp only [← ev_inter _ ht.measurableSet, Set.disjoint_iff_inter_eq_empty.mp hd,
      ev_empty, hc.bot, D.truth_bot]
  have cov (s : ℕ → Set α) (hs : ∀ n, IsOpen (s n)) (he : (⋃ n, s n) = univ) :
      ∀ᵐ a ∂w.mass, ∃ n, a ∈ E (s n) := by
    simp only [← mem_iUnion, ← w.ev_eq_top (MeasurableSet.iUnion (fun n => measurable (s n)))]
    rw [ev_iUnion]
    simp only [← yes_cell, cell, yes]
    exact h s hs he
  obtain ⟨f,hf,hf'⟩ := realize w.mass E measurable mono dis cov
  refine ⟨w.map f, (relUltra_iff_open hc).mpr fun s hs => ?_⟩
  change _ ≤ p s
  rw [← cell, cell_map' _ hf hs.measurableSet]
  exact w.cell_mono_ae (hf' s hs)

lemma tight_iff_exists (hc : CutTransfer cut) :
    Tight cut x ↔ ∃ y, RelUltra cut x y :=
  ⟨fun h => h.exists_relUltra hc, fun ⟨_,h⟩ => h.tight⟩

lemma Tight.ultra'_spec (h : Tight cut x) (hc : CutTransfer cut) :
    RelUltra cut x (ultra' hc x) :=
  choose_spec (h.exists_relUltra hc)

lemma Tight.ultra_spec [Nonempty α] (h : Tight cut x) (hc : CutTransfer cut) :
    RelUltra cut x (ultra cut x) :=
  h.ultra'_spec hc

lemma ultra_spec_compact [CompactSpace α] [Nonempty α] (hc : CutTransfer cut)
    (x : ∀ i, Label (L i) α) :
    RelUltra cut x (ultra cut x) :=
  (tight_compact hc x).ultra_spec hc

lemma RelUltra.eq_ultra' {y : Label M α} (h : RelUltra cut x y) (hc : CutTransfer cut) :
    y = ultra' hc x :=
  h.unique hc.mono (h.tight.ultra'_spec hc)

end Label
end OAI.NumberTheory.BSD
