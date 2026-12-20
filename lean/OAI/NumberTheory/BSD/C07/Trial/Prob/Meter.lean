module

public import OAI.NumberTheory.BSD.C07.Trial.Reading
public import OAI.NumberTheory.BSD.C07.Pair.BandStable

/-!
# Truth-space coordinates for slots

For `Meter` we need a probability model on the *closed generated* distributive lattice
(no claim that every event of the model corresponds to a cut). For the log-frequency and
age filtrations, continuous cuts read exactly as thresholds on real random variables.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

open HeckeWeil.AR

variable {L : Type*} [RankLat L] {B : Box} {C : Ctx B L}
variable {D : Stone L}

/-- Thresholds, via arrival time in the increasing family `f`. -/
lemma arrival (f : ℝ → L) (hf : Monotone f) (hc : Continuous f) (hm : ∀ t, f t ∈ D)
    {lo hi : ℝ} (hl : f lo = ⊥) (hh : f hi = ⊤) :
    ∃ X : D.Ω → ℝ, Measurable X ∧ ∀ t, D.Represents (f t) (X ⁻¹' Iic t) := by
  let s (p : D.Ω) := {t | p ∈ D.truth (f t)}
  let X p := sInf (s p)
  have hne p : (s p).Nonempty := ⟨hi, show p ∈ D.truth (f hi) from by rw [hh, D.truth_top]; trivial⟩
  have hb p : BddBelow (s p) := by
    refine ⟨lo, fun t ht ↦ le_of_not_gt fun h ↦ ?_⟩
    have := D.truth_mono (hm lo) (hf h.le) ht
    rw [hl, D.truth_bot] at this
    exact this
  have sub t : D.truth (f t) ⊆ X ⁻¹' Iic t := fun p hp ↦ csInf_le (hb p) hp
  have sup {t u} (h : t < u) : X ⁻¹' Iic t ⊆ D.truth (f u) := by
    intro p hp
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt (hne p) ((show X p ≤ t from hp).trans_lt h)
    exact D.truth_mono (hm u) (hf hvu.le) hv
  refine ⟨X, measurable_of_Iic (fun t ↦ ?_), fun t ↦ ⟨hm t, ?_⟩⟩
  · obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto t
    have : X ⁻¹' Iic t = ⋂ n, D.truth (f (u n)) :=
      Subset.antisymm (subset_iInter fun n ↦ sup (hu n))
        (fun _ hp ↦ ge_of_tendsto ht (.of_forall fun n ↦ sub _ (mem_iInter.mp hp n)))
    rw [this]
    exact .iInter fun _ ↦ D.truth_meas _
  · refine ae_eq_of_ae_subset_of_measure_ge (ae_of_all _ (sub t)) ?_
      (D.truth_meas _).nullMeasurableSet (measure_ne_top _ _)
    obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto t
    rw [D.mass_truth (hm _)]
    refine ge_of_tendsto (ENNReal.tendsto_ofReal ((hc.tendsto t).comp ht).len)
      (.of_forall fun n ↦ ?_)
    rw [Function.comp_apply, ← D.mass_truth (hm _)]
    exact measure_mono (sup (hu n))

lemma rep_compl {P : Cell L} {s} (h : D.Represents P.yes s) (hn : P.no ∈ D) :
    D.Represents P.no sᶜ := by
  have hc : IsCompl (D.truth P.yes) (D.truth P.no) :=
    ⟨disjoint_iff.mpr (by
      change _ ∩ _ = ∅
      rw [← D.truth_inf h.mem hn, P.inf_eq_bot, D.truth_bot]),
     codisjoint_iff.mpr (by
      change _ ∪ _ = univ
      rw [← D.truth_sup h.mem hn, P.sup_eq_top, D.truth_top])⟩
  refine ⟨hn, ?_⟩
  rw [← hc.compl_eq]
  exact h.ae.compl

lemma coordinates {slot : Box → L} (h : BoxLaw B slot)
    (hm : ∀ b ≤ B, slot b ∈ D) :
    ∃ T U : D.Ω → ℝ, Measurable T ∧ Measurable U ∧
      ∀ b ≤ B, D.Represents (slot b) ((fun p ↦ (T p, U p)) ⁻¹' b.Ioc) := by
  have fm (t) : (freqCell B slot t).yes ∈ D ∧ (freqCell B slot t).no ∈ D := by
    rcases freq_trichotomy B t with ht | ht | ⟨l, r, hp, rfl⟩
    · rw [freqCell_of_le ht]
      exact ⟨D.bot_mem, D.top_mem⟩
    · rw [freqCell_of_ge ht]
      exact ⟨D.top_mem, D.bot_mem⟩
    · rw [h.freqCell_yes hp, h.freqCell_no hp]
      exact ⟨hm _ hp.left_le, hm _ hp.right_le⟩
  have am (t) : ageCut B slot t ∈ D := by
    rw [ageCut]
    split
    · exact hm _ ⟨le_rfl, min_le_left _ _⟩
    · exact D.bot_mem
  obtain ⟨U, mU, hU⟩ := arrival _ h.ageCut_mono h.age.continuous_boxlet am
    ageCut_zero (ageCut_height.trans h.self)
  obtain ⟨T, mT, hT⟩ := arrival (lo := B.band.lo) (hi := B.band.hi)
    (fun t ↦ (freqCell B slot t).yes)
    (fun _ _ ht ↦ (h.freqCell_mono ht).1)
    (Cell.continuous_yes.comp h.freqCell_lipschitz.continuous)
    (fun t ↦ (fm t).1) (by simp) (by simp)
  have hu := (hU 0).ae
  rw [ageCut_zero, D.truth_bot] at hu
  refine ⟨T, U, mT, mU, fun b hb ↦ ?_⟩
  rw [h.slot_decomp hb]
  refine (((hU _).inf (hT _)).inf (rep_compl (hT _) (fm _).2)).congr ?_
  filter_upwards [hu.ge] with p hp
  have hpu : 0 < U p := lt_of_not_ge hp
  exact propext ⟨fun ⟨⟨au, hi⟩, lo⟩ ↦ ⟨⟨lt_of_not_ge lo, hi⟩, hpu, au⟩,
    fun ⟨⟨lo, hi⟩, _, au⟩ ↦ ⟨⟨au, hi⟩, not_le_of_gt lo⟩⟩

lemma exists_stone (h : C.OK) : ∃ D : Stone L, closure (hull C.gens : Set L) = (D : Set L) := by
  let S := (hull C.gens : Set L)
  refine ⟨{
    carrier := closure S
    supClosed' := fun _ hx _ hy ↦ map_mem_closure₂ continuous_sup hx hy
      (fun _ h₁ _ h₂ ↦ Gen.sup h₁ h₂)
    infClosed' := fun _ hx _ hy ↦ map_mem_closure₂ continuous_inf hx hy
      (fun _ h₁ _ h₂ ↦ Gen.inf h₁ h₂)
    bot_mem := subset_closure Gen.bot
    top_mem := subset_closure Gen.top
    distrib := ?_
  }, rfl⟩
  let E := {p : L × L × L | p.1 ⊓ (p.2.1 ⊔ p.2.2) = p.1 ⊓ p.2.1 ⊔ p.1 ⊓ p.2.2}
  have c : IsClosed E := isClosed_eq
    (continuous_fst.inf (continuous_snd.fst.sup continuous_snd.snd))
    ((continuous_fst.inf continuous_snd.fst).sup (continuous_fst.inf continuous_snd.snd))
  have sub : S ×ˢ S ×ˢ S ⊆ E := fun _ hp ↦ h.dist.distrib hp.1 hp.2.1 hp.2.2
  intro x y z hx hy hz
  apply closure_minimal sub c (a := (x, y, z))
  rw [closure_prod_eq, closure_prod_eq]
  exact ⟨hx, hy, hz⟩

lemma exists_meter (h : C.OK) : Nonempty (Meter C) := by
  obtain ⟨D, hD⟩ := exists_stone h
  obtain ⟨T, U, hT, hU, hr⟩ := coordinates (D := D) h.slot (fun _ hb ↦
    show _ ∈ (D : Set L) by rw [← hD]; exact subset_closure (Gen.base (C.slot_gen hb)))
  exact ⟨h, D, hD, T, U, hT, hU, fun hb ↦ hr _ hb⟩

end OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof

namespace OAI.NumberTheory.BSD.C07.Trial.Meter

open MeasureTheory Set HeckeWeil.AR

variable {L : Type*} [RankLat L] {B : Box} {C : Ctx B L} (O : Meter C)

/-- In any meter the frequency thresholds are realized by canonical cuts. -/
lemma rep_freqCell (t : ℝ) :
    O.D.Represents (freqCell B C.slot t).yes (O.t ⁻¹' Iic t) ∧
    O.D.Represents (freqCell B C.slot t).no (O.t ⁻¹' Ioi t) := by
  suffices H : O.D.Represents (freqCell B C.slot t).yes (O.t ⁻¹' Iic t) ∧
      (freqCell B C.slot t).no ∈ O.D by
    rw [← compl_Iic, preimage_compl]
    exact ⟨H.1, ProbabilityProof.rep_compl H.1 H.2⟩
  rcases freq_trichotomy B t with ht | ht | ⟨l, r, hp, rfl⟩
  · rw [freqCell_of_le ht]
    refine ⟨O.D.represents_bot.congr ?_, O.D.top_mem⟩
    exact O.ae_base.mono fun _ hx ↦ propext ⟨False.elim, (ht.trans_lt hx.1.1).not_ge⟩
  · rw [freqCell_of_ge ht]
    refine ⟨O.D.represents_top.congr ?_, O.D.bot_mem⟩
    exact O.ae_base.mono fun _ hx ↦ propext ⟨fun _ ↦ hx.1.2.trans ht, fun _ ↦ trivial⟩
  · rw [O.ok.slot.freqCell_yes hp, O.ok.slot.freqCell_no hp]
    refine ⟨(O.rep_base hp.left_le).congr ?_, O.slot_mem hp.right_le⟩
    exact O.ae_base.mono fun _ hx ↦ propext ⟨fun h ↦ h.1.2, fun h ↦
      ⟨⟨hp.left.trans_lt hx.1.1, h⟩, hx.2.1, hx.2.2.trans hp.height_left.ge⟩⟩

lemma freq_access (a s) (h : s = Iic a ∨ s = Ioi a) : O.D.Accessible (O.t ⁻¹' s) := by
  rcases h with rfl | rfl
  · exact (O.rep_freqCell a).1.accessible
  · exact (O.rep_freqCell a).2.accessible

end OAI.NumberTheory.BSD.C07.Trial.Meter
