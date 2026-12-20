module

public import OAI.NumberTheory.BSD.Prob.Label.UltraExist
public import OAI.NumberTheory.BSD.Prob.Label.Construct
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau
import OAI.NumberTheory.BSD.Prob.Portmanteau

/-!
# Mass convergence and tightness

Under `CutLimit`, the mass measure of a weak cut limit is the ordinary
weak limit of the scaled mass measures. This works on preserved cuts as
well. Conversely existence of a measure limit implies `Label.Tight`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*} {L : ι → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
variable {cut : (∀ i, L i) → M} {F : Filter ι} {U : Ultrafilter ι} {s : ι → ℝ}

open TopologicalSpace

namespace Label

section
variable {α : Type*} [MeasurableSpace α]

abbrev massFin (x : Label M α) : FiniteMeasure α := ⟨x.mass, inferInstance⟩
abbrev massOnFin (x : Label M α) (u : M) : FiniteMeasure α := ⟨x.massOn u, inferInstance⟩
lemma massOnFin_top (x : Label M α) : x.massOnFin ⊤ = x.massFin :=
  FiniteMeasure.toMeasure_injective x.massOn_top

abbrev lawFin (x : Label M α) : FiniteMeasure α := ⟨x.law, inferInstance⟩

end

end Label

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {x : ∀ i, Label (L i) α} {y : Label M α}

namespace CutLimit

variable (hc : CutLimit U s cut) {u : ∀ i, L i}
include hc

omit [TopologicalSpace α] in
lemma tendsto_massOn_real (hp : ∀ᶠ i in (U : Filter ι), (x i).Preserves (u i)) (t : Set α) :
    Tendsto (fun i => s i * ((x i).massOn (u i)).real t) U
      (𝓝 (len (cut u ⊓ cut (fun i => (x i).ev t)))) := by
  rw [← hc.inf]
  refine (hc.tendsto_len _).congr' ?_
  filter_upwards [hp] with i hi
  rw [hi.massOn_real]

omit [TopologicalSpace α] in
lemma tendsto_massOn_apply (hp : ∀ᶠ i in (U : Filter ι), (x i).Preserves (u i)) (t : Set α) :
    Tendsto (fun i => ((s i).toNNReal • (x i).massOnFin (u i)).toMeasure t) U
      (𝓝 (ENNReal.ofReal (len (cut u ⊓ cut (fun i => (x i).ev t))))) := by
  refine (ENNReal.tendsto_ofReal (hc.tendsto_massOn_real hp t)).congr ?_
  intro i
  rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal, FiniteMeasure.toMeasure_smul,
      ← Measure.coe_nnreal_smul, Measure.smul_apply, smul_eq_mul]
  rfl

omit [TopologicalSpace α] in
lemma tendsto_mass_real (x : ∀ i, Label (L i) α) (t : Set α) :
    Tendsto (fun i => s i * (x i).mass.real t) U (𝓝 (len (cut (fun i => (x i).ev t)))) := by
  simpa only [Label.len_ev] using hc.tendsto_len (fun i => (x i).ev t)

omit [TopologicalSpace α] in
lemma tendsto_mass_apply (x : ∀ i, Label (L i) α) (t : Set α) :
    Tendsto (fun i => ((s i).toNNReal • (x i).massFin).toMeasure t) U
      (𝓝 (ENNReal.ofReal (len (cut (fun i => (x i).ev t))))) := by
  simpa only [Label.massOnFin_top, hc.top, top_inf_eq] using
    hc.tendsto_massOn_apply (Eventually.of_forall fun i => (x i).preserves_top) t

end CutLimit

namespace Label.RelUltra

variable (h : RelUltra cut x y) (hc : CutLimit U s cut)
include h hc

lemma tendsto_mass [OpensMeasurableSpace α] :
    Tendsto (fun i => (s i).toNNReal • (x i).massFin) U (𝓝 y.massFin) := by
  apply tendsto_finiteMeasure_of_open
  · change Tendsto _ _ (𝓝 (y.mass univ))
    rw [← y.ofReal_len_ev]
    simpa only [ev_univ, hc.top] using hc.tendsto_mass_apply x univ
  · intro t ht
    rw [(hc.tendsto_mass_apply x t).liminf_eq]
    change y.mass t ≤ _
    rw [← y.ofReal_len_ev]
    exact ENNReal.ofReal_le_ofReal (strictMono_len.monotone (h.open_le t ht))

lemma tendsto_mass_real {t : Set α} (ht : y.mass (frontier t) = 0) :
    Tendsto (fun i => s i * (x i).mass.real t) U (𝓝 (y.mass.real t)) := by
  rw [← len_ev, ← h.ev hc.mono ht]
  exact hc.tendsto_mass_real x t

section
variable [PseudoMetrizableSpace α] [BorelSpace α] {u : ∀ i, L i}
  (hp : ∀ᶠ i in (U : Filter ι), (x i).Preserves (u i))
include hp

lemma tendsto_massOn :
    Tendsto (fun i => (s i).toNNReal • (x i).massOnFin (u i)) U (𝓝 (y.massOnFin (cut u))) := by
  have hy := h.preserves₀ hc.along hp
  apply tendsto_finiteMeasure_of_open
  · change Tendsto _ _ (𝓝 (y.massOn (cut u) univ))
    rw [hy.massOn_apply]
    simpa only [ev_univ, hc.top] using hc.tendsto_massOn_apply hp univ
  · intro t ht
    rw [(hc.tendsto_massOn_apply hp t).liminf_eq]
    change y.massOn (cut u) t ≤ _
    rw [hy.massOn_apply]
    exact ENNReal.ofReal_le_ofReal (strictMono_len.monotone
      (inf_le_inf_left _ (h.open_le t ht)))

lemma tendsto_massOn_real {t : Set α} (ht : y.massOn (cut u) (frontier t) = 0) :
    Tendsto (fun i => s i * ((x i).massOn (u i)).real t) U
      (𝓝 ((y.massOn (cut u)).real t)) := by
  have hy := h.preserves₀ hc.along hp
  have he : (y.massOn (cut u)).real t = len (cut u ⊓ cut (fun i => (x i).ev t)) := by
    apply le_antisymm
    · rw [measureReal_def, ← measure_interior_of_null_frontier ht, ← measureReal_def,
        hy.massOn_real]
      exact strictMono_len.monotone (inf_le_inf_left _ ((h.open_le _ isOpen_interior).trans
        (hc.mono fun i => (x i).ev_mono interior_subset)))
    · rw [measureReal_def, ← measure_closure_of_null_frontier ht, ← measureReal_def,
        hy.massOn_real]
      exact strictMono_len.monotone (inf_le_inf_left _ ((hc.mono fun i =>
        (x i).ev_mono subset_closure).trans (h.closed_le _ isClosed_closure)))
  rw [he]
  exact hc.tendsto_massOn_real hp t

end

end Label.RelUltra

/-! ### Normalized laws -/

omit [TopologicalSpace α] in
lemma Label.massFin_eq (x : Label M α) : x.massFin = (total M).toNNReal • x.lawFin := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_smul, ← Measure.coe_nnreal_smul]
  exact x.mass_eq_smul_law

lemma Label.RelUltra.tendsto_law [Nontrivial M] [OpensMeasurableSpace α]
    (h : RelUltra cut x y) (hc : CutLimit U s cut) :
    Tendsto (fun i => (x i).lawFin) U (𝓝 y.lawFin) := by
  have ht : (total M).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by
    rw [← len_bot (L := M)]; exact strictMono_len bot_lt_top)).ne'
  have hr : Tendsto (fun i => (s i * total (L i)).toNNReal) U (𝓝 (total M).toNNReal) :=
    ((show Continuous Real.toNNReal by fun_prop).tendsto _).comp hc.tendsto_total
  have hm := (hr.inv₀ ht).smul (h.tendsto_mass hc)
  rw [y.massFin_eq, inv_smul_smul₀ ht] at hm
  refine hm.congr' ?_
  filter_upwards [hc.nonneg, hr.eventually_ne ht] with i hi hi'
  rw [massFin_eq, smul_smul (s i).toNNReal, ← Real.toNNReal_mul hi, inv_smul_smul₀ hi']

/-! ### Numerical criteria for tightness -/

variable [OpensMeasurableSpace α]

lemma CutTransfer.tight_of_finite (hc : CutTransfer cut)
    (h : ∀ t : ℕ → Set α, (∀ n, IsOpen (t n)) → (⋃ n, t n) = univ →
      ∀ ε : ℝ, 0 < ε → ∃ I : Finset ℕ,
        len (cut (fun i => (x i).ev (⋃ n ∈ I, t n)ᶜ)) ≤ ε) :
    Label.Tight cut x := by
  intro t ht he
  refine eq_of_len le_top (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨I,hI⟩ := h t ht he ε hε
  have hm : MeasurableSet (⋃ n ∈ I, t n) :=
    .iUnion fun n => .iUnion fun _ => (ht n).measurableSet
  have hlen := (Cell.transfer cut (fun i => (x i).cell (⋃ n ∈ I, t n))).len_add
  simp only [hc.transfer_yes, hc.transfer_no, Label.no_cell _ hm, Label.yes_cell] at hlen
  rw [len_top, ← hlen]
  refine add_le_add (len_mono ?_) hI
  simp only [Label.ev_finset_iUnion, ← Finset.sup_eq_iSup]
  rw [hc.finset_sup I (fun n i => (x i).ev (t n))]
  exact Finset.sup_le fun n _ => le_iSup (fun n => cut (fun i => (x i).ev (t n))) n

namespace CutLimit

variable (hc : CutLimit U s cut)
include hc

lemma tight_of_compact
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set α, IsCompact K ∧
      ∀ᶠ i in (U : Filter ι), s i * (x i).mass.real Kᶜ ≤ ε) :
    Label.Tight cut x := by
  refine hc.tight_of_finite fun t ht he ε hε => ?_
  obtain ⟨K,hK,hK'⟩ := h ε hε
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover t ht (by rw [he]; exact subset_univ K)
  refine ⟨I, (len_mono (hc.mono fun i =>
    (x i).ev_mono (compl_subset_compl.mpr hI))).trans ?_⟩
  exact le_of_tendsto (hc.tendsto_mass_real x Kᶜ) hK'

lemma tight_of_compact_law
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set α, IsCompact K ∧
      ∀ᶠ i in (U : Filter ι), (x i).law.real Kᶜ ≤ ε) :
    Label.Tight cut x := by
  refine hc.tight_of_compact fun ε hε => ?_
  have hd : 0 < total M + 1 := add_pos_of_nonneg_of_pos (len_nonneg _) zero_lt_one
  obtain ⟨K,hK,hK'⟩ := h (ε / (total M + 1)) (div_pos hε hd)
  refine ⟨K,hK,?_⟩
  filter_upwards [hK', hc.tendsto_total.eventually
    (ge_mem_nhds (lt_add_one (total M)))] with i hi hi'
  rw [← Label.len_ev, Label.len_eq_mul_law, ← mul_assoc]
  exact (mul_le_mul hi' hi measureReal_nonneg hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')

lemma tight_of_tendsto [PseudoMetrizableSpace α] {μ : FiniteMeasure α}
    (h : Tendsto (fun i => (s i).toNNReal • (x i).massFin) U (𝓝 μ)) :
    Label.Tight cut x := by
  refine hc.tight_of_finite fun t ht he ε hε => ?_
  let f (I : Finset ℕ) := (⋃ n ∈ I, t n)ᶜ
  have hf (I) : IsClosed (f I) := (isOpen_iUnion fun n =>
    isOpen_iUnion fun _ => ht n).isClosed_compl
  have he' : (⋂ I, f I) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨n,hn⟩ := mem_iUnion.mp (he.symm ▸ mem_univ a)
    have := mem_iInter.mp ha {n}
    simp [f, hn] at this
  have hm : Tendsto (fun I => μ.toMeasure (f I)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ.toMeasure), ← he']
    refine tendsto_measure_iInter_atTop (fun I => (hf I).measurableSet.nullMeasurableSet)
      ?_ ⟨∅,measure_ne_top _ _⟩
    intro I J hIJ
    exact compl_subset_compl.mpr (iUnion₂_subset fun n hn a ha =>
      mem_iUnion₂.mpr ⟨n,hIJ hn,ha⟩)
  obtain ⟨I,hI⟩ := (hm.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨I, (ENNReal.ofReal_le_ofReal_iff hε.le).mp ?_⟩
  have hu := FiniteMeasure.limsup_measure_closed_le_of_tendsto h (hf I)
  rw [(hc.tendsto_mass_apply x (f I)).limsup_eq] at hu
  exact hu.trans hI

lemma tight_of_tendsto_law [PseudoMetrizableSpace α] {μ : FiniteMeasure α}
    (h : Tendsto (fun i => (x i).lawFin) U (𝓝 μ)) :
    Label.Tight cut x := by
  have hr : Tendsto (fun i => (s i * total (L i)).toNNReal) U (𝓝 (total M).toNNReal) :=
    ((show Continuous Real.toNNReal by fun_prop).tendsto _).comp hc.tendsto_total
  refine hc.tight_of_tendsto ((hr.smul h).congr' ?_)
  filter_upwards [hc.nonneg] with i hi
  rw [Label.massFin_eq, Real.toNNReal_mul hi, smul_smul]

end CutLimit

end OAI.NumberTheory.BSD
