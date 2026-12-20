module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Score.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.SumH
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureStack

/-!
# Chart score API
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

variable {C : Sheet} [C.Length] [C.Complete] {S T : Shell C}
variable {c : Chart S ℝ} {c' : Chart T ℝ} {A : S.F} {X Y : C.Ob}
variable {α : Type} [MeasurableSpace α]
variable {L : Label X.End α} {M : Label Y.End α} {s : α → ℝ}

private lemma corr' {B : T.F} (h : L.Scored (c.D A) s) (hc : c.Law) (hc' : c'.Law)
    {f} (k : c.Corr c' A B f) (i : L.Intertwines M f) : M.Scored (c'.D B) s where
  measurable := h.measurable
  integrable := i.law_eq k.iso ▸ h.integrable
  reg E := i.map_cut_epi k.iso.epi E ▸ k.map hc (h.reg E)
  eq he := by
    rw [← i.map_cut_epi k.iso.epi, ← i.law_eq k.iso]
    exact (k.eq (h.reg _)).trans (h.eq he)
  bound hu t := by
    rw [← (k.inv hc').score_map hc' hu, ← i.law_eq k.iso]
    exact h.bound ((k.inv hc').map hc' hu) t

private lemma event' {B : S.F} (h : L.Scored (c.D A) s) (hc : c.Law)
    {f : C.Arr} {E} (k : c.Tight B A f) (m : f.Mono)
    (hi : f.im = L.cut E) (i : M.Intertwines L f) : M.Scored (c.D B) s := by
  obtain ⟨E,he,hi⟩ : ∃ E, MeasurableSet E ∧ f.im = L.cut E := by
    by_cases he : MeasurableSet E
    · exact ⟨E,he,hi⟩
    · exact ⟨∅, MeasurableSet.empty, by rw [hi, L.cut_nonmeas he, L.cut_empty]⟩
  have r (F) : c.Reg B (M.cut F) := by
    rw [← i.comap_cut_mono m F]
    exact k.comap hc (h.reg _)
  refine ⟨h.measurable, h.integrable.mono_measure (i.law_le m), r, ?_, ?_⟩
  · intro F hf
    refine (k.deg_map_mono hc m (r F)).symm.trans ?_
    unfold Chart.deg
    rw [i.map_cut, hi, inf_comm, ← L.cut_inter hf he,
      h.eq (hf.inter he), i.law_restrict m he hi, Measure.restrict_restrict hf]
  · intro U hu t
    rw [i.law_restrict m he hi]
    have le : f.map U ≤ L.cut E := hi ▸ f.map_le_im U
    have b := h.event_bound' (hc.law k.ok_tgt) he (k.map hc hu) le t
    have d := k.deg_map_mono hc m hu
    unfold Chart.deg at d
    rw [Deg.score, d, m.len_map (by rw [k.on.src]; exact hc.le hu)] at b
    exact b

private lemma sub' [C.Ab] [Nonempty α] {q : S.Shapes} (h : L.Scored (c.D A) s)
    (hc : c.Law) (hf : c.Full q) (e : S.η A = X) (E) :
    (L.sub (L.cut E)).Scored (c.D (q.sub A (L.cut E))) s := by
  subst X
  exact h.event' hc (hf.incl (h.reg E)) (Ob.mono_incl ..)
    (Ob.im_incl (L.cut_le_full E)) (L.stable_cut E).incl

private lemma stack' [Nonempty α] {ι : Type} [Finite ι] {w : C.Stack ι}
    {a : ι → S.F} {N : ∀ i, Label (w.part i).End α}
    (hc : c.Law) (hw : c.Stable w a A) (hs : Measurable s)
    (h : ∀ i, (N i).Scored (c.D (a i)) s) : (w.label N).Scored (c.D A) s := by
  let := Fintype.ofFinite ι
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · rw [w.law_label, integrable_finsetSum_measure]
    exact fun i _ => (h i).integrable
  · intro E
    rw [w.cut_label]
    exact hw.box hc (fun i => (h i).reg E)
  · intro E he
    rw [w.cut_label, w.law_label, ← integral_indicator he,
      integral_finsetSum_measure (fun i _ => (h i).integrable.indicator he)]
    exact (hw.deg_box hc (fun i => (h i).reg E)).trans
      (Finset.sum_congr rfl fun i _ => ((h i).eq he).trans (integral_indicator he).symm)
  · intro U hu t
    have f (i) : (c.D (a i)).Feasible := ⟨⟨_, (h i).full'⟩, (h i).bdd', _, fun _ => hc.le⟩
    refine ((hw.feasible hc f).score_le_H t hu).trans_eq ?_
    rw [hw.H_sum hc f, w.law_label, integral_finsetSum_measure
      (fun i _ => int_payoff (h i).integrable t)]
    exact Finset.sum_congr rfl fun i _ => (h i).H' t

public theorem chartService : ChartAPI where
  corr h hc hc' := h.corr' hc hc'
  event h hc := h.event' hc
  sub h := h.sub'
  stack := stack'

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
