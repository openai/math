module

public import OAI.NumberTheory.Langlands.FlagDegree
public import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.MeasureTheory.Langlands.ReverseFatou
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Upper semicontinuity of the Lovász extension

On uniformly bounded flags, and on all L² flags if the HN flag
is L². Use reverse Fatou with the majorant by pairing.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
namespace OAI.NumberTheory.Langlands.Degree

open MeasureTheory.Langlands Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (D : Degree L)

section

variable {ι : Type*} {l : Filter ι} {f : ι → Score2 L} {x : Score2 L}

variable [l.NeBot]

theorem ae_limsup_layer_le (h : Tendsto f l (𝓝 x)) :
    ∀ᵐ t, limsup (fun i => D.layer (f i) t) l ≤ D.layer x t := by
  let := Ranked.metricSpace L
  filter_upwards [Score2.ae_tendsto_ge h] with t ht
  have he : limsup (fun i => D ((f i).ge t)) l ≤ D (x.ge t) :=
    (limsup_le_iff).mpr fun _ hr => ht.eventually (D.usc _ _ hr)
  unfold layer
  split
  · refine (EReal.limsup_add_le (v := fun _ => -D ⊤) (.inr ?_) (.inr ?_)).trans
      (add_le_add he (limsup_const ..).le) <;>
      simp [D.top_ne_bot]
  · simp only [sub_zero]
    exact he

variable [l.IsCountablyGenerated]

theorem limsup_lovasz_le_of_inRange {a b : ℝ}
    (hf : ∀ i, (f i).InRange a b) (hx : x.InRange a b) (h : Tendsto f l (𝓝 x)) :
    limsup (fun i => D.lovasz (f i)) l ≤ D.lovasz x := by
  obtain ⟨g, hg, he⟩ := D.exists_layer_bound a b
  exact limsup_eIntegral_le
    (fun _ => (D.measurable_layer _).aemeasurable) (D.measurable_layer _).aemeasurable
    (fun _ => hg) hg (fun i => ae_of_all _ (he _ (hf i))) (ae_of_all _ (he _ hx))
    (ae_of_all _ fun _ => tendsto_const_nhds) tendsto_const_nhds (D.ae_limsup_layer_le h)

theorem limsup_lovasz_le (hD : D.hn.L2) (h : Tendsto f l (𝓝 x)) :
    limsup (fun i => D.lovasz (f i)) l ≤ D.lovasz x := by
  refine limsup_eIntegral_le
    (fun _ => (D.measurable_layer _).aemeasurable) (D.measurable_layer _).aemeasurable
    (fun i => (hD.pair_by_layer (f i).l2).1) (hD.pair_by_layer x.l2).1
    (fun _ => ae_of_all _ (D.layer_le_pairLayer _)) (ae_of_all _ (D.layer_le_pairLayer _))
    ?_ ?_ (D.ae_limsup_layer_le h)
  · let := Ranked.metricSpace L
    filter_upwards [Score2.ae_tendsto_ge h] with t ht
    exact (((Score.uniformContinuous_pair_ind hD.l1).continuous.tendsto _).comp ht).sub
      tendsto_const_nhds
  · simp_rw [← fun y : Score2 L => (hD.pair_by_layer y.l2).2]
    let z : Score2 L := ⟨D.hn, hD⟩
    simpa only [Score2.pairing_eq] using (tendsto_const_nhds (x := z)).pairing h

end

theorem upperSemicontinuous_lovasz (hD : D.hn.L2) :
    UpperSemicontinuous fun x : Score2 L => D.lovasz x :=
  fun _ _ hr =>
    eventually_lt_of_limsup_lt ((D.limsup_lovasz_le hD tendsto_id).trans_lt hr)

/-- The flag degree given by Lovász extension. -/
def flagDegree (hD : D.hn.L2) : FlagDegree L where
  toFun x := D.lovasz x
  total := D.total
  zero := D.lovasz_zero
  ne_top x := (D.admissible_of_l2 hD x.l2).lovasz_ne_top
  usc := D.upperSemicontinuous_lovasz hD
  supermod x y := D.lovasz_supermod
    (D.admissible_of_l2 hD x.l2) (D.admissible_of_l2 hD y.l2)
    (D.admissible_of_l2 hD (x ⊔ y).l2) (D.admissible_of_l2 hD (x ⊓ y).l2)
  addConst x t := D.lovasz_addConst (D.admissible_of_l2 hD x.l2) t
  scale _ _ ha := D.lovasz_scale _ ha

theorem flagDegree_apply (hD : D.hn.L2) (x : Score2 L) :
    D.flagDegree hD x = D.lovasz x := rfl

omit [CutOK L] in
theorem lovasz_ne_bot_iff (F : Score L) :
    D.lovasz F ≠ ⊥ ↔ LowerIntegrable (D.layer F) := by
  refine ⟨fun h => ⟨(D.measurable_layer _).aemeasurable, lt_top_iff_ne_top.mpr fun e => h ?_⟩,
    LowerIntegrable.eIntegral_ne_bot⟩
  rw [lovasz, eIntegral, e]; simp

omit [CutOK L] in
theorem ae_ne_bot_ge {F : Score L} (h : D.lovasz F ≠ ⊥) :
    ∀ᵐ t, D (F.ge t) ≠ ⊥ := by
  filter_upwards [((D.lovasz_ne_bot_iff _).mp h).ae_ne_bot] with t ht
  exact fun he => ht (by simp [layer, he])

variable [MetricSpace L] [RankMetric L]

theorem ge_mem_closure {F : Score L} (h : D.lovasz F ≠ ⊥) (t : ℝ) :
    F.ge t ∈ closure {x | D x ≠ ⊥} := by
  obtain ⟨u, _, hu, ht⟩ := (Measure.dense_of_ae (D.ae_ne_bot_ge h)).exists_seq_strictMono_tendsto t
  have lim : Tendsto (fun n => F.ge (u n)) atTop (𝓝 (F.ge t)) :=
    (F.tendsto_ge_left t).comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, .of_forall fun n => (hu n).1⟩)
  exact mem_closure_of_tendsto lim (.of_forall fun n => (hu n).2)

theorem dense_of_dense_lovasz (h : Dense {x : Score2 L | D.lovasz x ≠ ⊥}) :
    Dense {x | D x ≠ ⊥} := by
  have hd (x : Score2 L) : ∀ t, x.ge t ∈ closure {a | D a ≠ ⊥} :=
    h.induction (fun _ hx => D.ge_mem_closure hx)
      (Score2.isClosed_forall_ge_mem isClosed_closure) x
  intro a
  simpa [not_le.mpr zero_lt_one] using hd (.ind a) 1

end OAI.NumberTheory.Langlands.Degree
