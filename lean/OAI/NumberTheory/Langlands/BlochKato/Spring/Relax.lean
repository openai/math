module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Seal
public import OAI.NumberTheory.Langlands.BlochKato.Raw.Adapt
import OAI.NumberTheory.Langlands.BlochKato.Section.Envelope
import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeSuper
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# The relaxed polar price for the free model

We keep the pair of charges at one and the same good cut **before** passing
to the upper envelope. This is the price tested by positive-direction
grids; we do not assume a priori that it is the sum of the separately
relaxed charges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

variable [F.Sound]

lemma super (M : F.Model) : Raw.Super M :=
  fun i _ _ hx hy => M.charge_super i hx.1 hy.1

variable [AxisAPI]

lemma fits_axis (M : F.Model) (i) : (Raw.axis M i).Fits (M.axis i) :=
  Raw.fits M (super M) i

open scoped RankMetric

lemma free_polar (F : Fam D) [F.Sound] (p : Weight) :
    ∃ d : Degree F.Generic, (tablet F.free p).Fits d ∧ d.hn.L2 := by
  let s := {x | F.Good x}
  let b : F.Generic → EReal := fun x => ↑((tablet F.free p).bill x)
  let f := envelope s b
  have h (x) : f x ≤ 0 :=
    envelope_le (fun _ g => EReal.coe_nonpos.mpr (free_le p g))
      (continuous_const.upperSemicontinuous x)
  have bot : f ⊥ = 0 := by
    refine le_antisymm (h _) (le_trans ?_ (le_envelope b (show ⊥ ∈ s from F.ax.good_bot)))
    simp [b, bill_bot]
  have dn : Dense s := F.ax.dense_good
  have sup' : Supermodular f :=
    envelope_super continuous_sup continuous_inf dn
      (fun _ ga _ gb => F.ax.good_sup ga gb)
      (fun _ ga _ gb => F.ax.good_inf ga gb)
      (fun _ ga _ gb => by
        simp only [b, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact Raw.polar_super _ (super _) _ _ ga gb)
      (fun x => ((h x).trans_lt (by simp)).ne)
  let d : Degree F.Generic :=
    { toFun := f
      bot := bot
      top_ne_bot := ((EReal.bot_lt_coe _).trans_le (le_envelope b (show ⊤ ∈ s from F.ax.good_top))).ne'
      bounded := ⟨0, by simpa using h⟩
      supermod := sup'
      usc := by
        rw [← metric_eq_ranked (m := inferInstanceAs (MetricSpace F.Generic))]
        exact envelope_usc }
  have neutral : d.Neutral := by
    refine ⟨h, le_antisymm (h _) (le_trans ?_ (le_envelope b (show ⊤ ∈ s from F.ax.good_top)))⟩
    simp [b, free_bill_top]
  have l2 : d.hn.L2 := by
    rw [neutral.hn_eq_zero]
    exact (0 : Score2 F.Generic).l2
  refine ⟨d, ⟨F.ax.good_sup, F.ax.good_inf,
    Raw.polar_super _ (super _) _ _, fun g => le_envelope b g, ?_⟩, l2⟩
  intro x hx ε e
  obtain ⟨y,yg,l,t⟩ := envelope_seq dn b x
  have v : ↑((d x).toReal - ε) < d x :=
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ e)).trans_eq (EReal.coe_toReal (d.ne_top _) hx)
  obtain ⟨n,dst,hit⟩ := ((Metric.tendsto_nhds.mp l ε e).and (t.eventually_const_lt v)).exists
  rw [RankMetric.dist_eq_rdist] at dst
  exact ⟨y n, yg n, dst, EReal.coe_lt_coe_iff.mp hit⟩

end OAI.NumberTheory.Langlands.BlochKato.Spring
