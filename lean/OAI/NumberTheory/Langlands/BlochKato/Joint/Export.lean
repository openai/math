module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Stage
import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet.Both
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Exporting RR estimates and slopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open Section
open scoped NNReal

variable [Degree.EnergyAPI.{0}]

namespace Echo

open Probability.Langlands

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {T : Raw.Tablet L} {x y : L} {h : x ≤ y} {S : House (RankIcc h)}
    {A : Lot S} (e : Echo T A)
include e

private lemma reads {d} (u : A.Extension d) (f : A.call.Finite) : Reads T d.hn where
  l2 := u.l2 f
  first := by rw [d.mean_hn,u.tracks.total,e.total]
  second := by
    rw [← e.energy, ← u.tracks.energy, d.ef.energy_eq_pair (u.l2 f),
      d.hn.pair_self_eq_integral]
  call t := by
    rw [← e.call, ← u.call,d.profit_eq_callPayoff]
    simp only [callPayoff, sub_neg_eq_add]
  reaches t _ m _ p := by
    obtain ⟨z,g,k,v⟩ := u.tracks.reaches t m p
    exact ⟨z,(e.good _).mp g,k,by rw [← e.call, ← e.ask]; exact v⟩
  hem t _ p := by
    obtain ⟨δ,pos,q⟩ := u.tracks.hem t p
    exact ⟨δ,pos,fun z g v => q z ((e.good _).mpr g) (by rw [e.call,e.ask]; exact v)⟩

lemma exists_reads (f : T.energy x y < ∞) : ∃ B : Score (RankIcc h), Reads T B := by
  have k : A.call.Finite := by rw [Call.Finite,e.energy]; exact f.ne
  obtain ⟨d,u⟩ := A.lift k.zero
  exact ⟨_, e.reads u k⟩

end Echo

variable {D : DivSys} {F : Fam D} {x y : F.Generic}

namespace Page.Stages

variable {P : Page x y} {W : Sheet (RankIcc P.le)} (e : P.Stages W)
include e

omit [Degree.EnergyAPI] in
theorem converse (h : P.mild) (f : P.chi ≠ ⊥) : P.Converse := by
  have v := e.sunny h f
  constructor
  · intro i
    rw [← e.energy]
    exact (v.axis i).lt_top
  · rw [← e.energy, ← e.energy, ← e.bill]
    exact v.cost
  · intro K p w hw r
    rw [e.residue h,EReal.toReal_coe,← e.bill]
    exact v.uniform _ p (hw _) (hw _) (r false) (r true)
  · intro K
    have proj i : Tendsto (fun w : Width => w i) (growing K) atTop := by
      refine tendsto_atTop.mpr fun t => ?_
      exact ((eventually_ge_atTop (fun _ : Bool => t)).filter_mono inf_le_left).mono fun _ hw => hw i
    have l := EReal.tendsto_coe.mpr (v.limit_box false (proj false) (proj true) K
      (mem_inf_of_right (mem_principal.mpr fun _ hw => ⟨hw false,hw true⟩)))
    rw [e.chi_exact h f] at l
    exact l.congr fun w => (e.residue h w).symm
  · intro l p
    rw [← e.square p]
    exact (v.mix (NNReal.coe_pos.mpr p)).lt_top
  · intro l p
    rw [← e.square p]
    exact v.polar (NNReal.coe_pos.mpr p)
  · intro l p
    rw [← e.square p,← e.total,← e.total]
    simpa [RankIcc.rk_eq, Call.E,W.D_total] using v.centered (NNReal.coe_pos.mpr p)

theorem joint (h : P.mild) (f : P.chi ≠ ⊥) : ∃ A, P.JointBound A := by
  have v := e.sunny h f
  obtain ⟨d,m⟩ := v.match_exists
  refine ⟨fun i => (d i).hn, ?_⟩
  constructor
  · exact fun i => (e.axis i).reads (m i) (v.axis i)
  · intro a b ab
    dsimp only
    rw [← e.H,← e.H]
    exact m.mono v false (ab false) (ab true)
  · intro w
    rw [← e.H]
    exact ⟨m.nonneg v _ _,m.upper v _ _⟩
  · exact m.total_le v
  · rw [m.equality v]
    simp only [J,← e.H]
    refine ⟨fun k w => k _ _,fun k a b => ?_⟩
    simpa [show wp false a b true = b from rfl, price] using k (wp false a b)
  · have mapp : Tendsto (fun w : Width => (w false,w true)) atTop atTop := by
      refine tendsto_atTop.mpr fun p => ?_
      filter_upwards [eventually_ge_atTop (wp false p.1 p.2)] with _ hw
      exact ⟨hw false,hw true⟩
    refine ((m.expansion v).comp mapp).congr fun w => ?_
    rw [← e.H]
    simp [mainTerm, Sheet.target, Sheet.A, (e.axis false).call, (e.axis true).call, RankIcc.rk_eq]

end Page.Stages

theorem export_laws (rr : F.RRFacts) (recog : ∀ M : F.Model, Raw.Recognition M)
    (stage : ∀ {x y : F.Generic} (P : Page x y), ∃ W, P.Stages W) : Laws F where
  estimate P h := by
    obtain ⟨_,e⟩ := stage P
    exact e.estimate h
  converse P h f := by
    obtain ⟨_,e⟩ := stage P
    exact e.converse h f
  joint P h f := by
    obtain ⟨_,e⟩ := stage P
    exact e.joint h f
  axis P _ h := by
    obtain ⟨_,e⟩ := stage P
    exact (e.axis _).exists_reads h
  combo P _ p h := by
    obtain ⟨_,e⟩ := stage P
    exact (e.combo p).exists_reads h
  regular P cell fin := by
    have h : P.mild := ((recog P.M).cell_polar cell zero_lt_one zero_lt_one).finite
    have f : P.chi ≠ ⊥ := rr.chiOn_finite fin cell
    obtain ⟨_,e⟩ := stage P
    obtain ⟨A,v⟩ := e.joint h f
    have eq : A = _ := funext fun i => (v.slopes i).on_grid ((recog P.M).cell_axis cell i)
    exact ⟨h,f,eq ▸ v⟩

end OAI.NumberTheory.Langlands.BlochKato.Joint
