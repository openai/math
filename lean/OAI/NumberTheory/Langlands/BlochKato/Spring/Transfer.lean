module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Paired
public import OAI.NumberTheory.Langlands.GridAPI
import OAI.NumberTheory.Langlands.BlochKato.Spring.Bridge
import OAI.NumberTheory.Langlands.BlochKato.Spring.Common
import OAI.NumberTheory.Langlands.BlochKato.Raw.Recovery
import OAI.NumberTheory.Langlands.BlochKato.Section.Close.SoftEnergy
import OAI.NumberTheory.Langlands.Degree.Linearity
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Relax

/-!
# Transfer the polar pricing system to general models

Identification in the free case fixes the regular locus of every strictly
positive combination of axes. A bounded change of model is harmless for
both regularity and attainment on either axis. This makes the explicit
positive combinations into a paired system, including raw approximation.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

abbrev mix (M : F.Model) (p : Weight) := M.mix p.an p.bn

abbrev Fixed (M : F.Model) := Paired M F.Regular (mix M)

variable [F.Sound] {M N : F.Model} {x : F.Generic}

private lemma close_axis (h : M ≤ N) (i) : Close (M.axis i) (N.axis i) := by
  obtain ⟨a,q,l,-,-,k⟩ := Model.bonus_extension h i
  refine ⟨a,q,k,fun x y => ?_⟩
  have e := l.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_rdist] at e
  exact (le_abs_self _).trans e

private lemma close_mix (h : M ≤ N) (p) :
    Close (mix M p) (mix N p) :=
  ((close_axis h false).smul _).add ((close_axis h true).smul _)

private lemma stamp_iff (h : M ≤ N) (i) (g : F.Good x) :
    M.axis i x = (Raw.axis M i).bill x ↔ N.axis i x = (Raw.axis N i).bill x := by
  simp only [Raw.axis, g.charge]
  rw [Model.axis_bonus h i g.1, Model.charge_add h i g.1]
  exact ⟨fun e => congrArg (· + _) e, cancel_coe _⟩

omit [F.Sound] in
private lemma stamp_mix (p) (h : ∀ i, (Raw.axis M i).Seal (M.axis i) x) :
    (tablet M p).Seal (mix M p) x := by
  refine ⟨(h false).good, ?_⟩
  simp only [tablet, Raw.polar, mix, Model.mix, Degree.add_apply, Degree.smul_apply,
    (h false).eq, (h true).eq, EReal.coe_add, EReal.coe_mul]

variable [Degree.GridAPI.{0}]

private lemma reg_add {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {D E : Degree L} {x} (h : D.Regular x) (k : E.Regular x) :
    (D + E).Regular x := by
  refine ⟨by simp [h.finite, k.finite], ?_, ?_⟩
  · rw [D.slice'_add E _ D.bot_ne_bot h.finite E.bot_ne_bot k.finite]
    exact (Degree.pf _ h.low).add_l2 k.low
  · rw [D.slice'_add E _ h.finite D.top_ne_bot k.finite E.top_ne_bot]
    exact (Degree.pf _ h.high).add_l2 k.high

variable [Degree.EnergyAPI.{0}]

private lemma approximates : Raw.Approximates := by
  intro _ _ _ _ _ h _ hx _ he
  obtain ⟨y,d,m,g⟩ := Raw.via_indicator h hx he
  exact ⟨y,d,m,(sub_lt_self _ he).trans_le g⟩

variable [AxisAPI]

theorem fixed (stage : StageOK F) (M : F.Model) : Fixed M := by
  obtain ⟨B,f⟩ := Price.free stage
  have id (p) : B p = mix F.free p := f.identify (F.ax.finiteChi_line 0) p
  have common (x) : (B 1).Regular x ↔ F.Regular x := by
    refine ⟨fun h i => f.axis i h, fun h => ?_⟩
    rw [id]
    change ((1 : ℝ≥0) • F.free.axis false + (1 : ℝ≥0) • F.free.axis true).Regular x
    simpa using reg_add (h false) (h true)
  have stamp i {x} (hx : F.Regular x) : (Raw.axis M i).Seal (M.axis i) x := by
    have e := f.stamp i ((common x).mpr hx)
    exact ⟨e.good, (stamp_iff le_sup_left i e.good).mpr
      ((stamp_iff le_sup_right i e.good).mp e.eq)⟩
  have reg (p x) : (mix M p).Regular x ↔ F.Regular x :=
    calc
      _ ↔ (mix (M ⊔ F.free) p).Regular x := (close_mix le_sup_left p).regular_iff
      _ ↔ (mix F.free p).Regular x := (close_mix le_sup_right p).regular_iff.symm
      _ ↔ F.Regular x := by rw [← id]; exact (f.reg p x).trans (common x)
  refine ⟨stage, fun p => ?_, reg, ?_,stamp⟩
  · have l := ((reg p _).mpr ((common _).mp f.bot)).hn_l2
    have s (x) (h : (mix M p).Regular x) :=
      stamp_mix p (fun i => stamp i ((reg _ _).mp h))
    exact ⟨Raw.polar_fit M (super M) approximates l s, l, fun hx => s _ hx⟩
  · intro i x hx
    exact (close_axis le_sup_left i).regular_iff.mpr ((close_axis le_sup_right i).regular (hx i))

theorem dense_regular (stage : StageOK F) : Dense {x | F.Regular x} := by
  have h := fixed stage F.free
  intro z
  refine closure_minimal ?_ isClosed_closure (F.ax.dense_good z)
  intro x g
  rw [Metric.mem_closure_iff]
  intro ε e
  obtain ⟨y,r,d,-⟩ := Raw.via_indicator (h.price 1).l2 ((h.price 1).fits.finite g) e
  exact ⟨y,(h.reg 1 y).mp r, by rw [dist_comm,dist_eq_rdist]; exact d⟩

end OAI.NumberTheory.Langlands.BlochKato.Spring
