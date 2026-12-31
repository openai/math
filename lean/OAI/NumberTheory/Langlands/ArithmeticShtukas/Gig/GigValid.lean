module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Still.Staged
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
public import OAI.NumberTheory.Langlands.Evaluators
import OAI.NumberTheory.Langlands.Donor.Inertia
import OAI.NumberTheory.Langlands.Cyc.CycloBasic
import OAI.NumberTheory.Langlands.Cyc.Action

/-! Sample compatibility at a donor, by the trial law. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open FundamentalCurve Tower Filter Cyc

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]

variable {d : Donor T.K} {F : TFun B.R.N (FB C)} (w : Gig d F)

private lemma vol_eq (i : I d) :
    w.check.volume i = (move i).scale * d.P := by
  rw [move, TimeGroup.scale_mul]
  change v (Cyc.pow _ _) = Real.exp 0 * Real.exp _ * _
  rw [Real.exp_zero, one_mul, Cyc.v_pow, Cyc.v_base, show (d.F^i.1).1.toAdd = i.1 * d.F.1.toAdd by simp, d.time]
  have hp : (0:ℝ) < d.p.val := by exact_mod_cast d.p.property.pos
  rw [← Real.log_zpow, Real.exp_log (zpow_pos hp _)]
  rfl

local notation "L" => (Level.full : T.Level)

variable [(Level.full : T.Level).CompactLaws]

omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] in
private lemma closedStab (d : Donor T.K) : IsClosed (d.ω.stab : Set T.Z) := by
  rw [d.ω.stab_eq]
  exact isClosed_eq (continuous_id.smul continuous_const) continuous_const

omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] in
private lemma lift (i : I d) :
    ∃ z : T.Z, z ∈ d.ω.stab ∧ z.scale = (move i).scale ∧
      ∀ {X} (x : (T.atLevel d.joined).sys.pred X),
        T.D.action.act z ((T.atLevel d.joined).incl x) =
        T.D.action.act (move i) ((T.atLevel d.joined).incl x) := by
  obtain ⟨h, hh, hc⟩ := d.exists_inertia (closedStab d) i.2.prop
  refine ⟨(1,h⁻¹) * d.F ^ i.1, d.ω.stab.mul_mem ?_ (d.ω.stab.zpow_mem d.mem _), rfl, ?_⟩
  · exact d.inertia.inv_mem hh
  intro X x
  have hg : h⁻¹ * i.2.val ∈ d.joined :=
    ⟨d.good.mul_mem (d.good.inv_mem (d.inertia_le hh)) i.2.prop, by
      change d.chi _ = 1
      rw [map_mul, map_inv, hc, inv_mul_cancel]⟩
  rw [show ((1,h⁻¹) : T.Z) * d.F ^ i.1 = (1,h⁻¹ * i.2.val) * move i by
    rw [move, ← mul_assoc]
    congr 1
    exact Prod.ext (one_mul _).symm (mul_inv_cancel_right _ _).symm]
  rw [T.D.action.act_mul_app,
    ((T.mem_atLevel (x := (T.atLevel d.joined).incl x)).mp x.property) _ hg]

variable [(Level.full : T.Level).WireTrialLaws]

private lemma read (hs : w.still.Staged d.eval)
    (i : I d) {X} (a : ℝ) (t : PPTrial (T.atLevel d.joined).sys.pred ℝ X) :
    rk ((w.check.still i).trial (w.check.volume i) a t) / (w.check.volume i) =
      ((L).compactPt (some d.p) d.eval).wireTrialLen (a*d.P) t ((T.atLevel d.joined).incl ·) (· * d.P)
      / d.P := by
  obtain ⟨z,hz,hscale,hgem⟩ := lift i
  rw [vol_eq, ← hscale]
  rw [d.ω.stab_eq] at hz
  have ht := hs (a * (z.scale * d.P)) t
    (fun x => T.D.action.act (move i) ((T.atLevel d.joined).incl x))
    (· * (z.scale * d.P))
  apply (congrArg (· / _) ht).trans
  apply (congrArg (· / _) ((L).wireTrialLen_compactPt (some d.p) d.eval _ t
    (fun x => T.D.action.act (move i) ((T.atLevel d.joined).incl x)) _).symm).trans
  have hm := ((L).compactPt (some d.p) d.eval).wireTrialLen_translate z (a*d.P) t
    ((T.atLevel d.joined).incl ·) (· * d.P)
  rw [MulAction.mem_stabilizer_iff.mp hz, mul_left_comm _ a] at hm
  have hw (r : ℝ) : z.scale * (r * d.P) = r * (z.scale * d.P) := mul_left_comm ..
  have hgem' {X} (x : (T.atLevel d.joined).sys.pred X) :
      (L).D.action.act z ((T.atLevel d.joined).incl x) =
        T.D.action.act (move i) ((T.atLevel d.joined).incl x) := hgem x
  simp_rw [hw, hgem'] at hm
  rw [hm, mul_div_mul_left _ _ z.scale_ne_zero]

public theorem check_valid (hs : w.still.Staged d.eval) (hw : w.toMixer.Valid) :
    w.check.Valid where
  toValid := hw
  good i := (good_base ..).pow _
  peak b := by
    obtain ⟨n, hn⟩ := ((tendsto_v_base d.p).eventually (eventually_gt_atTop b)).exists
    exact ⟨(n,1), by change b < v (Cyc.pow _ _); rw [Cyc.v_pow]; exact hn⟩
  law i j a t := (read w hs i a t).trans (read w hs j a t).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
