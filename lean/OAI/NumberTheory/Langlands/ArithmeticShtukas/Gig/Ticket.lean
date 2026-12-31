module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Setlist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Mimes
import OAI.NumberTheory.Langlands.Cyc.Action

/-! Trials at the origin sample. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}
variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {X : B.R.N}

abbrev Test (d : Donor T.K) (X) := PPTrial (Choir d).pred ℝ X

@[expose] def ticket [RankQuotients.{0}] (d : Donor T.K) (r : ℝ) (t : Test d X) :=
  d.eval.trial (B.prime d.p).canSpec (-(r*d.P)) 0 B.R.nIncl t (hall d ·) (· * d.P)

variable (b : w.Setlist)

open Cyc

@[expose] def feet (d : Donor T.K) : I d := (0,1)

omit [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] in
lemma vol_feet : v (w.check.z (feet d)) = d.P := by
  change v (pow _ (base _ 0)) = _
  rw [v_pow,v_base]
  simp; rfl

variable [RankQuotients.{0}]

include b

lemma Setlist.rk_ticket (r) (t : Test d X) :
    rk ((w.check.still (feet d)).trial d.P r t) = rk (ticket d r t) := by
  have h := b.staged (r*d.P) t ((T.atLevel d.joined).incl ·) (· * d.P)
  rw [Place.Eval.trialLen_eq_len_trial] at h
  apply Eq.trans _ h
  unfold Still.trial
  have e : move (feet d) = 1 := by simp [move,feet]
  congr 2
  funext X x
  change w.still.cut _ (T.D.action.act (move (feet d)) _) = _
  rw [e,T.D.action.act_one]
  rfl

variable {r : ℝ} {t u : Test d X}

namespace Setlist

lemma sample_ticket (i) (r) (t : Test d X) :
    rk ((w.check.still i).trial (v (w.check.z i)) r t) =
      rk (ticket d r t) * (v (w.check.z i) / d.P) := by
  have e := b.valid.law i (feet d) r t
  unfold Soundcheck.volume at e
  rw [vol_feet,b.rk_ticket] at e
  rw [(div_eq_iff (b.valid.good i).vpos.ne').mp e]
  ring

lemma sample_gap (i) (r) (t u : Test d X) :
    gap ((w.check.still i).trial (v (w.check.z i)) r t)
        ((w.check.still i).trial (v (w.check.z i)) r u) =
      gap (ticket d r t) (ticket d r u) * (v (w.check.z i) / d.P) := by
  rw [gap,gap,sub_mul,b.sample_ticket]
  exact congrArg (_ - ·) (b.sample_ticket _ _ (t.inf u))

lemma sample_eq (e : ticket d r t = ticket d r u) (i) :
    (w.check.still i).trial (v (w.check.z i)) r t =
      (w.check.still i).trial (v (w.check.z i)) r u := by
  rw [← dist_eq_zero, dist_eq_rdist, rdist,b.sample_gap,b.sample_gap,e,gap_self,zero_mul,zero_add]

variable {f : Film d.p (Choir d) F} (hf : w.check.Shows f) {z : K d.p}

include hf

lemma trial_rank (hz : Good z) (hr : 0 ≤ r) (t : Test d X) :
    rk (f.trial z r t) = rk (ticket d r t) * (v z / d.P) := by
  have h := hf.law b.valid hz (b.valid.good (feet d)) r t
  erw [(hf.mimes b.valid hr t).sample,vol_feet,b.rk_ticket] at h
  rw [(div_eq_iff hz.vpos.ne').mp h]
  ring

lemma trial_gap (hz : Good z) (hr : 0 ≤ r) (t u : Test d X) :
    gap (f.trial z r t) (f.trial z r u) =
      gap (ticket d r t) (ticket d r u) * (v z / d.P) := by
  rw [gap,gap,sub_mul,b.trial_rank hf hz hr]
  exact congrArg (_ - ·) (b.trial_rank hf hz hr (t.inf u))

lemma trial_eq (hz : Good z) (hr : 0 ≤ r) (e : ticket d r t = ticket d r u) :
    f.trial z r t = f.trial z r u := by
  rw [← dist_eq_zero, dist_eq_rdist, rdist,b.trial_gap hf hz hr,b.trial_gap hf hz hr,e,
    gap_self,zero_mul,zero_add]

lemma cleanMeet (hz : Good z) {x y : (Choir d).pred X}
    (h : CleanMeet (hall d x) (hall d y)) {a} (ha : 0 ≤ a) :
    f.cut z a (x ⊓ y) = f.cut z a x ⊓ f.cut z a y := by
  obtain ⟨r,rfl⟩ : ∃ r, r*v z = a := ⟨_,div_mul_cancel₀ _ hz.vpos.ne'⟩
  have p := nonneg_of_mul_nonneg_left ha hz.vpos
  refine b.trial_eq hf hz p (t := .cut (x ⊓ y)) (u := .inf (.cut x) (.cut y)) ?_
  rw [ticket,ticket,← Place.Eval.Q_trial, ← Place.Eval.Q_trial]
  apply congrArg
  let g := B.P.sp d.p (-(r*d.P)) 0 (B.R.ofN X)
  change g (hall d (x ⊓ y)) = g _ ⊓ g _
  rw [(hall d).app_inf]
  exact h _ _ _ (neg_nonpos.mpr (mul_nonneg p d.P_pos.le))

end Setlist
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
