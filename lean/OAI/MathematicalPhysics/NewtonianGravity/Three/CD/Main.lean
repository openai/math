module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post.Posting
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static.Digit
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Strip
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Restore

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post.Station
open NC Filter Two Final
open Lab (pick)
variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {l : Lab E} {K : Knobs}

open World CB Macro
variable (t : Station D l K)

/-! ## Crossed data

Implementation of three different sliding scales:
* for a big pitch we set a gateway flag for sliding;
* otherwise we move the tablet. If it's a tiny pitch the slide bit
  needn't be accessible, as long as we can still read the full stacks;
* at intermediate pitch, the slide bit is the tag.
-/

def flag (side tag : Bool) : Bool :=
  decide (t.call = Lab.slider) && side && bigPitch K t.n t.step && tag

def stageShift (side bit : Bool) : Rn D.d :=
  F K t.n t.step • t.shift side bit

def coarseQ (side tag : Bool) : Rn D.d :=
  if bigPitch K t.n t.step then 0 else t.stageShift side tag

def fineQ (side bit : Bool) : Rn D.d :=
  if tiny K t.n t.step then t.stageShift side bit else 0

def coarse (side tag : Bool) (p : Parts D.d) : Pairs D.d ℝ :=
  Sum.elim (t.coarseQ side tag)
    (K.tablet t.n • shareVec (80 * span K t.n) p)

def fine (x : Posting D.d) (side : Bool) : Pairs D.d ℝ :=
  Sum.elim (t.fineQ side x.bit)
    (K.tablet t.n • (t.mom x side - (value (80 * span K t.n) (x.pay side)
      + shareVec (80 * span K t.n) (x.parts side))))

def cross (s : Setting D) (x : Posting D.d) (side : Bool) : Cross D.d where
  pos := t.pos s x side
  pay := x.pay side
  far := t.base s (!side)
  flag := t.flag side (t.tag x.bit)
  coarse := t.coarse side (t.tag x.bit) (x.parts side)
  fine := t.fine x side

def digits (K : Knobs) := grid K + k + 2

lemma record_shift (side b) : t.stageShift side b (record D l) = 0 := by
  unfold stageShift shift
  split <;> simp [record_ne]

lemma dyad_shift (side b i) :
    DyadAt t.step (t.stageShift side b i) := by
  have d : DyadAt 0 (F K t.n t.step) := by
    rw [F]
    exact (by simpa only [Nat.mul_zero] using
      (DyadAt.ofNat (k := 0) 2).pow (mag K t.n t.step))
  have h : DyadAt t.step (t.shift side b i) := by
    unfold shift
    split
    · rw [Pi.single_apply]
      split
      · exact DyadAt.inv_two_pow _
      · exact .zero
    · exact .zero
  simpa only [Nat.zero_add, stageShift, Pi.smul_apply, smul_eq_mul] using d.mul h

namespace Good

variable {t} {s : Setting D} {x : Posting D.d} (g : t.Good s x) (side : Bool)
include g

lemma dyad (a) :
    DyadAt (digits K * t.n) ((t.cross s x side).coarse a) ∧
    DyadAt (digits K * t.n) ((t.cross s x side).fine a) := by
  cases a with
  | inl i =>
    have le : t.step ≤ digits K * t.n :=
      g.size.step_ub.trans (Nat.mul_le_mul_right _ (by unfold digits; omega))
    simp only [cross, coarse, fine, Sum.elim_inl, coarseQ, fineQ]
    constructor <;> split
    · exact .zero
    · exact (dyad_shift ..).mono le
    · exact (dyad_shift ..).mono le
    · exact .zero
  | inr i =>
    let w := grid K * t.n + k * t.n
    have size := g.size.span_size
    have sh : DyadAt w (shareVec (80 * span K t.n) (x.parts side) i) :=
      (dyad_share ..).mono
        ((Nat.mul_le_mul_left k (by omega : 80 * span K t.n + 1 ≤ t.n)).trans (by omega))
    have pay : DyadAt w (value (80 * span K t.n) (x.pay side) i) :=
      (dyadAt_center ..).mono
        ((Nat.mul_le_mul_left k (by omega : 80 * span K t.n ≤ t.n)).trans (by omega))
    have full : DyadAt w (t.mom x side i) := (dyadAt_div ..).mono (by omega)
    have le : K.tabBits t.n + w ≤ digits K * t.n := by
      have := tabBits_le K t.n
      rw [digits, add_mul, add_mul]
      omega
    have ht := dyadAt_tablet K t.n
    exact ⟨(ht.mul sh).mono le, (ht.mul (full.sub (pay.add sh))).mono le⟩

lemma coarse_small (a) :
    |(t.cross s x side).coarse a| ≤ K.tablet t.n / 32 := by
  have pos := K.tablet_pos t.n
  cases a with
  | inl i =>
    simp only [cross, coarse, Sum.elim_inl]
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ i).trans ?_
    unfold coarseQ
    cases all : bigPitch K t.n t.step
    · rw [ite_eq_right Bool.false_ne_true, stageShift]
      pb g.size [t.shift_small side (t.tag x.bit), g.size.F_short all, g.size.small_pitch all]
    · rw [ite_eq_left rfl, norm_zero]
      positivity
  | inr i =>
    simp only [cross, coarse, Sum.elim_inr]
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ i).trans ?_
    rw [norm_smul, Real.norm_of_nonneg pos.le]
    exact (mul_le_mul_of_nonneg_left (g.share side) pos.le).trans (by est)

lemma fine_small (a) :
    |(t.cross s x side).fine a| ≤
      CD.room K t.n (Cross.heights (record D l) (span K t.n) a) / 4 := by
  have pos := K.tablet_pos t.n
  cases a with
  | inl i =>
    simp only [cross, fine, Cross.heights, Sum.elim_inl, fineQ]
    split
    · rename_i eq
      split
      · rename_i e
        rw [e, record_shift, abs_zero]
        exact div_nonneg (room_pos ..).le (by est)
      rw [← Real.norm_eq_abs]
      refine (norm_le_pi_norm _ i).trans ?_
      rw [CD.room, stageShift]
      pb g.size [t.shift_small side x.bit, g.size.tiny_pitch eq, g.size.radix_upper 79 (by decide)]
    · rw [Pi.zero_apply, abs_zero]
      exact div_nonneg (room_pos ..).le (by est)
  | inr i =>
    simp only [cross, fine, Cross.heights, Sum.elim_inr]
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ i).trans ?_
    rw [norm_smul, Real.norm_of_nonneg pos.le, ← dist_eq_norm, CD.room]
    refine (mul_le_mul_of_nonneg_left (g.err side) pos.le).trans ?_
    est [one_le_radix_pow (80 * span K t.n)]

lemma cross_ok :
    (t.cross s x side).Good K t.n (span K t.n) (record D l) (digits K) where
  fits := by
    rintro (i | i)
    · simp only [Cross.heights, Cross.stage, cross, Sum.elim_inl]
      split
      · exact g.short_pos side i
      rename_i ne
      rw [pos, post_ne _ ne]
      exact g.short side i
    · exact (g.split side).short i
  far := g.short (!side)
  record := by
    simp only [cross, coarse, fine, Sum.elim_inl, coarseQ, fineQ]
    constructor <;> split <;> first | rfl | exact record_shift ..
  coarse := g.coarse_small side
  fine := g.fine_small side
  dyad := g.dyad side

lemma near_eq :
    (t.cross s x side).near (span K t.n) = t.base s side :=
  g.prefix_pos side

end Good

namespace Easy

variable {α : Type} {C : Ctx α} {m : NC.Mode} {t : α → Station D l K}
variable (e : Easy C t) (side : Bool)
variable {b : α → Bool} {p : α → Parts D.d} {x : α → Posting D.d}
include e

lemma runs_flag (hb : Runs m C b) :
    Runs m C (fun a => flag (t a) side (b a)) := by
  unfold flag
  nc

lemma runsR_coarse (hb : Runs m C b) (hp : Runs m C p) :
    RunsR m C (fun a => coarse (t a) side (b a) (p a)) := by
  unfold coarse coarseQ stageShift
  apply RunsR.pi; rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> nc

lemma runsR_fine (hx : Runs m C x) :
    RunsR m C (fun a => fine (t a) (x a) side) := by
  unfold fine fineQ stageShift
  apply RunsR.pi; rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> nc

end Easy

/-! ## Public and private -/

variable {α β : Type}

/-- A family to be executed on a common schedule. Placement choices
are known in the private context; the stations and headers are public;
knowing the setting gives access to the full private input. -/
structure Channel (W : World α β) (t : α → Station D l K)
    (s : β → Setting D) (x : β → Posting D.d) : Prop where
  easy : Easy W.C t
  sizes : ∀ᶠ a in W.C.l, Sizes K (t a).n (t a).step
  settings : Runs (slow K) W.D s
  posting : Runs (slow K) W.D x
  good : ∀ᶠ i in W.D.l, (t (W.p i)).Good (s i) (x i)
  head {γ : Type} {C : Ctx γ} {f} (v : W.View C f) :
    Runs .nc C (fun a => (s (f a)).head)
  access {γ : Type} {C : Ctx γ} {f} (v : W.View C f)
    (known : Runs .nc C (fun a => s (f a))) : Ext W.D C f

namespace Channel

variable {W : World α β} {t : α → Station D l K} {s : β → Setting D} {x : β → Posting D.d}
variable (c : Channel W t s x) (side : Bool)
include c

lemma n_eq : W.n = fun i => (t (W.p i)).n :=
  funext fun _ => (c.easy.large.1 _).symm

attribute [local nc] Easy.runs_flag Easy.runsR_coarse Easy.runsR_fine in
lemma family :
    Cross.Family K W (record D l) (fun a => span K (t a).n) (digits K)
      (fun i => (t (W.p i)).cross (s i) (x i) side) := by
  have e := c.easy
  have lift := e.lift W.ext
  have hs := c.settings
  have hx := c.posting
  refine {
    blocks := by nc
    size := c.sizes.mono fun a h =>
      ⟨by have := h.span_size; omega, (e.large.1 a) ▸ h.span_size.2⟩
    good := by rw [c.n_eq]; exact c.good.mono fun _ h => h.cross_ok side
    pos := by simp only [cross]; nc
    pay := by simp only [cross]; nc
    far := by simp only [cross]; nc
    flag := by simp only [cross]; nc
    coarse := by simp only [cross]; nc
    fine := by simp only [cross]; nc
    read := ?_
    both := ?_
    split := ?_
  }
  · intro γ C f v recAxis
    have ev := e.lift v.ext
    obtain ⟨bit, parts⟩ := ev.read (v.tendsto.eventually c.good) side recAxis
    exact ⟨(ev.runs_flag side bit).up, (ev.runsR_coarse side bit parts).up⟩
  · intro γ C f v near far
    have got := v.tendsto.eventually c.good
    exact c.access v ((e.lift v.ext).both got side (c.head v)
      (near.congr (got.mono fun _ h => h.near_eq side)) far)
  · intro γ C f v j hj near far tail
    exact c.access v
      ((e.lift v.ext).recover (v.tendsto.eventually c.good) side (c.head v) hj near far tail)

end Channel

/-! ## To the default tablet -/

def expand : Lift D.d ℂ := diag fun _ => mag K t.n t.step
def contract : Lift D.d ℂ := diag fun _ => -(mag K t.n t.step : ℤ)

lemma contract_cancel : t.contract * t.expand = 1 := by
  change diag (- (fun _ => mag K t.n t.step : Fin D.d → ℤ)) * t.expand = 1
  rw [diag_neg, expand, inv_mul_cancel]

lemma contract_center (v) :
    t.contract * (Lift.center v * t.expand) = Lift.center (t.contract.f v) := by
  rw [← mul_assoc, contract, diag_mul_center, mul_assoc, ← contract, contract_cancel, mul_one]

lemma contract_q (v : Pairs D.d ℝ) (i) :
    t.contract.f (fun a => v a) (.inl i) = ((v (.inl i) / F K t.n t.step : ℝ) : ℂ) := by
  rw [contract, diag_f_q, zpow_neg, zpow_natCast, F, div_eq_mul_inv]
  push_cast
  exact mul_comm ..

lemma contract_p (v : Pairs D.d ℝ) (i) :
    t.contract.f (fun a => v a) (.inr i) = ((F K t.n t.step * v (.inr i) : ℝ) : ℂ) := by
  rw [contract, diag_f_p, zpow_neg, zpow_natCast, F, inv_inv]
  push_cast
  rfl

/-- Also the strip ball. -/
def ball : Set (Pairs D.d ℂ) :=
  Metric.closedBall 0 (scaleL t.n ^ (-0.902 * K.A))

def start (s : Setting D) (x : Posting D.d) (side : Bool) : State D.d :=
  ((t.cross s x side).src K t.n (span K t.n)).frame t.expand

def stop (s : Setting D) (x : Posting D.d) (side : Bool) : State D.d :=
  ((t.cross s x side).dst K t.n (span K t.n) side).frame t.expand

def home (s : Setting D) : State D.d :=
  ⟨0, CD.place K t.n (fun _ => CK.depth K t.n) (CK.layout K t.n s)⟩

namespace Good

variable {t} {s : Setting D} {x : Posting D.d} (g : t.Good s x)
include g

lemma maps :
    Set.MapsTo t.expand.f t.ball (Cross.domain K t.n (span K t.n)) := by
  intro z hz
  rw [ball, Metric.mem_closedBall, dist_zero_right] at hz
  change ‖_‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (room_pos ..).le (by est))).mpr fun a => ?_
  rw [expand, diag_norm]
  have hg : (2 : ℝ) ^ gain (fun _ => mag K t.n t.step) a ≤ F K t.n t.step := by
    rw [F, ← zpow_natCast]
    exact zpow_le_zpow_right₀ one_le_two (gain_le _ _ (fun _ => by simp) a)
  rw [CD.room]
  pb g.size [hg, (norm_le_pi_norm z a).trans hz, g.size.radix_upper 87 (by decide)]

lemma home_in (h : K.tablet t.n ≤ (fmt E K t.n).eps) :
    (t.home s).In (fmt E K t.n) t.ball := by
  unfold home
  refine ⟨Nat.zero_le _, fun z hz => ?_⟩
  rw [ball, Metric.mem_closedBall, dist_zero_right] at hz
  refine le_trans ?_ h
  have pos := K.tablet_pos t.n
  refine (pi_norm_le_iff_of_nonneg pos.le).mpr fun a => ?_
  simp only [place_f]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have small : ‖z a‖ ≤ K.tablet t.n / 64 := by
    pb g.size [(norm_le_pi_norm z a).trans hz]
  exact (add_le_add small (anchors_le ..)).trans (by est [pos])

lemma goal (side) :
    (t.cross s x side).goal (span K t.n) side =
      Sum.elim (t.base s true) (t.base s false) := by
  rw [Cross.goal, g.near_eq]
  cases side <;> rfl

lemma shrink (side) :
    Static.scale (fun _ => -(mag K t.n t.step : ℤ)) (t.stop s x side) = t.home s := by
  refine State.ext rfl ?_
  change t.contract * (CD.place _ _ _ _ * t.expand) = CD.place _ _ _ _
  rw [CD.place, contract_center, CD.place, g.goal]
  refine congrArg Lift.center (funext ?_)
  rintro (i | i)
  · rw [contract_q]
    refine congrArg Complex.ofReal ?_
    simp only [anchors, Sum.elim_inl]
    rw [← value, base, q_value g.room g.size.gainDigits_le, ← F_eq]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ F_pos.ne']
  · rw [contract_p]
    refine congrArg Complex.ofReal ?_
    simp only [anchors, Sum.elim_inr]
    rw [← value, base, p_value g.room g.size.gainDigits_le, ← F_eq,
      mul_left_comm, mul_div_cancel₀ _ F_pos.ne']

end Good

namespace Channel

variable {W : World α β} {t : α → Station D l K} {s : β → Setting D} {x : β → Posting D.d}
variable (c : Channel W t s x) (res : Restore E K) (ready : Ready E K) (side : Bool)
include c res

lemma restore :
    W.Can E K (fun i => (t (W.p i)).ball)
      (fun i => (t (W.p i)).start (s i) (x i) side)
      (fun i => (t (W.p i)).stop (s i) (x i) side) := by
  have run := res (c.family side) side
  rw [c.n_eq] at run
  have e := c.easy.lift W.ext
  have exp : RunsLift (fast K) W.D (fun i => (t (W.p i)).expand) := by
    unfold expand
    refine runs_diag (by nc) (fun _ => ?_)
    simp only [Int.natAbs_natCast]
    nc
  exact run.frame exp (c.good.mono fun _ h => h.maps)

include ready

lemma move :
    W.Can E K (fun i => (t (W.p i)).ball)
      (fun i => (t (W.p i)).start (s i) (x i) side)
      (fun i => (t (W.p i)).home (s i)) := by
  have firstStep := c.restore res side
  refine firstStep.trans ?_
  obtain ⟨_, _, _, _, _, exec⟩ := firstStep
  have e := c.easy
  let gain a := mag K (t a).n (t a).step
  have magRun : Runs .nc W.C gain := by unfold gain; nc
  have magSize : W.C.Poly gain := by unfold gain; nc
  refine .of_poly (Static.index_shrinkPlan _ magRun) ?_ ?_
  · simp only [Static.length_shrinkPlan]
    exact (IsPoly.const D.d).mul magSize
  refine (Static.exec_shrink (magRun.lift W.ext) (W.ext.poly magSize) exec.dst_runs
    (exec.dst_in.and ?_)).dst (c.good.mono fun _ h => h.shrink side)
  rw [c.n_eq]
  have tablet := ready.tablet_eps 1
  simp only [one_mul] at tablet
  filter_upwards [c.good, (e.lift W.ext).large.eventually tablet] with i hi ht
  dsimp only [gain]
  rw [hi.shrink]
  exact hi.home_in ht

end Channel

/-! ## Matching at the gateway

The gateway translation still has to be arranged exactly. We specify it
here in terms of the required big-pitch slide.
-/

def translation (side bit : Bool) : Rn D.d :=
  pick side t.origin + if bigPitch K t.n t.step then t.shift side bit else 0

def port (side bit : Bool) : Lift D.d ℂ :=
  CB.place (t.translation side bit) (fun _ => mag K t.n t.step)

namespace Good

variable {t} {s : Setting D} {x : Posting D.d} (g : t.Good s x) (side : Bool)
include g

lemma slideTotal :
    t.fineQ side x.bit + t.coarseQ side (t.tag x.bit) =
      if bigPitch K t.n t.step then 0 else t.stageShift side x.bit := by
  unfold fineQ coarseQ tag
  cases h : tiny K t.n t.step
  · simp
  · simp [g.size.tiny_small h, stageShift, shift_false]

lemma q (i) :
    (t.cross s x side).launch K t.n (span K t.n) (.inl i) / F K t.n t.step +
      t.translation side x.bit i = pick side (t.centers s x).wide i := by
  simp only [Cross.launch, add_assoc, cross, fine, coarse, anchors,
    Pi.add_apply, Sum.elim_inl, Cross.stage, centers, pick_pair, write,
    Pi.smul_apply, smul_eq_mul]
  rw [← value, ← Pi.add_apply (t.fineQ side x.bit), g.slideTotal]
  rw [translation, Pi.add_apply]
  split
  · rw [Pi.zero_apply, add_zero, Q, div_mul_eq_mul_div]
    abel
  · rw [stageShift, Pi.smul_apply, smul_eq_mul, add_div, mul_div_cancel_left₀ _ F_pos.ne',
      Pi.zero_apply, Q, div_mul_eq_mul_div]
    abel

lemma p (i) :
    F K t.n t.step * (t.cross s x side).launch K t.n (span K t.n) (.inr i) =
      pick side (t.centers s x).narrow i := by
  rw [pick_narrow]
  simp only [Cross.launch, cross, fine, coarse, anchors, Pi.add_apply,
    Sum.elim_inr, Cross.stage, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [← value, (g.split side).short.value (by omega), ← mul_add, ← mul_add,
    ← sub_sub, add_assoc, sub_add_cancel, add_sub_cancel]
  rw [P, mul_comm (K.tablet _) (F ..), mul_assoc]

lemma align :
    t.port side x.bit * (t.start s x side).pose = (t.centers s x).place side := by
  change (qtrans _ * t.contract) * (Lift.center _ * t.expand) = Lift.center _
  rw [mul_assoc, contract_center, qtrans_mul_center]
  refine congrArg Lift.center (funext ?_)
  rintro (i | i)
  · rw [Pi.add_apply, qvec_inl, contract_q, ← Complex.ofReal_add, g.q]
    rfl
  · rw [Pi.add_apply, qvec_inr, contract_p, g.p, add_zero]
    rfl

lemma gate_momentum (z) (hz : z ∈ t.ball) (i) :
    2 ^ mag K t.n t.step * ‖(t.start s x side).pose.f z (.inr i)‖ ≤ 1 / 64 := by
  have eq := congrArg (fun A => A.f z (.inr i)) (g.align side)
  simp only [port, Lift.f_mul, Equiv.Perm.mul_apply, place_f_p,
    CE.Centers.place, CE.placeAt, Lift.f_center, Pi.add_apply, pairsPC_symm_inr,
    CE.Centers.point] at eq
  have he := congrArg norm eq
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at he
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real]
  rw [ball, Metric.mem_closedBall, dist_zero_right] at hz
  have small := (norm_le_pi_norm _ i).trans ((norm_pick side _).trans g.momentum)
  pb g.size [(norm_le_pi_norm z (.inr i)).trans hz, small]

end Good
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post.Station

/-! ## Serving calibration requests -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD
namespace Post

open NC Filter CE CB Two Final

structure Line (D : Dim) {A : Alphabet D.d} {E : Engine A} (l : Lab E) (K : Knobs) where
  S : Setup D
  a : Loop
  r : Requests D
  lab : l.Good K
  ref : l.ref.2 = S.w.1
  req : r.Easy K a
  ready : Ready E K
  budget : StripBudget E K
  sep : Sep K
  restore : Restore E K

namespace Line
variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {l : Lab E} {K : Knobs}
variable (p : Line D l K)

def clock (side : Bool) (x : PubIndex D) : Clock :=
  ⟨p.r.lane, p.r.off x + bif side then K.stripLen x.1.n - 1 else K.stripLen x.1.n⟩

def gate (side : Bool) (x : PubIndex D) : Gateway A where
  label := l.port (p.r.who x) side
  mag := mag K x.1.n (p.r.step x)
  slide := bif bigPitch K x.1.n (p.r.step x) then p.r.step x else 4

def origin (side : Bool) (x : PubIndex D) : Rn D.d :=
  E.score.origin (p.gate side x).label +
    E.pad (x.1.boot K) (p.clock side x) (p.gate side x) 0

def station (x : PubIndex D) : Station D l K :=
  ⟨x.1.n, p.r.step x, p.r.who x, p.origin true x, p.origin false x⟩

lemma large : Large (p.a.pub D) (fun x => x.1.n) :=
  ⟨fun _ => rfl, p.a.tends_pub D⟩

lemma sizes : ∀ᶠ x in (p.a.pub D).l, Sizes K x.1.n (p.r.step x) := by
  filter_upwards [p.large.eventually p.sep.sizes, p.req.pitch] with x h hp
  exact h _ hp

lemma gate_runs (side) : Runs .nc (p.a.pub D) (p.gate side) := by
  have lab : Runs .nc (p.a.pub D) (fun x => l.port (p.r.who x) side) :=
    p.req.who.finite (fun c => l.port c side)
  unfold gate
  nc [p.large, p.req.step]

lemma origin_runs (side) : RunsR .nc (p.a.pub D) (p.origin side) := by
  have clk : Runs .nc (p.a.pub D) (p.clock side) := by
    unfold clock
    nc [p.req.off, runs_stripWidth (D := D) K p.a]
  have boot := Job.runs_boot K (p.a.runs_pub D).fst
  unfold origin
  refine .add (by nc [p.gate_runs side])
    (p.budget.spec.runs_pad boot clk (p.gate_runs side) (.const 0) ?_)
  change (p.a.pub D).Poly (fun x => K.width x.1.n)
  nc [p.large]

lemma easy : Station.Easy (p.a.pub D) p.station :=
  ⟨p.lab, p.large, p.req.step, ((IsPoly.const 2).mul p.large.poly).mono
    (p.sizes.mono fun _ h => h.step_ub), p.req.who, .pair (p.origin_runs _) (p.origin_runs _)⟩

lemma pad (x) :
    dist (p.station x).origin (l.wides (p.station x).call) ≤ (2 ^ K.width x.1.n)⁻¹ := by
  rw [station, Prod.dist_eq, Lab.wides]
  simp only [origin, gate, dist_eq_norm, add_sub_cancel_left]
  exact max_le (p.budget.spec.pad ..) (p.budget.spec.pad ..)

lemma safe : ∀ᶠ y in (p.a.priv p.S K).l, (p.station (CE.drop y)).Safe y.1.s := by
  obtain ⟨c, axes, _, bounds⟩ := p.lab.bounds
  have rad : ∀ᶠ n in atTop, scaleL n ^ (-0.5 * K.ey) ≤ l.rad := by
    rw [neg_mul]
    exact ((tendsto_rpow_neg_atTop (show 0 < 0.5 * K.ey from by positivity)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (ge_mem_nhds p.lab.rad)
  have lim := p.a.tends_priv p.S K
  filter_upwards [(p.a.ext_drop p.S K).tendsto.eventually p.sizes, p.a.good_priv p.S K,
    lim.eventually (CK.room K), lim.eventually rad, lim.eventually bounds] with y h g room r b
  exact ⟨h, p.pad _, g.setting.fits, by rw [p.ref]; exact g.setting.mass,
    room, r, b.raw.raw _⟩

lemma gate_fits (side) :
    ∀ᶠ x in (p.a.pub D).l, (p.gate side x).Fits (fmt E K x.1.n) := by
  filter_upwards [p.sizes, p.large.eventually (p.ready.tabBits 0),
    p.large.eventually (width_sq K k)] with x h hs hw
  have le : (fmt E K x.1.n).shift ≤ K.tabBits x.1.n := by omega
  refine ⟨le.trans h.tab_mag, h.mag_le.trans hw, ?_⟩
  simp only [gate]
  cases b : bigPitch K x.1.n (p.r.step x)
  · exact ⟨le_rfl, h.mag_four⟩
  · exact ⟨h.step_lb, h.big_step b⟩

section
variable {x : PubIndex D} {s : Setting D} {q : Posting D.d} (side : Bool)

lemma erase :
    (p.gate side x).erase ((p.station x).start s q side).mem = 0 := by
  let f := (p.station x).flag side ((p.station x).tag q.bit)
  change (p.gate side x).erase (Rev.toggle 0 1 f) = 0
  simp only [Gateway.erase, gate, p.lab.slides]
  split
  · simp
  · rename_i h
    have : f = false := by simp [f, Station.flag, station, h]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, this]
    rfl

lemma shift (g : (p.station x).Good s q) :
    (p.gate side x).shift ((p.station x).start s q side).mem =
      if bigPitch K x.1.n (p.r.step x) then (p.station x).shift side q.bit else 0 := by
  change (p.gate side x).shift (Rev.toggle 0 1
    ((p.station x).flag side ((p.station x).tag q.bit))) = _
  funext i
  simp only [Gateway.shift, gate, p.lab.slides, Rev.testBit_toggle, Station.flag,
    Station.tag, Station.shift, station]
  cases h : bigPitch K x.1.n (p.r.step x)
  · simp
  have nt : tiny K x.1.n (p.r.step x) = false :=
    Bool.eq_false_iff.mpr fun ht => by
      have : bigPitch K x.1.n (p.r.step x) = false := g.size.tiny_small ht
      simp [h] at this
  by_cases b : (p.r.who x = Lab.slider ∧ side = true) ∧ q.bit = true
  · simp [nt, b.1.1, b.1.2, b.2, Pi.single_apply, pitch, eq_comm]
  · simp [nt, ← and_assoc, b]

lemma port (g : (p.station x).Good s q) :
    E.port (x.1.boot K) (p.clock side x) (p.gate side x) ((p.station x).start s q side).mem =
      (p.station x).port side q.bit := by
  rw [Engine.port, Engine.portOffset, p.erase, p.shift side g, ← add_assoc]
  cases side <;> rfl

lemma pass (g : (p.station x).Good s q) :
    Macro.mouth E (x.1.boot K) p.r.lane (p.clock side x).idx (p.gate side x)
        ((p.station x).start s q side) = ((p.station x).centers s q).place side := by
  change E.port _ (p.clock side x) _ _ * _ = _
  rw [p.port side g]
  exact g.align side

end

lemma runs_s : Runs .nc (p.a.priv p.S K) (fun y => y.1.s) :=
  Priv.runs_s (p.a.runs_priv p.S K).fst

lemma channel {q}
    (hq : Runs (low K) (p.a.priv p.S K) q)
    (good : ∀ᶠ y in (p.a.priv p.S K).l, (p.station (CE.drop y)).Good y.1.s (q y)) :
    Station.Channel (loopWorld p.S K p.a) p.station (fun y => y.1.s) q where
  easy := p.easy
  sizes := p.sizes
  settings := p.runs_s.up
  posting := hq
  good := good
  head v := (Job.runs_head (p.a.runs_pub D).fst).lift v.ext
  access v hs := v.recoverLoop hs

lemma ok {q : PrivIndex D → Posting D.d}
    (good : ∀ᶠ y in (p.a.priv p.S K).l, (p.station (CE.drop y)).Good y.1.s (q y)) (side) :
    ∀ᶠ y in (p.a.priv p.S K).l, GateOK E K y side (p.gate side (CE.drop y))
      ((p.station (CE.drop y)).start y.1.s (q y) side) := by
  filter_upwards [good, (p.a.ext_drop p.S K).tendsto.eventually (p.gate_fits side)] with y g h
  exact ⟨p.lab.ports .., h, g.gate_momentum side⟩

lemma serve : ∃ z, Placements l K p.S p.a p.r z := by
  have e := p.easy.lift (p.a.ext_drop p.S K)
  obtain ⟨post, run, duo⟩ := e.prepare p.runs_s p.safe
  have both := fun b => e.centers_runs p.runs_s (run.eval b)
  refine ⟨fun y b => (p.station (CE.drop y)).centers y.1.s (post y b),
    fun b => (both b).1, fun b => (both b).2, ?_, ?_⟩
  · filter_upwards [duo] with y h
    exact ⟨fun b => (h.good b).wide .., fun b => (h.good b).complete, h.toggle⟩
  intro bit hb _
  let q y := post y (bit y)
  have hq : Runs (low K) (p.a.priv p.S K) q := by unfold q; nc
  have good : ∀ᶠ y in (p.a.priv p.S K).l, (p.station (CE.drop y)).Good y.1.s (q y) :=
    duo.mono fun _ h => h.good _
  have move := (p.channel hq good).move p.restore p.ready
  refine ⟨(move true).send p.budget p.req.off (p.gate_runs _) (p.ok good _) ?_,
    (move false).recv p.budget (p.req.off.add (runs_stripWidth K p.a)) (p.gate_runs _)
      (p.ok good _) ?_⟩
  · exact good.mono fun _ g => ⟨rfl, p.pass true g⟩
  · filter_upwards [good] with y g
    refine ⟨p.pass false g, ?_⟩
    rw [two_mul, ← add_assoc]
    rfl

end Line
end Post

/-- Calibration gateway strips from the header engine and static
maneuvers (using the minted gate facility of CC). -/
public theorem gatewayTheorem : CC.Minting → StaticSpec → CE.GatewayTheorem := by
  intro mint st D A E band spec
  filter_upwards [restoreSpec mint st D.two_le E band spec, eventually_ready spec,
    eventually_stripBudget spec, Post.eventually_sep] with K res ready budget sep l S lab ref a r req
  exact (Post.Line.mk S a r lab ref req ready budget sep res).serve

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD
