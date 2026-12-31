module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.PhaseLiftedCharacteristic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Axis.Model
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.NormEstimates.Absorption
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
import OAI.Analysis.AsymptoticField.Integer


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wake
namespace Axis
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {x : Site} {p : Pt}

/-!
## Reading the earlier state

Along characteristics in the wake, we can pull back functions of
the earlier Newtonian state. Increase the delay and these functions
evolve by the Newtonian vector field; vary only the later endpoint
and they stay constant.

Using the former, we get jets in delay on a large scale, even if the
earlier axial scale is tiny in comparison. This is simply because
differentiating the pull leaves it a pull of the very same class, the
state evolution being slow.
-/

section

lemma dir_rate {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {K : Type} [RCLike K] {f : X → Col K} {P : Set X} {u : X} {A R : ℝ}
    (hf : JetBound P f u A) (hr : 0 < R) {v} (hv : multiples v R ⊆ P) :
    JetBound P (dirDerivWithin univ v f) u (A / R) :=
  hf.dirDerivWithin_of_width v hr (fun c h => hv ⟨c, h.le, rfl⟩)

def tube : Set Pt := {p | p.1 ∈ wake ∧ p.2 ∈ delays ∧ Bs / 3 < z p.1 - p.2}

lemma tube_sub : tube ⊆ domain := fun _ h => ⟨h.1.1, h.2.1⟩

lemma openTube : IsOpen tube :=
  (openWake.preimage continuous_fst).inter ((openDelay.preimage continuous_snd).inter
    (isOpen_lt continuous_const ((z.continuous.comp continuous_fst).sub continuous_snd)))

instance : Roof tube where
  isOpen := openTube
  sub hp d hd := by
    refine ⟨hp.1, shorter hp.2.1 hd, ?_⟩
    rcases mem_uIcc.mp hd with h | h
    · exact hp.2.2.trans_le (sub_le_sub_left h.2 _)
    · exact lt_of_lt_of_le hp.1.2 (le_add_of_nonneg_right (neg_nonneg.mpr h.2))

lemma tube_base (hx : x ∈ wake) : (x, 0) ∈ tube :=
  ⟨hx, zeroMem, by simpa [Hot] using hx.2⟩

def iU (a) := (U a)⁻¹

/-- Slow function of Newtonian state. -/
def Reads (f : State → 𝓡) (A : ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ states → JetBound stateCap f a A

lemma readU : Reads U 1 := fun _ => velocity_jet
lemma readL : Reads L E := fun _ => momentum_jet
lemma readI : Reads iU 1 := fun _ ha =>
  (readU ha).inv_unit ha.1.2

namespace Newton

variable (s : Newton) {f : State → 𝓡} {A : ℝ}

lemma land (hp : p ∈ tube) : s.trip.foot p ∈ wake :=
  ⟨s.foot_mem (tube_sub hp), hp.2.2⟩

def pull (f : State → 𝓡) (p : Pt) := f (s.state (s.trip.foot p))

lemma reg_pull (hf : RegularOn f states) : RegularOn (s.pull f) tube :=
  (hf.comp s.state_reg (fun _ => s.state_mem)).comp
    (s.good.regFoot.mono tube_sub) (fun _ => s.land)

lemma pull_end (hf : Reads f A) (hp : p ∈ tube) :
    HasRegularDerivAlongAt p (s.wind.V p.1, 1) (s.pull f) 0 := by
  have hx := s.land hp
  have hr := (hf (s.state_mem hx)).reg.comp (s.state_reg.regAt (openWake.mem_nhds hx))
  exact ((s.good.endpoint (tube_sub hp)).after _ hr).of_eq (map_zero _)

-- Differentiate at earlier end
def aU (a) := iU a * s.force a

lemma read_accel : Reads s.aU (E / ξ) := fun _ ha =>
  ((readI ha).mul (s.accel _ ha)).mono (one_mul _).le

def headway (a) := -(iU a • et + ez + s.aU a • eQ)

lemma state_cd (hx : x ∈ wake) :
    HasRegularDerivAlongAt x (-(s.wind.V x)) s.state (s.headway (s.state x)) := by
  let d := -(s.wind.V x)
  have eq : s.headway (s.state x) = ((surf d, -(s.aU (s.state x))), 0) := by
    unfold d; rw [map_neg]
    change _ = ((-((iU (s.state x), 1), 0), _), _)
    simp [headway, et, ez, eQ, here]
  rw [eq]
  refine ((HasRegularDerivAlongAt.id.clm surf).prod ⟨(s.wind.jetU hx.1).reg, ?_⟩).prod
    ⟨(s.jet_momentum hx).reg, ?_⟩
  · rw [s.drift_eq hx.1, ← neg_smul, dirDerivWithin_smul_dir]
    exact (congrArg _ (s.ax _ hx)).trans (neg_mul _ _)
  · rw [s.drift_eq hx.1, ← neg_smul, dirDerivWithin_smul_dir]
    exact (congrArg _ (s.torque _ hx)).trans (smul_zero _)

lemma state_d (hp : p ∈ tube) :
    HasRegularDerivAlongAt p ed (fun p => s.state (s.trip.foot p))
      (s.headway (s.state (s.trip.foot p))) :=
  have h := s.good.regFoot.regAt (openDomain.mem_nhds (tube_sub hp))
  (s.state_cd (s.land hp)).comp ⟨h, (along_deriv h).unique (s.good.deriv (tube_sub hp))⟩

def rate (f : State → 𝓡) (a) := dirDerivWithin univ (s.headway a) f a

lemma read_rate (hf : Reads f A) : Reads (s.rate f) (A / ξ) := by
  intro a ha
  have h := hf ha
  have xp : 0 < ξ := by tfast
  have len : 0 ≤ BroadInversion.Ray.slack⁻¹ := by tfast
  have en : 0 ≤ E := by tfast
  have ht : multiples et ξ ⊆ stateCap := by
    rintro _ ⟨c, hc, rfl⟩; simp [et, here, stateCap, box, ball, hc, xp.le, len, en]
  have hz : multiples ez ξ ⊆ stateCap := by
    rintro _ ⟨c, hc, rfl⟩; simp [ez, here, stateCap, box, ball, hc, xp.le, len, en]
  have hu : eQ ∈ stateCap := by simp [eQ, here, stateCap, box, ball, xp.le, len, en]
  refine ((((readI ha).mul (dir_rate h xp ht)).add (dir_rate h xp hz)).add
    ((s.read_accel ha).mul (h.cd hu))).neg.mono ?_ |>.congr ?_
  · trop [h.nonneg]
  · filter_upwards with b
    rw [rate, headway, dirDerivWithin_neg_dir, dirDerivWithin_add_dir,
      dirDerivWithin_add_dir, dirDerivWithin_smul_dir, dirDerivWithin_smul_dir]
    rfl

/-- Earlier axial velocity minus later speed label. -/
def gap (p : Pt) := s.pull U p - q p.1

lemma gap_end (hp : p ∈ tube) :
    HasRegularDerivAlongAt p (s.wind.V p.1, 1) s.gap (s.wind.j p.1) :=
  ((s.pull_end readU hp).sub (HasRegularDerivAlongAt.id.fst.clm q)).of_eq (by simp [Wind.V])

lemma gap_d (hp : p ∈ tube) :
    HasRegularDerivAlongAt p ed s.gap (-(s.pull s.aU p)) :=
  (((s.state_d hp).clm U).sub (HasRegularDerivAlongAt.id.fst.clm q)).of_eq
    (by simp [headway, U, et, ez, eQ, pull])

/-! ### Jet induction in delay -/

abbrev thin := partialCap ×ˢ ball 1

lemma thin_sub : thin ⊆ cones := fun _ h => ⟨partial_sub h.1, h.2⟩

lemma gap_thin (hp : p ∈ domain) : JetBound thin s.gap p E :=
  (s.good.velocityJet s.wind hp).mono_set thin_sub

lemma enters (hp : p ∈ domain) : PositiveOrderJetBound thin s.trip.foot p partialCap := by
  have h := (s.good.enters hp).mono_set thin_sub
  have id : PositiveOrderJetBound thin Prod.fst p partialCap :=
    positiveOrderJetBound_fst (by apply zero_box <;> tfast) (fun _ h => h.1)
  exact (((h.fst.fst.fst.prod id.fst.fst.snd).prod h.fst.snd).prod h.snd)

lemma pulled (hp : p ∈ tube) (hf : Reads f A) (n : ℕ) :
    MixedJet thin (multiples ed ξ) n (s.pull f) p A := by
  induction n generalizing f A with
  | zero =>
    have hx := s.land hp
    exact MixedJet.zero_iff.mpr (((hf (s.state_mem hx)).comp (s.state_jet hx)).comp
      (s.enters (tube_sub hp)))
  | succ n ih =>
    refine mixed_next (ih hf) ((ih (s.read_rate hf)).congr ?_)
    filter_upwards [openTube.mem_nhds hp] with y hy
    exact ((s.state_d hy).after f (hf (s.state_mem (s.land hy))).reg).eqn

lemma split (v) (hv : v ∈ partialCap ×ˢ ball ξ) :
    ∃ a ∈ thin, ∃ b ∈ multiples ed ξ, v = a + b :=
  ⟨(v.1, 0), ⟨hv.1, zero_ball zero_le_one⟩, v.2 • ed, ⟨_, hv.2, rfl⟩, by simp [ed]⟩

lemma pull_delay (hp : p ∈ tube) (hf : Reads f A) :
    JetBound (partialCap ×ˢ ball ξ) (s.pull f) p A :=
  MixedJet.finish split (s.pulled hp hf)

lemma gap_delay (hp : p ∈ tube) : JetBound (partialCap ×ˢ ball ξ) s.gap p E := by
  refine MixedJet.finish split ?_
  intro n
  induction n with
  | zero => exact MixedJet.zero_iff.mpr (s.gap_thin (tube_sub hp))
  | succ n ih =>
    exact mixed_next ih ((s.pulled hp s.read_accel n).neg.congr
      (Eventually.mono (openTube.mem_nhds hp) fun _ hy => (s.gap_d hy).eqn))

lemma conserved (hp : p ∈ tube) :
    s.momentum (s.trip.foot p) = s.momentum p.1 := by
  have h := along (s.reg_pull (f := L) (by fun_prop)) hp
  have e := h.ni.eq_of_deriv_zero (fun d hd => by
    have m : HasRegularDerivAlongAt (p.1, d) ed (s.pull L) 0 :=
      ((s.state_d (Roof.sub hp hd)).clm L).of_eq
        (by simp [headway, L, et, ez, eQ])
    rw [← m.eqn]
    exact (along_deriv m.reg).hasDerivWithinAt)
  exact e.trans (congrArg s.toSetting.momentum (s.good.zero hp.1.1))

end Newton

end

/-!
## Axial upgrade

We improve the pull and gap jets to the desired axial
scale at the later endpoint. Recall that when moving this endpoint
along the path, we are keeping earlier data unchanged. Thus the
pull satisfies homogeneous transport, while the gap picks up just
the endpoint speed drift.

For this mixed-jet induction we need the same axial control on the
transport field itself (the velocity reciprocal and speed drift).
This follows by inspecting the jets for the pull and gap **at
delay zero**, with use also of the constitutive equation for speed
drift.
-/

section
open BroadInversion.Ray (slack)

def belt (x : Site) : Belt where
  time := ξ
  axial := zSpan (z x) / slack
  layer := slack⁻¹
  speed := ‖B‖⁻¹
  phase := 1
  axial_pos := div_pos (zSpan_pos _) (by tfast)
  speed_pos := by tfast
  broad := div_le_div_of_nonneg_right (min_le_left ..) (by tfast)
  layer_nn := by tfast
  phase_nn := zero_le_one

lemma side_sub (x) : (belt x).side ⊆ partialCap :=
  box_mono le_rfl zero_le_one le_rfl le_rfl le_rfl

lemma belt_q {x} (v) (hv : v ∈ (belt x).full) : ‖q v‖ ≤ ‖B‖⁻¹ := hv.1.2

lemma belt_z {x} (v) (hv : v ∈ (belt x).full) : ‖z v‖ ≤ zSpan (z x) :=
  le_trans (show ‖z v‖ ≤ zSpan (z x) / slack from hv.1.1.1.2)
    (div_le_self (zSpan_pos _).le (by tfast))

namespace Newton

variable {s : Newton} {n : ℕ} {f : State → 𝓡}
  {A : ℝ}

structure Stage (s : Newton) (n : ℕ) : Prop where
  pull : ∀ {f A}, Reads f A → ∀ {p}, p ∈ tube → (belt p.1).phaseMixed n (s.pull f) p A
  gap : ∀ {p}, p ∈ tube → (belt p.1).phaseMixed n s.gap p E

lemma Stage.base (h : Stage s n) (hf : Reads f A) (hx : x ∈ wake) :
    (belt x).mixed n (fun x => f (s.state x)) x A :=
  ((belt x).fixed (x := x) (h.pull hf (p := (x, 0)) (tube_base hx))).congr
    (Eventually.mono (openChart.mem_nhds hx.1) fun x hx => by
      change f (s.state x) = s.pull f (x, 0)
      rw [Newton.pull, s.good.zero hx])

lemma Stage.i (h : Stage s n) (hx : x ∈ wake) :
    (belt x).mixed n s.wind.i x 1 :=
  h.base readI hx

lemma Stage.b (h : Stage s n) (hx : x ∈ wake) :
    (belt x).mixed n s.b x E := by
  apply ((belt x).fixed (x := x) (h.gap (p := (x, 0)) (tube_base hx))).congr
  filter_upwards [openChart.mem_nhds hx.1] with x hx
  rw [Newton.gap, Newton.pull, s.good.zero hx]
  exact (add_sub_cancel_left ..).symm

lemma Stage.v (h : Stage s n) (hx : x ∈ wake) :
    (belt x).mixed n s.v x E := by
  have hl : (belt x).mixed n s.momentum x E := h.base readL hx
  have hf : Reads s.factor 1 := fun _ => s.jet_factor
  exact ((hl.mul (h.base hf hx)).mono (mul_one _).le).congr
    (Eventually.mono (openWake.mem_nhds hx) fun _ => s.vel_eq)

lemma Stage.w (h : Stage s n) (hx : x ∈ wake) :
    (belt x).mixed n s.w x (E / zSpan (z x)) :=
  (((belt x).of_jet (damping_jet hx.1 belt_q belt_z)).mul ((h.b hx).add
    (((belt x).of_jet ((q_jet hx.1 belt_q).mul (ℓ_jet hx.1 belt_q))).mul (h.v hx)))).mono
      (by trop [zSpan_pos (z x)])

lemma Stage.tight (h : Stage s n) (hx : x ∈ wake) :
    (belt x).mixed n s.wind.j x (E / (belt x).axial) :=
  ((h.w hx).mul (h.i hx)).neg.mono
    (by simp only [belt]; trop [zSpan_pos (z x)])

lemma Stage.j (h : Stage s n) (hx : x ∈ wake) :
    (belt x).mixed n s.wind.j x ((belt x).speed / (belt x).axial) :=
  (h.tight hx).mono (div_le_div_of_nonneg_right (by simp only [belt]; tfast) (belt x).axial_pos.le)

lemma Stage.next (h : Stage s n) : Stage s (n + 1) where
  pull hf p hp := by
    apply (belt p.1).path_upgrade _ (h.i hp.1) (h.j hp.1) (h.pull hf hp)
    exact (MixedJet.zero.mono (div_nonneg (h.pull hf hp).nonneg (belt p.1).axial_pos.le)).congr
      (Eventually.mono (openTube.mem_nhds hp) fun _ h => (s.pull_end hf h).eqn)
  gap {p} hp :=
    (belt p.1).path_upgrade _ (h.i hp.1) (h.j hp.1) (h.gap hp)
      (((belt p.1).first (h.tight hp.1)).congr
        (Eventually.mono (openTube.mem_nhds hp) fun _ h => (s.gap_end h).eqn))

variable (s)

lemma stage (n : ℕ) : Stage s n := by
  induction n with
  | zero =>
    have sub x : (belt x).lateral ⊆ partialCap ×ˢ ball ξ :=
      fun _ h => ⟨side_sub x h.1, h.2⟩
    exact ⟨fun hf _ hp => MixedJet.zero_iff.mpr ((s.pull_delay hp hf).mono_set (sub _)),
      fun hp => MixedJet.zero_iff.mpr ((s.gap_delay hp).mono_set (sub _))⟩
  | succ n ih => exact ih.next

lemma jet_pull (hp : p ∈ tube) (hf : Reads f A) :
    JetBound (belt p.1).path (s.pull f) p A :=
  MixedJet.finish (belt p.1).splitPath (fun n => (s.stage n).pull hf hp)

lemma jet_gap (hp : p ∈ tube) :
    JetBound (belt p.1).path s.gap p E :=
  MixedJet.finish (belt p.1).splitPath (fun n => (s.stage n).gap hp)

lemma jet_i (hx : x ∈ wake) :
    JetBound (belt x).full s.wind.i x 1 :=
  MixedJet.finish (belt x).split (fun n => (s.stage n).i hx)

lemma jet_j_tight (hx : x ∈ wake) :
    JetBound (belt x).full s.wind.j x (E / (belt x).axial) :=
  MixedJet.finish (belt x).split (fun n => (s.stage n).tight hx)

lemma jet_j (hx : x ∈ wake) :
    JetBound (belt x).full s.wind.j x ((belt x).speed / (belt x).axial) :=
  MixedJet.finish (belt x).split (fun n => (s.stage n).j hx)

lemma jet_w (hx : x ∈ wake) :
    JetBound (belt x).full s.w x (E / zSpan (z x)) :=
  MixedJet.finish (belt x).split (fun n => (s.stage n).w hx)

lemma jet_b (hx : x ∈ wake) :
    JetBound (belt x).full s.b x E :=
  MixedJet.finish (belt x).split (fun n => (s.stage n).b hx)

lemma axial_dirDerivWithin (hx : x ∈ wake) :
    dirDerivWithin univ ez s.wind.u x = dirDerivWithin univ ez s.b x := by
  have hd := ((HasRegularDerivAlongAt.id.clm q).add ((s.jet_b hx).reg.cdat ez)).eqn
  exact hd.trans (zero_add _)

lemma jet_div (hx : x ∈ wake) :
    JetBound (belt x).full s.div x (k / zSpan (z x)) := by
  have hz := dir_rate (s.jet_b hx) (belt x).axial_pos (belt x).cross_sub
  have hq := dir_rate (s.jet_w hx) (belt x).speed_pos
    ((belt x).alongQ.trans (belt x).side_sub)
  refine ((hz.add hq).mono (by simp only [belt]; trop [zSpan_pos (z x)])).congr ?_
  filter_upwards [openWake.mem_nhds hx] with x hx
  rw [Stream.div, s.axial_dirDerivWithin hx]

end Newton

end

/-!
## Mean parameters and physical path

Integrate the angular velocity using conservation of momentum.
This also gives a way of following the physical trajectory when
the phase matches. We can check the phase match simply by differentiation.
-/

section
open BroadInversion.Bridge (PhysPt place)

variable {θ ψ : 𝓡}

lemma sampling (F : BroadInversion.Ray.Surf) (hz : Bs / 3 < F.1.2) (θ ψ q₀ : 𝓡) :
    ∃ a b : 𝓡, ‖F.1.2‖ < ‖b‖ ∧ ∀ q, ‖q - q₀‖ ≤ ‖F.1.2‖⁻¹ →
      Sample (place F θ ψ q) (a + b / q) := by
  obtain ⟨l, hl⟩ := Line.exists_valid q₀
  have big : ‖B‖ < ‖F.1.2‖ :=
    (Hot.lit (x := ((F, q₀), 0)) hz).big
  have shift q (hq : ‖q - q₀‖ ≤ ‖F.1.2‖⁻¹) : l.Valid q :=
    hl.shift (hq.trans (by trop [big]))
  rcases hl with hv | ⟨rfl, _⟩
  · refine ⟨-l.ω * F.1.1 + l.m * θ + l.r * ψ, l.ω * F.1.2, by trop [big, hv.one_lt],
      fun q hq => ⟨⟨l, 0, .inl (by simp)⟩, shift q hq, ?_⟩⟩
    change _ = l.ω * (F.1.2 / q - F.1.1) + l.m * θ + l.r * ψ + 0
    ring
  · let b := B * F.1.2
    refine ⟨0, b, by trop [big], fun q hq => ⟨⟨0, b / q, .inr rfl⟩, shift q hq, ?_⟩⟩
    simp [Pickup.angle, beat]

lemma mean {F : Pt → 𝓡} (hp : p ∈ tube) (hf : RegularOn F tube)
    (hj : ∀ p ∈ tube, JetBound (belt p.1).path (fun p => F p - (q p.1)⁻¹) p E) :
    JetBound (belt p.1).path (fun p => avg F p - (q p.1)⁻¹) p E := by
  have h : RegularOn (fun p : Pt => (q p.1)⁻¹) tube :=
    RegularOn.inv (by fun_prop) (fun _ hp => hp.1.1.ne)
  have h0 : 0 ∈ (belt p.1).full := (belt p.1).side_sub (belt p.1).zero_side
  apply (avg_jet (hf.sub h) hp (belt p.1).time_pos.le h0
    (fun s hs => hj (step s p) (step_mem hp hs))).congr
  filter_upwards [openTube.mem_nhds hp] with p hp
  change _ = intervalIntegral 0 1 (fun s => F (step s p) - (q p.1)⁻¹)
  rw [intervalIntegral_sub (fibers hf hp) (.const _), intervalIntegral_const, sub_zero, one_smul]
  rfl

namespace Newton

variable (s : Newton)

lemma regI : RegularOn (s.pull iU) tube :=
  (s.wind.regI.comp s.good.regFoot s.good.toTrial.maps).mono tube_sub

lemma jetI (hp : p ∈ tube) :
    JetBound (belt p.1).path (fun p => s.pull iU p - (q p.1)⁻¹) p E :=
  JetBound.inv_sub_unit (s.jet_gap hp) (by tfast)
    ((q_jet hp.1.1 (belt_q (x := p.1))).comp_fst (p := p) (fun _ h => h.1)) hp.1.1.norm

lemma jetTau (hp : p ∈ tube) :
    JetBound (belt p.1).path (fun p => s.trip.tau p - (q p.1)⁻¹) p E :=
  (mean hp s.regI (fun _ => s.jetI)).congr
    (Eventually.mono (openDomain.mem_nhds (tube_sub hp)) fun _ h =>
      congrArg (· - _) (s.good.avg_eq h))

def swirl (p : Pt) := s.pull s.factor p * s.pull iU p

lemma reg_swirl : RegularOn s.swirl tube := (s.reg_pull s.reg_factor).mul s.regI

lemma jetFactor (hp : p ∈ tube) :
    JetBound (belt p.1).path (fun p => s.pull s.factor p - 1) p E :=
  s.jet_pull hp (f := fun u => s.factor u - 1) (fun _ => s.factor_error)

lemma jet_swirl (hp : p ∈ tube) :
    JetBound (belt p.1).path (fun p => avg s.swirl p - (q p.1)⁻¹) p E := by
  refine mean hp s.reg_swirl (fun p hp => ?_)
  have h := ((s.jetFactor hp).mul (s.jet_pull hp readI)).add (s.jetI hp)
  simp only [sub_mul, one_mul, sub_add_sub_cancel, mul_one, max_self] at h
  exact h

lemma turnFactor (hp : p ∈ domain) {e} (he : Spin p.1 e) :
    s.pull s.factor (turn p.1 e, p.2) = s.pull s.factor p := by
  rw [pull, pull, s.turnFoot hp he]
  have eq (x) : surf (turn x e) = surf x := rfl
  exact congrArg (fun a => (s.area a)⁻¹) (eq _)

lemma turnAvg (hp : p ∈ domain) {e} (he : Spin p.1 e) :
    avg s.swirl (turn p.1 e, p.2) = avg s.swirl p := by
  refine intervalIntegral_congr (fun r hr => ?_)
  have h := step_mem hp hr
  change s.swirl (turn (step r p).1 e, (step r p).2) = _
  rw [swirl, swirl, s.turnFactor h he]
  congr 1
  rw [pull, s.turnFoot h he]
  exact s.turnI (s.foot_mem h) (s.spin h he)

/-! ### The physical variables -/

def bearing (θ : 𝓡) (p : Pt) := θ - s.momentum p.1 * prim s.swirl p

def view (θ ψ : 𝓡) (p : Pt) := mark (s.trip.foot p) (s.bearing θ p) ψ

lemma velocity (hp : p ∈ tube) :
    s.v (s.trip.foot p) = s.momentum p.1 * s.pull s.factor p := by
  rw [s.vel_eq (s.land hp), s.conserved hp]
  rfl

lemma bearing_deriv (θ) (hp : p ∈ tube) :
    HasDerivAt (fun d => s.bearing θ (p.1, d))
      (-s.wind.i (s.trip.foot p) * s.v (s.trip.foot p)) p.2 := by
  rw [s.velocity hp, neg_mul, mul_comm (s.wind.i _), mul_assoc]
  exact ((prim_deriv s.reg_swirl hp).const_mul (s.momentum p.1)).const_sub θ

lemma view_deriv (θ ψ) (hp : p ∈ tube) :
    HasDerivAt (fun d => s.view θ ψ (p.1, d))
      (-s.wind.i (s.trip.foot p) • s.vector (s.trip.foot p)) p.2 := by
  have h := s.good.deriv (tube_sub hp)
  rw [s.drift_eq (s.land hp).1, ← neg_smul] at h
  exact (((h.fst.fst.fst.prodMk (s.bearing_deriv θ hp)).prodMk
    (show HasDerivAt (fun _ => ψ) (-s.wind.i (s.trip.foot p) * 0) _ by
      rw [mul_zero]; exact hasDerivAt_const ..)).prodMk h.fst.fst.snd).prodMk h.fst.snd

lemma view_reg (θ ψ) : RegularOn (s.view θ ψ) tube :=
  have hb : RegularOn (s.bearing θ) tube :=
    (RegularOn.const θ).sub ((s.reg_momentum.comp (by fun_prop) (fun _ h => h.1)).mul
      (prim_reg s.reg_swirl))
  have h := s.good.regFoot.mono tube_sub
  (((h.fst.fst.fst.prod hb).prod (.const ψ)).prod h.fst.fst.snd).prod h.fst.snd

lemma angle_reg (g : Pickup) : RegularOn g.angle {p : PhysPt | p.q ≠ 0} := by
  change RegularOn (fun p : PhysPt => g.l.ω * (p.1.1.1.1.2 / p.2 - p.1.1.1.1.1) +
    g.l.m * p.1.1.1.2 + g.l.r * p.1.1.2 + g.e) _
  fun_prop (disch := exact fun _ h => h)

lemma phase_deriv (θ ψ) (hp : p ∈ tube) {g : Pickup}
    (hv : g.l.Valid (q (s.trip.foot p))) :
    HasDerivAt (fun d => g.angle (s.view θ ψ (p.1, d))) 0 p.2 := by
  have ha := g.angle_cd (p := s.view θ ψ p) (s.land hp).1.ne (s.vector (s.trip.foot p))
  have hd := ha.reg.cdat (-s.wind.i (s.trip.foot p) • s.vector (s.trip.foot p))
  rw [dirDerivWithin_smul_dir, ha.eqn, s.stationary (s.land hp).1 hv rfl rfl, smul_zero] at hd
  exact hd.comp_hasDerivAt (p := fun d => s.view θ ψ (p.1, d)) (t := p.2) (s.view_deriv θ ψ hp)

lemma phase (hp : p ∈ tube) (hs : Sample (mark p.1 θ ψ) (φ p.1)) :
    Sample (s.view θ ψ p) (φ (s.trip.foot p)) := by
  obtain ⟨g, hv, he⟩ := hs
  refine ⟨g, hv.shift (s.foot_close (tube_sub hp)), ?_⟩
  have ni := (along ((angle_reg g).comp (s.view_reg θ ψ)
    (fun _ h => (s.land h).1.ne)) hp).ni
  have e := ni.eq_of_deriv_zero (fun d hd =>
    have h := Roof.sub hp hd
    (s.phase_deriv θ ψ h (hv.shift (s.foot_close (tube_sub h)))).hasDerivWithinAt)
  have start : s.view θ ψ (p.1, 0) = mark p.1 θ ψ := by
    simp [view, bearing, s.good.zero hp.1.1]
  exact he.trans ((congrArg _ start).symm.trans e.symm)

end Newton

end

/-!
## Transporting the density

Along our characteristics, between points in the actual time tile, we
also have the continuity equation. The divergence term has cost small
on the axial scale; in particular the density does not change much.
-/

section
lemma time_anti {w : Wind} {r : Trip} (hr : r.Good w) (hp : p ∈ domain) :
    AntitoneOn (fun d => t (r.foot (p.1, d))) (uIcc 0 p.2) := by
  refine ((along hr.regFoot hp).ni.clm t).antitoneOn_of_deriv_nonpos
    ordConnected_uIcc ?_
  intro d hd
  have h := Roof.sub hp (interior_subset hd)
  have hx := hr.toTrial.maps h
  refine ⟨_, t.hasFDerivAt.comp_hasDerivAt _ (hr.deriv h), ?_⟩
  rw [map_neg]
  apply neg_nonpos.mpr
  unfold Wind.V
  rw [t_here, Wind.i, inv_nonneg, Wind.u, ← neg_le_iff_add_nonneg]
  exact (col_lt (qBand.pos hx.speed).le
    (by rw [norm_neg, hx.norm]; exact (w.jetB _ hx).norm.trans_lt (by tfast))).le

-- Small relative change, so detect nonzero
lemma retains {f : 𝓡 → 𝓡} {d} (hd : d ∈ delays) (hf : RegularOn f (uIcc 0 d)) (b : 𝓡)
    (h : ∀ s ∈ uIcc 0 d, ∃ c, HasDerivAt f c s ∧ ‖c‖ ≤ (k * ‖f s‖) / zSpan (b - s)) :
    f 0 ≠ 0 → f d ≠ 0 := by
  intro h0 e
  let test := AbsorptionTest.boundsOn (fun s => ‖f s‖) (uIcc 0 d)
  refine h0 (norm_le_zero_iff.mp
    (test.absorb_zero (show k < 1 by tfast) hf.ni.interval_bounded ?_ 0 left_mem_uIcc))
  intro r _ bound
  have gap s (hs : s ∈ uIcc 0 d) : ‖f s - f 0‖ ≤ k * r := by
    have sub := uIcc_subset_uIcc_left hs
    refine expanse (shorter hd hs) b (hf.mono sub) (fun t ht => ?_)
    obtain ⟨c, hc, le⟩ := h t (sub ht)
    exact ⟨c, hc, le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bound t (sub ht)) (by tfast)) (zSpan_pos _).le)⟩
  intro s hs
  exact um_pass (gap s hs) (by simpa [e] using gap _ right_mem_uIcc)

lemma in_patch (hx : x ∈ wake) (ht : t x ∈ timeTile.dom) : x ∈ patch :=
  ⟨memTile hx.1 ht, hx.2⟩

lemma patch_time (hx : x ∈ patch) : t x ∈ timeTile.dom := hx.1.1.1.1.1

structure Density (s : Newton) (m : Qpkt) : Prop where
  packet : Packet m
  change : ∀ x ∈ patch, s.drift (readout m) x + readout m x * s.div x = 0

namespace Density

variable {s : Newton} {m : Qpkt} (h : Density s m)

include h

lemma rate (hx : x ∈ patch) :
    HasRegularDerivAlongAt x (s.wind.V x) (readout m) (-(readout m x * s.div x * s.wind.i x)) := by
  refine ⟨(read_reg m).regAt (fatTile.isOpen.mem_nhds hx.1), ?_⟩
  rw [s.drift_eq (patch_sub hx).1, dirDerivWithin_smul_dir]
  change s.wind.i _ * s.drift _ _ = _
  rw [eq_neg_of_add_eq_zero_left (h.change x hx), mul_neg, mul_comm]

lemma jet (hx : x ∈ patch) :
    JetBound (belt x).full (readout m) x ‖m‖ := by
  have hw := patch_sub hx
  refine (belt x).recover _ (s.jet_i hw) (s.jet_j hw)
    ((read_jet h.packet hx.1 hx.2.lit).mono_set ((side_sub x).trans partial_sub))
    (fun n ih => ?_)
  exact (((ih.mul ((belt x).of_jet (s.jet_div hw))).mul ((belt x).of_jet (s.jet_i hw))).neg.mono
    (by simp only [belt]; trop [norm_nonneg m, zSpan_pos (z x)])).congr
      (Eventually.mono (openPatch.mem_nhds hx) fun _ h' => (h.rate h').eqn)

lemma change_bound (hp : p ∈ tube) (hx : s.trip.foot p ∈ patch) :
    ∃ c, HasDerivAt (fun d => readout m (s.trip.foot (p.1, d))) c p.2 ∧
      ‖c‖ ≤ k * ‖readout m (s.trip.foot p)‖ / zSpan (z p.1 - p.2) := by
  have hw := patch_sub hx
  have hd := (h.rate hx).reg.cdat (-(s.wind.V (s.trip.foot p)))
  refine ⟨_, hd.comp_hasDerivAt (p := fun d => s.trip.foot (p.1, d)) (t := p.2)
    (s.good.deriv (tube_sub hp)), ?_⟩
  rw [dirDerivWithin_neg_dir, (h.rate hx).eqn, neg_neg, show z p.1 - p.2 = z (s.trip.foot p) from rfl]
  trop [(s.jet_div hw).norm, (s.jet_i hw).norm, zSpan_pos (z (s.trip.foot p))]

lemma propagate (hp : p ∈ tube) (hd : 0 ≤ p.2)
    (hx : p.1 ∈ patch) (hy : s.trip.foot p ∈ patch) (hn : readout m p.1 ≠ 0) :
    readout m (s.trip.foot p) ≠ 0 := by
  have a := time_anti s.good (tube_sub hp)
  have start := s.good.zero hp.1.1
  have mem {r} (hr : r ∈ uIcc 0 p.2) : s.trip.foot (p.1, r) ∈ patch := by
    have hr' := (uIcc_of_le hd) ▸ hr
    refine in_patch (s.land (Roof.sub hp hr))
      (Time.ordConnected.out (patch_time hy) (patch_time hx)
        ⟨a hr right_mem_uIcc hr'.2, ?_⟩)
    simpa only [start] using a left_mem_uIcc hr hr'.1
  have reg := (read_reg m).comp (along s.good.regFoot (tube_sub hp))
    (fun _ hr => (mem hr).1)
  exact retains (tube_sub hp).2 reg (z p.1)
    (fun _ hr => h.change_bound (Roof.sub hp hr) (mem hr)) (by simpa [start])

end Density

end

/-!
## Stopping at a fixed axial section

We specify the paths for the Bridge. In particular, we look at
their stopping data at the section. With this particular stopping
rule, even speed coordinate has good jets (transport again).
-/

section
open BroadInversion
open BroadInversion.Ray (slack dMax)
open BroadInversion.Paths (distance lift)

lemma inner : Bs / 3 < Bs / 2 := by linarith [show 0 < Bs from cpowN_pos _]

lemma delay {d} (hd : d ∈ Ray.lag) : d ∈ delays :=
  ⟨Ray.norm_le_lag hd, -1, by simp, hd.1.le⟩

lemma inside (hp : p ∈ Ray.domain) : p.1 ∈ patch :=
  ⟨⟨⟨⟨⟨hp.1, trivial⟩, hp.2.1⟩, hp.2.2.1⟩, trivial⟩, inner.trans hp.2.2.2.1⟩

lemma traced : Ray.domain ⊆ tube :=
  fun _ hp => ⟨patch_sub (inside hp), delay hp.2.2.2.2.2, inner.trans hp.2.2.2.2.1⟩

lemma included : Ray.domain ⊆ domain := traced.trans tube_sub

lemma size (hp : p ∈ Ray.domain) : Bridge.cap p ⊆ (belt p.1).path := by
  rintro _ ⟨ht, hz, hy, hq, hf, hd⟩
  have w : Bridge.zWidth (z p.1) / slack ≤ (belt p.1).axial :=
    div_le_div_of_nonneg_right
      (le_min (min_le_right ..) ((min_le_left ..).trans (le_max_right ..))) (by tfast)
  exact ⟨⟨⟨⟨⟨ht.trans (w.trans (belt p.1).broad), hz.trans w⟩, hy⟩, hq⟩,
    hf.trans (show slack⁻¹ ≤ 1 by tfast)⟩,
    hd.trans (div_le_div_of_nonneg_right (Ray.width_le hp.2.2.2.2.2) (by tfast))⟩

/-- At the section. -/
def stop (x : Site) := (x, z x - Bs / 2)

lemma partWay (hp : p ∈ Ray.domain) {d} (hd : d ∈ Icc 0 dMax)
    (hb : d ≤ distance p) : (p.1, d) ∈ tube :=
  ⟨(traced hp).1, delay (Ray.Icc_lag hd), inner.trans_le (le_sub_comm.mp hb)⟩

lemma stop_mem (hp : p ∈ Ray.domain) (hd : distance p < dMax) : stop p.1 ∈ tube :=
  partWay hp ⟨sub_nonneg.mpr hp.2.2.2.1.le, hd.le⟩ le_rfl

lemma cont : Continuous stop :=
  continuous_id.prodMk (z.continuous.sub continuous_const)

lemma stopMap {P : Set Site} {r} (h : 0 ∈ P) (hr : 0 ≤ r)
    (hz : ∀ v ∈ P, ‖z v‖ ≤ r) :
    PositiveOrderJetBound P stop x (P ×ˢ ball r) :=
  (PositiveOrderJetBound.id h Subset.rfl).prod ((CJetOffset.of_clm z hr hz).sub_const _).toMap

namespace Newton

variable (s : Newton)

def paths : Paths where
  sample := Sample
  tau := s.trip.tau
  q₁ p := q (s.trip.foot p)
  u := s.pull U
  factor := s.pull s.factor
  avg := avg s.swirl

lemma jetStopTau (hx : stop x ∈ tube) :
    JetBound (belt x).full (fun x => s.trip.tau (stop x) - (q x)⁻¹) x E :=
  (s.jetTau hx).comp (stopMap ((belt x).side_sub (belt x).zero_side)
    (belt x).time_pos.le (fun _ h => le_trans h.1.1.1.2 (belt x).broad))

def slip (x : Site) := q (s.trip.foot (stop x)) - q x

lemma slip_cd (hx : stop x ∈ domain) :
    HasRegularDerivAlongAt x (s.wind.V x) s.slip (s.wind.j x) :=
  have d : HasRegularDerivAlongAt x (s.wind.V x) stop (s.wind.V x, 1) :=
    HasRegularDerivAlongAt.id.prod
      (((HasRegularDerivAlongAt.id.clm z).sub (.const _)).of_eq (sub_zero _))
  ((((s.good.endpoint hx).comp d).clm q).sub
    (HasRegularDerivAlongAt.id.clm q)).of_eq (by simp [Wind.V])

lemma jetSlip (hx : stop x ∈ tube) :
    JetBound (belt x).full (fun x => q (s.trip.foot (stop x)) - q x) x E := by
  have hw : x ∈ wake := hx.1
  have hd := tube_sub hx
  refine (belt x).recover s.wind (f := s.slip) (s.jet_i hw) (s.jet_j hw) ?_
    (fun n _ => ((belt x).of_jet (s.jet_j_tight hw)).congr
      (((cont.tendsto x).eventually (show ∀ᶠ p in 𝓝 (stop x), p ∈ domain from
        openDomain.mem_nhds hd)).mono fun _ h => (s.slip_cd h).eqn))
  have e : s.slip = fun y => (s.trip (stop y)).2 := by
    funext y; exact add_sub_cancel_left ..
  rw [e]
  exact (((s.good.jet _ hd).snd).comp
    (stopMap zero_cap zero_le_one (fun _ h => h.1.1.1.2))).mono_set
      ((side_sub x).trans partial_sub)

/-- Match with angular momentum packet. -/
def Carries (l : Qpkt) : Prop := EqOn (readout l) s.momentum patch

lemma exit (f : Qpkt) (p : Pt) :
    Spin.exit f (s.paths.gate p) = readout f (s.trip.foot (stop p.1)) := by
  unfold Spin.exit
  rw [show s.trip.foot (stop p.1) =
    (((( (s.paths.gate p).t, Bs / 2), y p.1), (s.paths.gate p).q), φ p.1) by
      unfold Trip.foot stop
      simp only [sub_sub_cancel]
      rfl]
  rfl

lemma nearFoot (hp : p ∈ tube) :
    ContinuousAt s.trip.foot p :=
  (s.good.regFoot.regAt (openDomain.mem_nhds (tube_sub hp))).continuousAt

variable {s} {l m : Qpkt}

lemma hit (hl : s.Carries l) (hm : Density s m) (hp : p ∈ Ray.domain)
    (hh : s.paths.Hit p) :
    (s.paths.gate p).q ∈ qBand.dom ∧
    lift l =ᶠ[𝓝 p] (fun p => Spin.exit l (s.paths.gate p)) ∧
    (lift m p ≠ 0 → Spin.exit m (s.paths.gate p) ≠ 0) := by
  have h := stop_mem hp hh.1
  have hx := in_patch (s.land h) hh.2
  refine ⟨(s.land h).1.speed, ?_, fun hn => ?_⟩
  · have c := (cont.comp continuous_fst).tendsto p
    filter_upwards [Ray.isOpen_domain.mem_nhds hp, c.eventually (openTube.eventually_mem h),
      ((s.nearFoot h).tendsto.comp c).eventually (openPatch.eventually_mem hx)] with p hp hs he
    rw [s.exit]
    exact (hl (inside hp)).trans ((hl he).trans (s.conserved hs)).symm
  · rw [s.exit]
    exact hm.propagate h (sub_nonneg.mpr hp.2.2.2.1.le) (inside (p := p) hp) hx hn

lemma dropped (hl : s.Carries l) (hp : p ∈ Ray.domain)
    {d} (hd : (p.1, d) ∈ tube) (ht : t (s.trip.foot (p.1, d)) < Time.start) :
    lift l =ᶠ[𝓝 p] 0 := by
  have c : Tendsto (fun p : Pt => (p.1, d)) (𝓝 p) (𝓝 (p.1, d)) :=
    (continuous_fst.prodMk continuous_const).tendsto p
  have late := (t.continuous.tendsto _).comp (s.nearFoot hd)
  filter_upwards [Ray.isOpen_domain.mem_nhds hp, c.eventually (openTube.eventually_mem hd),
    (late.comp c).eventually (eventually_lt_nhds ht)] with p hp hd ht
  change t (s.trip.foot (p.1, d)) < _ at ht
  change readout l p.1 = 0
  have h := s.conserved hd
  rw [hl (inside hp), ← h, Setting.momentum,
    (s.early (s.land hd).1 (InverseSweeps.plain_start.mono ht.le)).2.1, mul_zero]

lemma miss (hl : s.Carries l) (hp : p ∈ Ray.domain) (hh : ¬ s.paths.Hit p) :
    lift l =ᶠ[𝓝 p] 0 ∧ (distance p < dMax → (s.paths.gate p).t < Time.start) := by
  by_cases h : distance p < dMax
  · have hx := stop_mem hp h
    have ht : t (s.trip.foot (stop p.1)) < Time.start :=
      lt_of_not_ge fun e => hh ⟨h, in_time (s.land hx).1.time e⟩
    exact ⟨dropped hl hp hx ht, fun _ => ht⟩
  · have hx := partWay hp ⟨Ray.dMax_pos.le, le_rfl⟩ (le_of_not_gt h)
    exact ⟨dropped hl hp hx (s.good.at_long hx.1.1), fun c => False.elim (h c)⟩

end Newton

end

/-!
## Path specification
-/

section
open BroadInversion
open BroadInversion.Paths (Ready lift accuracy)

variable {i : Bank} {r : Jac.Base} {b v l m : Qpkt}

lemma period : wave (2 * cpi) = 1 := by simpa using wave_two_pi_mul (one_mem _)

lemma cycle {x} : Spin x (2 * cpi) := .inl period

lemma reg_lift (m) : RegularOn (lift m) Ray.domain :=
  (read_reg m).comp (by fun_prop) (fun _ hp => (inside hp).1)

lemma periodic (m) : Bridge.Periodic (lift m) := fun _ hp =>
  congrArg cre (Packet.lift_periodic m _ (inside hp).1.1 _ _ period)

lemma norm_m (h : Ready i r b v l m) : ‖m‖ ≤ Real.exp (-0.28) :=
  Packet.norm_le (fun _ _ hp => (h.bound _ _ hp).trans (ElasticDrive.majorant_max ..))

lemma band (h : Ready i r b v l m) (hp : p ∈ Ray.domain) (hn : lift m p ≠ 0) :
    ElasticDrive.majorant i (q p.1) ≠ 0 := fun e =>
  hn (read_zero (inside hp).1 (fun j =>
    norm_le_zero_iff.mp ((h.bound j _ (inside hp).1.1).trans_eq e)))

lemma ok_size : E ≤ accuracy := by tfast

lemma fromSite (hp : p ∈ Ray.domain) {f : Site → 𝓡} {A : ℝ}
    (hf : JetBound (belt p.1).full f p.1 A) :
    JetBound (Bridge.cap p) (fun p => f p.1) p A :=
  hf.comp_fst (fun _ h => (size hp h).1)

namespace Newton
variable {s : Newton} {θ ψ : 𝓡}

lemma agrees (hl : s.Carries l) (hx : p.1 ∈ patch) :
    s.paths.foot l θ ψ p = s.view θ ψ p := by
  unfold Paths.foot Paths.gamma
  rw [show lift l p = s.momentum p.1 from hl hx, mul_left_comm]
  rfl

lemma matched (hl : s.Carries l) (hr : s.Plays r.l) (hp : p ∈ Ray.domain)
    (hs : Sample (Bridge.here θ ψ p) (φ p.1)) (ht : s.paths.time p ∈ timeTile.dom) :
    s.Match (s.trip.foot p) r.l (s.paths.foot l θ ψ p) := by
  have hx := in_patch (s.land (traced hp)) ht
  obtain ⟨g, hg, e⟩ := (s.phase (traced hp) hs).pick hx
  rw [agrees hl (inside hp), ← e]
  exact hr.matching hg

lemma periodicU (s : Newton) : Bridge.Periodic s.paths.u := by
  intro p hp
  change s.wind.u (s.trip.foot (turn p.1 (2 * cpi), p.2)) = _
  rw [s.turnFoot (included hp) cycle, s.turnU (s.foot_mem (included hp)) cycle]
  rfl

lemma paths_ok (h : Ready i r b v l m)
    (hl : s.Carries l) (hr : s.Plays r.l) (hm : Density s m) :
    s.paths.OK i r l m where
  mass := reg_lift _
  ang := reg_lift _
  regTau := s.good.regTau.mono included
  regQ := s.good.regFoot.fst.snd.mono included
  regU := (s.reg_pull (f := U) (by fun_prop)).mono traced
  regFactor := (s.reg_pull s.reg_factor).mono traced
  regAvg := (avg_reg s.reg_swirl).mono traced
  perMass := periodic _
  perAng := periodic _
  perTau _ hp := s.turnTau (included hp) cycle
  perU := s.periodicU
  perFactor _ hp := s.turnFactor (included hp) cycle
  perAvg _ hp := s.turnAvg (included hp) cycle
  slope F _ hz _ θ ψ q₀ _ :=
    let ⟨a, b, hb, e⟩ := sampling F (inner.trans hz) θ ψ q₀
    ⟨a, b, hb, fun q _ => e q⟩
  foot_q _ hp := (s.foot_mem (included hp)).speed
  foot_zero p hp e := by
    rcases p with ⟨x, d⟩
    subst_vars
    exact congrArg q (s.good.zero (included hp).1)
  dens_eq θ ψ p hp hs := by
    obtain ⟨g, hg, e⟩ := Sample.pick (θ := θ) (ψ := ψ) hs (inside hp)
    rw [h.density]
    exact (hg.read_eq h.mass).trans (congrArg (fun x => (readout m x : 𝓒)) e)
  deriv θ ψ p hp hs ht := by
    have hm := matched hl hr hp hs ht
    have eq : Paths.velocity r (s.paths.foot l θ ψ p) = s.vector (s.trip.foot p) := by
      rw [Paths.velocity, hm.u, hm.v, hm.w, cre_ofReal, cre_ofReal, cre_ofReal]
      rfl
    rw [eq]
    exact (s.view_deriv θ ψ (traced hp)).congr_of_eventuallyEq
      (Eventually.of_forall fun d => agrees hl (p := (p.1, d)) (inside (p := p) hp))
  vel θ ψ p hp hs ht := by
    have hm := matched hl hr hp hs ht
    dsimp only
    refine ⟨hm.u, ?_, ?_⟩
    · rw [hm.v, s.velocity (traced hp),
        show lift l p = s.momentum p.1 from hl (inside hp)]
      rfl
    · rw [hm.w, cre_ofReal]
  jetMass _ hp := fromSite hp ((hm.jet (inside hp)).mono (norm_m h))
  band _ hp := band h hp
  jetTau _ hp := ((s.jetTau (traced hp)).mono_set (size hp)).mono ok_size
  jetU _ hp := ((s.jet_gap (traced hp)).mono_set (size hp)).mono ok_size
  jetFactor _ hp := ((s.jetFactor (traced hp)).mono_set (size hp)).mono ok_size
  jetAvg _ hp := ((s.jet_swirl (traced hp)).mono_set (size hp)).mono ok_size
  jetGateTime _ hp hd := fromSite hp ((s.jetStopTau (stop_mem hp hd)).mono ok_size)
  jetGateQ _ hp hd := fromSite hp ((s.jetSlip (stop_mem hp hd)).mono ok_size)
  hit _ hp := hit hl hm hp
  miss _ hp := miss hl hp

public theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Paths.Ready.paths
    (h : Ready i r b v l m) :
    ∃ p : Paths, p.OK i r l m := by
  obtain ⟨s, hr, hl⟩ := describe h
  exact ⟨s.paths, paths_ok h (fun _ hx => (hl _ hx).symm) hr
    ⟨h.mass, fun _ => hr.continuity h.mass h.density h.cont⟩⟩

end Newton
end

end Axis

end HarmonicTransfer.Wake

end

end OAI.MathematicalPhysics.NavierStokes
