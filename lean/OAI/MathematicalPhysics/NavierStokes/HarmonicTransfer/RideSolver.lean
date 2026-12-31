module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.DirectSolution
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RetardedTransport
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Propagation.Relations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.Drive
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Local dependence of the ride

We establish a common scheme for congruence through the differential
expressions in the retarded update. This handles the various support
and symbol conditions, as well as actual comparison statements.
-/

noncomputable section

namespace HarmonicTransfer.Ride
open Analysis.AsymptoticField Packet Compact ElasticDrive Set Filter Topology Propagation
open scoped FastPack

variable [Scale]

/-- Algebra and constants for these dynamics. -/
structure DiffRel (P : Binary) : Prop extends AlgRel P where
  speed : P speed speed
  pitch : P pitch pitch
  damp : P damp damp

/-- The additional relation for density should support the action
of this algebra. -/
structure BiRel (P R : Binary) : Prop extends DiffRel P where
  density : Stable R
  action {f f' g g'} : P f f' → R g g' → R (f * g) (f' * g')

variable {P R : Binary}

theorem DiffRel.both (d : DiffRel P) : BiRel P P where
  toDiffRel := d
  density := d.toStable
  action := d.mul

theorem BiRel.run_zero (d : BiRel P R) : Run.Rel P R 0 0 :=
  ⟨d.zero, d.zero, d.density.zero⟩

theorem BiRel.limit (d : BiRel P R) {u v : ℕ → Run Qpkt} {r r'}
    (hu : Tendsto u atTop (𝓝 r)) (hv : Tendsto v atTop (𝓝 r'))
    (h : ∀ i, Run.Rel P R (u i) (v i)) : Run.Rel P R r r' where
  du := d.toStable.limit hu.fst_nhds hv.fst_nhds (fun i => (h i).du)
  dv := d.toStable.limit hu.snd_nhds.fst_nhds hv.snd_nhds.fst_nhds (fun i => (h i).dv)
  dm := d.density.limit hu.snd_nhds.snd_nhds hv.snd_nhds.snd_nhds (fun i => (h i).dm)

namespace BiRel

variable (d : BiRel P R) {x x' : Kit Qpkt} {r r' : Run Qpkt}
  {μ μ' : Bool}
include d

theorem action' {f f' g g'} (h : R f f') (k : P g g') : R (f * g) (f' * g') := by
  rw [mul_comm, mul_comm f']
  exact d.action k h

theorem fire (h : Kit.Rel P R x x') (k : Run.Rel P R r r')
    (n : ‖2 * x.Y - 1‖ < 1) (n' : ‖2 * x'.Y - 1‖ < 1) (b : P (blind μ) (blind μ')) :
    Run.Rel P R (x.fire μ r) (x'.fire μ' r') ∧ P (x.rr r) (x'.rr r') := by
  have Y : P x.Y x'.Y := d.add h.Y₀ h.dY
  have Z : P x.Z x'.Z := d.add h.Z₀ h.dY
  have v : P (x.v r) (x'.v r') := d.add h.v₀ k.dv
  have u₀ : P x.u₀ x'.u₀ := d.add d.speed h.b₀
  have i : P x.iY x'.iY := d.inverse (d.mul d.two Y) n n'
  have cross : P crossDamp crossDamp := d.mul d.damp (d.mul d.speed d.pitch)
  have adv {f f'} (hf : P f f') : P (x.adv r f) (x'.adv r' f') :=
    d.add (d.mul k.du (d.add (d.dz hf) (d.mul d.damp (d.dq hf))))
      (d.mul k.dv (d.add (d.da hf) (d.mul cross (d.dq hf))))
  have D {f f'} (hf : P f f') : P (x.D r f) (x'.D r' f') := by
    have w := d.mul d.damp (d.add k.du (d.mul (d.mul d.speed d.pitch) k.dv))
    exact d.add (d.add (d.add (d.dt hf) (d.mul (d.add u₀ k.du) (d.dz hf)))
        (d.mul v (d.da hf))) (d.mul w (d.dq hf))
  have H : P (x.H r) (x'.H r') := D Z
  have rr : P (x.rr r) (x'.rr r') :=
    d.sub (d.sub (d.mul i (D H)) (d.pow (d.mul i H) 2)) (d.pow v 2)
  refine ⟨⟨?_, ?_, ?_⟩, rr⟩
  · have z := d.sub h.fz (d.mul rr (d.dz h.dY))
    exact d.mul b (d.sub (d.sub z (adv k.du)) (d.mul cross k.dv))
  · have a := d.sub (d.sub h.fa (d.mul rr (d.da h.dY))) (d.mul (D (d.mul d.two Y)) k.dv)
    exact d.mul b (d.sub (d.mul i a) (adv k.dv))
  · have s := d.density
    have Tz {f f'} (hf : R f f') : R (Tz f) (Tz f') :=
      s.add (s.dz hf) (s.dq (d.action d.damp hf))
    have Ta {f f'} (hf : R f f') : R (Ta f) (Ta f') :=
      s.add (s.da hf) (s.dq (d.action (d.mul (d.mul d.damp d.speed) d.pitch) hf))
    have m : R (x.m r) (x'.m r') := s.add h.m₀ k.dm
    exact d.action b (s.neg (s.add (Tz (d.action' m k.du)) (Ta (d.action' m k.dv))))

end BiRel

/-! ## Agreement and vanishing -/

theorem diff_agree {S : Set Compact.Coord} (hs : IsOpen S) : DiffRel (Agree S) where
  toAlgRel := agree_rel hs
  speed := .refl _ _
  pitch := .refl _ _
  damp := .refl _ _

variable {x x' : Kit Qpkt} {r r' : Run Qpkt} {μ : Bool}

open Kit in
theorem fire_zero (μ) : x.clear.fire μ 0 = 0 := by
  simp [fire, driveZ, driveA, driveM, forceZ, forceA, adv, clear, dY, fz, fa, Run.du, Run.dv]

variable {w : Width} {M : 𝓡 → ℝ}

theorem Ready.clear_near (h : Ready μ w M x) : ‖2 * x.clear.Y - 1‖ < 1 := by
  rw [Kit.clear_Y]
  exact h.near₀

theorem Ready.agree_clear {S} (h : Ready μ w M x)
    (a : Agree S x.dY 0) (b : Agree S x.fz 0) (c : Agree S x.fa 0) :
    Kit.Rel (Agree S) (Agree S) x x.clear :=
  ⟨.refl _ _, .refl _ _, .refl _ _, .refl _ _, .refl _ _, a, b, c, .of_eq h.old.mass⟩

theorem Ready.fire_silent (h : Ready μ w M x)
    (hr : r.All Silent) : (x.fire μ r).All Silent ∧ Silent (x.rr r) := by
  have d := diff_agree (isOpen_early.preimage Frame.t.continuous)
  obtain ⟨j, k⟩ := d.both.fire (h.agree_clear h.dY_silent h.fz_silent h.fa_silent)
    (r := r) (r' := 0) ⟨hr.du, hr.dv, hr.dm⟩ h.near h.clear_near (.refl _ (blind μ))
  rw [fire_zero] at j
  rw [x.idle.2, h.old.rr₀_zero] at k
  exact ⟨⟨j.du, j.dv, j.dm⟩, k⟩

public theorem Ready.rr_silent (h : Ready μ w M x)
    (hr : r.All Silent) : Silent (x.rr r) :=
  (h.fire_silent hr).2

theorem Ready.turn_silent {w M} (h : Ready μ w M x)
    (hr : r.All Silent) : (x.turn μ r).All Silent := by
  have s := (h.fire_silent hr).1
  exact ⟨s.du.dret, s.dv.ret, s.dm.ret⟩

/-! ## Comparison up to the limit -/

def Kit.path (μ : Bool) (x : Kit Qpkt) (i : ℕ) : Run Qpkt :=
  (x.turn μ)^[i] 0

theorem path_succ (μ x i) : Kit.path μ x (i + 1) = Kit.turn μ x (x.path μ i) :=
  Function.iterate_succ_apply' _ _ _

/-- A regular iteration converging to the given point. -/
structure Arrives (μ) (x : Kit Qpkt) (r : Run Qpkt) : Prop where
  near : ‖2 * x.Y - 1‖ < 1
  silent (i) : (x.fire μ (x.path μ i)).All Silent
  limit : Tendsto (x.path μ) atTop (𝓝 r)

theorem Arrives.compare {μ' : Bool} (a : Arrives μ x r) (a' : Arrives μ' x' r')
    (d : BiRel P R) (mask : P (blind μ) (blind μ'))
    (u : ByRet P dret) (v : ByRet P ret) (m : ByRet R ret)
    (h : Kit.Rel P R x x') : Linked P R x x' r r' := by
  have k : Run.Rel P R r r' := by
    refine d.limit a.limit a'.limit ?_
    intro i
    induction i with
    | zero => exact d.run_zero
    | succ i hi =>
      rw [path_succ, path_succ]
      have f := (d.fire h hi a.near a'.near mask).1
      have s := a.silent i
      have s' := a'.silent i
      exact ⟨u f.du s.du s'.du, v f.dv s.dv s'.dv, m f.dm s.dm s'.dm⟩
  exact ⟨k, h, (d.fire h k a.near a'.near mask).2⟩

/-! ## Unary properties -/

variable {p : Qpkt → Prop}

theorem Arrives.by_unary (a : Arrives μ x r) (d : DiffRel (unary p)) (mask : p (blind μ))
    (v : ByRet (unary p) ret) (u : ByRet (unary p) dret) (h : x.All p) :
    r.All p ∧ p (x.rr r) :=
  have j := a.compare a d.both mask u v v h; ⟨j.toRel, j.rr⟩

theorem Ready.fire_compact {w M} (h : Ready μ w M x)
    (k : r.All (CompactSym w)) : (x.fire μ r).All (CompactSym w) ∧ CompactSym w (x.rr r) := by
  have d : DiffRel (unary (CompactSym w)) := {
    closed := CompactSym.closed.preimage continuous_fst
    zero := CompactSym.zero
    add := CompactSym.add
    sub := CompactSym.sub
    da := CompactSym.da
    pd := CompactSym.pd
    scalar c := CompactSym.one.rsmul c
    mul := CompactSym.mul
    speed := compact_speed
    pitch := compact_pitch
    damp := compact_damp
  }
  exact d.both.fire (μ := μ) (μ' := μ) h.sym k h.near h.near (Wake.Gate.near.form μ).compact

theorem diff_real : DiffRel (unary fun f => star f = f) where
  closed := isClosed_eq continuous_fst.star continuous_fst
  zero := star_zero _
  add := fun hf hg => (star_add ..).trans (congrArg₂ (· + ·) hf hg)
  sub := fun hf hg => (star_sub ..).trans (congrArg₂ (· - ·) hf hg)
  da := fun hf => (da_star _).symm.trans (congrArg _ hf)
  pd := fun v hf => (pd_star v _).symm.trans (congrArg _ hf)
  scalar c := by simp [unary]
  mul := fun hf hg => (star_mul' ..).trans (congrArg₂ (· * ·) hf hg)
  speed := star_speed
  pitch := star_pitch
  damp := star_damp

public theorem Ready.rr_real (h : Ready μ w M x)
    (hx : x.All (fun f => star f = f)) (hr : r.All (fun f => star f = f)) :
    star (x.rr r) = x.rr r :=
  (diff_real.both.fire (μ := μ) (μ' := μ) hx hr h.near h.near
    (Wake.Gate.near.form _).fits.single.real).2

theorem Arrives.real (a : Arrives μ x r) (h : x.All (fun f => star f = f)) :
    r.All (fun f => star f = f) := by
  refine (a.by_unary diff_real (Wake.Gate.near.form _).fits.single.real ?_ ?_ h).1
  · exact fun _ _ hf _ _ => (star_ret _).trans (congrArg _ hf)
  · exact fun _ _ hf _ _ => (star_dret _).trans (congrArg _ hf)

end HarmonicTransfer.Ride

/-!
## Retarded comparison

We specialize the congruence results to precore and through-front
comparisons. We also record the support (relative to the far
template) and vertical rate properties.
-/

namespace HarmonicTransfer.Ride
open Analysis.AsymptoticField Packet Compact ElasticDrive Set Filter Topology Propagation
open scoped FastPack

variable [Scale]

theorem diff_pre : DiffRel (Agree (Column precore)) :=
  diff_agree stable_precore.column

abbrev Same := Agree (Column precore) (b := qSlab)

section

variable {f f' : Qpkt}

theorem Pre.map (h : Pre f f') (L : Qpkt →L[𝓒] Qpkt)
    (comm : ∀ g, L (kp g) = kp (L g)) (locality : ∀ ⦃a b⦄, Same a b → Same (L a) (L b)) :
    Pre (L f) (L f') where
  agree := locality h.agree
  no_k := by
    have m := locality h.no_k
    rw [comm, map_zero] at m
    exact m

theorem PreRest.map (h : PreRest f f') (L : Qpkt →L[𝓒] Qpkt)
    (comm : ∀ g, L (kp g) = kp (L g)) (locality : ∀ ⦃a b⦄, Same a b → Same (L a) (L b)) :
    PreRest (L f) (L f') := by
  rw [PreRest, ← comm, ← comm, ← map_sub, ← map_sub]
  exact locality h

end

theorem stable_rest : Stable PreRest where
  closed := by
    have c : Continuous fun f : Qpkt => f - kp f := continuous_id.sub kp.continuous
    exact diff_pre.closed.preimage (c.prodMap c)
  zero := PreRest.refl _
  add := PreRest.add
  sub := PreRest.sub
  pd v h := PreRest.map h _ (pd_kp v) (fun _ _ => diff_pre.pd v)
  da h := PreRest.map h _ da_kp (fun _ _ => diff_pre.da)

theorem bi_pre : BiRel Pre PreRest where
  closed := by
    have e (f f') : Pre f f' ↔ Same f f' ∧ Same (kp f) 0 :=
      ⟨fun h => ⟨h.agree, h.no_k⟩, fun h => ⟨h.1, h.2⟩⟩
    simp_rw [e, ofPred_and]
    exact diff_pre.closed.inter
      (diff_pre.closed.preimage ((kp.continuous.comp continuous_fst).prodMk continuous_const))
  zero := Pre.zero
  add := Pre.add
  sub := Pre.sub
  pd v h := Pre.map h _ (pd_kp v) (fun _ _ => diff_pre.pd v)
  da h := Pre.map h _ da_kp (fun _ _ => diff_pre.da)
  mul := Pre.mul
  scalar c := by rw [← Pack.single_zero_one, ← Pack.single_smul]; exact Pre.single _
  speed := Pre.speed
  damp := Pre.damp
  pitch := Pre.pitch
  density := stable_rest
  action h k := by
    rename_i f f' g g'
    rw [mul_comm, mul_comm f']
    exact PreRest.mul k h

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Propagation.ByRet.damped
    {P : Binary} (d : DiffRel P)
    (hs : ∀ a : TrigonometricField qSlab, P (Pack.single 0 a) (Pack.single 0 a))
    (h : ByRet P ret) : ByRet P dret :=
  fun _ _ k s s' =>
    d.mul (hs _) (h (d.mul (hs _) k) (s.mul_left _) (s'.mul_left _))

section

open HarmonicTransfer.Frame in
theorem byRet_agree {Z} (hz : ∀ {x y}, z x ∈ Z → Sweep.Back x y → z y ∈ Z) :
    ByRet (Agree (Column Z)) ret :=
  ByRet.agree ret_law (fun _ hx => (Sweep.speed_unit hx).ge) fun _ hx hxz _ hs =>
    hz hxz (Sweep.Back.of_ray hx
      (Time.ordConnected.out Time.start_mem (Panel.t_dom hx) hs) hs.2)

theorem byRet_same : ByRet Same ret :=
  byRet_agree fun hx b => ZLeft.of_le hx b.earlier

theorem ret_kp (f) : ret (kp f) = kp (ret f) := InverseSweeps.op_part _ _ _

theorem byRet_pre : ByRet Pre ret := by
  intro f f' h s s'
  refine ⟨byRet_same h.agree s s', ?_⟩
  have k := byRet_same h.no_k s.kp Silent.zero
  rw [ret_kp, map_zero] at k
  exact k

theorem byRet_rest : ByRet PreRest ret := by
  intro f f' h s s'
  rw [PreRest, ← ret_kp, ← ret_kp, ← map_sub, ← map_sub]
  exact byRet_same h (s.sub s.kp) (s'.sub s'.kp)

variable {μ μ' : Bool} {x x' : Kit Qpkt} {r r' : Run Qpkt}

theorem Arrives.front (a : Arrives μ x r) (a' : Arrives μ' x' r') :
    Kit.Rel AtFront AtFront x x' → Linked AtFront AtFront x x' r r' :=
  have d : DiffRel AtFront := diff_agree stable_front.column
  have h : ByRet AtFront ret :=
    byRet_agree fun hx b h => hx (ZRight.of_le h b.earlier)
  a.compare a' d.both ((front_blind μ).trans (front_blind μ').symm)
    (h.damped d (fun _ => Agree.refl _ _)) h h

theorem Arrives.pre (a : Arrives μ x r) (a' : Arrives μ' x' r') :
    Kit.Rel Pre PreRest x x' → Linked Pre PreRest x x' r r' :=
  have mask : Pre (blind μ) (blind μ') :=
    have h (m) : Same (blind m) 1 :=
      Agree.mono (front_blind m) (Column.mono precore_front)
    ⟨(h μ).trans (h μ').symm, ((h μ).part _).trans Pre.one.no_k⟩
  a.compare a' bi_pre mask (byRet_pre.damped bi_pre.toDiffRel Pre.single) byRet_pre byRet_rest

end

/-! ## Support -/

theorem short_open : IsOpen (Column {z | ‖emissionTimescale‖ < ‖z‖} : Set Compact.Coord) :=
  (isOpen_lt continuous_const continuous_norm).preimage Frame.z.continuous

variable {μ : Bool} {x : Kit Qpkt} {r : Run Qpkt}

theorem arrives_clear {w M} (h : Ready μ w M x) : Arrives μ x.clear 0 := by
  have path : x.clear.path μ = fun _ => 0 := by
    funext i
    induction i with
    | zero => rfl
    | succ i hi =>
      rw [path_succ, hi]
      simp [Kit.turn, fire_zero, Run.du, Run.dv, Run.dm]
  refine ⟨h.clear_near, fun i => ?_, path.symm ▸ tendsto_const_nhds⟩
  rw [path, fire_zero]
  exact ⟨Silent.zero, Silent.zero, Silent.zero⟩

theorem Arrives.short {w M} (j : Arrives μ x r) (h : Ready μ w M x)
    (a : Short x.dY) (b : Short x.fz) (c : Short x.fa) :
    r.All Short ∧ Short (x.rr r) := by
  have d := diff_agree short_open
  have v : ByRet (Agree (Column {z | ‖emissionTimescale‖ < ‖z‖})) ret :=
    byRet_agree fun hx g => g.far hx
  have k := j.compare (arrives_clear h) d.both (.refl _ _)
    (v.damped d (fun _ => Agree.refl _ _)) v v (h.agree_clear a b c)
  have e := x.idle.2.trans h.old.rr₀_zero
  exact ⟨⟨k.du, k.dv, k.dm⟩, k.rr.trans (.of_eq e)⟩

/-! ## Vertical rate -/

theorem rate_blind : Qpkt.YRate (blind μ) :=
  (Wake.Gate.near.form μ).fits.rate_one (by
    change ‖(0 : 𝓡)‖ ≤ ‖Bc‖
    rw [norm_zero]
    exact norm_nonneg _)

theorem Arrives.y_rate (a : Arrives μ x r)
    (h : x.All Qpkt.YRate) :
    r.All Qpkt.YRate ∧ Qpkt.YRate (x.rr r) := by
  have ok := qyRateOK
  have d : DiffRel (unary Qpkt.YRate) := {
    toAlgRel := rate_rel
    speed := Rate.of_pd_eq_zero dy_speed ok
    damp := Rate.of_pd_eq_zero dy_damp ok
    pitch := Rate.of_pd_eq_zero dy_pitch ok
  }
  exact a.by_unary d rate_blind (ByRet.rate fun _ => dy_ret) (ByRet.rate fun _ => dy_dret) h

end HarmonicTransfer.Ride

namespace HarmonicTransfer.Ride

open Analysis.AsymptoticField Packet Compact ElasticDrive Set Filter
open scoped FastPack Pointwise

section

variable [Scale] {w : Width} {μ : Bool} {M : 𝓡 → ℝ} {x : Kit Qpkt} {r : Run Qpkt}

/-! ## Strict return -/

section

variable {f : Qpkt} {z q : 𝓡} {c : Cost}

omit [Scale] in
theorem scale_one : (1 : ℝ) • c ≤ c :=
  Cost.le_of_eval_le (by simp)

theorem masked (hc : 0 ≤ c) (h : Need μ z → Pays z q f (discount z • c)) :
    Pays z q (blind μ * f) (discount z • c) := by
  by_cases n : Need μ z
  · exact (low_mul (((Wake.Gate.near.form μ).over pWeight).univQ z q) (h n)).mono scale_one
  · have hc' := Cost.smul_nonneg (show 0 ≤ discount z by cost_le) hc
    simp only [Need, not_forall, not_not] at n
    obtain ⟨rfl, hz⟩ := n
    intro y hy hys i
    rw [(blind_zero.mul_right f) i y hy (hz.near (by tfast) hys.1), zero_mul]
    exact (WAt.zero.mono hc') i

end

theorem Pilot.gain (p : Pilot μ w M x r) : Trial w M (D • x.turn μ r) := by
  have hs := (p.ready.fire_compact p.trial.sym).1
  have hz := (p.ready.fire_silent p.trial.silent).1
  have hz' := p.ready.turn_silent p.trial.silent
  refine ⟨?_, ⟨hz'.du.smul D, hz'.dv.smul D, hz'.dm.smul D⟩, ?_, ?_, ?_⟩
  · exact ⟨(hs.du.dret hz.du).rsmul D, (hs.dv.ret hz.dv).rsmul D,
      (hs.dm.ret hz.dm).rsmul D⟩
  · intro z q
    refine ((earlier_ax w).retarded hs.du hz.du ?_ z).2
    exact fun _ => masked (ang_nonneg.trans ang_le_ax) (fun n =>
      (p.driveZ n q).mono (by rates_le))
  · intro z q
    refine ((earlier_ang w).retarded hs.dv hz.dv ?_ z).1
    exact fun _ => masked ang_nonneg (fun n => (p.driveA n q).mono (by rates_le))
  · intro z q
    refine ((earlier_m.smul (p.nonneg q)).retarded hs.dm hz.dm ?_ z).1
    exact fun _ => masked (Cost.smul_nonneg (p.nonneg q) (mPrice_nonneg _))
      (fun n => p.driveM n q)

/-! ## The box -/

theorem Trial.norm (h : Trial w M r) (b : Budget M x) : ‖r‖ ≤ 1 := by
  have vel {f} (v : VelBounds f) : ‖f‖ ≤ 1 :=
    v.norm.trans (by tfast)
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (vel h.du) (max_le (vel h.dv)
    (pays_everywhere (f := r.dm) (c := .const 1) ?_).norm_const)
  intro z q
  exact (h.m z q).mono (by unfold mPrice; split_ifs <;> cost_le [b.nonneg q, b.le_one q])

theorem trial_closed : IsClosed {r | Trial w M r} := by
  have pays (c : 𝓡 → 𝓡 → Cost) : IsClosed {f | ∀ z q, Pays z q f (c z q)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_wOver ..
  simp only [trial_iff, Run.All, Run.rel_iff]
  exact (CompactSym.closed.prod (CompactSym.closed.prod CompactSym.closed)).inter
    ((isClosed_silent.prod (isClosed_silent.prod isClosed_silent)).inter
      ((pays _).prod ((pays _).prod (pays _))))

theorem Budget.box (b : Budget M x) : IsBox {r | Trial w M r} where
  isClosed := trial_closed
  isBounded := isBounded_iff_forall_norm_le.mpr ⟨1, fun _ h => Trial.norm h b⟩
  zero := ⟨⟨.zero, .zero, .zero⟩, ⟨.zero, .zero, .zero⟩,
    fun _ _ => WOver.zero.mono (ang_nonneg.trans ang_le_ax),
    fun _ _ => WOver.zero.mono ang_nonneg,
    fun _ q => WOver.zero.mono (Cost.smul_nonneg (b.nonneg q) (mPrice_nonneg _))⟩
  add := by
    rintro r s ⟨p, h, u, a, m⟩ ⟨p', h', u', a', m'⟩
    exact ⟨⟨p.du.add p'.du, p.dv.add p'.dv, p.dm.add p'.dm⟩,
      ⟨h.du.add h'.du, h.dv.add h'.dv, h.dm.add h'.dm⟩,
      fun v q => (u v q).add_same (u' v q), fun v q => (a v q).add_same (a' v q),
      fun v q => (m v q).add_same (m' v q)⟩
  smul := by
    rintro c r hc ⟨p, h, u, a, m⟩
    exact ⟨⟨p.du.rsmul c, p.dv.rsmul c, p.dm.rsmul c⟩,
      ⟨h.du.smul c, h.dv.smul c, h.dm.smul c⟩,
      fun v q => ((u v q).smul_bound hc).mono scale_one,
      fun v q => ((a v q).smul_bound hc).mono scale_one,
      fun v q => ((m v q).smul_bound hc).mono scale_one⟩

/-! ## Analyticity of one step -/

open Kit in
theorem rig_turn {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {s : Set E} {x : E → Kit Qpkt} {r : E → Run Qpkt} (hx : RigOn x s) (hr : RigOn r s)
    (n : ∀ t ∈ s, ‖2 * (x t).Y - 1‖ < 1) :
    RigOn (fun t => (x t).turn μ (r t)) s := by
  -- Unfold terms explicitly to reduce defeq costs.
  with_reducible_and_instances
    have c (a : Qpkt) : RigOn (fun _ => a) s := RigOn.const _
    have du := hr.fst
    have dv := hr.snd.fst
    have y := Asymptotic.RigOn.pmul (c 2) (rig_Y hx)
    have adv {f} (hf : RigOn f s) :
        RigOn (fun t => (x t).adv (r t) (f t)) s := by
      delta adv Qz Qa
      exact Asymptotic.RigOn.padd (Asymptotic.RigOn.pmul du (Asymptotic.RigOn.padd
        (Asymptotic.RigOn.pmap hf dz) (Asymptotic.RigOn.pmul (c damp) (Asymptotic.RigOn.pmap hf dq))))
        (Asymptotic.RigOn.pmul dv (Asymptotic.RigOn.padd (Asymptotic.RigOn.pmap hf da)
          (Asymptotic.RigOn.pmul (c crossDamp) (Asymptotic.RigOn.pmap hf dq))))
    have dY := hx.snd.fst.snd.snd
    have rr := rig_rr hx hr n
    have i : RigOn (fun t => (x t).iY) s := by delta iY; exact y.inverse n
    have z : RigOn (fun t => (x t).driveZ (r t)) s := by
      have f := Asymptotic.RigOn.psub hx.snd.snd.fst
        (Asymptotic.RigOn.pmul rr (Asymptotic.RigOn.pmap dY dz))
      delta driveZ forceZ
      exact Asymptotic.RigOn.psub (Asymptotic.RigOn.psub f (adv du))
        (Asymptotic.RigOn.pmul (c crossDamp) dv)
    have a : RigOn (fun t => (x t).driveA (r t)) s := by
      have f := Asymptotic.RigOn.psub hx.snd.snd.snd.fst
        (Asymptotic.RigOn.pmul rr (Asymptotic.RigOn.pmap dY da))
      delta driveA forceA
      exact Asymptotic.RigOn.psub (Asymptotic.RigOn.pmul i
        (Asymptotic.RigOn.psub f (Asymptotic.RigOn.pmul (rig_D hx hr y) dv))) (adv dv)
    have m : RigOn (fun t => (x t).driveM (r t)) s := by
      have g := rig_m hx hr
      delta driveM
      exact (Asymptotic.RigOn.padd (Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmul g du) Tz)
        (Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmul g dv) Ta)).neg
    have h := c (blind μ)
    delta turn fire Run.du Run.dv Run.dm
    exact (Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmul h z) dret).prodMk
      ((Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmul h a) ret).prodMk
        (Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmul h m) ret))

/-! ## Recovering the equations -/

theorem Pilot.driven (p : Pilot μ w M x r) (e : x.turn μ r = r) : Driven μ w M x r := by
  have s := (p.ready.fire_silent p.trial.silent).1
  have k (f) : Agree (Column (active μ)) (blind μ * f) f :=
    ((blind_one μ).mul_right f).trans (.of_eq (one_mul _))
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [← congrArg Run.du e]
    exact (Agree.of_eq (dret_right s.du)).trans (k _)
  · rw [← congrArg Run.dv e]
    exact (Agree.of_eq (ret_right s.dv)).trans (k _)
  · rw [← congrArg Run.dm e]
    exact (Agree.of_eq (ret_right s.dm)).trans (k _)

theorem Driven.good (p : Driven μ w M x r) : Good μ w M x r where
  ready := p.ready
  sym := p.trial.sym
  silent := p.trial.silent
  equation := p.equations
  du := p.trial.du
  dv := p.trial.dv
  du_z _ hz := pays_Z (p.dz_du (here_small hz))
  dv_z _ hz := pays_Z (p.dz_dv (here_small hz))
  s := VelBounds.of_ax (fun z q => (p.spin z q).mono ang_le_ax)
  rr_sym := (p.ready.fire_compact p.trial.sym).2
  rr := p.accel
  angular_peak := p.peak
  stiff h := by subst w; exact p.stiff
  slip := p.slip
  dm := p.massBounds
  m := p.toPilot.mass
  up_Du _ hz := pays_Z (p.upDu hz)
  up_Dv _ hz := pays_Z (p.upDv hz)

/-! ## Solving -/

def run (μ : Bool) (x : Kit Qpkt) : Run Qpkt := boxLimit (x.turn μ)

theorem run_spec (d : Direct μ w) (M) :
    RigOn (run μ) {x | Ready μ w M x} ∧
    ∀ x, Ready μ w M x → Good μ w M x (run μ x) ∧ Arrives μ x (run μ x) := by
  -- The budget box will use bounds on M from some ready input.
  by_cases h : ∃ x, Ready μ w M x
  swap
  · exact ⟨(RigOn.const (0 : Run Qpkt)).congr (fun x hx => (h ⟨_, hx⟩).elim),
      fun x hx => (h ⟨_, hx⟩).elim⟩
  let box := {r | Trial w M r}
  have b : IsBox box := by
    obtain ⟨_, hx⟩ := h
    exact hx.budget.box
  have rg : RigOn (Function.uncurry (Kit.turn μ)) ({x | Ready μ w M x} ×ˢ box) :=
    rig_turn RigOn.id.fst RigOn.id.snd (fun _ ht => Ready.near ht.1)
  have maps (x) (hx : Ready μ w M x) (y) (hy : y ∈ box) : x.turn μ y ∈ D⁻¹ • box :=
    ⟨_, Pilot.gain ⟨d, hx, hy⟩, inv_smul_smul₀ (by tfast) _⟩
  have g : ‖D⁻¹‖ < 1 := by tfast
  obtain ⟨rig, sol⟩ := b.boxLimit_spec _ rg g maps
  refine ⟨rig, fun x hx => ?_⟩
  obtain ⟨small, fix, lim⟩ := sol x hx
  have p : Pilot μ w M x (run μ x) := ⟨d, hx, b.smul_subset g.le small⟩
  refine ⟨(p.driven fix).good, ⟨hx.near, fun i => (hx.fire_silent ?_).1, lim 0 b.zero⟩⟩
  induction i with
  | zero => exact ⟨Silent.zero, Silent.zero, Silent.zero⟩
  | succ i hi =>
    rw [path_succ]
    exact hx.turn_silent hi

theorem arrives (d : Direct μ w) (hx : Ready μ w M x) : Arrives μ x (run μ x) :=
  ((run_spec d M).2 x hx).2

theorem supply : ∃ _ : Solver, SolverLaw :=
  let solver : Solver := ⟨run⟩
  ⟨solver, {
    good := fun d hx => ((run_spec d _).2 _ hx).1
    rig := fun d m => (run_spec d m).1
    real := fun d hx => (arrives d hx).real
    front := fun d hx d' hx' =>
      (arrives d hx).front (arrives d' hx')
    pre := fun d hx d' hx' =>
      (arrives d hx).pre (arrives d' hx')
    short := fun d hx => (arrives d hx).short hx
    y_rate := fun d hx => (arrives d hx).y_rate
  }⟩

end

public theorem solver_step :
    WStep () (Solver : SolverLaw) := by
  filter_upwards
  intros
  exact supply

end HarmonicTransfer.Ride

end

end OAI.MathematicalPhysics.NavierStokes
