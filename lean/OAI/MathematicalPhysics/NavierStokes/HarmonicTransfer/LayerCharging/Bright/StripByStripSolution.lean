module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Bright.Entry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Bright

open Analysis.AsymptoticField
open scoped FastPack

section

variable [Scale] [Params] [FarApart] [MovingLoop] [Choir] [Layout] [Skyline]

variable [Protocol]

/-- Two hypotheses met after through solution. The last term accounts
for stress. -/
structure Host (b : Block) (s : Strip) (h : Coeff) (n : Note) : Prop where
  tiny : Co.All (fun f => ‖dqS ((dial b s).sample n.phase f)‖ ≤ scalePowerNorm (-70)) h
  flux :
    let hear := (dial b s).sample n.phase
    ∃ X, dqS (hear (h.flux n.u)) =
      hear (h.vel n.u) * dqS (hear n.u) + X * audible (dqP (thread b s))

variable [Play] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]

/-- Extra guarantee of the solver. We can turn this into Finale once we have
the through solution (to fulfill Host). -/
class PlayLaw : Prop where
  play_report {slow red l c b s h} : Ticket slow red l c b s h →
    Host b s h (playOn l c b s h) →
    Report slow b s (l.2 b s) c h (playOn l c b s h)

end

section

open Set Filter Topology Skyline Shell

variable [Scale] [Params] [FarApart] [MovingLoop]

theorem transport_add (u : Plain) (f g : Echo) :
    transport u (f + g) = transport u f + transport u g := by
  simp only [transport, mul_add, ContinuousLinearMap.map_add]
  abel

theorem transport_smul (u : Plain) (c : 𝓡) (f : Echo) :
    transport u (c • f) = c • transport u f := by
  simp only [transport, ContinuousLinearMap.map_smul_of_tower, mul_smul_comm, smul_add]

theorem transport_fixed [MovingLoop.Wind] [MovingLoop.Room] (u h : Plain) (f : Echo)
    (ht : Packet.dt f = 0) (hz : strideE f = 0) :
    transport u (call h * f) = call (PiT h + stride (u * h)) * f := by
  rw [transport, Packet.dt, Packet.pd_mul, ← Packet.dt, ← mul_assoc (call u), ← call_mul]
  simp only [← mul_assoc, ← call_mul, strideE_mul, dt_call, ht, hz, strideE_call, mul_zero,
    add_zero, PiT_apply, ContinuousLinearMap.map_add, add_mul]

-- We work in a fixed solver context throughout the verification.

variable [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [ChargingGeometry.Selected] [Skyline] [SkylineLaw]
  [Choir] [Choir.Law] [ChargingGeometry.Ray] [Mallet]
variable [MalletLaw]
open ChargingGeometry
variable {b : Block} {s : Strip}
local notation "d" => dial b s

variable {slow red : Bool}

/-!
## Off-angle audit

Transfer the through identity in `Host` to the angle-free base where
the stress profile is locally constant. This unlocks the full angle-free estimates
(including the corridor conclusions).
-/

section

variable [Protocol] [ProtocolLaw]

omit [MovingLoop.Wind] [MovingLoop.Room] [Ray] [Mallet] [MalletLaw] [Protocol] [ProtocolLaw] in
private theorem away {x : PlainPt} (hx : x ∈ plain.dom)
    (h : Corridor b s x.2 ∨ Skyline.thread b s x.2 = 0) :
    x.2 ∉ (d).ang := by
  intro ha
  have hd := ang_gate ha
  rcases h with h | h
  · exact h.1 (SkylineLaw.gate_day hd)
  exact zero_ne_one (h.symm.trans (SkylineLaw.day_thread hx.2 (day_open hd)))

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem absent {x : PlainPt} (hx : x ∈ plain.dom)
    (h : Corridor b s x.2 ∨ Skyline.thread b s x.2 = 0) :
    dqP (Protocol.thread b s) x = 0 := by
  have eq : (Protocol.thread b s : PlainPt → 𝓒) =ᶠ[𝓝 x] fun _ => Protocol.thread b s x := by
    filter_upwards [plain.isOpen.mem_nhds hx,
      continuous_snd.continuousAt (Metric.ball_mem_nhds x.2 zero_lt_one)] with y hy hn
    have hn : ‖y.2 - x.2‖ < 1 := by rwa [← dist_eq_norm]
    rw [thread_apply b s hy, thread_apply b s hx]
    have m := SkylineLaw.thread_mask b s
    rcases h with h | h
    · have e := SkylineLaw.corridor_thread hx.2 h
      rw [(m.one_iff hn).mpr e, e]
    · rw [(m.zero_iff hn).mpr h, h]
  exact (TrigonometricField.pd_germ hx eq _).trans (dirDerivWithin_const ..)

namespace Entry
variable {p : Chart b s} (ok : Entry slow red p)
include ok

theorem audit (hh : Host b s p.h p.out) : Blank.Audit b s p.m p.z where
  tiny {x} hx hc := by
    have h {f} (hf : Voice slow d f)
        (h : ‖dqS ((d).sample p.out.phase f)‖ ≤ scalePowerNorm (-70)) :
        ‖dqP ((d).avg f) x‖ ≤ scalePowerNorm (-70) := by
      have e := (Packet.norm_ev_le x _).trans h
      rw [hf.aside.dq ok.sync.norm hx (away hx (.inl hc)), Pack.embed_eq, Pack.norm_single] at e
      exact e
    obtain ⟨a, r, i⟩ := ok.draft.voice
    exact ⟨h a hh.tiny.1, h r hh.tiny.2.1, h i hh.tiny.2.2⟩
  flux hx h := by
    refine ok.u_off.transfer_flux ok.sync.norm ok.draft.voice hx (away hx h) ?_
    obtain ⟨X, e⟩ := hh.flux
    rw [e, RingHom.map_add, RingHom.map_mul _ X, audible_apply _ hx, absent hx h,
      RingHom.map_zero, mul_zero, add_zero]

end Entry
end

/-!
## Sampling a correction equation
-/

section

variable {f g : Echo}

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Selected]
  [Skyline] [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem Glow.change (hf : Glow slow d f) {u v : Plain}
    (h : ∀ x ∈ plain.dom, x.2 ∈ (d).ang → u x = v x) :
    call u * f = call v * f :=
  Packet.ext_ev fun x hx => by
    rw [RingHom.map_mul, RingHom.map_mul, call_apply _ hx, call_apply _ hx]
    by_cases ha : x.1.2 ∈ (d).ang
    · rw [h _ hx.1 ha]
    · have h : Packet.ev x f = 0 := hf.off hx.1 ha x.2
      rw [h, mul_zero, mul_zero]

namespace Entry
variable {p : Chart b s} (ok : Entry slow red p)
include ok
local notation "hear" => Dial.sample d p.out.phase
local notation "W" => p.z.wind p.m

section

private theorem dt (hf : Glow slow d f) :
    Packet.dt (hear f) = hear (Packet.dt f + call (-(p.z.k * p.v)) * (d).rot f) := by
  rw [Dial.dt_sample _ ok.sync.norm ok.sync.clear.real, mul_comm p.z.k,
    hf.rot.change (v := -(p.v * p.z.k)) (fun _ hx ha => ok.sync.dt hx (ang_gate ha))]

private theorem dz (hf : Glow slow d f) :
    strideS (hear f) = hear (spine d p.z.k f) := by
  rw [Dial.strideS_sample _ ok.sync.norm ok.sync.clear.real, spine]
  rw [hf.rot.change (v := p.z.k) ?_]
  intro x hx ha
  rw [TrigonometricField.add_apply, TrigonometricField.smul_apply, add_comm]
  exact ok.sync.slope hx (ang_gate ha)

private theorem emit (hf : Glow slow d f) (hg : Glow slow d g)
    (eqn : transport p.v f + spine d p.z.k g = 0) :
    Packet.dt (hear f) + audible strain * hear f + strideS (hear (call p.v * f + g)) = 0 := by
  have hl : Glow slow d (call p.v * f) := by
    rw [mul_comm]; exact hf.mul (vel_clear ok.result).call
  rw [ok.dt hf, ← Dial.sample_call _ ok.sync.norm,
    ← Dial.sample_mul _ ok.sync.norm, ok.dz (hl.add hg),
    ← (hear).map_add, ← (hear).map_add, spine_add, ← (hear).map_zero]
  apply congrArg hear
  -- Cancellation of the angular transport frequencies.
  rw [← eqn, transport, spine]
  simp only [Dial.rot_mul, Dial.rot_call, zero_mul, zero_add, ContinuousLinearMap.map_neg,
    neg_mul, call_mul, mul_assoc]
  abel

/-- If state and flux decompose as base term plus correction, the
sampled continuity-form residual reduces to that for the base. -/
theorem remix (B C : Plain) (hf : Glow slow d f) (hg : Glow slow d g)
    (eqn : transport p.v f + spine d p.z.k g = 0) :
    Packet.dt (hear (call B + f)) + audible strain * hear (call B + f) +
      strideS (hear (call C + (call p.v * f + g))) =
      audible (PiT B + stride C) := by
  rw [(hear).map_add, (hear).map_add (call C)]
  have e := ok.emit hf hg eqn
  generalize hear (call p.v * f + g) = y at *
  simp only [Dial.sample_call _ ok.sync.norm, ContinuousLinearMap.map_add, mul_add, dt_audible,
    strideS_audible, PiT_apply, audible_mul]
  rw [add_add_add_comm _ (Packet.dt _) _ (_ * _), add_add_add_comm, e, add_zero]

variable (hv : Blank.Verified slow (dial b s).qRate b s p.m p.z)
include hv

-- The wind only sees off-angle material, hence behaves as in the base solve.
omit ok [MovingLoop.Wind] [MovingLoop.Room] [Ray] [MalletLaw] in
private theorem wind_mul {u : Sound} {B : Plain}
    (h : ∀ {x}, x ∈ plain.dom → x.2 ∉ (d).ang → Packet.ev x u = Pack.embed (B x)) :
    audible W * u = audible (W * B) :=
  Packet.ext_ev fun x hx => by
    have h' := to_plain hx
    rw [RingHom.map_mul, audible_apply _ h', audible_apply _ h', TrigonometricField.mul_apply,
      RingHom.map_mul]
    by_cases ha : x.2 ∈ (d).ang
    · rw [hv.wind_zero h' (.inl (day_open (ang_gate ha))),
        RingHom.map_zero, zero_mul, zero_mul]
    · rw [h h' ha]

theorem momentum :
    Packet.dt (hear p.out.u) + audible strain * hear p.out.u + strideS (hear (p.h.flux p.out.u)) +
      audible W * dqS (hear p.out.u) = 0 := by
  have eq : p.h.flux p.out.u = call (p.m.flux p.z.ub) + (call p.v * p.e + p.F p.e) := by
    change p.h.flux (p.U p.e) = _
    rw [Chart.F]
    abel
  rw [wind_mul hv (ok.u_off.dq ok.sync.norm), eq, show p.out.u = call p.z.ub + p.e from rfl,
    ok.remix _ _ ok.impulse.toGlow (ok.tension_F.send ok.impulse).toGlow ok.tension_F.eq,
    ← audible.map_add, ← Blank.residual, hv.momentum, audible.map_zero]

end

/-!
## The continuity equation
-/

omit [MovingLoop.Wind] [MovingLoop.Room] [Selected] [Skyline]
  [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem fixed (w : SkinPt) : Packet.pd (here w 0) p.M = 0 := by
  apply Pack.ext
  intro i
  rw [Packet.pd_apply, Pack.zero_apply]
  apply TrigonometricField.ext
  intro x hx
  have hz := tags_mem hx
  have hp := hx.1.1.1
  refine (pd _ hz hp _).trans ?_
  rw [dirDerivWithin_univ]
  have eq : (fun q => p.M i (here q (split x).2)) =ᶠ[𝓝 x.1.1.1] fun _ => p.M i x :=
    Eventually.mono (skin.isOpen.mem_nhds hp)
      (fun _ h => ok.prof.fixed (here_mem h hz).1 hx.1 i)
  rw [eq.fderiv_eq]
  simp

/-- The leading excess evolves exactly by base transport. -/
private theorem carry : transport p.v p.L = 0 := by
  have ht : Packet.dt p.M = 0 := ok.fixed (1, 0)
  have hz : Packet.dz p.M = 0 := ok.fixed (0, 1)
  rw [Chart.L, transport_smul, transport_fixed _ _ _ ht (by rw [strideE_eq, hz, mul_zero]),
    ok.glow_M.change (v := 0) ?_, call.map_zero, zero_mul, smul_zero]
  intro x hx ha
  exact ok.result.k_continuity hx (.inl (day_open (ang_gate ha)))

omit ok [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] [MalletLaw] in
private theorem flux (p : Chart b s) :
    p.h.vel p.out.u * p.out.D =
    call (p.v * p.z.low) + (call p.v * (p.L + p.r) + p.G p.r) := by
  change p.h.vel (p.U p.e) * p.D p.r = _
  rw [Chart.G, Chart.δ, sub_mul, ← add_assoc, call_mul, ← mul_add, ← add_assoc (call p.z.low),
    ← Chart.D]
  abel

theorem continuity (hv : Blank.Verified slow (d).qRate b s p.m p.z) :
    Packet.dt (hear p.out.D) + audible strain * hear p.out.D +
      strideS (hear (p.h.vel p.out.u) * hear p.out.D) +
      dqS (audible (p.z.wind p.m) * hear p.out.D) = 0 := by
  have glow := ok.glow_L.add ok.remainder.toGlow
  have eq : p.out.D = call p.z.low + (p.L + p.r) := add_assoc ..
  rw [wind_mul hv (ok.D_off.sample ok.sync.norm), dqS_audible,
    ← Dial.sample_mul _ ok.sync.norm, flux, eq,
    ok.remix _ _ glow (ok.tension_G.send ok.remainder).toGlow ?_, Chart.v, ← audible.map_add,
    hv.continuity, audible.map_zero]
  rw [transport_add, ok.carry, zero_add]
  exact ok.tension_G.eq

end Entry
end

/-!
## Cross-strip matching and free surfaces

On face neighborhoods only the angle-free base remains.
-/

section

variable {x : PlainPt}

namespace Entry
variable {p : Chart b s} (ok : Entry slow red p)
include ok

theorem equation (hx : x ∈ plain.dom) (ha : x.2 ∉ (d).ang) (hn : night b s x.2 ≠ 0) :
    TrigonometricField.dt (metric * (d).avg p.out.u) x +
      TrigonometricField.dz ((d).avg (p.h.flux p.out.u)) x = 0 := by
  have same : (metric * (d).avg p.out.u : Plain) =ᶠ[𝓝 x] (metric * p.z.ub : Plain) := by
    filter_upwards [(d).eventually_off hx ha] with y hy
    rw [TrigonometricField.mul_apply, TrigonometricField.mul_apply, ok.u_off.avg hy.1 hy.2]
  have h : Aside d (p.h.flux p.out.u) (p.m.flux p.z.ub) :=
    ok.u_off.flux ok.draft.voice
  rw [TrigonometricField.dt, TrigonometricField.pd_congr hx hx same, TrigonometricField.dz,
    h.pd_avg hx ha, ← TrigonometricField.dt, ← TrigonometricField.dz,
    ← TrigonometricField.add_apply, dt_metric_mul, ← metric_stride, ← mul_add, ← Blank.residual,
    TrigonometricField.mul_apply, ok.result.residual_zero hx (.inr (.inl hn)), mul_zero]

end Entry

variable {F F' : Face} {w : SkinPt} {e : 𝓡}

omit [FarApart] [MovingLoop.Wind] [MovingLoop.Room] [Ray] [Mallet] [MalletLaw] in
theorem away_face (F : Face) (he : ‖e‖ ≤ qBand.margin) : F.atQ e ∉ F.dial.ang := by
  rw [Face.dial, Choir.Law.ang]
  exact F.not_ang he

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Selected]
  [Skyline] [SkylineLaw] [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem end_spot (hf : F.End) (hw : w ∈ skin.dom) : F.pt w 0 ∈ plain.dom :=
  Face.pad (by rcases hf with rfl | rfl <;> exact zero_mem_yBand) hw Face.center_mem

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout]
  [Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem free (hf : F.End) : F.free = true := by rcases hf with rfl | rfl <;> simp

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem end_night (hf : F.End) : night F.block F.strip (F.atQ 0) ≠ 0 := by
  rw [F.night_eq Face.center_mem, ite_eq_left (free hf)]; exact one_ne_zero

variable {p : Chart F.block F.strip} {p' : Chart F'.block F'.strip}

theorem Entry.bank (ok : Entry slow red p) (hf : F.End) :
    BankEquation F (F.dial.avg p.out.u) (F.dial.avg (p.h.flux p.out.u)) where
  join ξ := by
    have hx := end_spot hf (w := (ChargingGeometry.join, ξ)) ⟨join_mem, trivial⟩
    exact (ok.u_off.avg hx (away_face _ Face.center_mem)).trans
      (ok.result.ub_join hx (end_night hf) (F.gamma_eq Face.center_mem) rfl)
  tiny w hw := by
    have hx := end_spot hf hw
    rw [ok.u_off.avg hx (away_face _ Face.center_mem)]
    exact ok.result.ub_night hx (end_night hf)
  equation _ hw := ok.equation (end_spot hf hw) (away_face _ Face.center_mem) (end_night hf)

theorem Entry.seam [LayoutBounds] (ok : Entry slow red p) (ok' : Entry slow red p')
    (cal : p'.c = p.c) (k : Kiss F F') (h : SeamCo F F' p.h p'.h) :
    SeamNote F F' p.out p'.out := by
  have m {w e} (hw : w ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
      p.z.ub (F.pt w e) = p'.z.ub (F'.pt w e) ∧
      p.z.low (F.pt w e) = p'.z.low (F'.pt w e) := by
    have f := ok.fed
    rw [← cal] at f
    have r := MalletLaw.congr f ok'.fed
      k.y_left (F.atQ_mem he) k.y_right (F'.atQ_mem he) (F.not_corridor he)
      (k.lab_eq he) (k.day_eq he) (k.night_eq he) (k.wideDay_eq he)
      ((F.gamma_eq he).trans (F'.gamma_eq he).symm) (fun _ hv =>
        Prod.ext (h.1 _ hv _ he) (Prod.ext (h.2.1 _ hv _ he) (h.2.2 _ hv _ he))) _ hw
    rw [Chart.z, ← cal]
    exact ⟨r.1, r.2.2⟩
  exact ⟨fun _ hw _ he =>
    (ok.u_off.avg (Face.pad k.y_left hw he) (away_face _ he)).trans ((m hw he).1.trans
      (ok'.u_off.avg (Face.pad k.y_right hw he) (away_face _ he)).symm),
    fun _ hw _ he =>
      (ok.D_off.avg (Face.pad k.y_left hw he) (away_face _ he)).trans ((m hw he).2.trans
        (ok'.D_off.avg (Face.pad k.y_right hw he) (away_face _ he)).symm)⟩

variable [Protocol] [ProtocolLaw]

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem thread_end (hf : F.End) (w) (hw : w ∈ skin.dom) :
    Protocol.thread F.block F.strip (F.pt w 0) = 0 := by
  rw [thread_apply _ _ (end_spot hf hw)]
  change (algebraMap 𝓡 𝓒) (Skyline.thread _ _ (F.atQ 0)) ^ 2 = _
  rw [F.thread_eq Face.center_mem, ite_eq_left (free hf), map_zero]
  simp

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
theorem thread_seam (k : Kiss F F') :
    SeamP F F' (Protocol.thread F.block F.strip) (Protocol.thread F'.block F'.strip) := by
  intro w hw e he
  rw [thread_apply _ _ (Face.pad k.y_left hw he), thread_apply _ _ (Face.pad k.y_right hw he)]
  exact congrArg (fun a => (algebraMap 𝓡 𝓒) a ^ 2) (k.thread_eq he)

end

/-!
## The bright momentum solver
-/

variable [Protocol] [ProtocolLaw]

theorem Entry.report {p : Chart b s} (ok : Entry slow red p) (hh : Host b s p.h p.out) :
    Report slow b s p.M p.c p.h p.out := by
  have a := ok.audit hh
  have hv := ok.result.verify a
  have e : p.out.err = p.e := add_sub_cancel_left _ _
  have r : p.out.rem p.c p.M = p.r := add_sub_cancel_left _ _
  exact
    { blank := ok.result
      audit := a
      sync := ok.sync
      err := fun hx => e.symm ▸ ok.impulse.cost hx
      vel_err := ok.velocity.cost
      rem := fun hx => r.symm ▸ ok.remainder.cost hx
      D_quiet := fun ht => ok.quiet_D ht
      vel_quiet := ok.quiet_vel
      u_off := ok.u_off
      D_off := ok.D_off
      positive := ok.positive hv
      momentum := ok.momentum hv
      continuity := ok.continuity hv }

@[implicit_reducible] def perform : Play where
  play b s M c h := (⟨h, c, M⟩ : Chart b s).out

omit [MovingLoop.Wind] [MovingLoop.Room] [Selected]
  [SkylineLaw] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem entry {l c h} (t : Ticket slow red l c b s h) :
    Entry slow red (⟨h, c, l.2 b s⟩ : Chart b s) :=
  ⟨t.valid.ready.profile b s, t.cal, t.draft⟩

attribute [local instance] perform

theorem law : PlayLaw where
  play_report t := (entry t).report

theorem price_law [LayoutBounds] [Riff] [Accept] : PlayPrice where
  stress h := h.ready.stress.trans (by trop [])
  thread_clear slow b s := by
    have c := (thread_clear b s).mono le_rfl (dial b s).one_le_qRate
    cases slow
    · exact c.relax
    · exact c
  thread_le := thread_norm
  thread_end := thread_end
  thread_seam := thread_seam
  face_off F := away_face F
  bare_tail b s h := (pitch b s).tail (le_of_not_gt h)
  price t := (entry t).price
  bank_equation t := (entry t).bank
  seam t t' := (entry t).seam (entry t') rfl
  play_disc {slow red b s l c h} dl dc dh t :=
    out_disc (p := fun z => ⟨h z, c z, (l z).2 b s⟩) dh dc ((dl.snd.apply b).apply s)
      (fun z hz => entry (t z hz))

end

theorem playStep :
    WStep (FarApart MovingLoop.Room Choir.Law SkylineLaw LayoutBounds
      MalletLaw ProtocolLaw Accept)
    (Play PlayPrice : PlayLaw) := by
  filter_upwards
  intros
  let := perform
  exact ⟨perform, price_law, law⟩

/-!
## Applying the momentum solver guarantees after through solution
-/

theorem finaleStep : WStep (EngineSpec PlayLaw) (: Finale) := by
  filter_upwards
  intros
  constructor
  intro slow red l t d hl b s
  have hw := hl.work b s
  have ht := hl.through b s
  rw [hw.note]
  apply PlayLaw.play_report hw.ticket
  rw [← hw.note]
  let r := d.reel b s
  refine ⟨ht.tiny, ⟨l.1 • r.hear b s r.rr, ?_⟩⟩
  rw [smul_mul_assoc]
  exact ht.dq_flux

end HarmonicTransfer.LayerCharging.Bright

end

end OAI.MathematicalPhysics.NavierStokes
