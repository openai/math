module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRelayData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelAerial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.StringClean
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondAirConn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console.SecondKernelEffects
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailPullEstimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Undisturbed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

/-!
# The wave equation for the readout distributions

[V] I2–3. Off the axis and in the smooth region (`clear`), they
satisfy the transpose frozen wave equation modulo:

* for direct voice, an incoming ray source;
* for all outputs, smooth terms away from the lobby (due to feedback).

No regularity of any adjoint variables is required here. Test with
the local operator applied to any compact tensor quieting the
sensors (`Effects`). The compact tensor itself solves the retarded
problem then: its field along the slot ray vanishes identically,
so no slot response; neither is there any unstable output. This
identifies the wave equation on all such tests. Hence by finite rank
(`Mixer`) only a smooth defect remains.

We obtain both:

* the full transpose equation, for the relay API (used also near
  the ray and in contact computations);
* patch statements of `StringClean` type (`Bare`): no ray source.
  These apply to direct voice away from its ray, to all unstable
  components, and to the *subtracted* response, the last with a
  uniformity proviso: all query rays in the late family must miss
  the patch.

Here also strong support properties, for wavefront propagation
and line integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console

set_option autoImplicit false

noncomputable section

open scoped Source.Config

open Set Filter Topology Kernel Veil Cyl Aug ER Weak
open scoped Accelerate FastAdditive

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}
variable (hs : s.Good)

local notation "P" => wave s.strings

/-! ## The test operator -/

public section
include hs

lemma coeff : COn ⊤ s.strings s.clear := by
  obtain ⟨_, hd, _⟩ := hs.exists_deck
  exact fun x hx => Frozen.eWave_cAt (clear_pull x hx)
    (temporal_clear hx).temporal
    (hd.full_ice x (clear_subset_tube hx))

omit hs [c.Ready] in
lemma principal (x) : (s.strings x).p = Wave.wpOf (s.glass x) := rfl

lemma frozen {x} {f : TenF} (hx : x ∈ tube 1) (hf : CAt 2 f x) :
    s.orbit.ice.linF s.orbit.pull f x = P f x :=
  Frozen.linF_eq_acc _ (hs.glass_temporal hx).temporal hf

lemma test {f} (hf : Test s.clear f) : Test s.clear (P f) :=
  wave_test isOpen_clear (coeff hs) hf

end

variable {D : Set Pt} {f : TenF}

section
omit [c.Ready]

lemma two (hf : Test D f) (x) : CAt 2 f x :=
  (show CAt ⊤ f x from hf.smooth.contDiffAt).lower le_top

lemma add {g} (hf : Test D f) (hg : Test D g) : P (f + g) = P f + P g :=
  funext fun x => Wave.Coeff.lhs_add _ (two hf x) (two hg x)

lemma smul (hf : Test D f) (r : ℝ) : P (r • f) = r • P f :=
  funext fun x => Wave.Coeff.lhs_smul _ _ (two hf x)

end

/-! ## Compact trial fields -/

/-- No linearized feedback response in the metric equation. -/
def FitsBox (s : Station c) (f : TenF) :=
  s.orbit.law.linF s.orbit.g (s.labForce f) = s.orbit.frozen.linF s.orbit.g (s.labForce f)

include hs

-- Pullback of the frozen linearized operator by a time-preserving chart.

lemma lab_wave (hf : Test D f) :
    EqOn (s.orbit.frozen.linF s.orbit.g (s.labForce f)) (s.labForce (P f)) (s.orbit.lab univ) := by
  rintro _ ⟨x, hx, rfl⟩
  have hy : s.orbit.phi x ∈ s.orbit.lab univ := ⟨x, hx, rfl⟩
  have h := hs.solves.sol
  have ht := h.ok.temporal _ hy
  have hc := hs.chart_full
  have e := linF_pull ((hc.phi_reg x).lower le_top) (hc.phi_det le_top x).ne'
    ((h.reg.g _ hy).lower (by budget c [])) ht.lorentz.det (two (hs.lab_test hf) _)
    ((lab_aux hs _ ((hc.phi_tube (by norm_num)).mpr hx.1)).lower le_top)
    (jac_time ((hc.phi_reg x).diff le_top) s.orbit.phi_time) (normalizer_ne ht)
  rw [hs.pull_lab] at e
  have ef := (frozen hs hx.1 (two hf x)).symm.trans e
  refine (congrFun (hs.lab_pull _) _).symm.trans (pull_eval ?_)
  rw [hc.psi_phi]
  exact ef.symm

-- The trial field is zero around slot events.

lemma lab_flat (hf : Test s.clear f) (t) :
    s.labForce f =ᶠ[𝓝 (s.orbit.ray t)] 0 := by
  refine notMem_tsupport_iff_eventuallyEq.mp fun h => ?_
  obtain ⟨x, hx, e⟩ := (hs.lab_test hf).supp h
  have : x = X.cons t focus := hs.chart_full.homeo.injective e
  exact clear_nonfocus hx (by simp [this])

section
variable (hf : Test s.clear f) (hl : FitsBox s f)
include hf hl
local notation "F" => s.labForce (P f)

lemma compact_trial :
    s.orbit.Lin univ (.ofForce F) (s.labForce f, 0) := by
  have hh (x) : CAt ⊤ (s.labForce f) x := (hs.lab_test hf).smooth.contDiffAt
  refine ⟨⟨fun _ _ => contDiffAt_const, fun _ _ => (hh _).lower le_top⟩, ?_, ?_⟩
  · intro x hx
    exact (congrFun hl x).trans (lab_wave hs hf hx)
  intro t _
  rw [hs.host.linVelocity_zero (.of_eq ((hh _).lower le_top) (lab_flat hs hf t))]
  exact hasDerivAt_const _ _

omit hs hf hl [c.Ready] in
lemma trial_zero {I J : Set ℝ} (h : During J (s.labForce f)) (hz : ∀ t ∈ I, t ∉ J) :
    s.orbit.Same I (s.labForce f, 0) 0 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h _ (by rw [Play.phi_time]; exact hz _ hx.2)

lemma compact_ret : s.orbit.Same univ (s.orbit.ret F) (s.labForce f, 0) := by
  obtain ⟨a, ha⟩ := (hs.lab_transient hf).start
  refine hs.host.dynamics.ret_unique (hs.lab_transient (test hs hf)).toRetarded
    (compact_trial hs hf hl)
    ⟨a-1, trial_zero ha (fun t ht => not_le_of_gt
      (lt_of_le_of_lt ht (sub_lt_self a zero_lt_one)))⟩

lemma quiet_bass : s.bass (P f) = 0 := by
  obtain ⟨a, ha⟩ := (hs.lab_transient hf).stop
  exact hs.host.retU_zero_of_end (a := a) (hs.lab_transient (test hs hf))
    (((compact_ret hs hf hl).mono (subset_univ _)).trans (trial_zero ha fun _ ht =>
      not_le_of_gt (mem_Ioi.mp ht)))

lemma quiet_alto {R q} (hq : s.Query R q) :
    s.alto q (P f) = reading s.glass f q := by
  have h := Aerial.eulerian hq (hs.lab_transient (test hs hf)).toRetarded
  refine (h.congr ?_).eq.symm
  intro t ht
  exact (pull_eval ((compact_ret hs hf hl).g (Aerial.lab hq ht))).trans
    (congrFun (hs.pull_lab f) _)

end

omit hs [c.Ready] in
lemma mute_bass (hb : s.bass f = 0) (e : s.U →L[ℝ] ℝ) : e (s.bass f) = 0 := by
  rw [hb, map_zero]

omit hs [c.Ready] in
lemma mute_twilight (hb : s.bass f = 0) {q : Port} {η N} {n : Ici (N : ℤ)}
    (ha : s.alto (q.shift (n.val*s.L)) f = 0) : s.twilight η N n q f = 0 := by
  rw [twilight, treble_eq, ha, mute_bass hb, sub_self, mul_zero]

/-! ## The transpose defect -/

variable {A : Type} {V : Set Port} {T : A → Port → TenF → ℝ} {q : Port}

lemma sample_wave (hd : D ⊆ s.clear) (hv : IsOpen V) (h : ParamAction V s.clear T) :
    Sample V D (fun a q φ => T a q (P φ)) :=
  (Sample.of_param h hv).pre (fun hf => test hs (hf.mono hd)) add smul

lemma response (hl : s.Lobby R)
    (hd : D ⊆ s.clear) (ho : IsOpen D) (hv : IsOpen V) (h : Sample V D T)
    (hz : ∀ a q, q ∈ V → ∀ φ, Test D φ → FitsBox s φ → T a q φ = 0) :
    ∃ u, Response D (tube R) V T u := by
  refine assemble ho hv (fun C hc _ hb => ?_)
  obtain ⟨l, sl, e⟩ := sensors hs hl (hc.trans hd) hb
  exact mixer sl (h.restrict hc) (fun a q hq φ hf hquiet =>
    hz a q hq φ (hf.mono hc) (e φ hf hquiet))

variable (hl : s.Lobby R)
include hl

omit [c.Ready] in
public lemma inlet (hq : s.Inlet R q) : s.Query R q := ⟨hs, hl, hq⟩

variable (m : s.Listener)

public lemma venue : IsOpen {q | m.Allowed R q} := by
  cases m with
  | some _ => simp [Listener.Allowed]
  | none =>
    exact isOpen_iff_mem_nhds.mpr fun q hq =>
      (inlet hs hl (hq rfl)).near.mono fun _ h _ => h.inlet

public lemma action : ParamAction {q | m.Allowed R q} s.clear (fun _ : Unit => m.read) := by
  cases m with
  | some e => exact hs.bass_param e
  | none => exact alto_param (fun _ hq => inlet hs hl (hq rfl))

public lemma pw : PWOn m.family {q | m.Allowed R q} s.clear :=
  pw_packReg (action hs hl m) (venue hs hl m) isOpen_clear

open MeasureTheory in
public lemma tends {φ} (hq : m.Allowed R q) (hf : Test s.clear φ) :
    Tendsto (Weak.seq (∫ x, m.field q x ⬝ᵥ φ x)) atTop (𝓝 (m.read q φ)) :=
  tends_packReg (action hs hl m) (venue hs hl m) isOpen_clear () hq hf

public lemma past {q} (hq : s.Inlet R q) {t} (ht : t ≤ q.time) :
    Ray.Segment s.glass q.time t (s.aim q) s.clear :=
  (Door.pastRoute (inlet hs hl hq) ht).leg

lemma rayLine : RayLine univ {q | s.direct.Allowed R q} s.clear (fun _ => s.glass) id := by
  refine ⟨venue hs hl _, isOpen_clear, isOpen_univ, fun _ _ => trivial,
    (fun _ hx => (temporal_clear hx.2).smooth.comp _ contDiffAt_snd),
    (fun _ _ _ hx => (temporal_clear hx).temporal),
    (fun _ _ => contDiffAt_id),
    (fun _ hq => ⟨hl.clear hs (hq rfl).rad.le, (hq rfl).ne⟩),
    fun _ hq _ _ ht => past hs hl (hq rfl) ht⟩

lemma direct : Sample {q | s.direct.Allowed R q} s.clear (fun _ : Unit => s.direct.sound) := by
  have ha := Sample.of_param (rayLine hs hl).param (venue hs hl _)
  simp only [univ_inter] at ha
  exact ha

open MeasureTheory in
/-- The relay's full wave equation. -/
public lemma transpose :
    ∃ f : Port → TenF,
      COn ⊤ (Function.uncurry f) ({q | m.Allowed R q} ×ˢ s.clear) ∧
      ∀ q, m.Allowed R q →
        (∀ x ∈ tube R, f q x = 0) ∧
        ∀ φ, Test s.clear φ →
          m.read q (wave s.strings φ) = m.sound q φ + ∫ x, f q x ⬝ᵥ φ x := by
  have obs : Sample {q | m.Allowed R q} s.clear (fun _ : Unit => m.sound) := by
    cases m with
    | some _ => exact Sample.zero
    | none => exact direct hs hl
  have hz : ∀ q, m.Allowed R q → ∀ φ, Test s.clear φ → FitsBox s φ →
      m.read q (P φ) = m.sound q φ := by
    intro q hq φ hf hb
    cases m with
    | some e => exact mute_bass (quiet_bass hs hf hb) e
    | none => exact quiet_alto hs hf hb (inlet hs hl (hq rfl))
  obtain ⟨u, hu⟩ := response hs hl Subset.rfl isOpen_clear (venue hs hl m)
    ((sample_wave hs Subset.rfl (venue hs hl _) (action hs hl m)).sub obs)
    (fun _ q hq _ hf hb => sub_eq_zero.mpr (hz q hq _ hf hb))
  refine ⟨u (), hu.uniform.smooth (), ?_⟩
  exact fun q hq => ⟨
    (fun x hx => hu.van () q hq x ⟨hl.clear hs hx, hx⟩),
    fun φ hf => sub_eq_iff_eq_add'.mp (hu.output () q hq φ hf)⟩

public theorem strung :
    ∃ f, Strung univ {q | s.direct.Allowed R q} s.clear (fun _ => s.glass) id
      s.direct.read (fun _ => s.strings) f := by
  obtain ⟨f, hf, e⟩ := transpose hs hl s.direct
  refine ⟨f, rayLine hs hl, (fun _ hx => (coeff hs _ hx.2).comp _ contDiffAt_snd),
    (fun _ _ x _ => principal x), hf, action hs hl _, ?_⟩
  intro q hq φ hφ
  rw [univ_inter]
  exact (e q hq).2 φ hφ

/-! ## Patches -/

/-- Wave equation has smooth RHS on region D (no ray source), uniformly
in a family. Enables local propagation via `Plain`. -/
@[expose] public def Bare (s : Station c) (V : Set Port) (D : Set Pt) (T : A → Port → TenF → ℝ) :=
  ∃ f, Plain V s.clear D s.glass T s.strings f

theorem bare (hd : D ⊆ s.clear) (ho : IsOpen D) (hv : IsOpen V) (h : ParamAction V s.clear T)
    (hz : ∀ a q, q ∈ V → ∀ φ, Test D φ → FitsBox s φ → T a q (P φ) = 0) :
    Bare s V D T := by
  obtain ⟨u, hu⟩ := response hs hl hd ho hv (sample_wave hs hd hv h) hz
  exact ⟨u, hv, isOpen_clear, h, hd, ho, fun _ hx => temporal_clear (hd hx),
    (fun _ hx => coeff hs _ (hd hx)), fun x _ => principal x,
    (fun _ hq _ hx => ⟨_, (hv.prod ho).mem_nhds ⟨hq, hx⟩, hu.uniform⟩),
    fun q hq a => hu.output a q hq⟩

public theorem bare_bass (e : s.U →L[ℝ] ℝ) :
    Bare s univ s.clear (fun (_ : Unit) _ f => e (s.bass f)) := by
  refine bare hs hl Subset.rfl isOpen_clear isOpen_univ (hs.bass_param e) ?_
  intro _ _ _ _ hf hbox
  exact mute_bass (quiet_bass hs hf hbox) e

@[expose] public def Far (s : Station c) (D : Set Pt) (q : Port) :=
  ∀ t ≤ q.time, q.hit s.glass t ∉ D

omit hl in
lemma far_alto (hd : D ⊆ s.clear) {q} (hq : s.Query R q) (hf : Far s D q)
    {φ} (hφ : Test D φ) (hbox : FitsBox s φ) : s.alto q (P φ) = 0 := by
  rw [quiet_alto hs (hφ.mono hd) hbox hq]
  exact (Heard.zero.congr fun t ht =>
    (not_not.mp fun h => hf t ht (hφ.mem h)).symm).eq

public lemma bare_alto (hd : D ⊆ s.clear) (ho : IsOpen D)
    (hv : IsOpen V) (hq : ∀ q ∈ V, s.Query R q)
    (hf : ∀ q ∈ V, Far s D q) :
    Bare s V D (fun _ : Unit => s.alto) :=
  bare hs hl hd ho hv (alto_param hq)
    (fun _ q h _ => far_alto hs hd (hq q h) (hf q h))

public theorem bare_twilight {W η} (hfad : s.Fading W R η) (he : 0 < η) (N)
    (hd : D ⊆ s.clear) (ho : IsOpen D)
    (hv : IsOpen V) (hq : ∀ q ∈ V, s.Query R q)
    (hf : ∀ q ∈ V, ∀ n : ℤ, N ≤ n → Far s D (q.shift (n*s.L))) :
    Bare s V D (s.twilight η N) := by
  refine bare hs hl hd ho hv (twilight_param hq hfad he N) ?_
  intro n q h φ hφ hbox
  exact mute_twilight (quiet_bass hs (hφ.mono hd) hbox)
    (far_alto hs hd ((hq q h).echo _) (hf q h n n.2) hφ hbox)

/-! ## Retarded support

Strictly outside the horizon the functionals vanish (even if computed on
tests reaching into low-regularity regions). Same in the future for direct voice.
In particular there's local eventual vanishing of the representative sequences
(smooth in the clear domain).
-/

variable {φ : TenF} {x : Pt}

section
omit hl

@[expose] public def Dead (T : A → Port → TenF → ℝ) (q : Port) (x : Pt) :=
  ∃ N ∈ 𝓝 x, ∀ᶠ q' in 𝓝 q, ∀ a φ, Test N φ → T a q' φ = 0

omit hs [c.Ready] in
public lemma Dead.zero (h : Dead T q x) (a) :
    ∀ᶠ z : Pt × ℕ in 𝓝 x ×ˢ atTop, Weak.seq (packReg D T a (q, z.1)) z.2 = 0 := by
  obtain ⟨N, hn, hz⟩ := h
  have h : Tendsto (fun z : Pt × ℕ => ((q, z.1), z.2)) (𝓝 x ×ˢ atTop) (𝓝 (q, x) ×ˢ atTop) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMap tendsto_id
  exact (h.eventually (zero_packReg (D := D) hn (hz.mono fun _ hz a φ hf =>
    hz a φ (hf.mono inter_subset_left)))).mono fun _ hh => hh a

lemma lab_outer (hf : Test {y | 0 < s.airGap y} φ) (y) (hy : gap (s.H .inner) y < 0) :
    s.labForce φ y = 0 := by
  refine pull_zero (not_not.mp fun e => hy.not_ge ?_)
  simpa [airGap, hs.chart_full.phi_psi] using (show 0 < s.airGap _ from hf.mem e).le

lemma bass_outer (hf : Test {y | 0 < s.airGap y} φ) : s.bass φ = 0 :=
  hs.retU_zero (hs.lab_transient hf) (lab_outer hs hf)

lemma alto_outer (hf : Test {y | 0 < s.airGap y} φ) (hq : s.Query R q) : s.alto q φ = 0 := by
  have h := (hs.lab_transient hf).toRetarded
  have e := (hs.ret_zero h (t := q.time) (fun y _ => lab_outer hs hf y)).2
  refine (Aerial.eulerian hq h).eq.symm.trans ?_
  refine (Heard.zero.congr fun t ht => Eq.symm (pull_zero ?_)).eq
  exact e _ (by rw [Play.phi_time]; exact ht) (hq.inside ht).le

public lemma dead_bass (e : s.U →L[ℝ] ℝ) (hx : 0 < s.airGap x) :
    Dead (fun (_ : Unit) _ f => e (s.bass f)) q x :=
  ⟨_, hs.airGap_outer_open.mem_nhds hx, .of_forall fun _ _ _ hf =>
    mute_bass (bass_outer hs hf) e⟩

lemma dead_alto (hq : s.Query R q) (hx : 0 < s.airGap x ∨ q.time < x 0) :
    Dead (fun _ : Unit => s.alto) q x := by
  rcases hx with hx | hx
  · exact ⟨_, hs.airGap_outer_open.mem_nhds hx, hq.near.mono fun _ h _ _ hf => alto_outer hs hf h⟩
  obtain ⟨t, ht, ht'⟩ := exists_between hx
  refine ⟨_, (continuous_apply 0).continuousAt (lt_mem_nhds ht'), ?_⟩
  have c : ContinuousAt Port.time q := by unfold Port.time; fun_prop
  filter_upwards [hq.near, c.eventually (gt_mem_nhds ht)] with p h hp
  intro _ f hf
  refine h.ret_start (hs.lab_transient hf).toRetarded hp.le (lab_during ?_)
  exact fun y hy => not_not.mp fun e => hy (show t < y 0 from hf.mem e).le

public lemma dead_twilight (hq : s.Query R q) (hx : 0 < s.airGap x) (η N) :
    Dead (s.twilight η N) q x := by
  refine ⟨_, hs.airGap_outer_open.mem_nhds hx, hq.near.mono fun _ h n _ hf => ?_⟩
  exact mute_twilight (bass_outer hs hf) (alto_outer hs hf (h.echo _))

end

public lemma dead (hq : m.Allowed R q) (hx : 0 < s.airGap x ∨ m = none ∧ q.time < x 0) :
    Dead (fun _ : Unit => m.read) q x := by
  cases m with
  | some e =>
    exact dead_bass hs e (hx.resolve_right (by simp))
  | none =>
    exact dead_alto hs (inlet hs hl (hq rfl)) (hx.imp_right And.right)

public lemma zero (hq : m.Allowed R q) (hx : 0 < s.airGap x ∨ m = none ∧ q.time < x 0) :
    ∀ᶠ z : Pt × ℕ in 𝓝 x ×ˢ atTop, Weak.seq (m.field q z.1) z.2 = 0 :=
  (dead hs hl m hq hx).zero ()

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console
