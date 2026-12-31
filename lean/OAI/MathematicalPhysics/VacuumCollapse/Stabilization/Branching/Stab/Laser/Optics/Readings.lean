module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.TransitionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Siren
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Path
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

open scoped Names

open_stabilization_methods

/-!
# Readings of optical meters on parameter arcs

We take rise limits using the meter secant theory. The fields input to
one meter need not have any regularity outside its footprint; periods
are requested in both the fields and the velocity choices if needed
by the meter. This lets us use wave data still involving a high-frequency
component for some readings, and work with modified fields for others.
Also, on arcs moving at the slow rate, we can monitor the rescaled
derivative at varying points in the path disk; this uses neither second
parameter derivative bounds nor convergence of the direction of the
tilt mapping all at once. Cf. Ho, particularly Ho2, Ho4; Xo2.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg Ha SmoothBranching.Ultra Branching.Stab.MR SmoothBranching.Stab.MR
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

abbrev WireField := Ground (Ten ℝ)

variable {K : Type} {n : ℕ} {U : Set (V 4)} {P : ℝ} {A : Set K}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Local field path requirements for a periodic reading; set the period
to zero to do without periodicity. -/
structure FieldJet (n : ℕ) (U : Set (V 4)) (P : ℝ) (T : Set X)
    (u : X → WireField) (du : X → X → WireField) : Prop where
  sound {p x} : p ∈ T → x ∈ U →
    LocalJet n (fun q => (u q).uncurry) (fun q v => (du q v).uncurry) p x
  periodic {p} : p ∈ T → Function.Periodic (u p) P
  vel {p} : p ∈ T → ∀ v, Function.Periodic (du p v) P

def KeyJets (A : Set K) (T : Set X) (z : X → K → ℝ) (dz : X → X → K → ℝ) : Prop :=
  ∀ a ∈ A, Jets .ofNorm T (fun p => z p a) (fun p v => dz p v a)

variable {T : Set X} {u : X → WireField} {du : X → X → WireField}
  {z : X → K → ℝ} {dz : X → X → K → ℝ} {p : X}

lemma FieldJet.clean (h : FieldJet n U P T u du) (hp : p ∈ T) :
    Clean n U (u p) :=
  fun _ hx => (h.sound hp hx).cont.contDiffAt

lemma FieldJet.vel_clean (h : FieldJet n U P T u du) (hp : p ∈ T) (v : X) :
    Clean n U (du p v) :=
  fun _ hx => ((h.sound hp hx).slope v).contDiffAt

lemma FieldJet.weaken {m W S} (h : FieldJet n U P T u du)
    (hm : m ≤ n) (hW : W ⊆ U) (hS : S ⊆ T) : FieldJet m W P S u du where
  sound hp hx := (h.sound (hS hp) (hW hx)).of_le (by exact_mod_cast hm)
  periodic hp := h.periodic (hS hp)
  vel hp := h.vel (hS hp)

lemma FieldJet.no_period (h : FieldJet n U P T u du) :
    FieldJet n U 0 T u du :=
  ⟨h.sound, fun _ => zero_period _, fun _ _ => zero_period _⟩

lemma keyJets_empty : KeyJets ∅ T z dz :=
  fun _ h => h.elim

structure Dial (K : Type) where
  n : ℕ
  U : Set (V 4)
  P : ℝ
  A : Set K
  F : Met → (K → ℝ) → ℝ

namespace Dial

variable (d : Dial K)

def reading (g : WireField) (k : K → ℝ) : ℝ := d.F (met g) k

def velocity (g : WireField) (k : K → ℝ) (v : WireField) (l : K → ℝ) : ℝ :=
  tangent d.F (met g) k (dmet g v) l

def Works (g : WireField) (k : K → ℝ) : Prop :=
  Stable d.n d.U d.P d.A d.F (met g) k uf (fun _ => d.F)

lemma read_jets (ho : IsOpen T)
    (hu : FieldJet d.n d.U d.P T u du)
    (hz : KeyJets d.A T z dz)
    (hw : ∀ p ∈ T, d.Works (u p) (z p)) :
    Jets .ofNorm T
      (fun p => d.reading (u p) (z p))
      (fun p v => d.velocity (u p) (z p) (du p v) (dz p v)) := by
  have prepare {p : X} (hp : p ∈ T) {q : Hy X} (hq : Near (𝓝 p) q) :
      Approach d.n d.U uf (fun _ => u q) (u p) ∧
        AtKeys d.A uf (fun _ => z q) (z p) ∧
          Ev (Function.Periodic (u q) d.P) :=
    ⟨fun _ hx => (hu.sound hp hx).cont.reindex hq.tendsto,
      fun _ ha => ((hz _ ha).continuousAt _ hp).tendsto.comp hq.tendsto,
      (hq.ev (ho.eventually_mem hp)).mono fun h => hu.periodic h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun _ _ => ⟨_, le_rfl⟩
  · exact fun _ _ _ => ⟨_, le_rfl⟩
  · intro p hp
    refine tendsto_ofNorm.mpr (tendsto_iff_near.mpr fun q hq => ?_)
    obtain ⟨ha, hb, hc⟩ := prepare hp hq
    exact Stable.tendsto (hw _ hp) (ha.moving (hu.periodic hp) hc) hb

  intro p hp v
  refine tendsto_ofNorm.mpr (tendsto_iff_near.mpr fun s hs => ?_)
  have hf : Near (𝓝 p) s.1 := hs.tendsto.fst_nhds
  obtain ⟨ha, hb, hc⟩ := prepare hp hf

  have fg {v' : Hy WireField}
      (he : Ev (rise (fun p => (u p).uncurry) (fun p v => (du p v).uncurry) s = v'.uncurry)) :
      Approach d.n d.U uf @v' (du p v) :=
    fun _ hx => (((hu.sound hp hx).slope v).reindex hs.tendsto).congr
      ((tendsto_fst.eventually he).mono fun _ h => congrFun h _) .rfl
  have bg {v' : Hy (K → ℝ)}
      (he : Ev (∀ a, rise (fun p => z p a) (fun p v => dz p v a) s = v' a)) :
      AtKeys d.A uf @v' (dz p v) :=
    fun _ h => (((hz _ h).rise_tendsto p hp v).comp hs.tendsto).congr' (he.mono fun h => h _)
  by_cases h : Ev (s.2.2 = 0)
  · have hud := fg (v' := du s.1 s.2.1) (h.mono fun h => ite_eq_left h)
    have hzd := bg (v' := dz s.1 s.2.1) (h.mono fun h _ => ite_eq_left h)
    refine (Stable.decoded_tangent (hw _ hp) ha hb hud hzd (hu.periodic hp)
      (hu.vel hp _) hc ?_).congr' (h.mono fun h => (ite_eq_left h).symm)
    exact (hf.ev (ho.eventually_mem hp)).mono fun h => hu.vel h _
  · have hn := ev_not.mpr h
    obtain ⟨ha', hb', hc'⟩ := prepare hp ((tip_tendsto p v).comp hs.tendsto)
    refine (Stable.decoded_secant (c := fun _ => s.2.2⁻¹)
      (v := du p v) (d := dz p v) (hw _ hp) ha hb ha' hb' (fg ?_) (bg ?_)
      (hu.periodic hp) (hu.vel hp _) hc hc').congr' (hn.mono fun h => (ite_eq_right h).symm)
    · exact hn.mono fun h => ite_eq_right h
    · exact hn.mono fun h _ => ite_eq_right h

variable {d}

lemma velocity_smul {g v : WireField} {k : K → ℝ}
    (hw : d.Works g k)
    (hg : Clean d.n d.U g) (hp : Function.Periodic g d.P)
    (hv : Clean d.n d.U v) (hp' : Function.Periodic v d.P)
    (a : ℝ) (l : K → ℝ) :
    d.velocity g k (a • v) (a • l) = a • d.velocity g k v l := by
  simpa only [zero_smul, add_zero] using! Stable.decoded_linear hw hg hv hv hp hp' hp' l l a 0

variable (d)

structure Live (g : WireField) (k : K → ℝ) : Prop where
  clean : Clean d.n d.U g
  per : Function.Periodic g d.P
  works : d.Works g k

structure Moving (g : WireField) (k : K → ℝ)
    (g' : Hy WireField) (k' : Hy (K → ℝ)) : Prop where
  now : Ev (d.Live g' k')
  base : d.Live g k
  approach : Approach d.n d.U uf @g' g
  keys : AtKeys d.A uf @k' k

end Dial

/-- Criterion for an individual output to play its part in a `Siren`. -/
structure Tone (r : ℝ) (pr : X → ℝ)
    (f : Hy (X → ℝ)) (df : Hy (X → X → ℝ)) : Prop where
  jets : Ev (Jets .ofNorm (Metric.ball 0 r) f df)
  origin : Ev (f 0 = 0)
  echo {p v : Hy X} : Ev (‖p‖ < r) → ‖v‖ ≲ 1 →
    Near (𝓝 0) (pulse.σ⁻¹ • df p v - pr v)

section

variable {r : ℝ} {pr : X → ℝ} {d : Dial K}
    {u : Hy (X → WireField)} {du : Hy (X → X → WireField)}
    {z : Hy (X → K → ℝ)} {dz : Hy (X → X → K → ℝ)}
    {g : WireField} {k : K → ℝ}

/-- Tone via proxy at each input/direction. The jets and measurement
point are actual. Only the dial reading the (scaled) velocity is
required to be matched by slow data. -/
theorem Dial.tone_proxy
    (hu : Ev (FieldJet d.n d.U d.P (Metric.ball 0 r) u du))
    (hz : Ev (KeyJets d.A (Metric.ball 0 r) z dz))
    (hr : Ev (d.reading (u 0) (z 0) = 0))
    (hl : ∀ p : Hy X, Ev (‖p‖ < r) → Ev (d.Live (u p) (z p)))
    (ha : ∀ p v : Hy X, Ev (‖p‖ < r) → ‖v‖ ≲ 1 →
      d.Live g k ∧ AtKeys d.A uf (fun _ => z p) k ∧
      ∃ a l, Function.Periodic a d.P ∧
        AtKeys d.A uf (fun _ => pulse.σ⁻¹ • dz p v) l ∧
        Near (𝓝 (d.velocity g k a l)) (pr v) ∧
        ∃ t y : Hy WireField,
          Approach d.n d.U uf @t g ∧
          Approach d.n d.U uf @y a ∧
          Ev (Function.Periodic t d.P) ∧
          Ev (Function.Periodic y d.P) ∧
          Ev (d.velocity (u p) (z p) (pulse.σ⁻¹ • du p v) (pulse.σ⁻¹ • dz p v)
            = d.velocity t (z p) y (pulse.σ⁻¹ • dz p v))) :
    Tone r pr
      (fun p => d.reading (u p) (z p))
      (fun p v => d.velocity (u p) (z p) (du p v) (dz p v)) where
  jets := by
    have hw : Ev (∀ p ∈ Metric.ball 0 r, d.Works (u p) (z p)) := ev_forall.mpr fun p =>
      ev_imp.mpr fun hp => (hl _ (by simpa using hp)).mono fun h => h.works
    filter_upwards [hu, hz, hw] with _ hu hz hw
    exact d.read_jets Metric.isOpen_ball hu hz hw
  origin := hr
  echo {p v} hp hv := by
    obtain ⟨hb, hk, a, l, hpa, hdl, hh, t, y, ht, hy, hpt, hpy, he⟩ := ha p v hp hv
    have hp' : Ev (p ∈ Metric.ball 0 r) := by simpa
    have h : Near (𝓝 (d.velocity g k a l))
        (pulse.σ⁻¹ • d.velocity (u p) (z p) (du p v) (dz p v)) := by
      refine (Stable.decoded_tangent hb.works ht hk hy hdl hb.per hpa hpt hpy).congr' ?_
      filter_upwards [hp', hl _ hp, hu, he] with i hp hm hu he
      exact he.symm.trans (Dial.velocity_smul hm.works hm.clean hm.per
        (hu.vel_clean hp _) (hu.vel hp _) _ _)
    simpa only [sub_self] using h.sub hh

/-- Simpler case (proxy is actual). -/
theorem Dial.tone
    (hu : Ev (FieldJet d.n d.U d.P (Metric.ball 0 r) u du))
    (hz : Ev (KeyJets d.A (Metric.ball 0 r) z dz))
    (hr : Ev (d.reading (u 0) (z 0) = 0))
    (hm : ∀ p : Hy X, Ev (‖p‖ < r) → d.Moving g k (u p) (z p))
    (ha : ∀ p v : Hy X, Ev (‖p‖ < r) → ‖v‖ ≲ 1 →
      ∃ a l, Function.Periodic a d.P ∧
        Approach d.n d.U uf (fun _ => pulse.σ⁻¹ • du p v) a ∧
        AtKeys d.A uf (fun _ => pulse.σ⁻¹ • dz p v) l ∧
        Near (𝓝 (d.velocity g k a l)) (pr v)) :
    Tone r pr
      (fun p => d.reading (u p) (z p))
      (fun p v => d.velocity (u p) (z p) (du p v) (dz p v)) := by
  refine Dial.tone_proxy (g := g) (k := k) hu hz hr (fun p hp => (hm p hp).now) ?_
  intro p v hp hv
  have m := hm p hp
  obtain ⟨a, l, hpa, ha, hl, hh⟩ := ha p v hp hv
  refine ⟨m.base, m.keys, a, l, hpa, hl, hh, u p, pulse.σ⁻¹ • du p v,
    m.approach, ha, m.now.mono fun h => h.per, ?_, .of_forall rfl⟩
  filter_upwards [hu, hp] with _ hu hp y
  exact congrArg (pulse.σ⁻¹ • ·) (hu.vel (by simpa) v y)

end

namespace Tone
open scoped SmoothBranching.Ultra.Grow

private lemma jet_vector {f : X → V n} {df : X → X → V n}
    (h : ∀ i, Jets .ofNorm T (fun p => f p i) (fun p v => df p v i)) :
    Jets .ofNorm T f df where
  mem _ _ := ⟨_, le_rfl⟩
  mem' _ _ _ := ⟨_, le_rfl⟩
  cont p hp := tendsto_ofNorm.mpr (tendsto_pi_nhds.mpr fun i => (h i).continuousAt p hp)
  slope p hp v := by
    refine tendsto_ofNorm.mpr (tendsto_pi_nhds.mpr fun i =>
      ((h i).rise_tendsto p hp v).congr fun s => ?_)
    by_cases hs : s.2.2 = 0 <;> simp [rise, hs]

theorem chorus [Keys] {e : Cal.Env} {r : ℝ} {pr : Cue e → V n}
    {f : Hy (Cue e → V n)} {df : Hy (Cue e → Cue e → V n)}
    (h : ∀ i, Tone r (fun p => pr p i) (fun p => f p i) (fun p v => df p v i)) :
    Siren r pr f df where
  jets := by
    have hh : Ev (∀ i, Jets .ofNorm (Metric.ball 0 r) (fun p => f p i) (fun p v => df p v i)) :=
      eventually_all.mpr fun i => (h i).jets
    exact hh.mono fun h => jet_vector h
  origin := by
    have hh : Ev (∀ i, f 0 i = 0) := eventually_all.mpr fun i => (h i).origin
    exact hh.mono fun h => funext h
  slope p v hp hv := by
    have hn : Near (𝓝 0) (pulse.σ⁻¹ • df p v - pr v) :=
      tendsto_pi_nhds.mpr fun i => (h i).echo hp hv
    have hb : ‖pulse.σ⁻¹ • df p v - pr v‖ ≺ 1 := by
      simpa using near_nhds_iff.mp hn
    have he : Ev (‖df p v - pulse.σ • pr v‖ =
        pulse.σ * ‖pulse.σ⁻¹ • df p v - pr v‖) :=
      pulse.σ_pos.mono fun h => by
        simpa [smul_sub, smul_inv_smul₀ h.ne', Real.norm_eq_abs, abs_of_pos h]
          using norm_smul pulse.σ (pulse.σ⁻¹ • df p v - pr v)
    ugrow [he, hb, pulse.σ_pos]

end Tone

/-! ### Bridge detunings -/

def detDial (r : Gear.Rack) (a : r.nodes) : Dial Unit where
  n := 100
  U := r.keep
  P := 0
  A := ∅
  F g _ := r.detune g a

variable {r : Gear.Rack} {g : WireField}

lemma live_det (h : Licensed r g) (a : r.nodes) :
    (detDial r a).Live g 0 :=
  ⟨h.clean, zero_period _, h.stable a⟩

lemma moving_det {g' : Hy WireField} (h : Licensed r g)
    (hg : Approach 100 r.keep uf @g' g) (a : r.nodes) :
    (detDial r a).Moving g 0 g' 0 :=
  ⟨(h.persists hg).mono fun _ h => live_det h a, live_det h a, hg, atKeys_const⟩

/-- Detuning on a moving arc. -/
lemma detuneJets (ho : IsOpen T)
    (hu : FieldJet 100 r.keep 0 T u du)
    (hw : ∀ p ∈ T, Licensed r (u p)) (a : r.nodes) :
    Jets .ofNorm T (fun p => readD r (u p) a) (fun p v => diffD r (u p) (du p v) a) :=
  (detDial r a).read_jets (z := 0) (dz := 0)
    ho hu keyJets_empty (fun _ hp => (live_det (hw _ hp) a).works)

/-! ### East dials -/

def eastDial (d : EastDevice) (n : ℕ) (i : ℕ) : Dial Hb.Knob where
  n := n
  U := eastWindow
  P := 0
  A := d.keys
  F g z := d.val g z i

lemma live_east {d : EastDevice} {z : Hb.Knob → ℝ}
    (h : d.Works n) (hn : 2 ≤ n) (hl : d.Live (met g) z)
    (hc : Clean n eastWindow g) (hs : ∀ x ∈ eastWindow, Sliced (met g x))
    {i} (hi : i ∈ d.rows) :
    (eastDial d n i).Live g z :=
  ⟨hc, zero_period _, h.stable hn hl (hc.met_form (zero_period _)) hs hi⟩

/-! ### Mark rows -/

open SmoothBranching.Hb

/-- Acceptance and regularity for Hb readings, with slip and tilt zero. -/
structure Colored (j : Job) (k : MarkKit) (U : Set (V 4)) (g : WireField)
    (z : Knob → ℝ) : Prop where
  works : k.Works j 1
  accepts : k.Accepts j U (met g) z 0
  periodic : Function.Periodic g j.P
  clean : Clean (1 + j.loss) (interior U) g
  sliced : ∀ x ∈ interior U, Sliced (met g x)

def colorDial (j : Job) (k : MarkKit) (U : Set (V 4)) (r : Row) : Dial Knob where
  n := 1 + j.loss
  U := interior U
  P := j.P
  A := j.keys
  F g z := k.eval j g z 0 0 r

namespace Colored

section
variable {j : Job} {k : MarkKit} {z : Knob → ℝ} (h : Colored j k U g z)
include h

lemma live [MarkAPI] {r} (hr : r ∈ j.rows) :
    (colorDial j k U r).Live g z :=
  ⟨h.clean, h.periodic, eval_stable_const h.works le_rfl h.accepts
    (h.clean.met_form h.periodic) h.sliced 0 hr⟩

variable {g' : Hy WireField} {z' : Hy (Knob → ℝ)}

lemma tendsMetric
    (hg : Approach (1 + j.loss) (interior U) uf @g' g)
    (hp : Ev (Function.Periodic g' j.P)) :
    TendsMetric j j.loss (interior U) uf (fun _ => met g') (met g) :=
  (hg.moving h.periodic hp).tendsMetric (by unfold Job.loss; omega) h.sliced (by omega)

lemma regular {x} (hx : x ∈ interior U) : Regular (met g) x :=
  (h.tendsMetric h.clean.approach (.of_forall h.periodic)).base x hx

lemma metricOn {m} (hm : m ≤ 1 + j.loss) :
    MetricOn m (interior U) (met g) :=
  fun _ hx => ⟨h.regular hx, ((h.clean.of_le hm).met_form h.periodic).cd _ hx⟩

lemma persists [MarkAPI]
    (hg : Approach (1 + j.loss) (interior U) uf @g' g)
    (hz : TendsKnobs j uf @z' z)
    (hp : Ev (Function.Periodic g' j.P))
    (hc : Ev (Clean (1 + j.loss) (interior U) g'))
    (hs : Ev (∀ x ∈ interior U, Sliced (met g' x))) :
    Ev (Colored j k U g' z') := by
  have ha := MarkAPI.eventually_accepts (u := fun _ => 0)
    h.works h.accepts (h.tendsMetric hg hp) hz
    (fun _ _ => ⟨tendsto_const_nhds, .of_forall fun _ => le_rfl⟩)
  filter_upwards [ha, hp, hc, hs] with _ ha hp hc hs using ⟨h.works, ha, hp, hc, hs⟩

lemma moving [MarkAPI]
    (hg : Approach (1 + j.loss) (interior U) uf @g' g)
    (hz : TendsKnobs j uf @z' z)
    (hn : Ev (Colored j k U g' z')) {r} (hr : r ∈ j.rows) :
    (colorDial j k U r).Moving g z g' z' :=
  ⟨hn.mono fun h => h.live hr, h.live hr, hg, hz⟩

end

end Colored

def rack (j : Job) (k : MarkKit) : Gear.Rack := ⟨j.c.nodes, k.setting⟩

section
variable {j : Job} {k : MarkKit} {z : Knob → ℝ}

lemma Colored.keep (h : Colored j k U g z) : (rack j k).keep ⊆ interior U :=
  iUnion₂_subset h.accepts.bridges.keep

lemma Colored.licensed (h : Colored j k U g z) : Licensed (rack j k) g where
  works i hi := ⟨_, _, by omega, h.works.setting _ hi⟩
  pass := h.accepts.bridges.pass
  sliced _ hx := h.sliced _ (h.keep hx)
  clean := (h.clean.of_le (by unfold Hb.Job.loss; omega)).mono h.keep

end

/-! ### Detuning locality

Transfers not requiring any matching on the full footprint, just on a
neighborhood of the bridge keeper set. -/

def Agree (U : Set (V 4)) (g g' : WireField) : Prop :=
  EqOn g.uncurry g'.uncurry (interior U)

namespace Agree
open SmoothBranching.Extensions

variable {g' v v' : WireField}

lemma metEq (h : Agree U g g') : EqOn (met g) (met g') (interior U) :=
  fun _ hx => congrArg _ (h hx)

lemma dmetEq (h : Agree U g g') (hv : Agree U v v') :
    EqOn (dmet g v) (dmet g' v') (interior U) := by
  intro x hx
  rw [dmet_apply, dmet_apply, h hx, hv hx]

private lemma detEq (h : Licensed r g) (hu : r.keep ⊆ interior U)
    (a : r.nodes) {f f' : Met} (he : EqOn f f' (interior U)) (hp : (r.slot a).pass f) :
    r.detune f a = r.detune f' a := by
  obtain ⟨_, _, -, hw⟩ := h.works a a.2
  exact congrArg (fun c : Cell => c.chart.d)
    (hw.localized hp (fun _ hx => he.eventuallyEq_of_mem (isOpen_interior.mem_nhds
      (hu (mem_iUnion₂.mpr ⟨_, a.2, hx⟩))))).2

lemma read (he : Agree U g g') (h : Licensed r g) (hu : r.keep ⊆ interior U) :
    readD r g = readD r g' :=
  funext fun a => detEq h hu a he.metEq (h.pass _ a.2)

private lemma pass_line (h : Licensed r g) (hv : Clean 100 r.keep v) (a : r.nodes) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (r.slot a).pass (met g + t • dmet g v) := by
  let f (t : ℝ) := met g + t • dmet g v
  have h0 : f 0 = met g := by simp [f]
  refine (tendsto_id.prodMk tendsto_id).eventually
    (Licensed.plot h a (gi := fun _ => f) h0 ?_).1
  intro x hx
  have hc := (h.clean.met_form (zero_period _)).cd x hx
  have hd := (h.clean.dmet_form hv (zero_period _) (zero_period _)).cd x hx
  have hcd : ContDiffAt ℝ (100 : ℕ) (Function.uncurry f) (0, x) :=
    (hc.comp ((0:ℝ), x) contDiffAt_snd).add (contDiffAt_fst.smul (hd.comp ((0:ℝ), x) contDiffAt_snd))
  have hs (t x) : (f t x).IsSymm :=
    (symm_met _ _).add ((symm_dmet g v x).smul t)
  exact plotAt_of_symm hcd.tendsCAt (by norm_num)
    (show Sliced (f 0 x) from h0.symm ▸ h.sliced x hx)
    (.of_forall fun _ => hs ..) (.of_forall fun _ => hs ..)

lemma diff (he : Agree U g g') (hd : Agree U v v') (h : Licensed r g)
    (hu : r.keep ⊆ interior U) (hv : Clean 100 r.keep v) :
    diffD r g v = diffD r g' v' := by
  funext a
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [pass_line h hv a] with t ht
  apply detEq h hu a _ ht
  intro x hx
  change met g x + t • dmet g v x = met g' x + t • dmet g' v' x
  rw [he.metEq hx, he.dmetEq hd hx]

lemma refl : Agree U g g := fun _ _ => rfl

end Agree

/-! ### Detuning range -/

/-- Submersion using ambient field velocities (not claimed to satisfy
any equation), sufficient for the kit transitions. -/
def DetRank (n : ℕ) (P : ℝ) (r : Gear.Rack) (g : WireField) : Prop :=
  ∀ b, ∃ v, Clean n univ v ∧ Function.Periodic v P ∧ diffD r g v = b

lemma DetRank.persists (h : DetRank n P r g) (hn : 100 ≤ n) (hg : Licensed r g)
    {g' : Hy WireField} (ha : Approach 100 r.keep uf @g' g) :
    Ev (DetRank n P r g') := by
  have clean {v : WireField} (hv : Clean n univ v) : Clean 100 r.keep v :=
    (hv.of_le hn).mono (subset_univ _)
  let b := Module.finBasis ℝ (r.nodes → ℝ)
  choose v hc hp hd using fun i => h (b i)
  have ht : Near (𝓝 ⇑b) (fun i => diffD r g' (v i)) :=
    tendsto_pi_nhds.mpr fun i => hd i ▸ hg.tendsto_diff ha (clean (hc i)).approach
  have hi := ht.ev (isOpen_setOfPred_linearIndependent.eventually_mem b.linearIndependent)
  filter_upwards [hi, hg.persists ha] with _ hi hl y
  have ym : y ∈ Submodule.span ℝ (range (fun i => diffD r g' (v i))) := by
    rw [LinearIndependent.span_eq_top_of_card_eq_finrank' hi (Fintype.card_fin _)]
    exact Submodule.mem_top
  induction ym using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨_, hc i, hp i, rfl⟩
  | zero =>
    exact ⟨0, clean_zero, fun _ => rfl,
      by simpa only [zero_smul, add_zero] using hl.linear clean_zero clean_zero 0 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, hp, rfl⟩ := hx
    obtain ⟨w, hw, hq, rfl⟩ := hy
    exact ⟨v + w, hv.add hw, hp.add hq,
      by simpa only [one_smul] using hl.linear (clean hv) (clean hw) 1 1⟩
  | smul a x _ hx =>
    obtain ⟨v, hv, hp, rfl⟩ := hx
    exact ⟨a • v, hv.smul a, fun t => congrArg (a • ·) (hp t),
      by simpa only [zero_smul, add_zero] using hl.linear (clean hv) clean_zero a 0⟩

/-! ### Footprint switch for a mounted color kit

Once the mark readings are imposed on the slowly varying field,
there is again a program. At this point we will narrow the kit as
needed (and use the narrow kit on actual fields). We preserve the
detuning differential there, independently of narrowness. And
we have the transition property on the other mark rows, using
arbitrary velocities known to agree on the narrow footprint and with
vanishing detuning variation. -/

section

variable {j : Job} {k : MarkKit} {v : WireField} {z : Knob → ℝ}

lemma Colored.variation (h : Colored j k U g z)
    (hv : Clean (1 + j.loss) univ v) (hp : Function.Periodic v j.P) :
    Variation j U (dmet g v) where
  cd := (h.clean.dmet_form (hv.mono (subset_univ _)) h.periodic hp).cd
  symm _ _ := symm_dmet ..
  periodic := periodic_dmet h.periodic hp

lemma Colored.submersive (h : Colored j k U g z)
    (hr : DetRank (1 + j.loss) j.P (rack j k) g) :
    k.Submersive j U (met g) := by
  intro b
  obtain ⟨v, hv, hp, he⟩ := hr (fun a => b a)
  exact ⟨_, h.variation hv hp, fun a ha => congrFun he ⟨a, ha⟩⟩

lemma Colored.basePoint (h : Colored j k U g z) :
    k.BasePoint j U (met g) z :=
  ⟨h.works, h.accepts, h.metricOn le_rfl⟩

end

structure Locked (j : Job) (k : MarkKit) (U : Set (V 4)) (g : WireField)
    (z : Knob → ℝ) (p : Program) : Prop extends Colored j k U g z where
  mounted : k.Mounted j U (met g) z p
  global_clean : Clean (1 + j.loss) univ g

variable {j : Job} {k k' : MarkKit} {z z' : Knob → ℝ} {script : Program} {W : Set (V 4)}

namespace Locked

variable (h : Locked j k U g z script)
include h

lemma marked [MarkAPI] : IsMarked j (met g) script :=
  MarkAPI.mounted h.works h.mounted

lemma cd (x) : ContDiffAt ℝ j.loss (met g) x :=
  ((h.global_clean.of_le (show j.loss ≤ _ by omega)).met_form h.periodic).cd x (mem_univ _)

lemma place [MarkAPI] {g₁ : Met} (hp : Function.Periodic g₁ (tx j.P 0))
    (he : EqOn (met g) g₁ (interior U)) :
    k.Mounted j U g₁ z script := by
  obtain ⟨ha, hm⟩ := MarkAPI.localized h.works h.accepts (fun _ _ _ => h.cd _) hp he
  exact MarkAPI.mount_congr h.works h.mounted ha hm

lemma narrow [MarkAPI]
    (hs : W ⊆ U) (ha : protectedRays j.c (met g) script ⊆ interior W)
    (m : ℕ) :
    ∃ k' z', Locked j k' W g z' script ∧ k'.Works j m ∧
      ∀ i, i ∉ j.keys → z' i = z i := by
  classical
  obtain ⟨k', z₀, hb⟩ := MarkAPI.build h.marked (fun _ _ => h.cd _)
    (Aperture.open_simple ha) (max 1 m)
  let z' : Knob → ℝ := fun i => if i ∈ j.keys then z₀ i else z i
  have hz : EqOn z₀ z' ↑j.keys := fun _ hi => (ite_eq_left hi).symm
  obtain ⟨ha', hm⟩ := MarkAPI.inactive hb.works hb.mounted.accepts hz (fun _ _ => rfl)
  exact ⟨k', z',
    ⟨⟨hb.works.of_le (le_max_left ..), ha', h.periodic,
      h.global_clean.mono (subset_univ _), fun _ hx => h.sliced _ (interior_mono hs hx)⟩,
      MarkAPI.mount_congr hb.works hb.mounted ha' hm, h.global_clean⟩,
    hb.works.of_le (le_max_right ..), fun _ hi => ite_eq_right hi⟩

variable [TransitionAPI] (h' : Locked j k' W g z' script)
    {g' v v' : WireField}
include h'

lemma transition (hs : W ⊆ U) :
    k.Transition j U (met g) z k' j z' 1 :=
  TransitionAPI.transfer h.works h'.works h.mounted (h'.mounted.mono hs) (h.metricOn le_rfl)

lemma detuning (hs : W ⊆ U) (hw : (rack j k).keep ⊆ interior W)
    (he : Agree W g g') (hv : Clean (1 + j.loss) univ v) (hp : Function.Periodic v j.P) :
    diffD (rack j k) g' v = diffD (rack j k') g' v := by
  have hc : Clean 100 univ v := hv.of_le (by unfold Job.loss; omega)
  rw [← he.diff .refl h.licensed hw (hc.mono (subset_univ _)),
    ← he.diff .refl h'.licensed h'.keep (hc.mono (subset_univ _))]
  funext a
  have hi := (h.transition h' hs).detune (h.variation hv hp) a.2
  rw [one_mul] at hi
  exact hi.symm

lemma rows (hs : W ⊆ U)
    (hr : DetRank (1 + j.loss) j.P (rack j k) g)
    (he : Agree W g g')
    (hv : Clean (1 + j.loss) univ v) (hp : Function.Periodic v j.P)
    (hd : diffD (rack j k) g v = 0) (hd' : Agree W v v')
    (hp' : Function.Periodic g' j.P) (hv' : Function.Periodic v' j.P)
    (dz : Knob → ℝ) :
    ∃ dz', (∀ i, i ∉ j.knobs → dz' i = dz i) ∧
      ∀ r ∈ j.rows,
        (colorDial j k' W r).velocity g' z' v' dz' = (colorDial j k U r).velocity g z v dz := by
  obtain ⟨dz', ho, hd⟩ := (h.transition h' hs).eval (h.submersive hr)
    (h.variation hv hp) (fun _ hi => congrFun hd ⟨_, hi⟩) dz
  refine ⟨dz', fun i hi => (ho i fun p => hi p.1).symm, fun r hrow => ?_⟩
  have hu := TransitionAPI.congr (dz := dz') h'.basePoint (h'.variation hv hp)
    (periodic_met hp') (periodic_dmet hp' hv') he.metEq (he.dmetEq hd')
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact (hu.2.2 _ hrow).symm.trans (hd _ hrow)

end Locked

lemma Locked.read_zero (h : Locked j k U g z script) :
    readD (rack j k) g = 0 :=
  funext fun a => h.mounted.calibrated.zero a a.2

lemma Locked.row_zero (h : Locked j k U g z script) {r} (hr : r ∈ j.rows) :
    (colorDial j k U r).reading g z = 0 :=
  h.mounted.calibrated.rows r hr

lemma detune_fixed [FiniteDimensional ℝ X]
    (ho : IsOpen T) (hu : FieldJet 100 r.keep 0 T u du)
    (hw : ∀ p ∈ T, Licensed r (u p)) (hd : ∀ p ∈ T, readD r (u p) = 0)
    (hp : p ∈ T) (v : X) : diffD r (u p) (du p v) = 0 := by
  funext a
  have he : (fun p => readD r (u p) a) =ᶠ[𝓝 p] (fun _ => 0) :=
    (ho.eventually_mem hp).mono fun _ hm => congrFun (hd _ hm) _
  have hf := (detuneJets ho hu hw a).fderiv_eq _ hp
  rw [he.fderiv_eq, fderiv_fun_const] at hf
  exact congrFun hf.symm v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
