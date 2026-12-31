module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.StampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Mobile
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Ink

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Inking the stamps

We use a fixed emitter-receiver pair along the repaired arc.
The exact passive trials give the bordered response on the whole
window. To conclude illumination we take the trial at its center,
and need also the shell geometry (in particular, exits in the
passive windows).

This uses the smearing criterion of `Pigment.Mobile`. Key to that
application is a two-stage approximation, with errors that can be
paid by the exact trials; see especially the packet argument at the
end of `glow`.
-/

set_option autoImplicit false

noncomputable section

open scoped Ultra.Grow Ultra.UPar
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Stabilization.Branching.Cal SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray Iris
open scoped Topology FastInstances Weyl.Fast Cx

local notation "Field" => Ground (Ten ℝ)

open Pigment
open Pigment.Mobile (tol test)

section

variable {d : ℕ} {a : Emitter d}

lemma quarter (ha : a.Good) : 2 * Probe.error d a.eps ≤ a.eps / 4 := by
  have hn : (1 : ℝ) ≤ d + 1 := le_add_of_nonneg_left (by positivity)
  unfold Probe.error
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [ha.eps_pos, one_le_pow₀ (n := 4) hn]

lemma tolerance (ha : a.Good) : 2 * Probe.error d a.eps ≤ tol d := by
  have hn : (1 : ℝ) ≤ d + 1 := le_add_of_nonneg_left (by positivity)
  have hε : a.eps ≤ 1 :=
    ha.eps_small.le.trans ((div_le_one (by positivity)).mpr (by linarith only [hn]))
  unfold Probe.error tol
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2 * 1 * (10 * ((d:ℝ)+1)^4) := by gcongr; norm_num
    _ ≤ _ := by linarith only [one_le_pow₀ (n := 4) hn]

/-- From repair by actuator columns, read out the pairing on a packet. -/
lemma packet [Tracks] {θ : Turf} {τ : Take θ}
    {j : Fin d} {t T : ℝ} {f : Field} {c : Cx (V d)} {s}
    (ha : a.Good) (pos : 0 < τ.P) (reg : Profile 0 f)
    (time : ∀ v, τ.P + T + 1 < |v| → f v = 0)
    (fly : τ.Kite (sun τ.P)
      (Probe.prompt τ.P T f (sun τ.P) + a.send τ.P (sun τ.P) c) s)
    (close : ‖c - Cx.single (Pi.single j t)‖ ≤ 2 * Probe.error d a.eps)
    {w} (pair : Tested τ a w) (l) :
    |test (w l) f - (if j = l then t else 0)| ≤ tol d := by
  let emitter := Probe.single τ.P T f
  have short : emitter.Short := fun _ => time
  have read : test (w l) f = c 1 l :=
    (Mobile.test_unfold (a := emitter) pos (Window.sun_pos _).ne'
      (pair.profile l).cd.continuous (pair.twist l) reg.cd.continuous short).trans
      (pair.reply (short.send_profile (fun _ => reg) pos ..) fly l)
  rw [read]
  have h := (norm_le_pi_norm _ l).trans ((c - Cx.single (Pi.single j t)).norm_re_le.trans
    (close.trans (tolerance ha)))
  simpa [Cx.re, Pi.single_apply, eq_comm (a := l)] using h

end

open Filter Set

def port : Set (V 4) := {x | rad (sp x) < 0.12}

lemma port_open : IsOpen port :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma port_ki {x} (h : x ∈ port) : sp x ∈ ki :=
  (show rad (sp x) < 0.12 from h).le.trans (by norm_num : (0.12:ℝ) ≤ 0.133)

section
open Bichar MeasureTheory

/-- The chamber-restricted data suffice to read the past phase. -/
lemma rephase {g : Met} {u v u' v' : V 4 → Ten ℝ} {φ : Farm} {b : Shell}
    {z : Sky} {T : ℝ} (he : Exits φ b T z) (hg : EqOn b.i g port)
    (hu : EqOn u u' port) (hv : EqOn v v' port) (h : PastOK g u' v' z) :
    PhaseOK b.i u v (Iic z.t) z ∧ phase b.i u v (Iic z.t) z = past g u' v' z := by
  have thru t (ht : t ≤ z.t) := he.thru t (ht.trans he.future.le)
  have eq : EqOn (fun t => Sky.rhs b.i (Sky.variation u v) (z.atTime b.i t))
      (fun t => Sky.rhs g (Sky.variation u' v') (z.atTime g t)) (Iic z.t) := by
    intro t ht
    have ht := thru t ht
    have p : (z.atTime b.i t).1 ∈ port := ht.mem t right_mem_uIcc
    have a : z.atTime g t = z.atTime b.i t :=
      congrArg _ (ht.congr (fun _ hx => hg.symm.eventuallyEq_of_mem (port_open.mem_nhds hx))).2
    simp only [a, Sky.rhs, Sky.src, Sky.nullVec, Sky.cov, hg p, Sky.variation_apply, hu p, hv p]
  exact ⟨⟨fun t ht => (thru t ht).lives,
    h.int.congr_fun eq.symm measurableSet_Iic⟩,
    setIntegral_congr_fun measurableSet_Iic eq⟩

end

/-! ## Illumination at a passive trial -/

/-- Enlarge a controlled error to allow at least the laser scale. -/
lemma enlarge {δ : Hy ℝ} (h : δ ≺[pulse.sub] 1) :
    ∃ δ' : Hy ℝ, δ' ≺[pulse.sub] 1 ∧ Ev (pulse.a ≤ δ') ∧ δ ≲[pulse.sub] δ' := by
  refine ⟨|δ| + pulse.a, ?_, .of_forall (le_add_of_nonneg_left (abs_nonneg _)), ?_⟩
  · ugrow [h, pulse.a_sub]
  · ugrow [pulse.a_pos]

lemma rehalo {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {δ : Hy ℝ} {k : ℕ} {x : E} {f g h m : Hy (E → F)}
    (base : Tri.Halo pulse δ k (Tri.trio f g h) x)
    (eq : ∀ y : Hy E, Near (𝓝 x) y → Ev (m y = h y)) :
    Tri.Halo pulse δ k (Tri.trio f g m) x := by
  apply base.congr
  rintro (_|_|_) y hy
  · exact .of_forall rfl
  · exact .of_forall rfl
  · exact eq y hy

lemma uncurry {u v : Field} (h : ∀ t, EqOn (u t) (v t) ki) :
    EqOn u.uncurry v.uncurry port :=
  fun _ hx => h _ (port_ki hx)

variable [Cusp.Engine] [Tracks] [Base] [Layout] [Laser.Plan] [Laser.Fill.Rim] [Lamp] [Requested]
  [Spot] [Lamp.API] [PoolAPI] [Layout.Basic] [Layout.ClearanceAPI]
  {e : Env}

local notation "base" => Base.show0 e
local notation "lamp" => Lamp.source e

lemma glow (he : Requested.valid e) {δ : Hy ℝ} {τ : Hy (Take e.θ)}
    {r : Hy (Receiver e.n)} {x : Hy (Mat e.n)} {b : Hy Shell}
    (trial : Trial e δ τ r (sun τ.P) x) (period : Ev (τ.P = (base).P))
    (metric : Ev (EqOn b.i (Iris.metric τ) port))
    (exits : ∀ i (z : Hy Sky), Near (𝓝 (Layout.spot e i)) z →
      Ev (Exits e.farm b (z.t + Layout.duration e i) z)) :
    Ev (Glow e.farm b τ lamp r) := by
  have live := Spot.on he
  have levels : fee e.θ + 8 ≤ Iris.level e.θ := by
    unfold fee Iris.level
    upar at live.valid.tower
  have good := (Lamp.API.good he).good
  refine ev_forall.mpr fun u => ev_forall.mpr fun v => ev_forall.mpr fun w =>
    ev_imp.mpr fun hu => ev_imp.mpr fun hv => ev_imp.mpr fun tester => ?_
  refine Mobile.lit (σ := pulse) (s := base) (k := fee e.θ)
    (tester.mono fun h => h.profile) fun i j => ?_
  let wdw : Passive e.n := .win (i, j)
  have clear := Layout.ClearanceAPI.clearance he wdw
  -- Identify incoming phases with those of the exact sensor-normalized responses.
  choose y c read wr using trial.sensor
  have past (l : Fin e.n) (z : Hy Sky) (hz : Near (𝓝 (Layout.spot e wdw)) z) :
      Ev (PhaseOK b.i u.uncurry (v l).uncurry (Iic z.t) z ∧
        phase b.i u.uncurry (v l).uncurry (Iic z.t) z = incoming τ (y l 1) z) := by
    filter_upwards [exits wdw z hz, metric, hu, hv, read l, (wr l (i, j)).past_ok hz]
      with n ex m hu hv rd ok
    exact rephase ex m (uncurry hu) (uncurry (hv l _ _ ⟨rd.1, rd.2.1⟩)) ok

  refine ⟨_, _, Base.readScale e wdw, Base.sendScale e wdw,
    clear.node, clear.cruise.toStroke, exits wdw, ?_, ?_,
    fun l z hz => (past l z hz).mono fun h => h.1, ?_, ?_⟩
  · intro x
    filter_upwards [metric, hu] with n m hu hx
    rw [m hx, uncurry hu hx]; rfl
  · obtain ⟨q, hq⟩ := trial.glass.track wdw
    refine ⟨δ, trial.glass.small, q, fun x hx =>
      rehalo ((hq x hx).of_le levels) (fun z hz => ?_)⟩
    filter_upwards [hu, hz.mem (port_open.mem_nhds
      (clear.cruise.path hx).self_of_nhds.1)] with n hu h using uncurry hu h
  · -- Thus retain the approximation by the ideal window readings.
    intro l
    obtain ⟨Z, Z', halo, smooth, bound⟩ := (wr l (i, j)).approximation
    refine ⟨δ, trial.glass.small, Z, Z', smooth, rehalo (halo.of_le levels) ?_, ?_⟩
    · exact fun z hz => (past l z hz).mono fun h => h.2
    · filter_upwards [bound, good] with n h g using h.trans (tolerance g)
  · -- Pair with the outgoing packet, summing over periods.
    intro t ht F cargo
    obtain ⟨δ₀, hδ₀, jets⟩ := cargo.atAll
    obtain ⟨δ', small, lower, weaker⟩ := enlarge hδ₀
    have time : |(Layout.spot e wdw).1 0| ≤ (base).P := by
      have h := ((PoolAPI.good he).tuple (Layout.Basic.nodes he)).time (.inr wdw)
      simpa only [Layout.spot, Node.spot, Prod.fst_zero, Node.center_zero, Layout.extra,
        Node.time] using (abs_of_pos h.1).le.trans h.2.le
    have gift : Gift e δ' (i, j) (Layout.duration e wdw) F :=
      ⟨cargo.lo, cargo.mid, cargo.hi, cargo.near,
        fun l => cargo.duration l _ time, fun x => (jets x).mono weaker⟩
    obtain ⟨song, k, play⟩ := trial.packet (p := (i, j)) rfl ht small lower gift cargo.base
    filter_upwards [period, good, tester, play, gift.hi, gift.duration .hi]
      with n eq g tester ans reg dur
    refine packet (τ := τ) g ((zero_lt_one.trans_le live.one).trans_eq eq.symm)
      ⟨reg.cd.of_le (by simp), reg.per⟩ ?_ ans.1 ans.2 tester
    rwa [eq]

/-! ## Pointwise stamps -/

/-- Fixed device pair for all post-repair takes at full power. -/
public theorem stamp [Keys] [FixM] [Iris.API] (he : Requested.valid e) :
    ∃ (a : Hy (Emitter e.n)) (b : Hy (Receiver e.n)),
      ∀ (p : Hy (Cue e)), Ev (‖p‖ < 4.5) → Ev (p.1.1 = 1) →
      ∀ (s : Hy Shell),
      Ev (∀ z, sp z ∈ ki → s.i z = Reduced.decode ((FixM.now e p).u.uncurry z)) →
      (∀ i (z : Hy Sky), Near (𝓝 (Layout.spot e i)) z →
        Ev (Exits e.farm s (z.t + Layout.duration e i) z)) →
      Ev (e.n ≠ 0 → (FixM.now e p).Shade e.n → Stamp e.farm s (FixM.now e p) a b p.1.2) := by
  obtain ⟨δ, r, recv, get⟩ := Iris.API.trial he
  refine ⟨lamp, r, fun p hp full s metric exits => ?_⟩
  by_cases hn : e.n = 0
  · exact .of_forall fun h => (h hn).elim

  let τ : Hy (Take e.θ) := FixM.now e p
  have trial (z : Hy ℂ) (hz : Ev (Window τ.P z)) :
      Trial e δ τ r z p.1.2 := get hn p hp full z hz
  have send := (Lamp.API.good he).good
  have lit : Ev (Glow e.farm s τ lamp r) :=
    glow he (trial _ (.of_forall (Window.center _))) (.of_forall rfl)
      (metric.mono fun m _ hz => m _ (port_ki hz)) exits

  have border : Ev (∀ z, Window τ.P z → τ.Border z lamp) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (trial z hz).border
  have read : Ev (∀ z, Window τ.P z → ∀ i, ∃ c y, Read τ lamp r z i c y ∧
      ‖c - ideal τ.P (lamp).eps z p.1.2 i‖ ≤ (lamp).eps / 4) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => eventually_all.mpr fun i => ?_
    obtain ⟨y, c, h, -⟩ := (trial z hz).sensor i
    filter_upwards [send, h] with n g rd using ⟨c, y, ⟨rd.1, rd.2.1⟩, rd.2.2.trans (quarter g)⟩
  filter_upwards [send, recv, border, read, lit] with n g r b rd l _ sh using ⟨sh, g, r, b, rd, l⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Ink
