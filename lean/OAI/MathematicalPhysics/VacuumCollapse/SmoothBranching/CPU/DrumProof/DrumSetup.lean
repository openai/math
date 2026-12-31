module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof.DrumSense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll.RollScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Studio

/-!
# The fixed chamber setup

The profiles used in the computation are fixed (standard at level YY),
with accessible evaluation algorithms. For the analytic estimates
we will need two such panels: one with only the bare chamber channels,
and one including scale paint (Ca2).

We collect the chamber hypotheses (`BoothOK`, `BoothExec`);
see `Gift` for their extraction on tiny tickets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof

set_option autoImplicit false

-- Products in the state coefficient package.

set_option synthInstance.maxSize 192

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Stab Ultra Param Ha EAlg WJ Feas Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "lim" => Budget.level YY

section
variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope]

def booth : Hy Setup := (Scope.scene generic).setup
def bare : Hy Scene := booth.shrink
def reel : Hy Roll := booth.roll cal.P

/-- The uniform picture for a near-reference station. -/
structure NearTicket (tk : Hy Station) : Prop where
  period : Ev (Scope.P tk = cal.P)
  scene : Ev (Scope.scene tk = bare)
  periodic : Ev (Function.Periodic (Scope.u tk) cal.P)
  cd : Ev (ContDiff ℝ (health+200 : ℕ) (uT tk))
  cue : ∃ r : Hy ℝ, r ≺[lim] 1 ∧
    ∀ x : Hy (V 4), Ev (sp x ∈ ki) → JetAt lim (health+200) r (uT tk - uT generic) x

/-- Local abbreviation of the station input. -/
class BoothOK : Prop where
  std : Std YY generic
  right : Ev (booth.RightI ⊤ cal.P)
  reference : NearTicket generic
  good : Ev (∀ x : V 4, sp x ∈ ki → Reduced.Good (uT generic x))
  damped : Ev (bare.Damped cal.P (Scope.u generic) ki)
  out : Ev (Outflow (met (Scope.u generic)) (Icc 0.112 0.133))
  ticket {tk : Hy Station} : CleanTicket tk → NearTicket tk

class BoothExec : Prop where
  play [Session] (p : Precision) (W : Work) : EvalSetup (plan p) W booth

end

/-! ### Periodic bounds on cylinders -/

section
variable {P : ℝ} {s : Set (V 3)} {E : Type}

def plinth (P : ℝ) (s : Set (V 3)) : Set (V 4) :=
  txCLE 3 '' (Icc 0 P ×ˢ s)

lemma plinth_compact (hc : IsCompact s) : IsCompact (plinth P s) :=
  (isCompact_Icc.prod hc).image (txCLE 3).continuous

lemma plinth_sp {x} (hx : x ∈ plinth P s) : sp x ∈ s := by
  obtain ⟨⟨t, y⟩, h, rfl⟩ := hx
  exact (sp_tx t y).symm ▸ h.2

lemma tx_shift (t P : ℝ) (y : V 3) :
    tx (t + P) y = tx t y + tx P 0 := by
  simpa using! (txCLE 3).map_add (t, y) (P, 0)

lemma periodic_uncurry {g : Ground E} (h : Function.Periodic g P) :
    Function.Periodic g.uncurry (tx P 0) := by
  intro x
  rw [← tx_sp x, ← tx_shift]
  simp [Ground.uncurry_apply, h _]

lemma periodic_jnorm [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (h : Function.Periodic f (tx P 0)) (k : ℕ) :
    Function.Periodic (jnorm k f) (tx P 0) := by
  intro x
  rw [← jnorm_comp_add_right, funext h]

lemma exists_plinth {f : V 4 → E} (h : Function.Periodic f (tx P 0))
    (hp : 0 < P) {x} (hx : sp x ∈ s) : ∃ y ∈ plinth P s, f y = f x := by
  have g : Function.Periodic (fun t ↦ f (tx t (sp x))) P :=
    fun t => by dsimp only; rw [tx_shift, h]
  obtain ⟨t, ht, e⟩ := g.exists_mem_Ico hp (x 0) 0
  rw [zero_add] at ht
  exact ⟨_, ⟨(t, _), ⟨Ico_subset_Icc_self ht, hx⟩, rfl⟩, by simpa using! e.symm⟩

lemma compact_image [TopologicalSpace E] {f : V 4 → E}
    (h : Function.Periodic f (tx P 0)) (hp : 0 < P) (hs : IsCompact s)
    (c : ∀ x : V 4, sp x ∈ s → ContinuousAt f x) :
    IsCompact (f '' {x | sp x ∈ s}) := by
  rw [show f '' _ = f '' plinth P s from ?_]
  · exact (plinth_compact hs).image_of_continuousOn fun x hx =>
      (c x (plinth_sp hx)).continuousWithinAt
  exact Subset.antisymm (image_subset_iff.mpr fun _ hx => exists_plinth h hp hx)
    (image_mono fun _ => plinth_sp)

end

section
open SmoothBranching.Extensions
variable {E : Type} [NormedAddCommGroup E]
  {s : Set (V 3)} {x : Hy (V 4)} {f : Hy (V 4 → E)}

lemma periodic_warm (sf : Std YY f) (hs : IsCompact s)
    (p : Ev (∃ P > 0, Function.Periodic f (tx P 0)))
    (c : Ev (∀ z, sp z ∈ s → ContinuousAt f z)) (hx : Ev (sp x ∈ s)) :
    Warm (· ∈ f '' {z | sp z ∈ s}) (f x) :=
  Warm.of_compact (sf.map (· '' _))
    ((p.and c).mono fun ⟨⟨_, hp, h⟩, cc⟩ => compact_image h hp hs cc)
    (hx.mono fun h => ⟨_, h, rfl⟩)

lemma periodic_bound [NormedSpace ℝ E] (sf : Std YY f) (hs : IsCompact s)
    (p : Ev (∃ P > 0, Function.Periodic f (tx P 0)))
    {k : Hy ℕ} (sk : Std YY k) (c : Ev (∀ z, sp z ∈ s → ContDiffAt ℝ k f z))
    (hx : Ev (sp x ∈ s)) : JetAt lim k 1 f x := by
  refine ⟨(c.and hx).mono fun e => e.1 _ e.2, ?_⟩
  have w := periodic_warm (sk.map₂ sf jnorm) hs
    (p.mono fun ⟨_, hp, h⟩ => ⟨_, hp, periodic_jnorm h _⟩)
    (c.mono fun u _ g => (u _ g).continuousAt_jnorm) hx
  simpa [abs_of_nonneg (jnorm_nonneg ..)] using w.lim

end

lemma kiwi {y : V 4} (h : rad (sp y) ≤ 0.13295) : sp y ∈ ki :=
  h.trans (by norm_num)

/-! ### Reference and nearby ticket fields -/

section

variable [Cal.Device] [Bench] [Stock] [Scope] {tk : Hy Station} {x : Hy (V 4)}

lemma NearTicket.periodic_u (h : NearTicket tk) :
    Ev (Function.Periodic (uT tk) (tx cal.P 0)) :=
  h.periodic.mono periodic_uncurry

lemma NearTicket.exists_period (h : NearTicket tk) :
    Ev (∃ P > 0, Function.Periodic (uT tk) (tx P 0)) :=
  h.periodic_u.mono fun e => ⟨_, cal.P_pos, e⟩

variable [Cal.Program] [BoothOK]
open BoothOK

lemma reference_bound (hx : Ev (sp x ∈ ki)) : JetAt lim (health+200) 1 (uT generic) x :=
  periodic_bound (BoothOK.std.map _) (isCompact_rad_le _) reference.exists_period
    (std_health.map (· + 200)) (reference.cd.mono fun c _ _ => c.contDiffAt) hx

lemma NearTicket.bound (h : NearTicket tk) (hx : Ev (sp x ∈ ki)) :
    JetAt lim (health+200) 1 (uT tk) x := by
  obtain ⟨_, r, j⟩ := h.cue
  simpa only [Pi.sub_apply, sub_add_cancel] using ((j x hx).mono r.bound).add (reference_bound hx)

lemma NearTicket.warm (h : NearTicket tk) (hx : Ev (sp x ∈ ki)) :
    Warm Reduced.Good (uT tk x) := by
  have w := periodic_warm (BoothOK.std.map _) (isCompact_rad_le _) reference.exists_period
    (reference.cd.mono fun c _ _ => c.continuous.continuousAt) hx
  have v : Warm Reduced.Good (uT generic x) := by
    apply w.mono
    filter_upwards [good]
    rintro i g _ ⟨y, hy, rfl⟩
    exact g y hy
  obtain ⟨_, r, j⟩ := h.cue
  exact v.perturb fun e => r (e.trans (j x hx).val)

lemma std_booth : Std YY booth :=
  BoothOK.std.map fun t => (Scope.scene t).setup

lemma std_period : Std YY cal.P := (BoothOK.std.map _).congr reference.period

end

/-! ### Two fixed panels -/

/-- Properties we'll use on both fixed environments. -/
structure Panel (s : Scene) : Prop where
  shape : Shape ⊤ s
  per : ∃ P, s.Periodic P
  sensor (x) : x ∈ s.sensors → rad (sp x) ≤ 0.121

structure Fixed (s : Hy Scene) : Prop where
  std : Std YY s
  panel : Ev (Panel s)

section
variable {s : Setup} {P : ℝ} (h : s.RightI ⊤ P)
include h

lemma base_sensor {x} (hx : x ∈ s.sensors) : rad (sp x) ≤ 0.121 :=
  le_trans (le_of_lt (h.supp (Or.inl hx))) (by norm_num)

lemma bare_panel : Panel s.shrink where
  shape := h.shape
  per := ⟨_, h.periodic.shrink⟩
  sensor _ hx := base_sensor h (s.shrink_sensors ▸ hx)

lemma roll_panel : Panel ((s.roll P).scene s 0) := by
  have v := h.periodic.roll_valid
  have e := h.periodic.roll_span.symm
  have a := h.periodic.span_pos
  refine ⟨⟨⟨h.smooth, v.paint_smooth _ _⟩, ?_, a⟩,
    ⟨_, v.periodic e h.periodic (fun _ => rfl)⟩, ?_⟩
  · obtain ⟨p, hp, ht⟩ := h.timed
    exact ⟨_, lt_min hp (div_pos v.span_pos (by norm_num)),
      v.timed e (ht.mono (min_le_left ..)) (min_le_right ..) _⟩
  · rintro x (hx|hx)
    · exact base_sensor h hx
    exact le_trans ((s.roll P).footprint_recv hx) (by norm_num)

end

def room (s : Scene) (f : Fld) : V 4 → Ambient :=
  (s.env (Ground.curry f)).uncurry

def dir (s : Scene) (f m : Fld) : V 4 → Ambient :=
  (s.denv (Ground.curry f) (Ground.curry m)).uncurry

lemma Panel.room {s} (h : Panel s) (f : Fld) : ContDiff ℝ ∞ (room s f) :=
  (Shape.env (k := ⊤) h.shape orthodox _).cd

lemma Panel.dir {s} (h : Panel s) (f m : Fld) : ContDiff ℝ ∞ (dir s f m) :=
  (Shape.denvξ (k := ⊤) h.shape orthodox _ _ 0).cd

variable [Cal.Device] [Bench] [Stock] [Scope]
variable {tk : Hy Station}

def painted : Hy Scene := reel.scene booth 0

lemma NearTicket.setup (h : NearTicket tk) : Ev ((Scope.scene tk).setup = booth) :=
  h.scene.mono fun e => by rw [e]; rfl

lemma NearTicket.roll (h : NearTicket tk) : Ev (rollT tk = reel) := by
  filter_upwards [h.period, h.setup] with i p e
  rw [rollT, p, e]; rfl

lemma NearTicket.heart (h : NearTicket tk) :
    Ev (sceneT tk = reel.heart booth (Scope.u tk)) := by
  filter_upwards [h.roll, h.setup] with i r e
  rw [sceneT, biasT, r, e]; rfl

lemma NearTicket.dir_eq (h : NearTicket tk) :
    Ev (denvT tk = dir painted (uT tk)) := by
  filter_upwards [h.heart] with i e
  funext m
  rw [denvT, dir, uT, Ground.curry_uncurry, e]
  rfl

variable [Cal.Program] [BoothOK]
open BoothOK

lemma std_reel : Std YY reel := std_booth.map₂ std_period _

lemma bare_fixed : Fixed bare := ⟨std_booth.map _, right.mono bare_panel⟩

lemma painted_fixed : Fixed painted :=
  ⟨std_reel.map₂ std_booth (fun r s => r.scene s 0), right.mono roll_panel⟩

lemma reel_valid : Ev reel.Valid := right.mono fun h => h.periodic.roll_valid

lemma span_eq : Ev (booth.span = reel.span) := right.mono fun h => h.periodic.roll_span.symm

lemma NearTicket.room_eq (h : NearTicket tk) : Ev (envT tk = room bare (uT tk)) := by
  filter_upwards [h.heart, reel_valid, span_eq] with i e v g
  rw [envT, room, uT, Ground.curry_uncurry, e, v.heart_env g]; rfl

lemma NearTicket.env_cd (h : NearTicket tk) : Ev (ContDiff ℝ ∞ (envT tk)) := by
  filter_upwards [h.room_eq, bare_fixed.panel] with i e b
  rw [e]
  exact b.room _

lemma NearTicket.denv_cd (h : NearTicket tk) (m : Hy Fld) :
    Ev (ContDiff ℝ ∞ (denvT tk m)) := by
  filter_upwards [h.dir_eq, painted_fixed.panel] with i e b
  rw [e]
  exact b.dir _ _

lemma NearTicket.state_eq (h : NearTicket tk) :
    Ev (stateT tk = (bare.state (Scope.u tk)).uncurry) := by
  filter_upwards [h.heart, reel_valid, span_eq] with i e v g
  rw [stateT_scene, e, v.heart_state g]; rfl

lemma NearTicket.state_periodic (h : NearTicket tk) :
    Ev (Function.Periodic (stateT tk) (tx cal.P 0)) := by
  filter_upwards [h.state_eq, right, h.periodic] with i e b p
  rw [e]
  exact periodic_uncurry (b.periodic.shrink.state orthodox p)

lemma NearTicket.std_span (h : NearTicket tk) : Std YY (sceneT tk).setup.span := by
  apply (std_booth.map Setup.span).congr
  filter_upwards [h.heart] with i e; rw [e]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof
