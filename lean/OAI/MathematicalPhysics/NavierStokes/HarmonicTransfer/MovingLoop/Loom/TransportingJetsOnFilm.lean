module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Loom.MeridiansInConstruction
public import OAI.Analysis.AsymptoticField.Radial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Scheduling
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength

/-!
# Transporting jets on a film

To pass from spatial slices to joint jets, represent quantities by
pullback from state space, with a transported weight (e.g., metric).
These representatives survive material differentiation; we keep
bounds in local duration units at the instant of interest. This also lets
us integrate the metric variation to get discrepancy-sensitive estimates
for the acceleration potential and its time derivatives.

Here we build `MovingLoop` itself, and select the transversal, but not yet prove
the geometry-dependent claims of `Room` etc; see `Build`.
-/

open OAI.Analysis.AsymptoticField StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop.Loom

open Analysis.AsymptoticField Set Filter Meridian
open scoped FastCol Topology

variable [Scale]

local notation "Jet" => StandardScale.VJet VScale.poly
attribute [local instance 100000] instModelProd

abbrev pulse (t : 𝓡) := {v | v ≼ₚ ChargingGeometry.h t}

lemma pulse_h (t) : ChargingGeometry.h t ∈ pulse t := show _ ≼ₚ _ by ctrop

/-- A smooth path of meridians with spatial jet control. -/
class Film where
  path : Plane → Plane
  regular : Regular path
  slice (t) : Static (fun x => path (t, x))

export Film (path slice)

section
variable [Film]

def frame (t : 𝓡) : Slice := fun x => path (t, x)

def radius (p) := (path p).1
def speedo (p : Plane) := speed (frame p.1) p.2
def tan (p : Plane) := unit (frame p.1) p.2
def act (p : Plane) : State := (path p, tan p)

lemma still (t) : Static (frame t) := slice t
lemma alive (p) : 0 < speedo p := (still _).pos _
lemma soft_act (p) : act p ∈ soft := (still _).soft _

def pathX := dirDerivWithin univ (0, 1) path

lemma pathX_eq (p) : pathX p = deriv (frame p.1) p.2 := by
  rw [deriv_as_dirDerivWithin]
  exact ((Film.regular.atPoint (x := p)).dirDerivWithin_right _).symm

lemma pathX_ne (p) : pathX p ≠ 0 := by rw [pathX_eq]; exact (still _).ne _

lemma speedo_eq : speedo = fun p => rad (pathX p) := by
  funext p; rw [pathX_eq]; rfl

lemma tan_eq : tan = fun p => (speedo p)⁻¹ • pathX p := by
  funext p; rw [pathX_eq]; rfl

lemma regular_pathX : Regular pathX := Film.regular.cd uniqueDiffOn_univ _

lemma regular_speedo : Regular speedo := by
  rw [speedo_eq]; exact Asymptotic.RegOn.rad regular_pathX fun p _ => pathX_ne p

lemma regular_tan : Regular tan := by
  rw [tan_eq]; exact (regular_speedo.inv fun p _ => (alive p).ne').smul regular_pathX

lemma regular_act : Regular act := Film.regular.prod regular_tan

/-- Spatial steps. -/
abbrev pace (p : Plane) := band (frame p.1) p.2

/-- Joint spacetime steps in label coordinates. -/
abbrev shoes (p : Plane) := pulse p.1 ×ˢ pace p

end

/-- State spacetime. -/
abbrev Air := 𝓡 × State
abbrev windage (t : 𝓡) := pulse t ×ˢ soft
abbrev dt (t : 𝓡) : Plane := (ChargingGeometry.h t, 0)

/-- Tests in state space with spacetime costs charged only at time t. -/
structure Price (t : 𝓡) (j : Air → 𝓡) : Prop where
  reg : Regular j
  jet {z} : z ∈ soft → Jet (windage t) j (t, z) 1

lemma soft_zero : (0 : State) ∈ soft := show cmag 0 ≼ₚ 1 by actrop

lemma pulse_zero (t) : 0 ∈ pulse t := show _ ≼ₚ _ by ctrop

lemma windage_zero (t) : (0 : Air) ∈ windage t := ⟨pulse_zero t, soft_zero⟩

lemma windage_time {t} {z} :
    PositiveOrderJetBound (windage t) Prod.fst (t, z) (pulse t) :=
  positiveOrderJetBound_fst (pulse_zero t) (fun _ h => h.1)

lemma windage_state {t z} (hz : z ∈ soft) :
    Jet (windage t) Prod.snd (t, z) 1 :=
  CJetMap.vjet (positiveOrderJetBound_snd soft_zero (fun _ h => h.2)) hz

namespace Price
variable {t} {j k : Air → 𝓡}

lemma test (hj : Price t j) : Test (fun z => j (t, z)) where
  reg := regular_right hj.reg t
  jet hz := (hj.jet hz).comp (f := fun z => (t, z)) (.prod (.const t (pulse_zero t))
    (.id soft_zero (Subset.refl _)))

lemma sub (hj : Price t j) (hk : Price t k) : Price t (fun p => j p - k p) :=
  ⟨hj.reg.sub hk.reg, fun h => (hj.jet h).sub (hk.jet h)⟩

lemma one : Price t (fun _ => 1) := ⟨.const _, fun _ => .one⟩

end Price

section
variable [Film]

/-- Scaled velocity of state space; `ode` holds everywhere. -/
structure Drift (t : 𝓡) (vel : Air → State) : Prop where
  reg : Regular vel
  jet {z} : z ∈ soft → Jet (windage t) vel (t, z) 1
  ode (p) : dirDerivWithin univ (dt t) act p = vel (p.1, act p)

/-- Represented by a priced function of state (and time), times w. -/
def Cargo (t : 𝓡) (w f : Plane → 𝓡) : Prop :=
  ∃ j, Price t j ∧ f = fun p => w p * j (p.1, act p)

/-- Acceptable weight w: has spatial bounds and evolves at a relative
rate given by a priced function. -/
structure Load (t : 𝓡) (w : Plane → 𝓡) : Prop where
  reg : Regular w
  spatial (x) : Jet (pace (t, x)) (fun x => w (t, x)) x (w (t, x))
  ode : Cargo t w (dirDerivWithin univ (dt t) w)

variable {t} {vel : Air → State} {w f : Plane → 𝓡}

lemma Cargo.reg (hf : Cargo t w f) (hw : Load t w) : Regular f := by
  obtain ⟨j, hj, rfl⟩ := hf
  exact hw.reg.mul (hj.reg.after (RegularOn.id.fst.prod regular_act))

lemma Cargo.spatial (hf : Cargo t w f) (hw : Load t w) (x) :
    Jet (pace (t, x)) (fun x => f (t, x)) x (w (t, x)) := by
  obtain ⟨j, hj, rfl⟩ := hf
  have k := (hj.test.jet (soft_act (t, x))).comp_ball (f := state (frame t))
    ((still t).jet_state x)
  simpa only [mul_one] using! (hw.spatial x).mul k

/-- Representation survives time differentiation. -/
lemma Cargo.dirDerivWithin_time (hf : Cargo t w f) (hv : Drift t vel) (hw : Load t w) :
    Cargo t w (dirDerivWithin univ (dt t) f) := by
  obtain ⟨j, hj, rfl⟩ := hf
  obtain ⟨k, hk, rate⟩ := hw.ode
  let dir : Air → Air × Air := fun p => (p, (ChargingGeometry.h t, vel p))
  refine ⟨fun p => k p * j p + cdir j (dir p), ⟨?_, ?_⟩, ?_⟩
  · exact (hk.reg.mul hj.reg).add (hj.reg.dir ((RegularOn.const _).prod hv.reg) isOpen_univ)
  · intro z hz
    have m : PositiveOrderJetBound (windage t) dir (t, z) (windage t ×ˢ windage t) :=
      .prod (.id (windage_zero t) Subset.rfl) (.prod (.const _ (pulse_zero t))
        (hv.jet hz).map)
    have hd : (ChargingGeometry.h t, vel (t, z)) ∈ windage t := ⟨pulse_h t, (hv.jet hz).eval⟩
    exact (((hk.jet hz).mul (hj.jet hz)).mono (by ctrop)).add
      (((hj.jet hz).offset.tangent hd).comp (f := dir) m)
  · funext p
    have a := (hw.reg.atPoint (x := p)).cdat (dt t)
    have b := (regular_act.atPoint (x := p)).cdat (dt t)
    rw [rate] at a
    rw [hv.ode] at b
    rw [(a.mul ((HasRegularDerivAlongAt.id.fst.prod b).after j hj.reg.atPoint)).eqn]
    rw [mul_assoc, mul_add]
    rfl

/-- Joint derivatives: commute off a time step reduces to lower
order for new cargo. Taking a spatial step instead is free, because
the induction carries *all further* spatial derivative bounds. -/
lemma Cargo.jet (hf : Cargo t w f) (hv : Drift t vel) (hw : Load t w) (x) :
    Jet (shoes (t, x)) f (t, x) (w (t, x)) := by
  let P := {d : Plane | d = dt t ∨ d.1 = 0 ∧ d.2 ∈ pace (t, x)}
  suffices j : Jet P f (t, x) (w (t, x)) from j.extend_span (by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change a ≼ₚ ChargingGeometry.h t at ha
    have nz := (ChargingGeometry.h_pos t).ne'
    rw [show (a, b) = (a / ChargingGeometry.h t) • dt t + (0, b) by simp [dt, nz]]
    exact .add (.smul (by ctrop [ha]) (.inl rfl)) (.gen (.inr ⟨rfl, hb⟩)))
  refine ⟨(hf.reg hw).atPoint, fun ds hd => ?_⟩
  suffices Jet (pace (t, x)) (fun y => cds univ ds f (t, y)) x (w (t, x)) from this.eval
  induction ds generalizing f with
  | nil => exact hf.spatial hw x
  | cons d ds ih =>
    obtain ⟨h, tail⟩ := List.forall_mem_cons.mp hd
    rw [cds_cons]
    rcases d with ⟨a, b⟩
    rcases h with e | ⟨rfl, hb⟩
    · rw [e]
      simp_rw [← (hf.reg hw).atPoint.cds_dirDerivWithin]
      exact ih (hf.dirDerivWithin_time hv hw) tail
    · have r := (hf.reg hw).cds uniqueDiffOn_univ ds
      simp_rw [← r.atPoint.dirDerivWithin_right]
      exact (ih hf tail).cd hb

lemma Load.jet (hw : Load t w) (hv : Drift t vel) (x) :
    Jet (shoes (t, x)) w (t, x) (w (t, x)) :=
  Cargo.jet ⟨_, Price.one, by simp⟩ hv hw x

lemma Drift.jet_path (hv : Drift t vel) (x) :
    Jet (shoes (t, x)) path (t, x) 1 := by
  have hw : Load t (fun _ => 1) := by
    refine ⟨.const _, fun _ => .one, _, Price.one.sub Price.one, ?_⟩
    funext p
    simp [dirDerivWithin]
  have a : Price t (fun z => z.2.1.1) :=
    ⟨RegularOn.id.snd.fst.fst, fun h => (windage_state h).fst.fst⟩
  have b : Price t (fun z => z.2.1.2) :=
    ⟨RegularOn.id.snd.fst.snd, fun h => (windage_state h).fst.snd⟩
  have h₁ : Cargo t (fun _ => 1) (fun p => (path p).1) := ⟨_, a, by simp [act]⟩
  have h₂ : Cargo t (fun _ => 1) (fun p => (path p).2) := ⟨_, b, by simp [act]⟩
  exact (h₁.jet hv hw x).prod (h₂.jet hv hw x)

def strip (f : Plane → 𝓡) (p : Plane) := intervalIntegral 0 p.2 (fun x => f (p.1, x))

omit [Film] in
lemma strip_dt (hf : Regular f) (v) :
    dirDerivWithin univ (v, 0) (strip f) = strip (dirDerivWithin univ (v, 0) f) := by
  funext p
  have r : Regular (strip f) := regular_prim hf
  rw [← (r.atPoint (x := p)).dirDerivWithin_left]
  exact cds_total hf 0 p.2 p.1 [v]

/-- Along-curve density of mean zero. -/
structure EvenCargo (t : 𝓡) (f : Plane → 𝓡) : Prop where
  cargo : Cargo t speedo f
  mean (u) : strip f (u, 1) = 0

lemma EvenCargo.bound (hf : EvenCargo t f) (hb : Balanced (frame t)) (x) :
    strip f (t, x) ≼ₚ 1 := by
  obtain ⟨⟨j, hj, rfl⟩, m⟩ := hf
  exact hb hj.test (m t) x

lemma EvenCargo.dirDerivWithin_time (hf : EvenCargo t f) (hv : Drift t vel) (hw : Load t speedo) :
    EvenCargo t (dirDerivWithin univ (dt t) f) where
  cargo := hf.cargo.dirDerivWithin_time hv hw
  mean u := by
    have r : Regular (strip f) := regular_prim (hf.cargo.reg hw)
    rw [← strip_dt (hf.cargo.reg hw)
      (ChargingGeometry.h t), ← (r.atPoint (x := (u, 1))).dirDerivWithin_left, funext hf.mean]
    simp [dirDerivWithin]

lemma EvenCargo.bounds (hf : EvenCargo t f) (hb : Balanced (frame t))
    (hv : Drift t vel) (hw : Load t speedo) (x) :
    strip f (t, x) ≼ₚ 1 ∧ dirDerivWithin univ (dt t) (strip f) (t, x) ≼ₚ 1 ∧
    cds univ [dt t, dt t] (strip f) (t, x) ≼ₚ 1 := by
  have dg := hf.dirDerivWithin_time hv hw
  rw [cds_cons, cds_singleton, strip_dt (hf.cargo.reg hw), strip_dt (dg.cargo.reg hw)]
  exact ⟨hf.bound hb x, dg.bound hb x, (dg.dirDerivWithin_time hv hw).bound hb x⟩

end

/-!
## Evolution of state under meridian wind

Also a sharper bound on relative metric acceleration for later
particles passing at intermediate speeds.
-/

section
variable [Score]

abbrev Node := Chord.Notes voice × State

def move (n : Node) := Chord.wind (n.1, n.2.1)
def rel (n : Node) := Chord.radial (n.1, Chord.belt n.2.1)
def force (n : Node) := dirDerivWithin univ (0, n.2.2) Chord.wind (n.1, n.2.1)
def boost (n : Node) := Meridian.dot n.2.2 (force n)

/-- State velocity: position and unit tangent. -/
def fan (n : Node) := (move n, force n - boost n • n.2.2)

private lemma point : Kernel (fun n : Node => (n.1, n.2.1)) :=
  Kernel.id.fst.prod Kernel.id.snd.fst

lemma kmove : Kernel move := Chord.kwind.comp point

lemma krel : Kernel rel :=
  Chord.kradial.comp (point.fst.prod (Chord.kbelt.comp point.snd))

private lemma ktangent : Kernel (fun n : Node => n.2.2) := Kernel.id.snd.snd

lemma kforce : Kernel force := by
  have e (n : Node) : force n = n.2.2.1 • dirDerivWithin univ (0, (1, 0)) Chord.wind (n.1, n.2.1)
      + n.2.2.2 • dirDerivWithin univ (0, (0, 1)) Chord.wind (n.1, n.2.1) := by
    rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir]; simp; rfl
  rw [funext e]
  exact (ktangent.fst.smul ((Chord.kwind.cd (by simp)).comp point)).add
    (ktangent.snd.smul ((Chord.kwind.cd (by simp)).comp point))

lemma kboost : Kernel boost :=
  (ktangent.fst.mul kforce.fst).add (ktangent.snd.mul kforce.snd)

lemma kfan : Kernel fan := by
  unfold fan
  simp_rw [sub_eq_add_neg]
  exact kmove.prod (kforce.add (kboost.smul ktangent).neg)

end

section
variable [Score] [Track]

/-- Notes in time units d. -/
def notes (d r : 𝓡) := d • tone r
def node (d : 𝓡) (z : Air) : Node := (notes d z.1, z.2)

lemma regular_notes (d) : Regular (notes d) := (RegularOn.const d).smul regular_tone

lemma regular_node (d) : Regular (node d) :=
  ((regular_notes d).after RegularOn.id.fst).prod RegularOn.id.snd

variable [Film]

/-- Film moving to the polynomial velocity, with commands controlled
in steps of the time quantum. -/
class Motion : Prop where
  movePath (p) : dirDerivWithin univ (1, 0) path p = air (p.1, path p)
  timed (t) : StandardScale.VJet .arch (fine t) tone t (quantum t)⁻¹

variable [Motion]

lemma jet_node (t) {z} (hz : z ∈ soft) :
    Jet (windage t) (node (ChargingGeometry.h t)) (t, z) 1 := by
  have b : Jet (pulse t) tone t (quantum t)⁻¹ :=
    ((Motion.timed t).ball_promote .poly).mono_set (fun d hd => by
      rw [VScale.mem_ball, VScale.scalar]
      show d ≼ₚ quantum t
      ctrop [show d ≼ₚ ChargingGeometry.h t from hd])
  have j : Jet (pulse t) (notes (ChargingGeometry.h t)) t 1 :=
    ((VJet.const (A := ChargingGeometry.h t) (by actrop)).smul b).mono (by ctrop)
  exact (j.comp (windage_time (z := z))).prod (windage_state hz)

lemma price_node (t) {f : Node → 𝓡} (k : Kernel f) :
    Price t (fun z => f (node (ChargingGeometry.h t) z)) where
  reg := k.reg.after (regular_node _)
  jet hz := (k.vjet (jet_node _ hz).eval).comp_ball (jet_node _ hz)

def now (d) (p : Plane) := node d (p.1, act p)

lemma path_dt (d p) : dirDerivWithin univ (d, 0) path p = move (now d p) := by
  rw [show (d, (0 : 𝓡)) = d • ((1, 0) : Plane) by simp, dirDerivWithin_smul_dir, Motion.movePath]
  exact (Chord.wind_smul ..).symm

lemma radius_dt (d p) :
    dirDerivWithin univ (d, 0) radius p = radius p * rel (now d p) := by
  unfold radius; rw [(Film.regular.atPoint (x := p)).cdr.dirDerivWithin_fst, path_dt]
  rfl

omit [Score] [Track] [Motion] in
lemma speed_tan (p) : speedo p • tan p = pathX p := by
  rw [tan_eq]
  exact smul_inv_smul₀ (alive p).ne' _

lemma pathX_dt (d p) :
    dirDerivWithin univ (d, 0) pathX p = speedo p • force (now d p) := by
  rw [pathX, (Film.regular.atPoint (x := p)).dirDerivWithin_comm, funext (path_dt d)]
  change dirDerivWithin univ (0, 1) (fun p => Chord.wind (notes d p.1, path p)) p = _
  have dc := (HasRegularDerivAlongAt.id (x := p) (v := (0, 1))).fst.after _ (regular_notes d).atPoint
  simp only [dirDerivWithin_zero_dir] at dc
  have dp : HasRegularDerivAlongAt p (0, 1) path (speedo p • tan p) := by
    rw [speed_tan]
    exact (Film.regular.atPoint (x := p)).cdat _
  rw [((dc.prod dp).after _ Chord.kwind.reg.atPoint).eqn]
  conv_rhs => rw [force, ← dirDerivWithin_smul_dir, Prod.smul_mk, smul_zero]
  rfl

lemma speed_dt (d p) :
    dirDerivWithin univ (d, 0) speedo p = speedo p * boost (now d p) := by
  conv_lhs => rw [speedo_eq]
  rw [(Asymptotic.CDAt.rad ((regular_pathX.atPoint (x := p)).cdat (d, 0)) (pathX_ne p)).eqn, pathX_dt]
  rw [← show speedo p = rad (pathX p) from congrFun speedo_eq _]
  rw [← speed_tan, Meridian.dot_smul_left, Meridian.dot_smul_right,
      mul_div_cancel_left₀ _ (alive p).ne']
  rfl

lemma tan_dt (d p) :
    dirDerivWithin univ (d, 0) tan p = force (now d p) - boost (now d p) • tan p := by
  apply smul_right_injective _ (alive p).ne'
  dsimp only
  rw [smul_sub, smul_smul, ← pathX_dt, ← speed_dt]
  conv_rhs => rw [← funext speed_tan]
  rw [(regular_speedo.atPoint (x := p)).cdr.dirDerivWithin_smul (regular_tan.atPoint (x := p)).cdr]
  abel

lemma act_dt (d p) : dirDerivWithin univ (d, 0) act p = fan (now d p) := by
  unfold act
  rw [(Film.regular.atPoint (x := p)).cdr.dirDerivWithin_prod
    (regular_tan.atPoint (x := p)).cdr, path_dt, tan_dt]
  rfl

lemma drift (t) : Drift t (fun z => fan (node (ChargingGeometry.h t) z)) where
  reg := kfan.reg.after (regular_node _)
  jet hz := (kfan.vjet (jet_node _ hz).eval).comp_ball (jet_node _ hz)
  ode := act_dt _

lemma speed_load (t) : Load t speedo where
  reg := regular_speedo
  spatial := (still t).jet_s
  ode := ⟨_, price_node t kboost, funext (speed_dt _)⟩

lemma radius_load (t) : Load t radius where
  reg := Film.regular.fst
  spatial := (still t).jet_r
  ode := ⟨_, price_node t krel, funext (radius_dt _)⟩

/-! For Jacobi, scaled notes and their derivatives are limited. -/

lemma fine_notes (t) : StandardScale.VJet .arch (fine t) (notes (quantum t)) t 1 :=
  ((VJet.const (A := quantum t) (by actrop)).smul (Motion.timed t)).mono (by ctrop)

lemma limited_now (p) : Limited (now (quantum p.1) p) :=
  Limited.prod (fine_notes _).eval ((still _).limited_state _)

lemma limited_boost (p : Plane) :
    let d := quantum p.1
    Limited (boost (now d p)) ∧ Limited
      (dirDerivWithin univ (d, 0) (fun q => boost (now d q)) p) := by
  intro d
  have j := kboost.vjet (v := .arch) (limited_now p)
  refine ⟨j.eval, ?_⟩
  have h : HasRegularDerivAlongAt p (d, 0) (now d)
      (dirDerivWithin univ d (notes d) p.1, dirDerivWithin univ (d, 0) act p) :=
    (HasRegularDerivAlongAt.id.fst.after _ (regular_notes d).atPoint).prod
      ((regular_act.atPoint (x := p)).cdat _)
  rw [(h.after _ j.reg).eqn, act_dt]
  have a : Limited (fan (now d p)) := (kfan.vjet (v := .arch) (limited_now p)).eval
  exact (j.cd (Limited.prod ((fine_notes p.1).cd (quantum_mem _)).eval a)).eval

lemma jet_path (p) : Jet (shoes p) path p 1 := (drift p.1).jet_path p.2

lemma jet_speed (p) : Jet (shoes p) speedo p (speedo p) :=
  (speed_load _).jet (drift p.1) p.2

lemma jet_radius (p) : Jet (shoes p) radius p (radius p) :=
  (radius_load _).jet (drift p.1) p.2

omit [Score] [Track] [Motion] in
lemma sat_shoes (p) (c : 𝓡) (hc : ‖c‖ < 1) (d : Plane) (hd : ‖d.1‖ ≤ 1 ∧ ‖d.2‖ ≤ ‖speedo p‖⁻¹) :
    c • d ∈ shoes p := by
  constructor
  · show c * d.1 ≼ₚ ChargingGeometry.h p.1
    ctrop (mode := fine) [hc, hd.1, ChargingGeometry.norm_h p.1]
  · show c * d.2 * speedo p ≼ₚ 1
    ctrop (mode := fine) [hc, hd.2]

/-- Our meridian. -/
local instance shape : MovingLoop where
  Y := path
  g := speedo
  regular_Y := Film.regular
  regular_g := regular_speedo
  period_Y := fun p => by rcases p with ⟨t, x⟩; simp; exact (still t).period x
  period_g := fun p => by rcases p with ⟨t, x⟩; simp; exact (still t).period_s x
  g_pos := alive
  one_le_g p := by
    simpa [speedo] using VScale.le.norm (v := .poly) ((still p.1).wide p.2)
  jet_g p := JetBound.radialSaturate (jet_speed p).cjet (sat_shoes p)

lemma Y_jet (p) : JetBound (cap p) Y p 1 :=
  (JetBound.radialSaturate (jet_path p).cjet (sat_shoes p)).mono (by simp)

lemma r_jet (p) : JetBound (cap p) r p ‖r p‖ :=
  JetBound.radialSaturate (jet_radius p).cjet (sat_shoes p)

lemma tangent_eq : tangent = tan := tan_eq.symm

lemma scaled_m (d p) : d * m p = boost (now d p) := by
  rw [m, ← mul_div_assoc, ← smul_eq_mul, ← dirDerivWithin_smul_dir,
      show d • ((1, 0) : Plane) = (d, 0) by simp]
  change dirDerivWithin univ _ speedo p / speedo p = _
  rw [speed_dt, mul_div_cancel_left₀ _ (alive p).ne']

lemma limited_m (p : Plane) :
    let d := quantum p.1
    d * m p ≼ₐ 1 ∧ d ^ 2 * dirDerivWithin univ (1, 0) m p ≼ₐ 1 := by
  intro d
  rw [sq, mul_assoc d d, ← smul_eq_mul d (dirDerivWithin univ _ m p), ← dirDerivWithin_smul_dir,
      show d • ((1, 0) : Plane) =
        (d, 0) by simp, ← (regular_m.atPoint (x := p)).cdr.dirDerivWithin_const_mul,
      scaled_m, funext (scaled_m d)]
  exact (limited_boost p).imp limited_real.mp limited_real.mp

/-! ## Acceleration estimates from balanced observations -/

open ChargingGeometry (h)

lemma shoe_x (p) : VSpan .poly (shoes p) (g p) (0, 1) := by
  rw [show ((0, 1) : Plane) = g p • ((0, (g p)⁻¹) : Plane) by simp [(g_pos p).ne']]
  exact .smul (by ctrop) ⟨pulse_zero _, (still _).band_mem _⟩

omit [Score] [Track] [Motion] in
lemma shoe_t (p) : VSpan .poly (shoes p) (h p.1)⁻¹ (1, 0) := by
  rw [show ((1, 0) : Plane) = (h p.1)⁻¹ • dt p.1 by simp [dt, (ChargingGeometry.h_pos p.1).ne']]
  exact .smul (by ctrop) ⟨pulse_h _, show 0 * _ ≼ₚ _ by ctrop⟩

lemma g_s (p) : dirDerivWithin univ (0, 1) g p ≼ₚ g p ^ 2 := by
  rw [sq]
  exact ((jet_speed p).offset.dirDerivWithin_span (shoe_x p)).scalar

lemma m_jet (p) : Jet (shoes p) m p (h p.1)⁻¹ := by
  have j : Jet (shoes p) g p (g p) := jet_speed p
  exact ((j.offset.dirDerivWithin_span (shoe_t p)).div j (g_pos p).ne' (by ctrop)).mono (by ctrop)

lemma m_s (p) : h p.1 * dirDerivWithin univ (0, 1) m p ≼ₚ g p := by
  ctrop [((m_jet p).offset.dirDerivWithin_span (shoe_x p)).scalar]

lemma m_bound (p) : h p.1 * m p ≼ₚ 1 := by
  ctrop [(m_jet p).scalar]

lemma b_bound (p) : h p.1 ^ 2 * ChargingGeometry.jacobi p ≼ₐ crpow clogN 1.8 := by
  obtain ⟨a, b⟩ := limited_m p
  unfold quantum at a b
  unfold ChargingGeometry.jacobi
  ctrop [a, b]

lemma len_jet (t) : Jet (pulse t) len t (len t) := by
  refine ⟨regular_len.atPoint, fun ds hd => ?_⟩
  unfold len arc
  rw [cds_total regular_g]
  let vs := ds.map fun d => (d, (0 : 𝓡))
  have b (x) : cds univ vs g (t, x) ≼ₚ g (t, x) := by
    have h := (jet_speed (t, x)).bound vs (by
      intro v hv
      obtain ⟨d, hm, rfl⟩ := List.mem_map.mp hv
      exact ⟨hd d hm, show 0 * _ ≼ₚ _ by ctrop⟩)
    change cds univ vs speedo (t, x) ≼ₚ speedo (t, x)
    actrop [h]
  have w := weight_intervalIntegral (regular_right (regular_g.cds uniqueDiffOn_univ vs) t)
    (regular_right regular_g t)
    (fun _ => (g_pos _).ne') b 1
  show cmag (intervalIntegral 0 1 fun x => cds univ vs g (t, x)) ≼ₚ _
  actrop [w]

omit [Film] [Score] [Track] [Motion] in
lemma h_span (t) : VSpan .poly (pulse t) (h t)⁻¹ 1 :=
  scalar_span (ChargingGeometry.h_pos t).ne' (pulse_h t) (by ctrop)

lemma mu_jet (t) : Jet (pulse t) mu t (h t)⁻¹ :=
  (((len_jet t).offset.dirDerivWithin_span (h_span t)).div (len_jet t) (len_pos t).ne'
    (by ctrop)).mono (by ctrop)

lemma mu_bound (t) : h t * mu t ≼ₚ 1 := by ctrop [(mu_jet t).scalar]

lemma mu_t (t) : h t ^ 2 * dirDerivWithin univ 1 mu t ≼ₚ 1 := by
  ctrop [((mu_jet t).offset.dirDerivWithin_span (h_span t)).scalar]

lemma price_mu (t) : Price t (fun p => h t * mu p.1) where
  reg := (RegularOn.const _).mul (regular_mu.after RegularOn.id.fst)
  jet _ := ((VJet.const (A := h t) (by actrop)).mul
    ((mu_jet t).comp windage_time)).mono (by ctrop)

/-- Cargo giving (via zero mean and integration) the primitive `accel`,
scaled by a time unit. -/
def dash (t) (p) := h t * strainDefect p

lemma dash_accel (t) : strip (dash t) = fun p => h t * accel p := by
  funext p
  exact intervalIntegral_smul ((regular_right regular_strainDefect p.1).ni.onSet) _

lemma dash_even (t) : EvenCargo t (dash t) where
  mean u := by simp only [dash_accel, accel_one, mul_zero]
  cargo := by
    refine ⟨_, (price_node t kboost).sub (price_mu t), ?_⟩
    funext p
    change h t * strainDefect p = g p * (boost (now _ p) - h t * mu p.1)
    rw [← scaled_m, strainDefect]
    ring

lemma accel_bounds (p : Plane) (hb : Balanced (frame p.1)) :
    h p.1 * accel p ≼ₚ 1 ∧
    h p.1 ^ 2 * dirDerivWithin univ (1, 0) accel p ≼ₚ 1 ∧
    h p.1 ^ 3 * cds univ [(1, 0), (1, 0)] accel p ≼ₚ 1 := by
  have d {f : Plane → 𝓡} (hf : Regular f) (c : 𝓡) :
      dirDerivWithin univ (dt p.1) (fun p => c * f p) =
        (fun z => (h p.1 * c) * dirDerivWithin univ (1, 0) f z) := by
    funext z
    rw [show dt p.1 = h p.1 • ((1, 0) : Plane) by simp [dt], dirDerivWithin_smul_dir,
        (hf.atPoint (x := z)).cdr.dirDerivWithin_const_mul, smul_eq_mul, mul_assoc]
  have b := (dash_even p.1).bounds hb (drift _) (speed_load _) p.2
  rw [dash_accel, cds_cons, cds_singleton, d regular_accel,
    d (regular_accel.cd uniqueDiffOn_univ _)] at b
  rw [pow_succ' _ 2, sq]
  exact b

end

/-! ## Choosing a transversal -/

open ChargingGeometry (budget)

variable [Film]

def flare (p) := cstep (radius p * budget⁻¹ - 1)
/-- Transversal obtained by interpolation from rotated unit tangent (in
thick regions) to radial direction (in very narrow neck). -/
def spar (p) := ((1 : 𝓡), 0) + flare p • ((tan p).2 - 1, -(tan p).1)

lemma regular_spar : Regular spar := by
  have rf := ((Film.regular.fst.mul (RegularOn.const budget⁻¹)).sub (.const 1)).cstep
  exact (RegularOn.const _).add (rf.smul ((regular_tan.snd.sub (.const _)).prod regular_tan.fst.neg))

lemma per_spar : Function.Periodic spar (0, 1) := by
  rintro ⟨t, x⟩
  have e : path (t, x + 1) = path (t, x) := (still t).period x
  simp [spar, flare, radius, tan, (still t).period_u x, e]

lemma tan_unit (p) : Meridian.dot (tan p) (tan p) = 1 := by
  have e : rad (tan p) = 1 := (still _).unit_rad _
  rw [Meridian.dot_self, ← sq_rad, e, one_pow]

lemma flare_ne {p} (h : flare p ≠ 1) : radius p ≺ₚ 1 := by
  have a : radius p * budget⁻¹ - 1 < 1 :=
    lt_of_not_ge fun e => h (cstep_one_of_one_le e)
  have b : radius p * budget⁻¹ < 2 := by linarith
  have r : 0 < radius p := (still _).radius _
  ctrop [b, r, ChargingGeometry.budget_pos, ChargingGeometry.budget_small]

lemma spar_disk {p} (h : 1 ≼ₚ radius p) :
    spar p = ((tan p).2, -(tan p).1) := by
  have f : flare p = 1 := by
    by_contra g
    ctrop (mode := polylog) [h, flare_ne g]
  simp [spar, f]

lemma spar_narrow {p} (h : ‖radius p‖ < 1) :
    spar p = (1, 0) := by
  have a : radius p * budget⁻¹ ≤ 1 := by ctrop (mode := fine) [h, ChargingGeometry.norm_budget]
  rw [spar, flare, cstep_zero_of_nonpos (sub_nonpos.mpr a), zero_smul, add_zero]

lemma spar_det (p) (up : radius p ≺ₚ 1 → 0 < (tan p).2) :
    1 / 2 ≤ wedge (spar p) (tan p) := by
  have e := tan_unit p
  unfold Meridian.dot at e
  have d : wedge (spar p) (tan p) =
      1 - (1 - flare p) * (1 - (tan p).2) := by
    simp [wedge, spar]
    linear_combination flare p * e
  rw [d]
  by_cases h : flare p = 1
  · rw [h]; norm_num
  have a : 1 - (tan p).2 ≼ₚ radius p ^ 2 := (still _).lag _ up
  rw [le_sub_comm, show (1 : 𝓡) - 1 / 2 = 1 / 2 by norm_num]
  have f : flare p ≤ 1 := cstep_le_one _
  have g : 0 ≤ flare p := cstep_nonneg _
  ctrop (mode := polylog) [a, flare_ne h, f, g]

variable [Score] [Track]
local instance rig : Wind := setWind spar
variable [Motion]
attribute [local instance] shape

lemma flare_jet (p) : JetBound (cap p) flare p 1 := by
  have k : JetBound (cap p) (fun p => radius p * budget⁻¹ - 1) p 1 :=
    (((Y_jet p).fst.mul (JetBound.const _)).sub
      (JetBound.const _)).mono (by simp [ChargingGeometry.norm_budget])
  exact JetBound.comp_ball (f := fun p => radius p * budget⁻¹ - 1) (cjet_cstep _) k

lemma tan_jet (p) : JetBound (cap p) tan p 1 := by
  rw [← tangent_eq]
  exact jet_arc_deriv (Y_jet p)

lemma spar_jet (p) : JetBound (cap p) spar p 1 :=
  ((JetBound.const _).add ((flare_jet p).smul (((tan_jet p).snd.sub (JetBound.const _)).prod
    (tan_jet p).fst.neg))).mono (by simp [Prod.norm_def])

lemma rest {t v} (h : frame t = frame v) (z : tone t = 0) : RestAt t v where
  Y x := congrFun h _
  g x := congrArg (speed · x) h
  nu x := by
    change spar _ = spar _
    have e : radius (t, x) = radius (v, x) := congrArg Prod.fst (congrFun h _)
    have f : tan (t, x) = tan (v, x) := congrArg (unit · x) h
    simp [spar, flare, e, f]
  potential _ := by
    change Chord.phi (tone t, _) = 0
    rw [z, Chord.phi_zero]
  u _ := by
    change Chord.wind (tone t, _) = 0
    rw [z, Chord.wind_zero]

end HarmonicTransfer.MovingLoop.Loom

end

end OAI.MathematicalPhysics.NavierStokes
