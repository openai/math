module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.ExecVerifyGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStudio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Across

/-!
# Template search for the ticket

Verification Vq, Vs, at the boundary of ordinary estimates with execution.
We specify a search problem over real arrays.

* `Trial`: proposed solution fields and coefficients, including a linear
  impulse response.
* `Catalog`: template parameters to decode a trial from unit-box real keys.
  `Catalog.raw` decodes from the box; `Trial.canon` projects to canonical
  representatives from chamber values.
* `Trial.score`: the test functional, built from values and derivatives.
  We use it on canonical trials. We permit a small perturbation of the tilt
  input for evaluation.
* `Verified`: the intended ordinary estimates for this search problem,
  **uniform** near the generic station. As cutoff is increased there are
  robustly good codes; and every code with a good score gives readings close
  to the true fields. All candidate fields have strong priors and are
  localized about the generic station fields, so that one can evaluate
  the tests even on *bad* candidates.
* `TemplateAPI`: actual presses have this verification property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra EAlg Ground Feas Set Filter
open scoped FastInstances Weyl.Fast

inductive Pulse
  | tape (m : Weyl.Mono) (i j : Fin 2)
  | force (f : Field)
  deriving Inhabited

def Pulse.drive (θ : Turf) (u : Page) : Pulse → Drive
  | .tape m i j => pageKick m i j θ u
  | .force f => Drive.accel f

def Pulse.good (θ : Turf) (H : ℝ) : Pulse → Prop
  | .tape m _ _ => m.depth ≤ θ.B
  | .force f => LocalForce θ f H

abbrev Call := ℕ × Req

abbrev Tilt := Hb.TiltKey → ℝ

variable {θ : Turf} (p : Press θ)

abbrev Ctrl := V p.desk.n × Volts p.desk.B

def Trial := (Ctrl p × Field) × (Strand θ × Strand θ)

namespace Trial

instance : AddCommGroup (Trial p) := by unfold Trial; infer_instance
instance : Module ℝ (Trial p) :=
  inferInstanceAs (Module ℝ ((Ctrl p × Field) × (Strand θ × Strand θ)))
instance : Inhabited (Trial p) := ⟨0⟩

variable {p}

def mk (ctrl : Ctrl p) (v : Field) (base kick : Strand θ) : Trial p :=
  ((ctrl,v),base,kick)

def ctrl : Trial p →ₗ[ℝ] Ctrl p := (LinearMap.fst ..).comp (LinearMap.fst ..)
def v : Trial p →ₗ[ℝ] Field := (LinearMap.snd ..).comp (LinearMap.fst ..)
def base : Trial p →ₗ[ℝ] Strand θ := (LinearMap.fst ..).comp (LinearMap.snd ..)
def kick : Trial p →ₗ[ℝ] Strand θ := (LinearMap.snd ..).comp (LinearMap.snd ..)

section
variable (a : Ctrl p) (u : Field) (s z : Strand θ)

@[simp] lemma ctrl_mk : (mk a u s z).ctrl = a := rfl
@[simp] lemma v_mk : (mk a u s z).v = u := rfl
@[simp] lemma base_mk : (mk a u s z).base = s := rfl
@[simp] lemma kick_mk : (mk a u s z).kick = z := rfl

@[ext]
lemma ext {x y : Trial p} (hc : x.ctrl = y.ctrl) (hv : x.v = y.v)
    (hb : x.base = y.base) (hk : x.kick = y.kick) : x = y :=
  Prod.ext (Prod.ext hc hv) (Prod.ext hb hk)
end

variable (x : Trial p) (w : Call) (l : Pulse)

abbrev delta : V p.desk.n := x.ctrl.1
abbrev z : Volts p.desk.B := x.ctrl.2

def blend : Entry := (p.series w.1).blend x.z
def tape : Page := ((p.series w.1).play x.z x.delta).1
abbrev xi : Ha.Slots ℝ := (x.blend w).2.1
abbrev knobs : Hb.Knob → ℝ := (x.blend w).2.2

def run : Run θ :=
  { p.base.toRun with
    rates := (p.feed w.1 w.2).rates
    k := (p.feed w.1 w.2).k
    u := x.base.u
    slots := x.base.q
    v := x.v
    tape := x.tape w
    xi := x.xi w }

def cmd (η : Tilt) : Cmd :=
  { p.base.cmd with
    knobs := x.knobs w
    slip := w.2.slip
    tilt := η }

def orb : Orbit θ :=
  .mk (.mk 0 (fun _ => x.tape w) (p.feed w.1 w.2).rates) x.base

def drive : Drive := l.drive θ (x.tape w)
def pulse : Orbit θ := .mk (x.drive w l) x.kick

end Trial

def answer [Tracks] (w : Call) (l : Pulse) : Song θ :=
  let t := p.ticket w.1 w.2
  t.response (l.drive θ t.tape)

def actual [Cusp.Engine] [Tracks] (w : Call) (l : Pulse) : Trial p :=
  let t := p.shot w.1 w.2
  .mk (t.delta, t.z) t.v (loopOrbit t.toTake).strand
    (tangent t.toTake (answer p w l)).strand

def Strand.canon : Module.End ℝ (Strand θ) where
  toFun s := .mk (Phi.canon s.u) s.q (Phi.canon s.y)
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp

def eCanon : Module.End ℝ Field :=
  (Ha.canonE p.base.cap).compLeft _

def Trial.canon {p : Press θ} : Module.End ℝ (Trial p) where
  toFun x := .mk x.ctrl (eCanon p x.v) x.base.canon x.kick.canon
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp

namespace Trial

variable {p} (x : Trial p) (w : Call)

/-- Meter errors (detuning array, board). -/
def errors (η : Tilt) : (p.base.cmd.job.c.nodes → ℝ) × Volts p.desk.B :=
  (fun i => (x.run w).detune (x.cmd w η) i,
   fun i => (x.run w).outputs (x.cmd w η) i - p.target w.2 i)

end Trial

/-- Take-shaped input for an I test. Only used in expressions not
mentioning the (placeholder) page. -/
def rig (w : Call) (o : Orbit θ) : Take θ :=
  { p.base.toTake with k := (p.feed w.1 w.2).k, rates := o.rates, u := o.u, slots := o.q }

def signal [Cusp.Engine] (w : Call) (o : Orbit θ) : Strand θ :=
  let τ := rig p w o
  let cusp := τ.tip.play τ.cut τ.P o.tape
  .mk (τ.F - o.force) τ.tip.err (o.u - cusp - o.y)

set_option backward.isDefEq.respectTransparency.types false in
inductive Check
  | both
  | east
  | rim
  deriving Fintype

instance : Nonempty Check := ⟨.east⟩

def Check.region : Check → Set (V 3)
  | .both => Ha.ki
  | .east => Ha.ke p.base.cap
  | .rim => Ha.ke 0.133

def Dial.window (d : Dial θ) : Set ℝ := Icc (-(2*d.n : ℝ)) (2*d.n)

abbrev Point4 := ℝ × V 3

namespace Trial
variable [Cusp.Engine] {p} (x : Trial p) (w : Call) (l : Pulse) (d : Dial θ)

def perturbed : Orbit θ := x.orb w + d.probe • x.pulse w l

def height : Check → Point4 → ℝ
  | .both => fun z =>
    max ‖tap z.1 z.2 (signal p w (x.orb w))‖
      ‖tap z.1 z.2 (signal p w (x.perturbed w l d))‖
  | .east => fun z => ‖(p.base.east.expand (x.xi w)).F x.v z.1 z.2‖
  | .rim => fun z => ‖x.v z.1 z.2 - Ha.across x.base.u z.1 z.2‖

def peak (c : Check) : ℝ :=
  sSup ((x.height w l d c) '' (d.window ×ˢ c.region p))

def score (η : Tilt) : ℝ :=
  max ‖x.errors w η‖ (d.fee (-170) * ⨆ c, x.peak w l d c)

/-- Global in time. -/
def Smooth (C : ℝ) : Prop :=
  ∀ c : Check, ∀ a b : Point4, a.2 ∈ c.region p → b.2 ∈ c.region p →
    dist (x.height w l d c a) (x.height w l d c b) ≤ C * dist a b

lemma errors_le (η : Tilt) : ‖x.errors w η‖ ≤ x.score w l d η :=
  le_max_left ..

lemma score_nonneg (η : Tilt) : 0 ≤ x.score w l d η :=
  (norm_nonneg _).trans (x.errors_le ..)

end Trial

/-! ## Catalog -/

abbrev Slot (θ : Turf) := Cusp.Slots θ

structure Media (θ : Turf) where
  u : Cart (Ten ℝ)
  q : Cart (Slot θ)
  y : Cart (Ten ℝ)

structure Catalog (θ : Turf) where
  base : Media θ
  kick : Media θ
  v : Cart (Ten ℝ)
  dial : ℚ

abbrev Channels (θ : Turf) := Lines (Ten ℝ) ⊕ Lines (Slot θ) ⊕ Lines (Ten ℝ)
abbrev Controls := Fin p.desk.n ⊕ p.desk.B
abbrev Labels := (Controls p ⊕ Lines (Ten ℝ)) ⊕ (Channels θ ⊕ Channels θ)

namespace Keys

variable {I J : Type}

def left : Keys (I ⊕ J) →ₗ[ℝ] Keys I where
  toFun a i := a (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def right : Keys (I ⊕ J) →ₗ[ℝ] Keys J where
  toFun a j := a (.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def join (a : Keys I) (b : Keys J) : Keys (I ⊕ J) := Sum.elim a b

def Same (d : Dial θ) (a b : Keys I) :=
  ∀ l (i : ℤ) k, |i| ≤ d.n → k ∈ Codec.box d.n → a l i k = b l i k

variable {a b : Keys (I ⊕ J)} {d : Dial θ}

lemma Same.left (h : Same d a b) : Same d a.left b.left :=
  fun i => h (.inl i)
lemma Same.right (h : Same d a b) : Same d a.right b.right :=
  fun j => h (.inr j)

end Keys

def unroll : Keys (Controls p) →ₗ[ℝ] Ctrl p where
  toFun a := (fun i => a (.inl i) 0 0, fun j => a (.inr j) 0 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p}

def Media.decode (g : Media θ) (m : Codec.Panel.Mode) (d : Dial θ) (a : Keys (Channels θ)) :
    Strand θ :=
  .mk (Cell.render ⟨m,false⟩ d g.u a.left)
    (fun t => Cell.render ⟨m,false⟩ d g.q a.right.left t 0)
    (Cell.render ⟨m,true⟩ d g.y a.right.right)

def Catalog.raw (g : Catalog θ) (d : Dial θ) (a : Keys (Labels p)) : Trial p :=
  .mk ((g.dial : ℝ) • unroll p a.left.left)
    (Cell.render ⟨.loop p.base.P,false⟩ d g.v a.left.right)
    (g.base.decode (.loop p.base.P) d a.right.left)
    (g.kick.decode .run d a.right.right)

namespace Keys.Same

variable {d : Dial θ}

lemma decode {a b : Keys (Channels θ)} (h : Same d a b)
    (g : Media θ) (m : Codec.Panel.Mode) :
    g.decode m d a = g.decode m d b := by
  simp only [Media.decode]
  rw [Cell.compatible _ _ _ h.left, Cell.compatible _ _ _ h.right.left,
    Cell.compatible _ _ _ h.right.right]

lemma unroll {a b : Keys (Controls p)} (h : Same d a b) :
    unroll p a = unroll p b := by
  have k (i) := h i 0 0 (by simp) (by simp [Codec.box, Pi.le_def])
  exact Prod.ext (funext fun i => k _) (funext fun i => k _)

lemma raw {a b : Keys (Labels p)} (h : Same d a b) (g : Catalog θ) :
    g.raw d a = g.raw d b := by
  rw [Catalog.raw, Catalog.raw, h.left.left.unroll, Cell.compatible _ _ _ h.left.right,
    h.right.left.decode, h.right.right.decode]

end Keys.Same

/-! ## Verification property -/

def distance (i j : ℕ) : Gauge (Trial p) :=
  (Gauge.ofNorm.prod (Iso j univ)).prod ((strings i univ).prod (strings i univ))

abbrev gauge (i : ℕ) : Gauge (Trial p) := distance i i

abbrev readGauge : Gauge (Trial p) := distance (bar θ 645) (bar θ 100)

def center [Cusp.Engine] (p : Press θ) : Trial p :=
  .mk 0 p.base.v (loopOrbit p.base.toTake).strand 0

def Trial.mute : Module.End ℝ (Trial p) where
  toFun x := .mk x.ctrl x.v x.base 0
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp

structure Strand.Tiled (s : Strand θ) : Prop where
  u : Per s.u univ
  y : Per s.y univ

namespace Trial

structure Tiled (x : Trial p) : Prop where
  base : x.base.Tiled
  kick : x.kick.Tiled
  v : Per x.v univ

structure Looped (x : Trial p) : Prop where
  u : Function.Periodic x.base.u p.base.P
  q : Function.Periodic x.base.q p.base.P
  y : Function.Periodic x.base.y p.base.P
  v : Function.Periodic x.v p.base.P

structure Prior [Cusp.Engine] (x : Trial p) (C r : ℝ) : Prop where
  tiled : x.Tiled
  looped : x.Looped
  bound : gauge (bar θ 790) x C
  near : gauge (bar θ 790) (x.mute - center p) r

end Trial

def Strand.Synced (s : Strand θ) : Prop :=
  ∀ t, ∀ x ∈ Ha.ki, tap t x s.canon = tap t x s

variable [Cusp.Engine]

/-! ### Safety margins -/

section Safe
omit [Cusp.Engine]

variable {E : Type} [NormedAddCommGroup E] {P : E → Prop}

/-- Compact guard region for a test-domain condition, in a finite-dimensional space. -/
def margin (P : E → Prop) (C : ℝ) : Set E :=
  {x | ‖x‖ ≤ C} ∩ {x | ∀ y, ¬ P y → (|C|+1)⁻¹ ≤ dist x y}

lemma compact_margin [ProperSpace E] (P : E → Prop) (C : ℝ) :
    IsCompact (margin P C) := by
  refine IsCompact.inter_right ?_ ?_
  · simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:E) C
  · simp only [ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))

lemma margin_safe {C} {x} (h : x ∈ margin P C) : P x := by
  by_contra e
  exact not_lt_of_ge (h.2 x e) (by rw [dist_self]; positivity)

/-- At unlimited radius every safe compact is inside, for an open condition. -/
lemma eventually_margin {C : Hy ℝ} (h : Near atTop C)
    {s : Set E} (hs : IsCompact s) (safe : ∀ x ∈ s, ∀ᶠ y in nhds x, P y) :
    Ev (s ⊆ margin P C) := by
  obtain ⟨R,b⟩ := (hs.image continuous_norm).bddAbove
  obtain ⟨δ,pos,d⟩ := hs.exists_thickening_subset_open isOpen_interior
    (t := interior {x | P x}) (fun x hx => mem_interior_iff_mem_nhds.mpr (safe x hx))
  filter_upwards [Filter.Tendsto.eventually h (eventually_ge_atTop R),
    Filter.Tendsto.eventually h (eventually_ge_atTop δ⁻¹)]
    with i r l x hx
  refine ⟨(b (mem_image_of_mem _ hx)).trans r, fun y hy => ?_⟩
  by_contra! a
  have e : dist y x < δ := by
    rw [dist_comm]
    apply a.trans_le
    rw [inv_le_comm₀ (by positivity) pos]
    exact l.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact hy (interior_subset (d (Metric.mem_thickening_iff.mpr ⟨x,hx,e⟩)))

end Safe

open scoped Cusp.Fast in
structure Guard (w : Call) (o : Orbit θ) (C : ℝ) (p : Press θ) : Prop where
  tape : Cusp.tape θ p.base.P 0 C o.tape C
  lens (t) : (rig p w o).tip.lens (Cusp.depth θ) t ∈
    margin (fun a => a.view.Well p.base.cut) C
  tip (t) : sp ((rig p w o).tip.tip t) ∈ Ha.ki
  good (t y) : y ∈ Ha.ki → o.u t y ∈ margin Reduced.Good C

structure Trial.Safe (x : Trial p) (w : Call) (l : Pulse) (d : Dial θ) (C r : ℝ) : Prop where
  pos : 0 < C
  orb : Guard w (x.orb w) C p
  plus : Guard w (x.perturbed w l d) C p
  east (t y) : y ∈ Ha.ke p.base.cap → x.v t y ∈ margin Reduced.Good C
  switch (z) : sp z ∈ Ha.ke 0.133 → C⁻¹ ≤ Ha.switched x.base.u z 1 1
  knobs (k) : |x.knobs w k - p.base.cmd.knobs k| ≤ r
  slip (n) : |w.2.slip n| ≤ r
  mom : Weyl.Mom θ.B (x.tape w)

/-! ### Certification -/

structure Trial.Ready (x : Trial p) (w : Call) (l : Pulse) (d : Dial θ) (C r : ℝ) : Prop where
  raw : x.Prior C r
  canon : x.canon.Prior C r
  safe : x.canon.Safe w l d C r
  base : x.base.Synced
  kick : x.kick.Synced
  v : ∀ t, EqOn (x.canon.v t) (x.v t) (Ha.ke p.base.cap)
  smooth : x.canon.Smooth w l d C

def Catalog.score (g : Catalog θ) (w : Call) (l : Pulse) (d : Dial θ) (η : Tilt)
    (a : Keys (Labels p)) : ℝ :=
  (g.raw d a).canon.score w l d η

variable [Tracks] (p)

/-- Certification for a choice of search parameters and inputs. -/
structure Specs (g : Catalog θ) (C r : ℝ)
    (w : Call) (l : Pulse) (d : Dial θ) (η : Tilt) (error : ℝ) : Prop where
  ready (a : Keys (Labels p)) : holds a 1 → (g.raw d a).Ready w l d C r
  robust : ∃ a : Keys (Labels p), holds a 1 ∧
    ∀ b, holds b 1 → holds (b-a) (d.fee 400) → g.score w l d η b ≤ C * error
  accuracy (a : Keys (Labels p)) : holds a 1 →
    readGauge ((g.raw d a).canon - actual p w l) (C * (error + g.score w l d η a))

def Surrogate (w : Call) (η : Tilt) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ i ∈ p.base.cmd.job.tilts, |η i - w.2.tilt i| ≤ Δ

def Validated (g : Catalog θ) (N : ℕ) (H C r : ℝ) (w : Call) : Prop :=
  ∀ (l : Pulse) (d : Dial θ) (η : Tilt) (Δ : ℝ), l.good θ H → N ≤ d.n →
    Surrogate p w η Δ → Δ ≤ (N+1:ℝ)⁻¹ →
    Specs p g C r w l d η (d.floorCost + Δ)

def Verified : Prop :=
  ∀ H : ℝ, ∃ C > 0, ∀ r > 0, ∃ (g : Catalog θ) (N : ℕ),
    ∀ᶠ w in p.roll, Validated p g N H C r w

class TemplateAPI [Studio] : Prop where
  verified : Ev (Verified press)

/-! ## Pointwise Lipschitz estimates -/

omit [Cusp.Engine] [Tracks]
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] {k : ℕ} {R : ℝ}

lemma cube_lip (hk : 1 ≤ k) {f : E → F} (h : Gauge.ofNorm.cube k univ f R)
    (a b : E) : ‖f a - f b‖ ≤ R * ‖a - b‖ := by
  simpa only [div_one] using
    (Gauge.cube_ofNorm_iff.mp h).2.norm_sub_le_convex one_pos one_pos (convex_univ)
      hk (mem_univ a) (mem_univ b)

lemma iso_lip (hk : 1 ≤ k) {f : Ground F} (h : Iso k univ f R)
    (a b : Point4) : ‖f a.1 a.2 - f b.1 b.2‖ ≤ R * ‖a - b‖ := by
  rw [← uncurry_tx f a.1, ← uncurry_tx f b.1, Prod.norm_def]
  exact (cube_lip hk (f := f.uncurry) h _ _).trans_eq (by rw [← tx_sub, norm_tx]; rfl)

lemma tap_lip (hk : 1 ≤ k) {s : Strand θ} (h : strings k univ s R)
    (a b : Point4) : ‖tap a.1 a.2 s - tap b.1 b.2 s‖ ≤ R * ‖a - b‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (iso_lip hk h.1.1 a b) (max_le
    ((cube_lip hk h.1.2 a.1 b.1).trans (mul_le_mul_of_nonneg_left
      (norm_fst_le (a-b)) h.1.2.1)) (iso_lip hk h.2 a b))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
