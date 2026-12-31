module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.PilotFlag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonCcKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.KernelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialTwin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec

/-!
# Dressing the loom

Construction of the tuner and pilot, using a large (but YY-standard)
global boost to make the required masses small enough for tuning.
This includes estimates on a live trial and on the calendar, and execution. For
output quality see Sew.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow Ultra.UPar

section

open Ultra Param Cal Code Stab Pass Shine Matrix
open EAlg (Ten SymIx)
open Pulp (seed)
open Pass.Paint (ideal pair)

open scoped Matrix.Norms.Elementwise

/- This is internal to one synthesis construction; work under a common
bundle of earlier contracts (including some that matter only later).
Instances are assembled at project roots.
-/

set_option linter.unusedSectionVars false

variable [Built] [Device] [Program] [Bench] [Stock] [Scope]
variable [Colors] [Flags] [Ink] [Paint] [Shapes] [Pulp] [Wind]
variable {t u : Hy Trial} {y : Hy ℕ} {g : Hy Gate} {p : Hy Span}
variable {w : Hy Wire} {d : Hy Terminal}

/-! ## Circuit lemmas and TT bounds -/

abbrev Hot (g : Hy Gate) := Ev (g ∈ layout.emitters)

abbrev SocketMem (p : Hy Span) := Ev (p.Ok circuit)

abbrev PathMem (w : Hy Wire) := Ev (w ∈ layout.wires)

abbrev Last (d : Hy Terminal) := Ev (d ∈ layout.terms)

abbrev Sentry (g : Hy Gate) := Ev (g ∈ layout.gates ∧ layout.dark g)

def Plugs (p : Hy Span) (b : Hy Bool) := SocketMem p ∧ Ev (p.island = b)

variable [BuiltOK] [ColorsOK] [FlagsOK] [KickOK] [Quad.KernelOK] [PaletteOK]
variable [ShapesOK] [PulpOK] [WindOK]

theorem SocketMem.src (h : SocketMem p) : Ev (p.src.cord ∈ circuit.cords) :=
  filter_all _ => circuit.mem_sockets.mp (¡h).src

theorem SocketMem.dst (h : SocketMem p) : Ev (p.dst.cord ∈ circuit.cords) :=
  filter_all _ => circuit.mem_sockets.mp (¡h).dst

theorem Hot.gate (h : Hot g) : Ev (g ∈ layout.gates) :=
  filter_all _ => (layout.mem_emitters.mp ¡h).1

theorem Hot.kind (h : Hot g) : Ev (g.kind ≠ .write) :=
  filter_all _ => (layout.mem_emitters.mp ¡h).2

theorem Hot.last (h : Hot g) (i : Hy (Fin 4)) : Last ⟨g, i⟩ :=
  filter_all _ => layout.mem_terms.mpr ¡h.gate

theorem PathMem.hot (h : PathMem w) : Hot w.src :=
  filter_all _ => (¡BuiltOK.valid).src ¡h

theorem PathMem.dst (h : PathMem w) : Last w.dst :=
  filter_all _ => (¡BuiltOK.valid).dst ¡h

theorem PathMem.bank (h : PathMem w) : Ev (w.src.outBank = w.dst.gate.bank) :=
  filter_all _ => (¡BuiltOK.valid).bank ¡h

theorem Hot.plug (h : Hot g) : Plugs (startSpan g) g.outBank :=
  ⟨filter_all _ => (¡BuiltOK.valid).start_ok ¡h, .of_forall rfl⟩

theorem Hot.left (h : Hot g) (j : Hy (Fin 2)) (b : Hy Bool) :
    Plugs (polarLeft g j b) g.outBank :=
  ⟨filter_all _ => (¡BuiltOK.valid).polarLeft_ok ¡h j b, .of_forall rfl⟩

theorem Hot.right (h : Hot g) (j : Hy (Fin 2)) (b : Hy Bool) :
    Plugs (polarRight g j b) g.outBank :=
  ⟨filter_all _ => (¡BuiltOK.valid).polarRight_ok ¡h j b, .of_forall rfl⟩

theorem Sentry.left (h : Sentry g) : Plugs (layout.sensorLeft g) g.bank :=
  ⟨filter_all _ => (¡BuiltOK.valid).sensorLeft_ok (¡h).1, .of_forall rfl⟩

theorem Sentry.right (h : Sentry g) : Plugs (layout.sensorRight g) g.bank :=
  ⟨filter_all _ => (¡BuiltOK.valid).sensorRight_ok (¡h).1, .of_forall rfl⟩

theorem Last.plug (h : Last d) : Plugs (layout.lastSpan d) d.gate.bank :=
  ⟨filter_all _ => (¡BuiltOK.valid).last_ok ¡h, .of_forall rfl⟩

theorem path_plug {r : Hy Route} {n : Hy ℕ} (h : PathMem r.wire)
    (hn : Ev (n < layout.len r.wire)) : Plugs (layout.span r n) r.wire.src.outBank :=
  ⟨filter_all _ => (¡BuiltOK.valid).span_ok (layout.mem_paths.mpr ¡h) ¡hn,
   filter_all _ => by
     change ((layout.span r n).node layout.toCircuit).bank = _
     rw [layout.span_node, (¡BuiltOK.valid).node_bank ¡h]
     exact (¡h.bank).symm⟩

theorem PathMem.plain {n : Hy ℕ} (h : PathMem w) (hn : Ev (n ∈ plains w)) :
    Plugs (Helix.plain w n) w.src.outBank :=
  path_plug h (hn.mono fun hn => Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1)

theorem PathMem.coeff (h : PathMem w) : Cap (coeff w) :=
  .std (BuiltOK.std_coeff.app (std_wire h))

theorem PathMem.bare (h : PathMem w) : Std YY (bare w) := by
  unfold Helix.bare slots
  ustd [BuiltOK.std_layout, std_wire h]

theorem PathMem.plains (h : PathMem w) : Std YY (plains w) := by
  unfold Helix.plains
  ustd [BuiltOK.std_layout, std_wire h]

theorem seed_peg : Peg seed :=
  Peg.std ((PulpOK.std.mono (by decide)).map fun f => (f .W 0 0 0).1 0) PulpOK.seed_ne

theorem ratio_cap : Cap ratio := .std (ShapesOK.std_ratio.mono (by decide))

section
variable [Scale]

abbrev Seat := InkSlot
abbrev Lit (t : Hy Trial) (g : Hy Gate) := Hot g ∧ Wired t g.outBank
abbrev Run (t : Hy Trial) (w : Hy Wire) := PathMem w ∧ Wired t w.src.outBank
abbrev Deep (t : Hy Trial) (g : Hy Gate) := Sentry g ∧ Wired t g.bank

theorem Run.lit (h : Run t w) : Lit t w.src := ⟨h.1.hot, h.2⟩

theorem wire {b c : Hy Bool} (h : Wired t b) (e : Ev (c = b)) : Wired t c :=
  ⟨h.1, filter_all _ => (congrArg t.Q ¡e).trans ¡(h.2)⟩

theorem powered {b : Hy Bool} (h : Trial.On t y) (e : Ev (b = Calendar.bank y)) : Wired t b :=
  wire ⟨h.live, h.Q⟩ e

theorem Plugs.atBank {b : Hy Bool} (p' : Plugs p b) (h : Wired t b) : Seat t p :=
  ⟨p'.1, wire h p'.2⟩

theorem Seat.src (h : Seat t p) : PolFlag.Sound (flag t p.src) :=
  FlagsOK.sound h.2.1.tiny (SocketMem.src h.1)

theorem Seat.dst (h : Seat t p) : PolFlag.Sound (flag t p.dst) :=
  FlagsOK.sound h.2.1.tiny (SocketMem.dst h.1)

theorem Seat.glint (h : Seat t p) (s : Hy (Fin 2)) : Peg (tt t p s) :=
  PaletteOK.tt h s

theorem Seat.cap (h : Seat t p) : Cap (ideal t p) :=
  PaletteOK.ideal h

theorem Seat.clean (h : Seat t p) : Ev (Clean t p) := by
  have hn : Ev (∀ s, tt t p s ≠ 0) := ev_forall.mpr fun s => (h.glint s).ne
  exact filter_all _ => ⟨¡h.src.ok, ¡(PaletteOK.polar h), ¡hn⟩

theorem unit_cap (s : Hy (Fin 2)) : Cap (E := Fin 2 → ℂ) (Pi.single s 1) :=
  .std (((Std.const Finset.univ).of_mem_fs (x := s) (.of_forall (Finset.mem_univ _))).map
    (fun s => Pi.single s 1))

theorem Seat.frame (h : Seat t p) (s : Hy (Fin 2)) : Cap (frame t p s) :=
  (h.glint s).inv.cap.smul (h.cap.mv (Cap.mv h.src.put (unit_cap s)))

theorem Seat.mouth (h : Seat t p) {x : Hy (Ten ℂ)} (hx : Cap x) (s : Hy (Fin 2)) :
    Cap (mouth t p x s) :=
  ((Cap.mv h.dst.see (h.cap.mv hx)).app s).div (h.glint s)

theorem Lit.seat (h : Lit t g) : Seat t (startSpan g) := h.1.plug.atBank h.2

/-- Calendar normalization before the Jacobian. -/
def theta [UIdx] (t : Trial) (g : Gate) : ℝ :=
  (t.wave g.bank / t.wave g.outBank) ^ (4 * a + 2) * (2 * Real.pi) ^ 3

def jac [UIdx] (t : Trial) (g : Gate) : ℝ :=
  (Colors.hinge (factory t.req) g 0).jac 0

theorem theta_peg (ht : Trial.Live t) (g : Hy Gate) : Peg (theta t g) := by
  have e : Std YY (4 * a + 2) := by upar
  have he : Ev ((t.wave g.bank / t.wave g.outBank) ^ (4 * a + 2) =
      t.wave g.bank ^ (4 * a + 2) / t.wave g.outBank ^ (4 * a + 2)) :=
    filter_all _ => Real.div_rpow (¡(ht.wave_pos g.bank)).le (¡(ht.wave_pos g.outBank)).le _
  refine Peg.mul ?_ (.const _ (by positivity))
  have p : Ev (0 < hh ^ (4 * a + 2)) := ht.ok.pos.mono fun h => Real.rpow_pos_of_pos h _
  unfold Peg
  simp only [Real.norm_eq_abs]
  ugrow [he, p, ht.wave_rpow g.bank e, ht.wave_rpow g.outBank e]

theorem Lit.jac (h : Lit t g) : Peg (jac t g) := by
  have e : Helix.jac t g ≐[small] 1 :=
    (((ColorsOK.good h.2.1.tiny).at_cycle 0).logic h.1).jac_unit.center
  unfold Peg
  simp only [Real.norm_eq_abs]
  ugrow [e]

theorem Lit.gamma (h : Lit t g) : Peg (gamma t g) :=
  (theta_peg h.2.1 g).mul h.jac

theorem Hot.input (hg : Hot g) (i : Hy (Fin 4)) :
    Ev ((Hb.Socket.arm (.into ⟨g, i⟩)).cord ∈ circuit.cords) :=
  (hg.last i).mono fun e => circuit.arm_mem_cords.mpr (circuit.into_mem_arms.mpr e)

theorem Lit.kick (h : Lit t g) :
    ∃ c : Hy ℂ, Peg c ∧ Ev (PosKick t g c) ∧ Ev (kappa t g = Shine.gamma t g * c) := by
  have good : Ev (∀ i, (flag t (.arm (.into ⟨g, i⟩))).Ok) :=
    ev_forall.mpr fun i => (FlagsOK.sound h.2.1.tiny (h.1.input i)).ok
  obtain ⟨c, hc, e⟩ := KickOK.logic h.2.1.tiny h.1
  have k : Ev (PosKick t g c) := by
    filter_upwards [e] with _ e
    intro v z hv
    obtain ⟨h1, h2⟩ := e v (fun i => (hv i).1)
    exact ⟨h1, h2 z (fun i => (hv i).2)⟩
  exact ⟨c, hc, k, filter_all _ => kappa_eq ¡k ¡good⟩

theorem Lit.kappa (h : Lit t g) : Peg (kappa t g) := by
  obtain ⟨c, hc, _, e⟩ := h.kick
  exact (h.gamma.ofReal.mul hc).congr (e.mono Eq.symm)

theorem keys (a : Input) : ∏ i, ‖key (a i)‖ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (by
    intro i _; unfold key; split
    · rw [Pi.norm_single, norm_one]
    · simp)

theorem Lit.raw (h : Lit t g) (a : Hy Input) :
    Cap (Quad.kick (factory t.req) g (fun i => key (a i))) :=
  (Quad.KernelOK.bound h.2.1 h.1.gate _).trans (.of_le
    (.of_forall (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (.of_forall (keys _)))

theorem Lit.first (h : Lit t g) (a : Hy Input) : Cap (first t g a) :=
  h.gamma.ofReal.cap.smul (h.raw a)

theorem Lit.head (h : Lit t g) (a : Hy Input) (s : Hy (Fin 2)) : Cap (head t g a s) :=
  h.seat.mouth (h.first a) s

theorem Lit.left (h : Lit t g) (j : Hy (Fin 2)) (b : Hy Bool) : Seat t (polarLeft g j b) :=
  (h.1.left j b).atBank h.2

theorem Lit.right (h : Lit t g) (j : Hy (Fin 2)) (b : Hy Bool) : Seat t (polarRight g j b) :=
  (h.1.right j b).atBank h.2

theorem Lit.stripe (h : Lit t g) (j : Hy (Fin 2)) (b : Hy Bool) (s : Hy (Fin 2)) :
    Cap (stripe t g j b s) :=
  (((h.left j b).glint s).mul ((h.right j b).glint s)).cap

theorem Lit.stripes (h : Lit t g) (j : Hy (Fin 2)) : Peg (stripes t g j) :=
  PaletteOK.split h.1 h.2 j

theorem Lit.foil (h : Lit t g) (j : Hy (Fin 2)) (b : Hy Bool) : Cap (foil t g j b) := by
  refine Cap.div ?_ (h.stripes j)
  rcases em (Ev (b = true)) with hb|hb
  · exact (h.stripe j false 1).neg.congr (hb.mono fun e => (ite_eq_left e).symm)
  · exact (h.stripe j true 1).congr ((ev_not.mpr hb).mono fun e => (ite_eq_right e).symm)

theorem PathMem.seeds (h : PathMem w) : Peg (∏ _ ∈ Helix.bare w, seed) :=
  Peg.prod (x := fun _ => seed) h.bare fun _ _ => seed_peg

theorem Run.plain (h : Run t w) {n : Hy ℕ} (hn : Ev (n ∈ plains w)) : Seat t (plain w n) :=
  (h.1.plain hn).atBank h.2

theorem Run.core (h : Run t w) (s : Hy (Fin 2)) : Peg (core t w 1 s) :=
  (seed_peg.mul h.1.seeds).mul (Peg.prod
    (x := fun n => 1 * tt t (Helix.plain w n) s) h.1.plains
    fun _ hn => (Peg.const 1 one_ne_zero).mul ((h.plain hn).glint s))

theorem Run.modulator (h : Run t w) : Cap (modulator t w) :=
  h.1.coeff.div (h.lit.kappa.mul (h.core 0))

theorem Deep.left (h : Deep t g) : Seat t (layout.sensorLeft g) :=
  h.1.left.atBank h.2

theorem Deep.right (h : Deep t g) : Seat t (layout.sensorRight g) :=
  h.1.right.atBank h.2

theorem Deep.pair (h : Deep t g) : Cost 0 (pair t g) :=
  .of_one (PaletteOK.pair h)

theorem Deep.beta (h : Deep t g) (s : Hy (Fin 2)) : Cost 0 (beta t g s) := by
  have left := Cap.kin (d := 0) h.left.src.put
  have right := Cap.kin (d := 0) h.right.dst.see
  dsimp only [Helix.beta, div_eq_mul_inv]
  exact (((right.mat (.refl h.pair)).mat left).entry s s).src.mul_right
    ((h.left.glint s).mul (h.right.glint s)).inv.cap.cost

theorem Deep.dark (h : Deep t g) : Cost 0 (dark t g) :=
  (ratio_cap.mul seed_peg.cap).neg.cost.mul_left (h.beta 0)

theorem Deep.darkMass (h : Deep t g) : Cost ι (darkMass t g) := by
  have hw : Cost ι (t.wave g.bank ^ ι) := by
    refine Cost.of_real ((h.2.1.wave_rpow _ (by upar)).1.mono level_le_sub)
  exact hw.ofReal.mul_right h.dark

end

/-! ## Boost and tuning -/

open Wind (pick disk)

def Small (z : Hy ℂ) := Ev (‖z‖ ≤ (disk : ℝ))

theorem Small.hit {z : Hy ℂ} (h : Small z) : Ev (Pulp.mass (pick z) = z) :=
  filter_all _ => (¡WindOK.hit) z ¡h

theorem Small.pick {z : Hy ℂ} (h : Small z) : Cap (pick z) := WindOK.bound h

theorem Deep.small [Scale] (h : Deep t g) : Small (Helix.darkMass t g) := by
  have p : Ev (0 < (disk : ℝ)) := .of_forall WindOK.disk_pos
  have i := h.2.1.ok.strict_rpow (a := ι) (by upar) (by upar)
  unfold Small
  ugrow [h.darkMass.bound, i, p, Budget.Bound.const (b := sub) ((disk : ℝ)⁻¹)]

variable [Dock]

abbrev Listed (t : Hy Trial) (y : Hy ℕ) := Ev (listed t y)

abbrev Island (y : Hy ℕ) (b : Hy Bool) := Ev (b = Calendar.bank y)

/-- All polarizer and coefficient mass requests (before dividing by M). -/
def requisition [UIdx] (z : ℂ) : Prop :=
  ∃ t y, listed t y ∧
    ((∃ g j b, g ∈ layout.emitters ∧ g.outBank = Calendar.bank y ∧ z = foil t g j b) ∨
     (∃ w, w ∈ layout.wires ∧ w.src.outBank = Calendar.bank y ∧ z = modulator t w))

class Boost where
  gainN : Hy ℕ
  std : Std YY gainN
  pos : Ev (0 < gainN)
  shrink (z : Hy ℂ) : Ev (requisition z) → Small (z / gainN)

theorem requisition_cap [DockOK] (z : Hy ℂ) (hz : Ev (requisition z)) : Cap z := by
  unfold requisition at hz
  simp only [ev_exists, ev_and, ev_or] at hz
  obtain ⟨t, y, h, e⟩ := hz
  let : Scale := ⟨cal.h y⟩
  have on := (DockOK.mem t y h).2
  rcases e with ⟨g, j, b, hg, eg, e⟩|⟨w, hw, ew, e⟩
  · exact (Lit.foil ⟨hg, powered on eg⟩ j b).congr (e.mono Eq.symm)
  · exact (Run.modulator ⟨hw, powered on ew⟩).congr (e.mono Eq.symm)

theorem existsBoost [DockOK] : Nonempty Boost := by
  obtain ⟨C, ⟨D, hD, g⟩, _, e⟩ := small.uniform requisition norm (fun _ => 1) requisition_cap
  refine ⟨⟨_, hD.map (fun d => ⌈d / (disk : ℝ)⌉₊ + 1), .of_forall (Nat.succ_pos _), ?_⟩⟩
  intro z hz
  filter_upwards [hz, e, g] with _ hz e g
  rw [norm_div, Complex.norm_natCast]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  have l : ‖z‖ ≤ C := by simpa using e z hz
  refine ((l.trans (le_abs_self _)).trans g).trans ?_
  exact (div_le_iff₀' WindOK.disk_pos).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))

@[instance_reducible] def makeBoost [DockOK] : Boost := Classical.choice existsBoost

variable [Boost]
open Boost (gainN)

theorem peg_M : Peg (gainN : Hy ℂ) :=
  Peg.std (Boost.std.map Nat.cast) (Boost.pos.mono fun e => Nat.cast_ne_zero.mpr e.ne')

theorem peg_pow (n : ℕ) : Peg ((gainN : ℂ) ^ n) :=
  Peg.std ((Boost.std.map (Nat.cast (R := ℂ))).map (·^n)) (peg_M.ne.mono (pow_ne_zero _))

theorem Listed.foil (hl : Listed t y) (hg : Hot g) (eb : Island y g.outBank)
    (j : Hy (Fin 2)) (b : Hy Bool) : Small (foil t g j b / gainN) :=
  Boost.shrink _ (filter_all _ => ⟨t, y, ¡hl, .inl ⟨g, j, b, ¡hg, ¡eb, rfl⟩⟩)

theorem Listed.modulator (hl : Listed t y) (hw : PathMem w) (eb : Island y w.src.outBank) :
    Small (modulator t w / gainN) :=
  Boost.shrink _ (filter_all _ => ⟨t, y, ¡hl, .inr ⟨w, ¡hw, ¡eb, rfl⟩⟩)

theorem dial_cases {e : Hy Link} (he : Ev (e ∈ layout.links)) :
    Ev (∀ t, dial gainN t e = 0) ∨
    (∃ (g : Hy Gate) (j : Hy (Fin 2)) (b : Hy Bool), Hot g ∧ Ev (g.outBank = e.src.bank) ∧
      Ev (∀ t, dial gainN t e = pick (foil t g j b / gainN))) ∨
    (∃ w : Hy Wire, PathMem w ∧ Ev (w.src.outBank = e.src.bank) ∧
      Ev (∀ t, dial gainN t e = pick (modulator t w / gainN))) ∨
    (∃ g : Hy Gate, Sentry g ∧ Ev (g.bank = e.src.bank) ∧
      Ev (∀ t, dial gainN t e = pick (darkMass t g))) := by
  suffices Ev (
    (∀ t, dial gainN t e = 0) ∨
    (∃ g j b, g ∈ layout.emitters ∧ g.outBank = e.src.bank ∧
      ∀ t, dial gainN t e = pick (foil t g j b / gainN)) ∨
    (∃ w, w ∈ layout.wires ∧ w.src.outBank = e.src.bank ∧
      ∀ t, dial gainN t e = pick (modulator t w / gainN)) ∨
    (∃ g, (g ∈ layout.gates ∧ layout.dark g) ∧ g.bank = e.src.bank ∧
      ∀ t, dial gainN t e = pick (darkMass t g))) by
    simpa only [ev_or, ev_exists, ev_and, Hot, PathMem, Sentry] using this
  filter_upwards [he, BuiltOK.valid] with _ he v
  have r := v.role_spec he
  unfold dial
  generalize layout.role e = role at r ⊢
  cases role with
  | polarizer g j b =>
    exact .inr (.inl ⟨g, j, b, r.1, by rw [r.2]; rfl, fun _ => rfl⟩)
  | coeff w =>
    exact .inr (.inr (.inl ⟨w, r.1, by rw [r.2]; exact v.bank r.1, fun _ => rfl⟩))
  | sensor g =>
    exact .inr (.inr (.inr ⟨g, ⟨r.1, r.2.1⟩, by rw [r.2.2]; rfl, fun _ => rfl⟩))
  | _ => exact .inl fun _ => rfl

@[instance_reducible] def makeTuner : Tuner :=
  ⟨fun t _ => dial gainN t⟩

attribute [local instance] makeTuner

theorem Island.of {b c : Hy Bool} (h : Island y b) (e : Ev (c = b)) : Island y c :=
  filter_all _ => (¡e).trans ¡h

theorem dial_cap [Scale] (ht : Trial.On t y) (hl : Listed t y) {e : Hy Link}
    (he : Ev (e ∈ layout.links)) (hb : Island y e.src.bank) : Cap (dial gainN t e) := by
  rcases dial_cases he with h|⟨g, j, b, hg, eg, h⟩|⟨w, hw, ew, h⟩|⟨g, hg, eg, h⟩
  · exact Cap.zero.congr (h.mono fun f => (f t).symm)
  · exact (hl.foil hg (hb.of eg) j b).pick.congr (h.mono fun f => (f t).symm)
  · exact (hl.modulator hw (hb.of ew)).pick.congr (h.mono fun f => (f t).symm)
  · have d : Deep t g := ⟨hg, powered ht (hb.of eg)⟩
    exact d.small.pick.congr (h.mono fun f => (f t).symm)

theorem tunerOK : TunerOK where
  tilt _ ht _ hl _ e := by
    refine ⟨dial_cap ht hl (e.mono And.left) (e.mono And.right), .of_forall ?_⟩
    intro
    change dial gainN _ _ ≠ 0 → _
    unfold dial
    cases layout.role _ <;> simp [Trial.tiltable]

/-! ## Pilot and calendar lemmas

At emitters we use the frames at the auxiliary ticket so our contractions
are exact there. At write gates we use the actual ticket to match the flag.
(Write gates do not emit.) Tags only have to be available when powered.
-/

variable [Annual] [AnnualOK] [Schedule] [WriterMap] [ScheduleOK]

def power [UIdx] (i : ℤ) (d : Terminal) :=
  ∃ y, d.gate.bank = Calendar.bank y ∧ cal.active y i

def T [UIdx] (i : ℤ) : Trial := aux (cal.label i)
def U [UIdx] (i : ℤ) : Trial := actual (cal.label i)

open Classical in
def beacon [UIdx] (i : ℤ) (d : Terminal) : Ten ℂ :=
  if power i d then
    if d.gate.kind = .write then label gainN (U i) d
    else label gainN (T i) d
  else 0

@[instance_reducible] def makePilot : Pilot where
  boost := gainN
  tag i t := keying (beacon i t)
  joinCoeff i := join gainN (T i)

attribute [local instance] makePilot

theorem vec_eq [UIdx] (i : ℤ) (d : Terminal) : tagVec i d = beacon i d := by
  funext k
  change keying (beacon i d) (k, 0) = _
  simp [keying]

variable [Scale] {i : Hy ℤ}

theorem Lit.join (h : Lit t g) (a : Hy Input) : Cap (join gainN t g a) :=
  (h.head a 0).div (h.kappa.mul (peg_pow 4))

theorem Last.cap (hd : Last d) (hw : Wired t d.gate.bank) : Cap (label gainN t d) :=
  peg_M.cap.smul ((hd.plug.atBank hw).frame 0)

abbrev Power (i : Hy ℤ) (d : Hy Terminal) := Ev (power i d)

theorem Power.wired (hp : Power i d) (hi : AliveCycle i) :
    Wired (T i) d.gate.bank ∧ Wired (U i) d.gate.bank := by
  obtain ⟨y, e⟩ := ev_exists.mp hp
  obtain ⟨he, ha⟩ := ev_and.mp e
  exact ⟨powered (hi.plate.aux_on ha) he, powered (hi.on ha) he⟩

theorem beacon_cap (hi : AliveCycle i) (hd : Last d) : Cap (beacon i d) := by
  by_cases hp : Power i d
  · obtain ⟨ht, hu⟩ := hp.wired hi
    by_cases w : Ev (d.gate.kind = .write)
    · exact (hd.cap hu).congr (by
        filter_upwards [hp, w] with _ hp w; rw [beacon, ite_eq_left hp, ite_eq_left w])
    · exact (hd.cap ht).congr (by
        filter_upwards [hp, ev_not.mpr w] with _ hp w; rw [beacon, ite_eq_left hp, ite_eq_right w])
  · exact Cap.zero.congr ((ev_not.mpr hp).mono (by intro _ hp; rw [beacon, ite_eq_right hp]))

abbrev Burst := Emit

theorem Burst.cycle (h : Burst g i y) : AliveCycle i := h.1

theorem Burst.next (h : Burst g i y) : Ev (cal.active (g.nextY y) i) :=
  (Emit.powered h (j := i) (by simp only [sub_self]; exact .zero)).mono And.right

theorem Burst.lit (h : Burst g i y) : Lit (T i) g :=
  ⟨h.mem, powered (h.cycle.plate.aux_on h.next) h.outBank⟩

theorem Burst.contract (h : Burst g i y) :
    Ev (∑ a ∈ inputs, joinCoeff i g a * quad (fun r => tag i ⟨g, r⟩ (a r)) = 1) := by
  have b := h.lit
  have hw := powered (h.cycle.plate.aux_on h.active) h.bank
  have last : Ev (∀ r, Clean (T i) (layout.lastSpan ⟨g, r⟩)) :=
    ev_forall.mpr fun r => ((b.1.last r).plug.atBank hw).clean
  obtain ⟨c, _, hk, he⟩ := b.kick
  filter_upwards [Boost.pos, hk, he, b.kappa.ne, b.seat.clean, last, h.bank, h.active, b.1.kind]
    with _ hp hk he hn hs hl e w kind
  have beac (r) : beacon i ⟨g, r⟩ = label gainN (T i) ⟨g, r⟩ := by
    rw [beacon, ite_eq_left (show power i ⟨g, r⟩ from ⟨y, e, w⟩), ite_eq_right kind]
  have et (r) : tag i ⟨g, r⟩ = keying (label gainN (T i) ⟨g, r⟩) :=
    congrArg keying (beac r)
  simp_rw [et]
  exact Helix.contract hp hk he hn hs hl

omit [Scale] in
theorem pilotOK : PilotOK where
  std_boost := Boost.std
  pos_boost := Boost.pos
  tag_supp := .of_forall (by
    intro _ i t c
    contrapose!
    change _ → keying (beacon i t) c = 0
    intro h; exact ite_eq_right h)
  join_supp := .of_forall (fun _ _ _ => join_supp)
  tag_bound := by
    intro _ i hi d hd c
    change Cap (keying (beacon i d) c)
    by_cases e : Ev (c.2 = 0)
    · exact ((beacon_cap hi hd).app c.1).congr (e.mono fun e => (ite_eq_left e).symm)
    · exact Cap.zero.congr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)
  join_bound h a := (Burst.lit h).join a
  contract := Burst.contract

omit [Scale] in
theorem pilotFlag : PilotFlag where
  write hi h hp := by
    have e := (Last.plug (h.mono And.left)).atBank (Power.wired hp hi).2
    filter_upwards [hp, h, e.clean] with _ hp h e
    change power _ _ at hp
    rw [vec_eq, beacon, ite_eq_left hp, ite_eq_left h.2]
    exact label_rule _ e

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Spec.Helix.makeBoost
  SmoothBranching.CPU.Spec.Helix.makeTuner
  SmoothBranching.CPU.Spec.Helix.tunerOK
  SmoothBranching.CPU.Spec.Helix.makePilot
  SmoothBranching.CPU.Spec.Helix.pilotOK
  SmoothBranching.CPU.Spec.Helix.pilotFlag

end

/-!
## Running a tuning needle

Feasibility on the calendar, using arithmetic on the focused transmissions,
helicity flags, hinge, gate operator and masks. Software for selected masses
does not need to solve for a phase-shifted trial.

Also: one application to coherence of labels, using the two-case session.
-/

open Ultra Param Cal Code Stab Pass Shine Matrix
open EAlg (Ten SymIx)
open Pulp (seed)
open Pass.Paint (ideal pair)

open scoped Matrix.Norms.Elementwise

set_option linter.unusedSectionVars false

open Feas

variable [Built] [Device] [Program] [Bench] [Stock] [Scope]
variable [Colors] [Flags] [Ink] [Paint] [Shapes] [Pulp] [Wind]
variable [BuiltOK] [ColorsOK] [FlagsOK] [KickOK] [Quad.KernelOK] [PaletteOK]
variable [ShapesOK] [PulpOK] [WindOK]
variable [Dock] [Boost] [DeviceOK] [ProgramOK]
open Boost (gainN)
attribute [local instance] makeTuner makePilot

section
variable [Session] {W : Work} {r : Precision}

private theorem poly [Point] : small ≤ (plan r).poly := level_le_sub.trans r.sub_le

private theorem switch {E : Type} [Coords E] (p : Hy Prop)
    [∀ [UIdx], Decidable p] {x y : Var E}
    (hx : Comp (plan r) W x) (hy : Comp (plan r) W y) :
    Comp (plan r) W (if p then x else y) := by
  by_cases h : Ev p
  · exact hx.congr (.of (fun _ => h.mono fun e => (ite_eq_left e).symm))
  · exact hy.congr (.of (fun _ => (ev_not.mpr h).mono fun e => (ite_eq_right e).symm))

private theorem product {s : Hy (Finset ℕ)} (hs : Std YY s) (f : Var (ℕ → ℂ))
    (c : ∀ i : Hy ℕ, Ev (i ∈ s) → Comp (plan r) W (f i))
    (b : ∀ [Point], Active W → ∀ i : Hy ℕ, Ev (i ∈ s) → Cap (f i)) :
    Comp (plan r) W (∏ i ∈ s, f i) := by
  have sd := hs.map Finset.card
  refine Comp.prod_std s (sd.mono YY_le_TicketLvl) f c ?_
  intro _ a
  refine (prod_bound _ (fun i => max 1 ‖f i‖)
    (Budget.level_powers _ sd) (fun i hi => ?_)).mono poly
  have h : ‖f i‖ ≲[small] 1 := b a i hi
  refine Budget.Bound.trans (.of_le (.of_forall (le_max_of_le_left zero_le_one))
    (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left zero_le_one)))) (.add .rfl h)

private theorem comp_M : Comp (plan r) W (E := ℂ) gainN :=
  (Comp.nat_std (Boost.std.mono YY_le_TicketLvl)).ofReal.congr (.of_all (Complex.ofReal_natCast _))

private theorem peg [Point] {z : Hy ℂ} (h : Peg z) : 1 ≲[(plan r).poly] ‖z‖ := h.2.mono poly

private theorem scale_vec {x : Var ℂ} {y : Var (Ten ℂ)}
    (hx : Comp (plan r) W x) (hy : Comp (plan r) W y) : Comp (plan r) W (x • y) :=
  Comp.pi fun i => hx.mul_complex (hy.app i)

private theorem col_comp {f : Var PolFlag} (h : PolFlag.Feasible r W f) (s : Hy (Fin 2)) :
    Comp (plan r) W (col f s) := by
  refine h.put.mulVec (.pi fun i => ?_)
  exact (switch (i = s) .one_complex .zero).congr (.of_all (Pi.single_apply _ _ _).symm)

structure Working (r : Precision) (W : Work) (t : Var Trial) (b : Hy Bool) : Prop where
  feas : Trial.Feasible r W t
  wired : ∀ [Point], Active W → Wired t b

variable {t : Var Trial} {b : Hy Bool} {p : Hy Span} {g : Hy Gate} {w : Hy Wire} {d : Hy Terminal}

namespace Working

variable (h : Working r W t b)
include h

theorem src (m : Plugs p b) : PolFlag.Feasible r W (flag t p.src) :=
  FlagsOK.comp h.feas m.1.src

theorem dst (m : Plugs p b) : PolFlag.Feasible r W (flag t p.dst) :=
  FlagsOK.comp h.feas m.1.dst

theorem optic (m : Plugs p b) : Comp (plan r) W (ideal t p) :=
  PaletteOK.ideal_comp h.feas (fun a => m.atBank (h.wired a))

theorem glint (m : Plugs p b) (s : Hy (Fin 2)) : Comp (plan r) W (tt t p s) :=
  (((h.dst m).see.mat_mul (h.optic m)).mat_mul (h.src m).put).entry s s

theorem frame (m : Plugs p b) (s : Hy (Fin 2)) : Comp (plan r) W (frame t p s) :=
  scale_vec ((h.glint m s).inv_complex (fun a => peg ((m.atBank (h.wired a)).glint s)))
    ((h.optic m).mulVec (col_comp (h.src m) s))
end Working

theorem Working.label (h : Working r W t d.gate.bank) (m : Last d) :
    Comp (plan r) W (label gainN t d) :=
  scale_vec comp_M (h.frame m.plug 0)

end

section
variable [Annual] [AnnualOK] [Schedule] [WriterMap] [ScheduleOK]

theorem pilotExec [AnnualExec] : PilotExec where
  comp_tag := by
    intro _ r W enr i hi d hd hp c
    have p : Here W (power i d) := hp
    have wires : ∀ [Point], Active W → Wired (T i) d.gate.bank ∧ Wired (U i) d.gate.bank :=
      fun a => Power.wired (p.ev a) ((hi.alive a).year)
    have ft : Working r W (T i) d.gate.bank :=
      ⟨hi.feasible_aux enr, fun a => (wires a).1⟩
    have fu : Working r W (U i) d.gate.bank :=
      ⟨hi.feasible enr, fun a => (wires a).2⟩
    have f : Comp (plan r) W (beacon i d) :=
      (switch (d.gate.kind = .write) (fu.label hd) (ft.label hd)).congr
        (p.map fun e => by rw [beacon, ite_eq_left e])
    exact switch (c.2 = 0) (f.app c.1) .zero

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Spec.Helix.pilotExec

theorem label_close [Scale] {d : Hy Terminal} {t u : Hy Trial} (hd : Last d)
    (ht : Wired t d.gate.bank) (hu : Wired u d.gate.bank) (hc : Trial.Close t u)
    {a : Hy ℝ} (ha : Std YY a) :
    Kin a (label gainN t d) (label gainN u d) := by
  refine ⟨(hd.cap ht).cost, (hd.cap hu).cost, ht.1.ok.negl_iff.mp ?_ _ ha⟩
  let v : Hy (Bool → Trial) := fun b => if b then u else t
  refine twin_get ht.1.huge_ticket (fun b => label gainN (v b) d) ?_
  let := Session.twin ht.1.huge_ticket
  have fv := Trial.Close.feasible (t := v) hc ht.1 hu.1
  have h : Working .high blank (v side) d.gate.bank := by
    refine ⟨fv, fun e => ⟨fv.live e, ?_⟩⟩
    filter_upwards [ht.2, hu.2] with _ t u
    dsimp only [v]
    split <;> assumption
  exact h.label hd

end

/-! ## Mass software -/

variable [ColorsExec] [PulpExec] [ShapesExec] [WindExec] [WireExec]
variable [Session] {W : Work} {r : Precision} {t : Var Trial}
variable {g : Hy Gate} {w : Hy Wire}

private theorem comp_seed : Comp (plan r) W seed :=
  (PulpExec.mask .W .zero (fun _ => Cap.zero) (.const _) (.const _) .zero
    (.of_all (by norm_num))).1

private theorem exponent : Comp (plan r) W (4 * a + 2) :=
  (Comp.ofNat.mul (Comp.decimal.mul ((Comp.nat_std
    (show Std TicketLvl S by upar)).sub .decimal))).add .ofNat

private theorem comp_gamma (ht : Trial.Feasible r W t) (hg : Hot g) :
    Comp (plan r) W (gamma t g) := by
  have w : ∀ [Point], Active W → t.wave g.bank / t.wave g.outBank ≐[small] 1 := by
    intro _ e
    ugrow [(ht.live e).wave g.bank, (ht.live e).wave g.outBank, (ht.live e).ok.pos]
  have pos : Here W (0 < t.wave g.bank / t.wave g.outBank) :=
    .of (fun e => filter_all _ =>
      div_pos ¡((ht.live e).wave_pos g.bank) ¡((ht.live e).wave_pos g.outBank))
  have den : Comp (plan r) W (t.wave g.bank / t.wave g.outBank) :=
    (ht.wave _).div (ht.wave _) (fun e => (((ht.live e).costs r).wave _).2)
  refine ((den.rpow exponent pos (fun e => (w e).2.mono poly) ?_).mul
    ((Comp.ofNat.mul Comp.real_pi).pow _)).mul ?_
  · intro _ e
    have s := (w e).rpow (Budget.level_powers _) (show Std YY (4 * a + 2) by upar)
      (pos.ev e) (.of_forall one_pos)
    simp only [Real.one_rpow] at s
    exact s.1.mono poly
  · exact (ColorsExec.logic ht.req hg 0).jac .rfl .zero (fun e => by
      simp only [norm_zero]
      ugrow [])

namespace Working

section
variable (h : Working r W t g.outBank) (hg : Hot g)
include h hg

lemma lit [Point] (e : Active W) : Lit t g := ⟨hg, h.wired e⟩

lemma kappa : Comp (plan r) W (kappa t g) := by
  refine (comp_gamma h.feas hg).ofReal.mul_complex
    (((h.src hg.plug).see.mulVec (Quad.KernelOK.comp h.feas hg.gate ?_)).app 0)
  refine Comp.pi fun i => ?_
  have c : PolFlag.Feasible r W (flag t (.arm (.into ⟨g, i⟩))) :=
    FlagsOK.comp h.feas ((hg.last i).mono fun e =>
      circuit.arm_mem_cords.mpr (circuit.into_mem_arms.mpr e))
  have z := col_comp c 0
  exact switch _ z (.pi fun k => (z.app k).conj)

lemma stripe (j : Hy (Fin 2)) (b : Hy Bool) (s : Hy (Fin 2)) :
    Comp (plan r) W (stripe t g j b s) :=
  (h.glint (hg.left j b) s).mul_complex (h.glint (hg.right j b) s)

lemma foil (j : Hy (Fin 2)) (b : Hy Bool) : Comp (plan r) W (foil t g j b) :=
  (switch (b = true) (h.stripe hg _ _ _).neg (h.stripe hg _ _ _)).div_complex
    (((h.stripe hg _ _ _).mul_complex (h.stripe hg _ _ _)).sub
      ((h.stripe hg _ _ _).mul_complex (h.stripe hg _ _ _)))
    (fun e => peg ((h.lit hg e).stripes j))

end

section
variable (h : Working r W t w.src.outBank) (hw : PathMem w)
include h hw

lemma run [Point] (e : Active W) : Run t w := ⟨hw, h.wired e⟩

lemma core : Comp (plan r) W (core t w 1 0) :=
  (comp_seed.mul_complex (product hw.bare (fun _ => seed)
    (fun _ _ => comp_seed) (fun _ _ _ => seed_peg.cap))).mul_complex
  (product hw.plains (fun n => 1 * tt t (plain w n) 0)
    (fun _ hn => Comp.one_complex.mul_complex (h.glint (hw.plain hn) 0))
    (fun e _ hn => (Cap.const 1).mul ((((h.run hw e).plain hn).glint 0).cap)))

lemma modulator : Comp (plan r) W (modulator t w) :=
  (WireExec.coeff (std_wire hw)).div_complex
    ((h.kappa hw.hot).mul_complex (h.core hw))
    (fun e => peg ((h.run hw e).lit.kappa.mul ((h.run hw e).core 0)))

end

section
variable (h : Working r W t g.bank) (hg : Sentry g)
include h hg

lemma deep [Point] (e : Active W) : Deep t g := ⟨hg, h.wired e⟩

lemma beta : Comp (plan r) W (beta t g 0) :=
  (Comp.entry
    ((((h.dst hg.right).see.mat_mul (PaletteOK.pair_comp h.feas (h.deep hg))).mat_mul
      (h.src hg.left).put)) 0 0).div_complex
    ((h.glint hg.left 0).mul_complex (h.glint hg.right 0))
    (fun e => peg (((h.deep hg e).left.glint 0).mul ((h.deep hg e).right.glint 0)))

lemma darkMass : Comp (plan r) W (darkMass t g) := by
  have i : Comp (plan r) W ι := by
    have s : Std TicketLvl D := by upar
    refine (Comp.nat_std s).inv (fun _ => ?_)
    exact .of_le (.of_forall zero_le_one) (show Ev (1 ≤ (D : ℝ)) by upar)
  refine Comp.mul_complex (((h.feas.wave g.bank).rpow i (.of (fun e => (h.feas.live e).wave_pos _))
    (fun e => (((h.feas.live e).costs r).wave _).2) ?_).ofReal)
    ((ShapesExec.comp_ratio.mul_complex comp_seed).neg.mul_complex (h.beta hg))
  intro _ e
  refine Budget.Bound.mono ?_ r.sub_le
  exact (((h.feas.live e).wave_rpow g.bank (show Std YY ι by upar)).1.mono level_le_sub).trans
    ((h.feas.live e).ok.strict_rpow (by upar) (by upar)).bound

end
end Working

private theorem solver {z : Var ℂ} (c : Comp (plan r) W z)
    (h : ∀ [Point], Active W → Small z) : Comp (plan r) W (Wind.pick z) :=
  WindExec.solve (.of h) c

omit [Session] in
theorem tunerExec : TunerExec where
  tilt := by
    intro _ r W t ht y _ on lst e he eb
    have l : ∀ [Point], Active W → Listed t y := fun a => lst.ev a
    have i {b : Hy Bool} (hb : Ev (b = e.src.bank)) :
        ∀ [Point], Active W → Island y b :=
      fun a => Island.of (eb.ev a) hb
    have w {b : Hy Bool} (hb : Ev (b = e.src.bank)) : Working r W t b :=
      ⟨ht, fun a => powered (on a).2 (i hb a)⟩
    rcases dial_cases he with h|⟨g, j, b, hg, eg, h⟩|⟨v, hv, ev, h⟩|⟨g, hg, eg, h⟩
    · exact Comp.zero.congr (.of (fun _ => h.mono fun e => (e t).symm))
    · exact (solver (((w eg).foil hg j b).div_complex comp_M (fun _ => peg peg_M))
        (fun a => (l a).foil hg (i eg a) j b)).congr (.of (fun _ => h.mono fun e => (e t).symm))
    · exact (solver (((w ev).modulator hv).div_complex comp_M (fun _ => peg peg_M))
        (fun a => (l a).modulator hv (i ev a))).congr (.of (fun _ => h.mono fun e => (e t).symm))
    · exact (solver ((w eg).darkMass hg)
        (fun a => ((w eg).deep hg a).small)).congr (.of (fun _ => h.mono fun e => (e t).symm))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Spec.Helix.tunerExec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix
