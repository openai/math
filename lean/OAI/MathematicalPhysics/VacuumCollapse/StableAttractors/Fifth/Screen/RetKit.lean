module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Strip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Tile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBurstKit

/-!
# Retarded conormal waves: specification

A milestone en route to `PlateKit`. Still at one shot (one spot in
the array, one slice frequency, one payload), before readout by
stencil calculus. Control the retarded wave `Seat.U` on the short
slab and its demodulated outgoing amplitude `Seat.H`. Wave for the
mesh-blended actual source, precise nominal calibration on the slice,
constraint bounds, comparison and discrepancy at first variation,
plots etc., as needed later to apply the Packet tests and then
assemble.

Proof: `RetKitAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K l)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open Ep (RefTime linLowLF tplDrive lineScene printChange printGain printBias)

variable [Epoch] {c : Tint}

/-- Constraint of a single wave. -/
def Seat.bond [Cur] (q : Seat c) (k : X 3) (b : Glyph) (v : Low) (i : ℤ) :=
  (lens c v i).fr.linCℂ (lens c v i).g (q.U k b v i)

/-- Basic estimates as the low data vary. -/
structure Undercoat (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph) : Prop where
  sol {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Ret.Sol c.x (Ep.printBase c.sender i v.lf).p
      (q.blend k b (actual c v i)) (q.U k b v i)
  reg {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Ret.Priced c.x 5000 (q.U k b v i)
  homogeneous {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Negl (ShortWave.P (lens c v i).wave (q.U k b v i) x)
  sym {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Sym c.h 5000 (q.H k b v i) x

  plot {v : ℋ (ℝ → Low)} (hv : LowArc v) (i : ℋ ℤ)
      {x : ℋ (X 4)} (hx : Ret.Slab x) :
    K.Plot .arc (fun t => q.U k b (v t) i x)
  sync {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
      {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
      (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
      {i : ℋ ℤ} (hi : τ.has (Ep.mark i))
      {x : ℋ (X 4)} (hx : Ret.Slab x) :
    K.Negl (q.U k b v i x - q.U k b v' (i + τ.epochs) x)
  cost {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      (d : ℝ) (hd : d ≤ 1000)
      (h : (c = .act ∧ LowDrive.Good (-d) v.drive) ∨ (c ≠ .act ∧ d = 0))
      {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Sym c.h (60+d) (q.H k b v i) x
  transfer (hc : c = .act) {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      {r : ℋ ℝ} (hr : K.Bd 500 r) (p : ℝ) (hp : 0 ≤ p)
      (close : ∀ j : ℋ Spout, Ev (∃ s ∈ q.aim.slots, q.aim.loom s = .late j) →
        K.Pays p (v.drive j i - r • tplDrive j i))
      {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Sym c.h (60-p) (q.H k b v i - r • q.H k b (v.lf, tplDrive) i) x

omit [Epoch] in
theorem early_sender (hc : c ≠ .act) : c.sender = false := by
  cases c <;> first | rfl | contradiction

theorem line_scene_zero [Cur] (hc : c ≠ .act) (f : LF) :
    lineScene f 0 = scene c := by
  simp [lineScene, Ep.printLine, scene, early_sender hc]

/-- Canonical comparison (clean first variation), after synthesis.

* Identification of wave `w` with variation of the actual wave
  plus the bias subtraction, chart/scale and Lie gauge terms;
  demodulated gauge potential has amplitude estimates.
* Sharp price `d` (growth) for this wave near the target.
* Value-level multiplier law at target, capturing discrepancy.

We give conclusions directly on the outgoing side here (`w` will
actually come from a retarded solve). -/
structure Comparison (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph)
    (i : ℋ ℤ) (l : ℋ LF) (d : ℝ) (w : ℋ CT) (V : ℋ (CF (Fin 4))) : Prop where
  agree {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Bd (-0.07*Ep.b) (
      let G := lens c (lineScene l 0) i
      let u := fun t => q.U k b (lineScene l t) i
      w x -
        ((printGain • K.pcoeff .arc (fun t => u t x) 1 - (4 * printBias i l) • u 0 x) +
          G.actC (printChange i l) (u 0) x + G.fr.Jℂ G.g V x))
  gauge {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Sym c.h 300000 (Ret.demod (q.front k) V) x
  sharp {x : ℋ (X 4)} (hx : NearOut q.page x) :
    K.Sym c.h d (Ret.demod (q.front k) w) x

  disc (hc : c = .Q) (hk : @k = fun [Cur] => q.aim.ξ) :
    K.Bd d (q.aim.disc i l q.j) ∧
    K.Bd (d - 0.5*Ep.q)
      (w q.page.exit - q.aim.disc i l q.j • q.U k b (lineScene l 0) i q.page.exit)

/-- Calibration estimates and canonical comparison. -/
structure Glaze (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph) : Prop where
  nom (i : ℋ ℤ) {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Sym c.h 0 (q.H k b (scene c) i) x
  principal (i : ℋ ℤ) {x : ℋ (X 3)} (hx : Near q.page x) :
    K.Bd (-0.1*l) (q.H k b (scene c) i (X.cons 0 x) -
      (b x * q.scalar) • (fun j => (q.ref.dust q.xy j : ℂ)))

  con (i : ℋ ℤ) {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Bd (-1.95*Ep.b) (q.bond k b (scene c) i x)
  dCon (hc : c ≠ .act) (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Bd (-0.07*Ep.b) (printGain • K.pcoeff .arc
      (fun t => q.bond k b (lineScene (linLowLF h) t) i x) 1)
  -- Using the fixed range for e as in Variation (hi not essential here).
  compare (hc : c ≠ .act) (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {e : ℝ} (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h)) :
    ∃ (w : ℋ CT) (V : ℋ (CF (Fin 4))), Comparison q k b i (linLowLF h) (e + c.loss) w V

/-- Estimates on actual and canonical retarded solutions; also
includes the local geometry inputs `ShortRoutes` and `Anchor`,
for reusing e.g. eikonal lemmas. -/
class RetKit : Prop extends ShortRoutes, Anchor where
  base {c : Tint} {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph}
      (s : Shot q k b) :
    Undercoat q k b
  coat {c : Tint} {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph}
      (s : Shot q k b) :
    Glaze q k b
  tune {c : Tint} {q : ℋ (Seat c)} (hq : Seated q)
      {m : PlotKind} {k : ℋ (ℝ → X 3)} (hk : Tune q.page m k)
      {b : ℋ (ℝ → Glyph)} (hb : InkPath c m b)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      {x : ℋ (X 4)} (hx : Ret.Out x) :
    K.Plot m (fun t => q.H (k t) (b t) v i x)

  scalar {c : Tint} {q : ℋ (Seat c)} (hq : Seated q) :
    K.Mag 0 q.scalar
  scene_good (c : Tint) : Low.Good (scene c)
  drive : LowDrive.Good (-1) tplDrive
  line {l : ℋ LF} (hl : Ep.PrintDir l) : LowArc (lineScene l)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
