module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dew

/-!
# Epic vacancy score for issued pulses

Short blockage judged on the two boundaries of the era-specialized D room.
No yaw or price parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
open Filter _root_.Topology LatticeModifications Place Coat Display Yard Supply PIT

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop}

namespace Timbral.Twin

variable {x : Host l y} (q : t.Twin s x) (w : Height)

/-- Unstaked ambient room. -/
abbrev Cupola (v : PIT.Grade) := (q.eye w).eval (q.R.v v)

/-- Wash of the D jacket linings. -/
def coping (hi : Bool) (v : PIT.Grade) : Sb (q.Cupola w v) :=
  let f := (q.D.eye w).eval
  (q.film w).wash _ ((f.map (q.CD.π.app v)).pull
    ((f.map (q.CD.i.app v)).push (if hi then ⊤ else ⊥)))

abbrev Pendulum (u : PIT.Grade) := Mor ((q.eye w).eval (tUnit _)) (q.Cupola w u)

abbrev Oar (u : PIT.Grade) := Car q.CD.B q.D.B.A u (tUnit _) (tUnit _)

/-- Specialization of an ambient lift (when ok). -/
def reach {u} (f : q.Oar u) : q.Pendulum w u :=
  (q.film w).sp (f.arr ≫ₐ q.D.B.F.map (tLUnit _).hom)

/-- Multiply into a cell. -/
def tapper {u} (v : PIT.Grade) (c : q.Pendulum w u) :
    Mor (q.Cupola w v) (q.Cupola w (v + u)) :=
  (q.eye w).eval.map (tRUnit _).inv ≫ₐ
    (q.eye w).active.wl (q.R.v v) c ≫ₐ
    (q.eye w).eval.map (q.R.mul rfl)

abbrev solar (W : ℝ) : AT (AF.id (q.H w).C) (AF.id (q.H w).C) :=
  letI := (epLens m x.2).qLinear
  (epLens m x.2).A.scalar w W

def blockage (W : ℝ) {u} (v : PIT.Grade) (c : q.Pendulum w u) : ℝ :=
  let z := q.coping w true (v + u)
  len (q.H w).C (z.defect ((q.tapper w v c).push (q.coping w true v) ⊔
    q.coping w false (v + u) ⊔ ((q.solar w W).app _).push z))

def CanRow (W α ε : ℝ) {u} (v : PIT.Grade) (d : Coin q.D.B (q.gearD.v u)) :=
  ∃ f : q.Oar u, q.CD.Rep
    (Car.mk (d ≫ₐ q.D.B.F.map (tLUnit _).inv)) f ∧
    (q.ink w).ok f.arr ∧ α * q.blockage w W v (q.reach w f) ≤ ε

end Timbral.Twin

namespace Alps.Arena

variable [VelocityKit.{0}]
variable {I : Type} {U : UFrame I} {f : Face} {D ι : Type} {x : Rise l y I}
variable (a : Arena x t s U f D ι)

variable {e : Bool} {n : x.Pages m}

/-- Annual vacancy test at an input word and marker. -/
def EpicCool (h : a.seen e n) (o : x.Orbit) (i : I) (ε : ℝ)
    (X : Tokens) (j : Marker) {Y} (g : a.engine.Mask i → EntryCoin a.engine i Y) :=
  let q := (Trail.mk e n h o).twins i
  q.CanRow (a.j.level i) (x.W i) (a.j.factor i / (a.old.st.s i).unit j)
    ε (u := deg Y) (deg X) (g (a.office.mask i))

/--
Weak diagonal vacancy bound per episode. Spin may change with the trial.
-/
def Greve (P : Dew a.engine) :=
  ∀ e n (h : a.seen e n) (o : ℕ → x.Orbit) (R δ ε : ℝ),
    0 < R → 0 < δ → 0 < ε →
    ∀ (y : ℕ → Qty) (Y : ℕ → I → Tokens) (m : ℕ → I → Marker)
      (g : ∀ k, Pulse a.engine (Y k))
      (X : ℕ → I → Tokens) (j : ℕ → I → Marker),
    Tendsto y atTop (𝓝 0) →
    (∀ k, Bud a.old.st (y k) (Y k) (m k)) →
    (∀ k, P (m k) (Y k) (g k)) →
    (∀ k, ∀ᶠ i in U.f,
      TestWord a.old.st.F (a.old.st.K i) R (X k i) (j k i) ∧
      Margin a.old.st.F δ (X k i)) →
    (∀ k, Fits a.old.st (X k) (j k) (Y k)) →
    Sluggish U (fun z => ∀ᶠ i in U.f,
      a.EpicCool h (o (z i)) i ε (X (z i) i) (j (z i) i) (g (z i) i))

end Alps.Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas
