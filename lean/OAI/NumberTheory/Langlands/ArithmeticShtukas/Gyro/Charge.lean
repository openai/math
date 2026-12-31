module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Downstairs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-!
# Ammunition: a passive trim, rotor, and epic print

The passive trim may need an extra
battery on output of rank exactly one. We keep such batteries
as individual wires. All epic readings here are annual.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Place Supply PIT Display Timbral Yard

section
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}


/-- Additional supply inputs to a year. -/
structure Material (t : Timbral m) : Prop where
  sep (a) : Display.Separable a t.pod
  supply : Spigot.Supply m.A.op.W.rank

/-- Cell (points on either side can use the same wires `T E R`). -/
structure Cell (b : Bench) (X T E R : b.N) where
  trim : Mor T (X ⊗ₒ E)
  wheel : Mor R (T ⊗ₒ R)

namespace Cell

variable {b : Bench} {X T E R : b.N} (c : Cell b X T E R)

abbrev rotor : Spigot T := ⟨R, c.wheel⟩

structure Valid : Prop where
  battery : b.rank E = 1
  rotor : c.rotor.Rotor b.rank

def nozzle : Mor R (X ⊗ₒ E ⊗ₒ R) := Insert.through c.trim c.wheel

end Cell

def cyl {b : Bench} (e : Socket b) (E : b.N) {X : b.N} (U : Sb (e.eye.eval X)) :
    Sb (e.eye.eval (X ⊗ₒ E)) :=
  e.fit.port.ten.cylSb E U

structure Cover {b : Bench} (e : Socket b) {X T E : b.N} (U : Sb (e.eye.eval X))
    (f : Mor T (X ⊗ₒ E)) (d : ℝ) : Prop where
  range : (e.eye.eval.map f).range ≤ cyl e E U
  size : (len _).sb U - (len _).rk (e.eye.eval.map f) ≤ d

/-- One annual gyro control room; includes the Timbral year setup. -/
structure Desk (m : Actual B p) where
  t : Timbral m
  v : t.Valid
  band : Band (chart p)
  cabin : Cabin

namespace Desk

variable (d : Desk m)
abbrev D := (d.t.root d.band d.cabin).armor
abbrev A (_ : Desk m) := m.toPodium.armor
abbrev Ep := (epLens m d.cabin).armor

-- Keep `N` as the **uncentered** (spooled) wires when working on multiple
-- sides. For direct crossing from d.D.B.N to d.Ep.B.N (both centered),
-- definitional equality can be expensive; keep type annotation d.N.
abbrev N := (d.t.actor d.band d.cabin).op.N
abbrev atWire (j : d.cabin.J) (X : d.N) : d.A.B.N :=
  (d.cabin.V.pass (fun _ => m.A) j).op X

def send (X Y : d.N) (f : ∀ j, Mor (d.atWire j X) (d.atWire j Y)) :
    @Mor d.Ep.B.N X Y :=
  Showroom.send m.A d.cabin.V X Y f

abbrev medium (w : Height) := d.t.medium d.v d.band d.cabin w
abbrev End := d.band.Ends d.cabin.J
abbrev film (w : Height) (z : d.End) := d.t.epFilm d.v d.band d.cabin z w
abbrev Cut (w : Height) (X : d.N) := Sb ((d.D.eye w).eval X)
abbrev Target (w : Height) (X : d.N) := Sb ((d.Ep.eye w).eval X)
abbrev washed (w : Height) (z : d.End) {X : d.N} (J : d.Cut w X) : d.Target w X :=
  (d.film w z).wash X J

abbrev Row (X T E R : d.N) :=
  ∀ j, Cell d.A.B (d.atWire j X) (d.atWire j T) (d.atWire j E) (d.atWire j R)

variable {d} {X T E R : d.N} {w : Height}

abbrev lastWire (d : Desk m) (X : d.N) : d.Ep.B.N := X

def Row.trim (r : d.Row X T E R) : Mor (d.lastWire T) (d.lastWire X ⊗ₒ d.lastWire E) :=
  d.send T (X ⊗ₒ E) (fun j => (r j).trim)

def Row.wheel (r : d.Row X T E R) : Mor (d.lastWire R) (d.lastWire T ⊗ₒ d.lastWire R) :=
  d.send R (T ⊗ₒ R) (fun j => (r j).wheel)

def Row.nozzle (r : d.Row X T E R) :
    Mor (d.lastWire R) (d.lastWire X ⊗ₒ d.lastWire E ⊗ₒ d.lastWire R) :=
  d.send R (X ⊗ₒ E ⊗ₒ R) (fun j => (r j).nozzle)

variable (d)

structure Annual {X T E R : d.N} (w : Height) (r : d.Row X T E R)
    (J : d.Target w X) (loss : ℝ) : Prop where
  valid (j) : (r j).Valid
  cover : Cover (d.Ep.socket w) J r.trim loss

def Loaded (w : Height) {X : d.N} (J : d.Target w X)
    (h : Mor ((d.Ep.eye w).eval (tUnit _)) ((d.Ep.eye w).eval X)) (loss : ℝ) :=
  ∃ (T E R : d.N) (r : d.Row X T E R), d.Annual w r J loss ∧
    ∃ g : Coin d.Ep.B X,
      Exposes g r.nozzle ∧ (d.Ep.eye w).map g = h

def Charge (w : Height) (z : d.End) {X : d.N} (J : d.Cut w X)
    (g : Coin d.D.B X) (loss : ℝ) :=
  d.Loaded w (d.washed w z J) ((d.film w z).sp g) loss

structure Paired (w : Height) (z : d.End) (X Y : d.N)
    (f : @Mor d.D.B.N X Y) (g : @Mor d.Ep.B.N X Y) : Prop where
  ok : (d.medium w).ok (d.D.B.F.map f)
  eq : (d.film w z).sp (d.D.B.F.map f) = (d.Ep.eye w).eval.map g

set_option backward.isDefEq.respectTransparency.types false in
structure Panel (X : d.N) where
  T : d.N
  E : d.N
  R : d.N
  cell : Cell d.D.B X T E R
  row : d.End → d.Row X T E R

variable {d}

structure Panel.Sound (b : d.Panel X) (w : Height)
    (J : d.Cut w X) (loss : ℝ) (epi : d.End → ℝ) : Prop where
  valid : b.cell.Valid
  trim_ok : (d.medium w).ok (d.D.B.F.map b.cell.trim)
  wheel_ok : (d.medium w).ok (d.D.B.F.map b.cell.wheel)
  nozzle_ok : (d.medium w).ok (d.D.B.F.map b.cell.nozzle)
  cover : Cover (d.D.socket w) J b.cell.trim loss
  trim (z) : d.Paired w z _ _ b.cell.trim (b.row z).trim
  wheel (z) : d.Paired w z _ _ b.cell.wheel (b.row z).wheel
  nozzle (z) : d.Paired w z _ _ b.cell.nozzle (b.row z).nozzle
  annual (z) : d.Annual w (b.row z) (d.washed w z J) (epi z)

/-- Free active cut on the aperture. -/
abbrev Free (J : d.Cut w X) :=
  (d.D.socket w).fit.ctrl.Supports ⊥ J

end Desk
end

section
variable {b : Bench} {r : Graded b.N Grade}

/-- Plain ceiling: corresponds to the negative of a cell at unit, removing its unit whisker. -/
def ceiling {h : Heart} (e : b.Eye h) (c : Coat r) (g : Grade) :
    Sb (e.eval (c.B.v g)) :=
  (e.eval.map (c.π.app g)).pull ((e.eval.map (c.i.app g)).push ⊤)

lemma ceiling_free (e : Socket b) (c : Coat r) (g : Grade) :
    e.fit.ctrl.Supports ⊥ (ceiling e.eye c g) := by
  intro m n _
  change (e.fit.ctrl.run m).wireSb _ = (e.fit.ctrl.run n).wireSb _
  simp only [ceiling, RawPP.Hom.wireSb_map_pull, RawPP.Hom.wireSb_map_push,
    RawPP.Hom.wireSb_top]
end

/-- The Ammo supply: flawless specialization *at the width of issue*
on a support-free cut. -/
class Ammo : Prop where
  panel [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend] [GenericKit.{0}]
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
    {d : Desk m} (h : Material d.t) {w : Height} {X : d.N}
    (J : d.Cut w X) (hJ : Desk.Free J) :
    ∃ b : d.Panel X, b.Sound w J 0 (fun _ => 0)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro
