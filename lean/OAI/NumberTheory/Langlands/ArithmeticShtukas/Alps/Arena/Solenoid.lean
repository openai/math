module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Forecast

/-! Projection credentials at guard width G. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)

/-- Narrow a normalized cut by the aperture projection. -/
def pmReduce (C : Cloud) {w v : {x : ℝ // 0 < x}} (h : v ≤ w) (X : C.N)
    (q : Sb (C.W.aperture w X)) : Sb (C.W.aperture v X) :=
  (C.spread v X).symm (((C.W.down (show v.val ≤ w.val from h)) X).push (C.spread w X q))

/-- Station's broad test-word property. -/
def Flake (s : Station I) (Y : I → Tokens) (m : I → Marker) :=
  ∃ R : ℝ, ∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (Y i) (m i)

abbrev Wider (G : I → ℝ) := ∀ i, a.j.level i ≤ Cloud.normalize (G i)

abbrev Barrel (i : I) := (a.engine.bench i)
abbrev satchel (a : Arena x t s U f D ι) (i : I) (w : {x : ℝ // 0 < x}) :=
  let _ := a
  (t.here (x.host i)).armor.eye w

abbrev pmLens (a : Arena x t s U f D ι) (i : I) : Timbral.Lens :=
  let _ := a
  t.yearLens (x.dBand i) x.cabin

def pmInner (i : I) {X Y : (a.Barrel i).N} (h : Mor X Y) :=
  letI := (a.pmLens i).qLinear
  ∃ f : @Mor (a.pmLens i).A.N X Y, (a.pmLens i).A.armorInner.incl.map f = h

abbrev pmStem (i : I) (g : Grade) := (a.sleeve.coat i).B.v g

abbrev pmCap (i : I) (w : {x : ℝ // 0 < x}) (g : Grade) :=
  ((a.satchel i w).eval.map ((a.sleeve.coat i).π.app g)).pull
    (((a.satchel i w).eval.map ((a.sleeve.coat i).i.app g)).push ⊤)

abbrev pmLook (e : Bool) (spin : x.Orbit) := x.pose a.v (x.ep e spin)

abbrev pmView (e : Bool) (spin : x.Orbit) (i : I) (w : {x : ℝ // 0 < x}) :=
  ((a.pmLook e spin).probe i).film w

abbrev pmScreen (e : Bool) (spin : x.Orbit) (i : I) (w : {x : ℝ // 0 < x}) (g : Grade) :=
  (a.pmView e spin i w).wash _ (a.pmCap i w g)

variable {G : I → ℝ}

abbrev chamber (G : I → ℝ) (i : I) :=
  a.satchel i (Cloud.normalize (G i))

abbrev glove (G : I → ℝ) (i : I) :=
  (a.rd.paper a.v G).ink i


/-- Era speed zero on marker scale. -/
def Dusted (m : I → Marker) (r : I → ℝ) :=
  Tendsto (fun i => a.j.factor i * r i / a.old.st.unit m i) U.f (𝓝 0)

def Passes (G : I → ℝ) :=
  ∀ (w : a.Wider G) (Y : I → Tokens) (m : I → Marker),
    Flake a.old.st Y m →
    ∀ e spin, a.Dusted m fun i =>
      gap
        (a.pmScreen e spin i (a.j.level i) (deg (Y i)))
        (pmReduce (a.pmLook e spin).lens.A (w i) _ (a.pmScreen e spin i (Cloud.normalize (G i)) (deg (Y i))))

/-- Data of an issuance query at guard G. -/
structure Trigger (G : I → ℝ) where
  Y : I → Tokens
  m : I → Marker
  z : Qty
  r : Region a.engine
  E : ∀ i, (a.Barrel i).N
  h (i) : Mor (E i) (a.pmStem i (deg (Y i)))
  cut (i) : Sb ((a.chamber G i).eval (E i))

namespace Trigger

variable {a} (b : a.Trigger G)

/-- Shelf projection. -/
abbrev pr (i) := (a.Barrel i).F.map (b.h i)

/-- The year's column object. -/
abbrev Column := ∀ i, (a.Barrel i).Arr (tUnit _) (b.E i)


/-- Payload collapses a column along the coat. -/
def payload (u : b.Column) : PIT.Pulse a.engine b.Y := fun i _ =>
  u i ≫ₐ b.pr i ≫ₐ (a.Barrel i).F.map
    ((a.sleeve.coat i).π.app _ ≫ₐ (a.sleeve.coat i).ρ _)

def Clear (u : b.Column) :=
  ∀ᶠ i in U.f,
    (a.Barrel i).s.Supports (b.r i) (u i) ∧ (a.glove G i).ok (u i) ∧
      ((a.chamber G i).map (u i)).range ≤ b.cut i

def Fits (i) :=
  (a.glove G i).ok (b.pr i) ∧ a.pmInner i (b.h i) ∧
  (∃ (T : (a.Barrel i).N) (u : (a.Barrel i).Arr T (b.E i)),
    (a.Barrel i).s.Supports (b.r i) u ∧ ((a.chamber G i).map u).range = b.cut i) ∧
  (((a.chamber G i).map (b.pr i)).push (b.cut i) ≤
    a.pmCap i (Cloud.normalize (G i)) (deg (b.Y i)))

def loss (w : a.Wider G) (e : Bool) (spin : x.Orbit) (i : I) :=
  let v := a.pmView e spin i (Cloud.normalize (G i))
  gap
    (a.pmScreen e spin i (a.j.level i) (deg (b.Y i)))
    (pmReduce (a.pmLook e spin).lens.A (w i) _ ((v.sp (b.pr i)).push (v.wash _ (b.cut i))))

structure Lit (w : a.Wider G) : Prop where
  bank : BankZone U b.r
  dyed : Dyed a.old.st b.z b.Y b.m
  fits : ∀ᶠ i in U.f, b.Fits i
  spec (e spin) : a.Dusted b.m (b.loss w e spin)

end Trigger

/-- From a low-loss projection, request an annual solving column.
Its payload must have the specified PIT.Pulse credential. -/
def Solenoid (G : I → ℝ) (P : a.Blossom) :=
  ∀ (w : a.Wider G) (b : a.Trigger G),
    b.Lit w → ∃ u : b.Column, b.Clear u ∧ P b.m b.Y (b.payload u)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
