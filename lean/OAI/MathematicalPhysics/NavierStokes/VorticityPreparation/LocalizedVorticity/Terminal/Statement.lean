module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Caps
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract
public import OAI.Analysis.VectorCalculus.Dipole
public import OAI.Analysis.HeatKernel.Definition


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Terminal

open SDK Set Metric
open scoped ContDiff FastVector

variable {ι κ : Type}

def poses (d : ι → R3) (i : ι) : Look := ⟨d i, 0⟩
def dyes (d : ι → Fin 3) (i : ι) : Look := ⟨0, d i⟩

/-- Icon before trimming: register profile in pose, after reference heat. -/
def target (c : Caps) (p : Look) : VF :=
  heat (Real.log c.N)⁻¹ (p.map c.reg.profile)

/-- Calibration vectors for the writing chamber. -/
def basis (c : Caps) (j : Fin 3) : R3 := cycle j (reVec ℂ (dipole c.reg.profile))

abbrev price (c : Caps) := c.u 1200
abbrev cost (c : Caps) := c.u 55000
/-- Packet sup norm cap on the input to a sunny solver. -/
def cap (E : ℝ) := E ^ (1e-11 : ℝ)
/-- Physical charge cap; also the maximum fee for exposing. -/
def bill (c : Caps) (E : ℝ) := cap E * (c.cell E).unit
abbrev radius (c : Caps) := c.N ^ (0.18 : ℝ)
abbrev board (c : Caps) (E : ℝ) := (c.cell E).board (ι := ι)

/-- Usually f here will be the largest fee at input or output.
The actual emissions remain small until quite large β in low-fee
uses, as needed for analyticity arguments. -/
def Charges (c : Caps) (E : ℝ) (f : ℝ) (β : ℂ) :=
  ‖β‖ * f ≤ bill c E

/-- Extra ambient regularity we can trade for sharper packets. -/
def Dear (c : Caps) (E : ℝ) (k : ℕ) (I : Set ℝ) (e : Env) : Prop :=
  2 ≤ k ∧ k + 1 ≤ c.depth ∧
  ∀ t ∈ I,
    JetBoundOn (k + 1) 2 (E ^ (-70 : ℝ)) (e.w t) univ (E ^ (-0.1 : ℝ) / c.V)

/-- Centered local coordinates. -/
structure Grid (p : Cell) (R : ℝ) [Fintype ι] (x : ι → R3)
    (s : ι → Book.Place) : Prop where
  bank : Bank p R x
  refinement : ∃ m, p.Refinement m
  point : x = Book.point p ∘ s
  lane : ∀ i, (s i).lane ≤ 1000

/-- Legal translations in cell units (markers). -/
structure Settle (s : ι → Book.Place) (d : ι → R3) : Prop where
  small : ∀ i, ‖d i‖ ≤ 1
  choice : ∀ i j, (s i).lane = (s j).lane →
    (s i).site 0 ≡ (s j).site 0 [ZMOD 3] →
    d i = d j

/-- Legal colors (basis indices). -/
def Ordered (s : ι → Book.Place) (d : ι → Fin 3) : Prop :=
  ∀ i j, (s i).lane = (s j).lane → d i = d j

/-- Spectator store clearance and size (through ordinary release).
Radius growth factor 4 during the store. Absolute coordinates. -/
structure Storage (c : Caps) (l : Reel) (z : R3) (R : ℝ)
    (C : Board κ) : Prop where
  ok : C.OK c
  apart : (C.grow 4).Apart
  fee : ∀ i, C.fee i ∈ Icc (c.V ^ (-10 : ℝ)) (c.V ^ (-0.7559 : ℝ))
  rad : ∀ i, C.rad i ∈ Icc (radius c) (c.N ^ (0.25 : ℝ))
  center : ∀ i, ‖(C.port i).center‖ ≤ c.outer - 1
  gap : ∀ i, ‖z‖ + l.work z R + 20 ≤ ‖(C.port i).center‖

/-- Per-site tests on arbitrary packets, relative to individual sup.
Also used by Marker (in departure chambers). -/
structure Picture (c : Caps) (E : ℝ) (p : Look) (x y : VF) (A : ℝ) : Prop where
  norm : SupLe y (c.N ^ (0.001 : ℝ) * A)
  sup : SupLe (y - c.reg.read x • target c p) (E⁻¹ * A)
  moment : ‖dipole y - c.reg.read x • ofRealVec ℂ (basis c p.turn)‖ ≤ E⁻¹ * A

/-- Input guarantee: near the register profile times a signal. -/
def Styled (c : Caps) (E : ℝ) (a : ℂ) (x : VF) : Prop :=
  SupLe (x - a • c.reg.profile) (E ^ (-0.5 : ℝ) * ‖a‖)

/-- Output calibration for signal `a`, accurate relative to `‖a‖`. -/
structure Imprint (c : Caps) (E : ℝ) (j : Fin 3) (a : ℂ) (y : VF) : Prop where
  sup : SupLe y (c.N * ‖a‖)
  moment : ‖dipole y - a • ofRealVec ℂ (basis c j)‖ ≤ E ^ (-0.1 : ℝ) * ‖a‖

/-- A retainable calibration stamp. The extra field tracks an ideal
smooth output for comparisons across storage. -/
structure Ink (c : Caps) (E : ℝ) (j : Fin 3) (a : ℂ) (y : VF) : Prop extends
    Imprint c E j a y where
  near : SupLe (y - a • target c ⟨0, j⟩) (E ^ (-0.4 : ℝ) * ‖a‖)

/-- Per-lane solver; no emission. -/
structure Night (ι : Type) where
  score : MotionSchedule
  lane : Env → ι → VF → VF

abbrev Night.out (D : Night ι) (e : Env) (x : ι → VF) : ι → VF :=
  fun i => D.lane e i (x i)

/-- Passive service. Fully decoupled lane-by-lane. -/
structure Dark (c : Caps) (E : ℝ) (a b : Board ι) (D : Night ι) : Prop where
  has {e i x} : c.Mild E D.score.I e → IsPacket (a.rad i) x →
    IsPacket (b.rad i) (D.lane e i x)
  add {e i x y} : c.Mild E D.score.I e → IsPacket (a.rad i) x → IsPacket (a.rad i) y →
    D.lane e i (x + y) = D.lane e i x + D.lane e i y
  smul {e i x} : c.Mild E D.score.I e → IsPacket (a.rad i) x →
    ∀ t : ℂ, D.lane e i (t • x) = t • D.lane e i x
  silky {e i x A k B} : c.Mild E D.score.I e → IsPacket (a.rad i) x → SupLe x A →
    k ≤ c.depth → B ∈ Icc 1 c.high → Pace D.score.I k B e.w →
    Silky k 0.7 ((c.tax k) ^ 10 * B * A) (D.lane e i x)
  test {m e i x A} :
    TestEnv m D.score.I e → TestVF m x →
    (∀ z ∈ disk, c.Mild E D.score.I (e z)) →
    (∀ z ∈ disk, IsPacket (a.rad i) (x z)) →
    (∀ z ∈ disk, SupLe (x z) A) →
    TestVF m (fun z => D.lane (e z) i (x z))
  shadow {e x} : c.Mild E D.score.I e → a.Has x → (∀ i, SupLe (x i) (c.u 300)) →
    Shadow c D.score a b e x (D.out e x) 0 (price c) (cost c)

/-- Passive heater (e.g. after enlarging cells). -/
structure Mist (c : Caps) (E : ℝ) (x : ι → R3) (f r s : ℝ)
    (D : Night ι) : Prop extends Dark c E (board c E x f r) (board c E x f s) D where
  fog {e i g A} : c.Mild E D.score.I e → IsPacket r g → SupLe g A →
    SupLe (D.lane e i g - heat (1 : ℝ) g) (E ^ (-2 : ℝ) * A)

/-- Passive exposure of marker displacements. -/
structure Screen (c : Caps) (E : ℝ) (x : ι → R3) (d : ι → R3)
    (D : Night ι) : Prop extends Dark c E (c.cut E x)
      (board c E x (c.fee E) (radius c)) D where
  look {e i g A} : c.Mild E D.score.I e → IsPacket (c.cell E).regRad g → SupLe g A →
    Picture c E (poses d i) g (D.lane e i g) A
  sharp {e i g A k} : c.Mild E D.score.I e → IsPacket (c.cell E).regRad g → SupLe g A →
    Dear c E k D.score.I e →
    Jets k (c.N ^ (0.01 : ℝ) * A) (D.lane e i g)

/-- Solver giving emission on the score interval, and terminal packets. -/
structure Day (ι κ : Type) where
  score : MotionSchedule
  emission : Env → (ι → VF) → ℂ → ℝ → VF
  out : Env → (ι → VF) → ℂ → κ → VF

/-- Day domain. Mild environment, payload capped; emission multiplies
all fees by the same mark `z` in the multiplier range `d`. -/
structure Admits (c : Caps) (E : ℝ) (d : ℂ → Prop) (a : Board ι)
    (S : MotionSchedule) (e : Env) (x : ι → VF) (z : ℂ) : Prop where
  mild : c.Mild E S.I e
  charge : d z
  has : a.Has x
  sup : ∀ i, SupLe (x i) (cap E)

/-- Active service. Signature of auxiliary histories (`Radiant`: leakage,
regularity and evolution law up to seams for emissions)
plus shadow guarantee for physical use. Charge marking on d, e.g. `Charges`. For a
genuinely bright-only case we may use d supported on one. -/
structure Sunny (c : Caps) (E : ℝ) (d : ℂ → Prop)
    (a : Board ι) (b : Board κ) (D : Day ι κ) : Prop where
  through {e x z} : Admits c E d a D.score e x z →
    Radiant c E D.score e (D.emission e x z)
  has {e x z} : Admits c E d a D.score e x z →
    b.Has (D.out e x z)
  zero {e x} : Admits c E d a D.score e x 0 →
    D.emission e x 0 = 0
  inlet {e x z} : Admits c E d a D.score e x z →
    D.emission e x z D.score.a = a.load c (fun _ => z) x
  outlet {e x z} : Admits c E d a D.score e x z →
    SupLe (D.emission e x z D.score.b - b.load c (fun _ => z) (D.out e x z)) (c.D⁻¹)
  pace {e x z k B} : Admits c E d a D.score e x z →
    k ≤ c.depth → B ∈ Icc 1 c.high → Pace D.score.I k B e.w →
    (∀ i, Jets k B (x i)) →
    Pace D.score.I k ((c.tax k) ^ 10 * B) (D.emission e x z)
  silky {e x z k B} : Admits c E d a D.score e x z →
    k ≤ c.depth → B ∈ Icc 1 c.high → Pace D.score.I k B e.w →
    ∀ i, Silky k 0.7 ((c.tax k) ^ 10 * B) (D.out e x z i)
  test {m e} {x : ℂ → ι → VF} {z} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun t => x t i)) → Test m z →
    (∀ t ∈ disk, Admits c E d a D.score (e t) (x t) (z t)) →
    TestTape m univ (fun t => D.emission (e t) (x t) (z t)) ∧
      ∀ i, TestVF m (fun t => D.out (e t) (x t) (z t) i)
  shadow {e x} : Admits c E d a D.score e x 1 →
    Shadow c D.score a b e x (D.out e x 1) (D.emission e x 1) (price c) (cost c)

/-- Spent emitter. -/
abbrev Eject (c : Caps) (E : ℝ) (x : ι → R3) (f r : ℝ) (D : Day ι Empty) :=
  Sunny c E (Charges c E f) (board c E x f r) Board.empty D

abbrev stock (c : Caps) (E : ℝ) (x : ι → R3) (r : ℝ) :=
  board c E x (c.fee E) r

abbrev Poses (c : Caps) (E : ℝ) (x : ι → R3) (f r : ℝ) (D : Day ι ι) :=
  Admits c E (Charges c E f) (stock c E x r) D.score

/-- Solo exposure: go from the book fee to `f`, pose, and get the
corresponding vector calibration. -/
structure Expose (c : Caps) (E : ℝ) (x : ι → R3)
    (d : ι → Fin 3) (f r : ℝ) (D : Day ι ι) : Prop extends
    Sunny c E (Charges c E f)
      (stock c E x r) (board c E x f (radius c)) D where
  look {e g z i A} : Poses c E x f r D e g z → SupLe (g i) A →
    Picture c E (dyes d i) (g i) (D.out e g z i) A
  sharp {e g i A k} : Poses c E x f r D e g 0 → SupLe (g i) A →
    Dear c E k D.score.I e →
    Jets k (c.N ^ (0.01 : ℝ) * A) (D.out e g 0 i)
  lane {e g h i a} : Poses c E x f r D e g 0 → Poses c E x f r D e h 0 →
    g i = (a : ℂ) • h i → D.out e g 0 i = a • D.out e h 0 i
  ink {e g z i a} : Poses c E x f r D e g z → Styled c E a (g i) →
    Ink c E (d i) a (D.out e g z i)

abbrev Colors (c : Caps) (E : ℝ) (x : ι → R3) (r : ℝ) (C : Board κ)
    (D : Day (ι ⊕ κ) (ι ⊕ κ)) (e : Env) (g : ι ⊕ κ → VF) : Prop :=
  Admits c E (· = 1) ((stock c E x r).sum C) D.score e g 1

/-- Joint painting with spectators in store. -/
structure Paint (c : Caps) (E : ℝ) (x : ι → R3)
    (d : ι → Fin 3) (f r : ℝ) (C : Board κ)
    (D : Day (ι ⊕ κ) (ι ⊕ κ)) : Prop extends
    Sunny c E (· = 1) ((stock c E x r).sum C)
      ((board c E x f (radius c)).sum (C.grow 4)) D where
  here {e g i a} : Colors c E x r C D e g → Styled c E a (g (.inl i)) →
    Imprint c E (d i) a (D.out e g 1 (.inl i))
  there {e g i a E' j} : Colors c E x r C D e g →
    c.Allows E' → Ink c E' j a (g (.inr i)) →
    Imprint c E' j a (D.out e g 1 (.inr i))

def input (c : Caps) := Icc 1 (c.N ^ (0.5 : ℝ))

abbrev Paid (c : Caps) (l : Reel) (z : R3) (R : ℝ) :=
  Book.Paid c (closedBall z (l.seat R))

/-- Terminal capabilities on the reel. Bank or grid coordinates are
local about `z`; all ports are aligned at both ends (except erased packets).
See `Storage` for spectator clearance, in world coordinates. -/
structure Lease (c : Caps) (l : Reel) : Prop where
  basis (j) : ‖Terminal.basis c j - unitVec j‖ ≤ c.N ^ (-8 : ℝ)
  mist {E z R a b f r s}
      {ι : Type} [Fintype ι] {x : ι → R3} :
    c.Allows E → l.Fits c z R → Book.Length c (b - a) →
    Bank (c.cell E) R x → f ∈ c.Duties →
    r ∈ Icc 1 (c.N ^ (0.15 : ℝ)) → s ∈ input c → radius c ≤ s →
    ∃ D, Mist c E (fun i => z + x i) f r s D ∧ Paid c l z R a b D.score
  screen {E z R a b}
      {ι : Type} [Fintype ι] {x : ι → R3} {s d} :
    c.Allows E → l.Fits c z R → Book.Length c (b - a) →
    Grid (c.cell E) R x s → Settle s d →
    ∃ D, Screen c E (fun i => z + x i) d D ∧ Paid c l z R a b D.score
  eject {E z R a b f r}
      {ι : Type} [Fintype ι] {x : ι → R3} :
    c.Allows E → l.Fits c z R → Book.Length c (b - a) →
    Bank (c.cell E) R x → f ∈ Icc (c.Q ^ (-2 : ℝ)) (bill c E) → r ∈ input c →
    ∃ D, Eject c E (fun i => z + x i) f r D ∧ Paid c l z R a b D.score
  expose {E z R a b f r}
      {ι : Type} [Fintype ι] {x : ι → R3} {s d} :
    c.Allows E → l.Fits c z R → Book.Length c (b - a) →
    Grid (c.cell E) R x s → Ordered s d →
    f ∈ Icc (c.fee E) (bill c E) → r ∈ input c →
    ∃ D, Expose c E (fun i => z + x i) d f r D ∧ Paid c l z R a b D.score
  paint {E z R a b f r}
      {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → R3} {s d} {C : Board κ} :
    c.Allows E → l.Fits c z R → Book.Length c (b - a) →
    Grid (c.cell E) R x s → Ordered s d → Storage c l z R C →
    f ∈ Icc (c.V ^ (-10 : ℝ)) (bill c E) → r ∈ input c →
    ∃ D, Paint c E (fun i => z + x i) d f r C D ∧ Paid c l z R a b D.score

class API : Prop where
  lease : ForReels Lease

end VorticityPreparation.LocalizedVorticity.Terminal

end

end OAI.MathematicalPhysics.NavierStokes
