module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Console
public import OAI.NumberTheory.Langlands.Trial

/-!
# Angular dial

Two-slot system at a diagonal stage, before the comparison of arrows.
Fix duration t and short duration d. In one tape workspace L,
we have vertical and horizontal slots read through t, in coordinates.
All beta subscripts refer to a slot thickness, never a tape width.
V orientation (a slot is a subobject).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} (s : Stage σ S) (P : WireSys K)

/-- A piece of tape. -/
abbrev slip (t : ℝ) (L : s.D.N) (X : K) :=
  s.D.W.eval t (s.rightWire L X)

@[instance_reducible] def reel (t : ℝ) (L : s.D.N) : AF K s.D.C :=
  s.root.toAF.seq ((tRight L).seq (s.D.W.eval t))

def actSlot (t : ℝ) (X : K) {L L' : s.D.N}
    (f : s.D.W.Mat L L') : Mor (s.slip t L X) (s.slip t L' X) :=
  s.D.W.coeff (s.D.R.active.wl (s.root X) f) t

def projectSlot (t : ℝ) (X : K) {L L' : s.D.N}
    (f : Mor L L') : Mor (s.slip t L X) (s.slip t L' X) :=
  (s.D.W.eval t).map (s.root X ◁ₐ f)

/-- A common tape workspace with a family of neutral probes. -/
structure Rail where
  L : s.D.N
  T : ℝ → s.D.N
  read (b : ℝ) : Mor L (T b)

variable {s}
structure Rail.Intervals (r : Rail s) (t A : ℝ) : Prop where
  size {b} (hb : b ∈ Set.Icc 0 A) : s.D.W.rank (r.T b) = b/t
  total : s.D.W.rank r.L = A/t
  grade {a b} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) :
    ∃ (p : Mor (r.T b) (r.T a)), r.read b ≫ₐ p = r.read a ∧
    ∃ (V : s.D.N) (q : Mor (r.T b) V), s.D.W.rank V = (b-a)/t ∧
    ∃ i j, p ≫ₐ i + q ≫ₐ j = aid _

/-- One kind of slot. Injection through, filling read at t. -/
structure Pocket (r : Rail s) (t : ℝ) where
  place (b : ℝ) : s.D.W.Mat (r.T b) r.L
  film (b : ℝ) {X} : P.pred X → Sb (s.slip t r.L X)

variable (s)
structure Dial (t : ℝ) where
  rail : Rail s
  /-- JP slots (horizontal). -/
  x : Pocket P rail t
  /-- Vertical slots. -/
  y : Pocket P rail t

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {s P} {t : ℝ} {KBook : ChartBook S} {M : PackOn KBook K}
    (k : Sky s G H) (g : Console M P G)

def Above (k : Sky s G H) {X Y} (f : s.D.W.Mat X Y) : Prop :=
  ∃ h, k.floor.hmat X Y h = f

def bare (e : ℝ) {X} (p : P.pred X) : Sb (s.D.W.eval e (s.root X)) :=
  k.w.cut e (g.amp.base p)

namespace Pocket

variable {r : Rail s} (e : Pocket P r t)

def endpt (b : ℝ) (X : K) : Sb (s.slip t r.L X) := e.film b ⊤

def projected (b : ℝ) {X} (p : P.pred X) : Sb (s.slip t (r.T b) X) :=
  (s.projectSlot t X (r.read b)).push (e.film b p)

def flag (b a : ℝ) (X : K) : Sb (s.slip t (r.T b) X) :=
  (s.projectSlot t X (r.read b)).push (e.endpt a X)

/-- JP lifted trial ranks. Include one date a. -/
def Runs (b a : ℝ) : Prop :=
  ∀ {X} (j : PPTrial P.pred Unit X),
    (len s.D.C).sb (j.read (S := (s.reel t (r.T b)).pp.toRawPP)
      (e.projected b) (fun _ => e.flag b a _)) =
    (len s.D.C).sb (j.read (S := (s.root.toAF.seq (s.D.W.eval b)).pp.toRawPP)
      (bare k g b) (fun _ => Depths.D (b-a) _))

structure Fits (A : ℝ) : Prop where
  endpt {b} (hb : b ∈ Set.Icc 0 A) (X) :
    (s.actSlot t X (e.place b)).range = e.endpt b X
  read {b} (hb : b ∈ Set.Icc 0 A) :
    e.place b ≫ₐ s.D.W.wire.map (r.read b) = aid _
  within {b} (hb : b ∈ Set.Icc 0 A) {X} (p) :
    e.film b p ≤ e.endpt b X
  mono {a b} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) {X} (p : P.pred X) :
    e.film a p ≤ e.film b p
  place_empty {b} (hb : b ∈ Set.Icc 0 A) : s.D.R.stored.Supports ⊥ (e.place b)

def Thin (A : ℝ) : Prop :=
  ∀ {X} (p : P.pred X) {ε : ℝ}, 0 < ε → ∃ δ > 0,
    ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ A → b - a ≤ δ →
    (len s.D.C).sb (e.film b p) -
    (len s.D.C).sb (e.film b p ⊓
      (s.D.R.cyl r.L (bare k g t p) ⊔ e.endpt a X)) ≤ ε * (b-a)

def Cyl (ht : 0 < t) (b : ℝ) : Prop :=
  ∀ (Z : K) {X} (p : P.pred X),
    ((s.D.W.eval t).map (tAssoc (s.root Z) (s.root X) (r.T b)).hom).push
      (e.projected b (P.ten.lcyl Z p)) =
    (s.D.R.port ht).ten.lcyl (s.root Z) (e.projected b p)

end Pocket

namespace Dial

structure Works (d : ℝ) (ζ : Tie G H) (D : s.Dial P t) : Prop where
  rail : D.rail.Intervals t (t + 2 * d)
  x : D.x.Fits (t + 2 * d)
  y : D.y.Fits (t + 2 * d)
  runs {a b} (hb : 0 < b) (hb' : b ≤ t + 2 * d) (ha : a ∈ Set.Icc 0 b) :
    D.x.Runs k g b a
  cyl (ht : 0 < t) : D.x.Cyl ht t
  clear {X} (p : P.pred X) (q : Sb (H.F X)) (hp : g.amp.base p = ζ.inc.sb q) :
    D.x.projected t p = s.D.R.cyl (D.rail.T t) (bare k g t p)
  horizontal {b} (hb : b ∈ Set.Icc 0 (t + 2 * d)) : Above k (D.x.place b)
  columns {X} (p : P.pred X) :
    ∃ f : s.D.W.Mat (s.rightWire (D.rail.T t) X) (s.rightWire (D.rail.T t) X),
      Above k f ∧ (s.D.W.coeff f t).range = D.x.projected t p
  quiet {X} (p : P.pred X) : s.D.R.SupportsSb ⊥ (D.x.projected t p)
  volume {b} (hb : b ∈ Set.Icc 0 (t + 2 * d)) {X} (p : P.pred X) :
    (len s.D.C).sb (D.y.film b p) = (len s.D.C).sb (D.x.film b p)
  image {b} (hb : b ∈ Set.Icc 0 (t + 2 * d)) {X Y} (p : P.pred X) (u : Mor X Y) :
    (len s.D.C).sb (((s.reel t D.rail.L).map u).push (D.x.film b p)) ≤
    (len s.D.C).sb (((s.reel t D.rail.L).map u).push (D.y.film b p))
  thin : D.y.Thin k g (t + 2 * d)
  crossing {X} (p : P.pred X) : D.x.film d p ≤ D.y.film (t + 2 * d) p

end Dial

end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
