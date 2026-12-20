module
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.HeckeWeil.EN.System

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.Ent HeckeWeil.AR

structure Diorama (s : HeckeWeil.Ent.Scale) where
  I : Type 1
  lab : I → Reg s
  Pt : I → Type
  sq {i} : Pt i → Pt i → ℝ
  /-- Anchors. Values at negative times don't matter. -/
  anc (i : I) : ℝ → Pt i
  shear {i j} : Pt i → Pt j → Value (lab i) (lab j) → Prop

variable {F : NF} {s : HeckeWeil.Ent.Scale}

namespace Diorama

variable (D : Diorama s)

/-- Path for a point `x`, parallel to the anchors for positive times.
The start need only agree up to distance zero. -/
structure Path {i} (x : D.Pt i) (X : ℝ → D.Pt i) : Prop where
  start : D.sq (X 0) x = 0
  speed {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    D.sq (X t) (X u) = (t - u)^2 * (D.lab i).rate
  pace {t : ℝ} (ht : 0 ≤ t) :
    D.sq (X t) (D.anc i t) = D.sq x (D.anc i 0)

/-- Each pair has simultaneous paths preserving their distance. -/
def Flows : Prop :=
  ∀ i (x y : D.Pt i), ∃ X Y, D.Path x X ∧ D.Path y Y ∧
    ∀ t : ℝ, 0 ≤ t → D.sq (X t) (Y t) = D.sq x y

/-- Pictures in an entropy geometry; accuracy asserted separately. -/
abbrev Picture (G : Geo s) :=
  ∀ i : D.I, D.Pt i → G (D.lab i)

/-- Positive model represented, preserving distances, anchors and shears. -/
structure Accurate {G : Geo s} (a : D.Picture G) : Prop where
  dist_sq {i} (x y : D.Pt i) : dist (a i x) (a i y) ^ 2 = D.sq x y
  anchor (i) {t : ℝ} (ht : 0 ≤ t) : a i (D.anc i t) = anchor t
  shear {i j} {x : D.Pt i} {y : D.Pt j} {f} (h : D.shear x y f) :
    Emit (a i x) f (a j y)

end Diorama

/-- Pictures at all places. -/
abbrev Pictures (d : F.Pl → Diorama s) (M : Sys s F.wt) :=
  ∀ v, (d v).Picture (M.L v)

structure Request (d : F.Pl → Diorama s) where
  lab : Reg s
  mass : ℝ
  price : ℝ
  /-- Required emissions at place `v` and duration `h` (positive). -/
  tests (v : F.Pl) (h : ℝ) (i : (d v).I) :
    (d v).Pt i → Value lab ((d v).lab i) → Prop

variable {d : F.Pl → Diorama s}

namespace Request

variable (r : Request d) {M : Sys s F.wt} (a : Pictures d M)

structure WeakLocal (v : F.Pl) (x : M.G r.lab)
    (z : ℝ → M.L v r.lab) : Prop where
  bound (h : ℝ) (hh : 0 < h) :
    size (z h) ^ 2 ≤ h ^ 2 * r.mass
  lower (h : ℝ) (hh : 0 < h) : Lower (z h) 0
  emits (h : ℝ) (hh : 0 < h) (i y f) (hy : r.tests v h i y f) :
    Emit (z h) f (a v i y)
  specialization (he : ∀ h : ℝ, 0 < h → size (z h)^2 = h^2 * r.mass)
      (h : ℝ) (hh : 0 < h) : z h = M.R v (dil h x)

/-- The weak bounds before recognition. -/
def Weak (V : Set F.Pl) : Prop :=
  ∃ x : M.G r.lab, M.h x ≤ ↑r.price ∧ ∀ v ∈ V, ∃ z, r.WeakLocal a v x z

/-- The strong answer: an indicator of codimension `mass`. -/
structure Answer (V : Set F.Pl) (x : M.G r.lab) : Prop where
  price : M.h x ≤ ↑r.price
  lower : Lower x 0
  upper : Upper x 1
  emits_self : Emit x (Value.id _) x
  size_sq : size x ^ 2 = r.mass
  length : len x = r.mass
  emits (v : F.Pl) (hv : v ∈ V) (h : ℝ) (hh : 0 < h) (i y f) (hy : r.tests v h i y f) :
    Emit (M.R v (dil h x)) f (a v i y)

end Request

/-- Places of an initial segment. -/
def NF.seg (F : NF) (p : Nat.Primes) : Set F.Pl := {v | v.1.val ≤ p.val}

/-- Excluding the last prime used for width change. -/
def NF.inner (F : NF) (p : Nat.Primes) : Set F.Pl := {v | v.1.val < p.val}

def Regularizes (goals : Set (Set (Request d))) (targets : Set (Request d)) : Prop :=
  ∀ (p : Nat.Primes), 2 < p.val →
  ∀ (M : Sys s F.wt) [M.FullEA] (a : Pictures d M),
    (∀ v ∈ F.seg p, (d v).Accurate (a v)) →
    (∀ g ∈ goals, ∃ r ∈ g, r.Weak a (F.seg p)) →
    ∀ r ∈ targets, ∃ x, r.Answer a (F.inner p) x

end OAI.NumberTheory.BSD.C02
