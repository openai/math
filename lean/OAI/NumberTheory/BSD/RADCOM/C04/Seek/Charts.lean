module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Sim
public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Defs

/-!
# Common restriction: geometry interface

Coordinates for all rectangles and simplex scores (on one coloring).
The rectangular cuts needed by search themselves must be fixed across
the charts and before scales; they have independence as specified
below.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR

/-- The coordinate score, zero off its box. Axis age widths R. -/
def Sim.score {E : Curve} {g : ℕ} (s : Sim E g) (R : ℝ) : Age (Fin g) → ℝ :=
  (Age.rectangle s.box (fun _ => R)).indicator
    (Age.normScore s.box.h (fun _ => R) s.c)

/-- Auxiliary rectangle operations (needed by search). -/
structure Controls (E : Curve) (g : ℕ) (L : Type*) where
  /-- Own box. -/
  frame : Color E → Box → L
  /-- Prefix in box on one axis. -/
  front : Color E → Box → Fin g → E.Point KB → ℝ → L

variable {E : Curve} {g : ℕ} {X : Type*} [Flags X]

/-- Chart properties on one rectangle, with horizontal point labels P
and reserve labels Q. Reserve prefixes needed only when the label
differs from the actual label. -/
structure ChartSpec
    (S : Tuner E g X) (U : Controls E g (Obj X))
    (R W : ℝ) (k : ℕ) (B : Box) (c : Color E)
    (P Q : Fin g → E.Point KB)
    (D : EventChart (Obj X) (Age.law B (fun _ : Fin g => R))) : Prop where
  lo : D.lo = ⊥
  scale : D.scale = (W * c.degree)⁻¹
  frame (b : Box) (hb : b ≤ B) :
    D.Has (Age.rectangle b (fun _ => R)) (U.frame c b)
  front (i) (t) (ht : t ∈ Set.Icc 0 R) :
    D.Has {r | Age.y r i ≤ t} (U.front c B i (P i) t)
  rear (i) (hne : Q i ≠ P i) (t) (ht : t ∈ Set.Icc 0 R) :
    D.Has {r | R - t < Age.y r i} (U.front c B i (Q i) t)
  score (s : Sim E g) (hs : s.Valid W k)
      (hc : s.color = c) (hb : s.box ≤ B)
      (hp : ∀ i, 0 < s.c i → s.P i = P i) :
    D.Score (s.score R) (S.sim s)

/-- Geometry requirements on a component (with chosen controls). -/
structure Charts
    (S : Tuner E g X) (U : Controls E g (Obj X))
    (R W : ℝ) (k : ℕ) : Prop where
  chart (B : Box) (hmass : B.mass ≤ W) (hpos : 0 < B.h)
      (c : Color E) (hc : c.depth ≤ k)
      (P Q : Fin g → E.Point KB)
      (hp : ∀ i, P i ∈ E.rational (E.packetField k))
      (hq : ∀ i, Q i ∈ E.rational (E.packetField k)) :
    ∃ D, ChartSpec S U R W k B c P Q D
  color_mono (s : Sim E g) (hs : s.Valid W k)
      (c : Color E) (hc : c.depth ≤ k)
      (h : s.color.colors ⊆ c.colors) :
    S.sim s ≤ S.sim {s with color := c}
  frame_free {ι : Type} [Fintype ι] (B : ι → Box) (c : ι → Color E)
      (hmass : ∀ i, (B i).mass ≤ W)
      (hc : ∀ i, (c i).depth ≤ k)
      (disj : Pairwise (fun i j => (B i).Disj (B j).band))
      (small : ∑ i, (B i).mass / (W * (c i).degree) ≤ 1) :
    len (⨆ i, U.frame (c i) (B i)) = ∑ i, len (U.frame (c i) (B i))
  front_free (B : Box) (hmass : B.mass ≤ W) (hpos : 0 < B.h)
      (c : Color E) (hc : c.depth ≤ k) (i : Fin g)
      {ι : Type} [Fintype ι] (P : ι → E.Point KB)
      (hp : ∀ j, P j ∈ E.rational (E.packetField k))
      (inj : Function.Injective P)
      (t : ι → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 R) (full : ∑ j, t j = R) :
    len (⨆ j, U.front c B i (P j) (t j)) = ∑ j, len (U.front c B i (P j) (t j))

end OAI.NumberTheory.BSD.RADCOM.Find
