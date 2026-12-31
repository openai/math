module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Complete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.JetLaws

/-!
# Simultaneous interpolation, main statement

`toric:theorem`. We package monomial projections on a family of
spindles; extend these projections to the completed emitter-side tapes;
and assert jet laws with packets there. Thus spindle theory also applies
to these tapes (energy, aperture and label laws).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open Mixed
open scoped Ac

/-- Family of spindles with monomial projections. -/
structure Loom (B : Base) where
  spindle : Shape → Spindle B.R
  proj {a b} (f : Slice a b) (w : ℝ) :
    Mor ((spindle a).X w).obj ((spindle b).X w).obj

namespace Loom

variable {B : Base} (s : Loom B)

structure Valid : Prop where
  spindle (a) : (s.spindle a).Valid B.pal Set.univ a.mult
  id (a) {w} : 0 ≤ w → s.proj (.id a) w = aid _
  comp {a b c} (f : Slice a b) (g : Slice b c) {w} : 0 ≤ w →
    s.proj f w ≫ₐ s.proj g w = s.proj (f.trans g) w
  rad {a b} (f : Slice a b) {w v j} : Hop w v j →
    (s.spindle a).rad w v j ≫ₐ s.proj f v =
      s.proj f w ≫ₐ (s.spindle b).rad w v j
  push {a b} (f : Slice a b) {w} (F g) : 0 ≤ w →
    (((s.spindle a).X w).map ((s.spindle b).X w) (s.proj f w)).push
      ((s.spindle a).slot w F g) = (s.spindle b).slot w F g
  split {a b c i} {f : Slice a b} {g : Slice a c} {w} :
    Slice.Split i f g → 0 ≤ w →
      (bip.lift (s.proj f w) (s.proj g w)).IsIso

@[implicit_reducible]
def tape (a : Shape) : ETape B.P 0.54 :=
  (s.spindle a).complete B.P a.mult

@[implicit_reducible]
def projMap {a b} (f : Slice a b) : ETape.Map (s.tape a) (s.tape b) :=
  ETape.extendMap _ _ (s.proj f)

/-- Additional packet flags at each site on each axis. -/
abbrev Packets :=
  ∀ (a : Shape) (I : Box 0.54) (w : ℝ), ℕ → Site → ℝ → ((s.tape a).S I w).Cut

@[implicit_reducible]
def jets (p : s.Packets) : Jets B 0.54 :=
  ⟨s.tape, s.projMap, p⟩

end Loom

/-- Simultaneous interpolation. All shapes at once, within a given valid arithmetic. -/
def Theorem : Prop :=
  ∀ (B : Base) [B.Valid], ∃ (s : Loom B) (p : s.Packets),
    s.Valid ∧ (s.jets p).Laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
