module

public import OAI.NumberTheory.Langlands.Arrows.Atlas
public import OAI.NumberTheory.Langlands.Arrows.Scene.Hom
public import OAI.NumberTheory.Langlands.AR.Fill
public import OAI.NumberTheory.Langlands.AR.Hom.HomStationary

/-!
# From scene to arithmetic morphisms

An atlas hom gives `AR.Hom`; validity gives `.Scales`. The relation
`Tracks` lets us reason about these and their composites, including
construction of 2-cells via `AR.FillTheorem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Atlas

open Scene

variable {I : Type} {n : I → ℝ} {C D E : Ac.{0}}

/-- Data of a morphism. -/
structure Hom (A : Atlas n C) (B : Atlas n D) (F : AF C D) (r : ℝ) where
  gen : A.gen.Hom B.gen F r
  loc (v) : (A.loc v).Hom (B.loc v) F r

variable {A : Atlas n C} {B : Atlas n D} {Z : Atlas n E} {F : AF C D} {G : AF D E} {r s : ℝ}

namespace Hom

def id (A : Atlas n C) : A.Hom A (.id _) 1 :=
  ⟨.id _, fun _ => .id _⟩

def seq (h : A.Hom B F r) (k : B.Hom Z G s) : A.Hom Z (F.seq G) (r * s) :=
  ⟨h.gen.seq k.gen, fun v => (h.loc v).seq (k.loc v)⟩

/-- Morphism respects solar maps and does not decrease scaled degree on indicators. -/
structure Valid (h : A.Hom B F r) : Prop where
  sun (v) {X} (x : A.gen.P X) :
    h.loc v (A.sun v x) = B.sun v (h.gen x)
  mul_d_le {X} {x : A.gen.P X} (hx : IsLamp x) : r * A.d X x ≤ B.d (F X) (h.gen x)

/-- Compatibility of a row transformation with point predicates. -/
structure Sends {F' : AF C D} (h : A.Hom B F r) (k : A.Hom B F' s) (t : AT F F') : Prop where
  gen {X} (x : A.gen.P X) :
    B.gen.arrow.arr (h.gen x) (t.app X) (k.gen x)
  loc (v) {X} (x : (A.loc v).P X) :
    (B.loc v).arrow.arr (h.loc v x) (t.app X) (k.loc v x)

end Hom

variable [AtlasTheorem]
variable (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)
  (g' : B.gen.Indicators) (w' : ∀ v, (B.loc v).Windows)

theorem filled (A : Atlas n C) (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows) :
    (A.present g w).Filled :=
  ⟨g.dense, fun v => (w v).dense⟩

theorem filled_ar (A : Atlas n C) : A.ar.Filled := A.filled _ _

section
variable [LiftTheorem]

/-- Associated arithmetic morphism data between the chosen presentations. -/
@[instance_reducible] def Hom.present (h : A.Hom B F r) :
    AR.Hom (A.present g w) (B.present g' w') where
  row := F
  gen := (h.gen.genLift g g').map
  loc v := ((h.loc v).winLift (w v) (w' v)).map
  gi := (h.gen.genLift g g').iso
  wi v := ((h.loc v).winLift (w v) (w' v)).iso

/-- Associated arithmetic morphism data. -/
@[instance_reducible] def Hom.ar (h : A.Hom B F r) : AR.Hom A.ar B.ar :=
  h.present _ _ _ _

end

variable {g w g' w'}

/-- Compatibility via the lenses. -/
structure Tracks (q : AR.Hom (A.present g w) (B.present g' w')) (h : A.Hom B q.row r) : Prop where
  gen : q.gen.Scales r
  loc (v) : (q.loc v).Scales r
  read_genSub {X} (u : Sb (g.gen X)) :
    g'.lens.read (q.genSub u) = h.gen (g.lens.read u)
  read_winSub (v) {X a b} (u : Sb ((w v).win X a b)) :
    ((w' v).lens a b).read (X := q.row X) (q.winSub v u) =
      h.loc v (((w v).lens a b).read (X := X) u)

theorem Hom.tracks_present [LiftTheorem] (h : A.Hom B F r)
    (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)
    (g' : B.gen.Indicators) (w' : ∀ v, (B.loc v).Windows) :
    Tracks (h.present g w g' w') h where
  gen := (h.gen.genLift g g').scales
  loc v := ((h.loc v).winLift (w v) (w' v)).scales
  read_genSub := (h.gen.genLift g g').read_sub
  read_winSub v := ((h.loc v).winLift (w v) (w' v)).read_sub

theorem Hom.tracks_ar [LiftTheorem] (h : A.Hom B F r) :
    Tracks h.ar h :=
  h.tracks_present ..

namespace Tracks

variable {q q' : AR.Hom (A.present g w) (B.present g' w')}
  {h : A.Hom B q.row r} {k : A.Hom B q'.row s}

theorem exact (p : Tracks q h) : q.Exact :=
  ⟨p.gen.exact, fun v => (p.loc v).exact⟩

theorem clocks (p : Tracks q h) : q.Clocks (A.station g w) (B.station g' w') := by
  intro v X t a b u
  apply ((w' v).lens _ _).read_injective (X := q.row X)
  change _ = ((w' v).lens _ _).read (X := q.row X) (((w' v).clock _).move t _)
  rw [p.read_winSub, (w' v).read_move, p.read_winSub]
  -- shift through
  rw [← (h.loc v).map_shift]
  exact congrArg _ ((w v).read_move ..)

theorem scales (p : Tracks q h) (ok : h.Valid) : q.Scales r where
  gen := p.gen
  loc := p.loc
  sp v X u a b := by
    apply ((w' v).lens a b).read_injective (X := q.row X)
    rw [p.read_winSub, A.read_sp, (h.loc v).map_shift, ok.sun,
      h.gen.map_dilate, B.read_sp, p.read_genSub]
  mul_d_le {X} u := by
    change _ ≤ B.d _ (g'.lens.read (q.genSub u))
    rw [p.read_genSub]
    exact ok.mul_d_le (g.isLamp u)

theorem sends (p : Tracks q h) (p' : Tracks q' k) {t : AT q.row q'.row}
    (ht : h.Sends k t) : q.Sends q' t where
  gen {X} u := by
    apply (g'.lens.test ..).mpr
    rw [p.read_genSub, p'.read_genSub]
    exact ht.gen _
  loc v {X a b} u := by
    apply (((w' v).lens a b).test (t.app X) ..).mpr
    rw [p.read_winSub, p'.read_winSub]
    exact ht.loc v _

/-- Induced cell for compatible transformation. -/
@[instance_reducible] def cell [AR.FillTheorem] (p : Tracks q h) (p' : Tracks q' k)
    {t : AT q.row q'.row} (a : h.Sends k t) : q.Cell q' :=
  (p.sends p' a).cell (A.filled g w) p.exact p'.exact

end Tracks
end OAI.NumberTheory.Langlands.Arrows.Atlas
