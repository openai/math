module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Archive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Blur
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT
public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.Rack.Defs

/-!
# Literal markings

For an archive, generator families arising from moving frames (requests).
Maps passed to a limit in the arithmetic lattice. The formula uses
may-be-meaningless limits to avoid threading hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) [v.Central] (A B : R.Bundle)

open Classical in
/-- Image of the source origin under a bounded arrow, plus a floor.
Uses price `c ≥ 0` for a cost bound and floor `-c`. -/
def stamp (f : Mor (v.atL A.inB) (v.atL B.inB)) (c : ℝ) : v.Lat B :=
  if h : v.HasBound f c then
    let u : Mor (v.tail (2*c) A.obj) (v.tail (2*c) B.obj) :=
      (win (2*c)).map (BF.Bound.lift h)
    BT.shift (v.grow _ _ B u.range) c
  else 0

lemma stamp_mem (f : Mor (v.atL A.inB) (v.atL B.inB)) {c : ℝ} (hc : 0 ≤ c) :
    v.stamp A B f c ∈ Set.Icc (BT.shift 0 (-c)) (BT.shift 0 c) := by
  have hg : ∀ X, BT.shift (v.grow (-(2*c)) 0 B X) c ∈
      Set.Icc (BT.shift 0 (-c)) (BT.shift 0 c) := by
    intro X
    constructor
    · have h := shift_mono (v.grow_lower _ _ B X) (le_refl c)
      rwa [min_eq_left (by linarith), Lat.scalarLat_eq, shift_shift, show -(2*c)+c = -c by ring]
        at h
    · simpa [Lat.scalarLat_eq] using shift_mono (v.grow_upper _ _ B X) (le_refl c)
  unfold stamp
  split
  · exact hg _
  constructor
  · exact (shift_mono le_rfl (neg_nonpos.mpr hc)).trans (shift_zero _).le
  · exact (shift_zero _).symm.le.trans (shift_mono le_rfl hc)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine Filter
open scoped Ac Topology

variable {p : ℕ} [Fact p.Prime]

namespace Pool

variable (P : Pool p)

/-- Approach through blue parameters. -/
def fromBlue (x : P.Space) : Filter P.Space :=
  𝓟 P.blue ⊓ comap (fun y => P.sep y x) (𝓝 (0:ℝ))

end Pool

/-- Fill in values everywhere on the pool (assuming limits exist). -/
def fill {Y : Type} [TopologicalSpace Y] [Zero Y]
    (P : Pool p) (f : P.Space → Y) (x : P.Space) : Y :=
  letI : Nonempty Y := ⟨0⟩
  limUnder (P.fromBlue x) f

variable {R : Arith} {v : R.Place}

namespace ReelCase

variable (d : ReelCase p v)

/-- Bundle of a request. -/
abbrev base (r : Request p) : R.Bundle := d.bundle r.a r.block

abbrev row (r : Request p) (h : 0 < (d.base r).rank) :=
  (d.base r).row h

/-- Literal matrix applied to the origin with a known cost (both ways). -/
def imprint {X Y} (a : PosReal) (F : Twist p X Y) (c : ℝ) : v.Lat (d.bundle a Y) :=
  letI := d.central
  v.stamp (d.bundle a X) (d.bundle a Y) ((d.shelf a).map F.hom) (a*c : ℝ)

def dry (r : Request p) : r.f.Space → v.Lat (d.base r) :=
  fun y => d.imprint r.a (r.frame y) r.cost

def paint (r : Request p) : r.f.Space → v.Lat (d.base r) :=
  fill r.f.toPool (d.dry r)

def stroke (r : Request p) : Ground p → v.Lat (d.base r) :=
  fun z => d.paint r (r.f.obs z)

/-- Families as raw markings on bundles. -/
inductive Mark (S : StudyOf p) (U : Region p) :
    ∀ A : Row R.B, (Ground p → v.Lat A.bdl) → Prop
  | of_request {r : Request p} (h : r.Good S U) (pos : 0 < (d.base r).rank) :
      Mark S U (d.row r pos) (d.stroke r)

/-- Generator families. Use with any evaluation, or with the ordinary LMS. -/
def gens (S : StudyOf p) (U : Region p)
    (X : LMS R.B) (read : ∀ A : Row R.B, v.Lat A.bdl → X A) :
    Rack.Gens X (Ground p) :=
  fun A => {x | ∃ y, d.Mark S U A y ∧ x = read A ∘ y}

variable {d} {S : StudyOf p} {U V : Region p}
  {X : LMS R.B} {read : ∀ A : Row R.B, v.Lat A.bdl → X A}

lemma stroke_mem {r : Request p} (h : r.Good S U) (pos : 0 < (d.base r).rank) :
    (fun z => read (d.row r pos) (d.stroke r z)) ∈ d.gens S U X read (d.row r pos) :=
  ⟨_, .of_request h pos, rfl⟩

lemma gens_anti (i : V ⊆ U) : d.gens S U X read ≤ d.gens S V X read := by
  rintro A _ ⟨y, h, rfl⟩
  cases h with
  | of_request h pos => exact stroke_mem (h.mono i) pos


lemma imprint_mem {X Y : Block} (a : PosReal) (F : Twist p X Y) {c : ℝ} (hc : 0 ≤ c) :
    d.imprint a F c ∈ Set.Icc (shift 0 (-(a*c))) (shift 0 (a*c)) :=
  letI := d.central
  v.stamp_mem _ _ _ (mul_nonneg a.prop.le hc)

lemma Valid.rank_pos (w : d.Valid) {r : Request p} (h : r.Good S U) :
    0 < (d.base r).rank :=
  lt_of_lt_of_eq h.rank_pos (w.law.rank_eq _ _).symm

end ReelCase

namespace Diagram.Law

variable {C : Ac.{0}} {d : Diagram p C} (h : d.Law) {X Y : Block} {F : Twist p X Y}
include h

lemma hom_inv (k : F.Good) : d.map F.hom ≫ₐ d.map F.inv = aid _ := by
  rw [← h.seq k.small k.inv_small, ← h.id]
  exact h.congr (k.small.seq k.inv_small) k.left

lemma inv_hom (k : F.Good) : d.map F.inv ≫ₐ d.map F.hom = aid _ :=
  h.hom_inv k.symm

end Diagram.Law
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
