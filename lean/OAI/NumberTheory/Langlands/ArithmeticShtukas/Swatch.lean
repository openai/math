module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.Bracket

/-!
# Fixed-palette mixer rays

A swatch here is just a static palette: we are in **one** Vista.
We use only rational absolute lengths. A breadth-one ray in a
subswatch made by a spark can be nominally relit in the full swatch,
with strictly positive rational weights. This file concerns palette
geometry only, not price interpretation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F} {I : Type}

structure Swatch (g : Config F) where
  shape : Face
  color : Col → g.clock.Color

abbrev Spark.swatch (b : Spark g) : Swatch g := ⟨b.face,b.colors⟩

namespace Swatch

variable (x y : Swatch g)

abbrev ramp (I : Type) : Ramp g.clock I := ⟨x.shape,fun _ => x.color⟩
abbrev palette (u : UFrame I) := (x.ramp I).palette u

abbrev patch : Swatch g :=
  ⟨x.shape ∪ y.shape, fun i => if i ∈ x.shape then x.color i else y.color i⟩

structure Extends : Prop where
  sub : x.shape ⊆ y.shape
  agree : ∀ i ∈ x.shape, x.color i = y.color i

instance : Preorder (Swatch g) where
  le := Extends
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun _ a => (h.2 _ a).trans (k.2 _ (h.1 a))⟩

lemma left : x ≤ x.patch y :=
  ⟨Finset.subset_union_left, fun _ hi => (ite_eq_left hi).symm⟩

def All (P : g.clock.Color → Prop) : Prop :=
  ∀ i ∈ x.shape, P (x.color i)

abbrev Rational := x.All g.clock.RatLen
abbrev polar := StarPower.polar x.color x.shape

abbrev Length (a : x.shape → ℚ) :=
  x.polar (fun i => (a i : ℝ))

variable {x y} {P : g.clock.Color → Prop}

lemma All.patch (h : x.All P) (k : y.All P) :
    (x.patch y).All P := by
  intro i hi
  change P (if i ∈ x.shape then x.color i else y.color i)
  split
  · exact h i ‹_›
  · exact k i ((Finset.mem_union.mp hi).resolve_left ‹_›)

lemma All.mono (h : y.All P) (l : x ≤ y) : x.All P := by
  intro i hi
  rw [l.2 i hi]
  exact h i (l.1 hi)

lemma right (d : Disjoint x.shape y.shape) : y ≤ x.patch y :=
  ⟨Finset.subset_union_right, fun _ hi =>
    (ite_eq_right (fun h => Finset.disjoint_left.mp d h hi)).symm⟩

lemma mono (l : x ≤ y) (u : UFrame I) : x.palette u ≤ y.palette u :=
  ⟨l.1,Eventually.of_forall (fun _ => l.2)⟩

lemma route (l : x ≤ y) (a : x.shape → ℝ) :
    y.polar ((x.shape.route y.shape).vec a) = x.polar a := by
  rw [polar,StarPower.extends_map y.color l.1,StarPower.polar,
    show (fun i : x.shape => y.color i) = (fun i : x.shape => x.color i)
      from funext fun i => (l.2 i i.2).symm]

variable {b : Spark g}

lemma has (l : b.swatch ≤ x) :
    StarPower.Has x.color b.star b.slot b.center :=
  ⟨fun j => (l.2 _ (b.star.name_mem_face b.slot j)).symm.trans
    (b.star.nameColor_name _ _)⟩

lemma stars (l : b.swatch ≤ x) (u : UFrame I) : (x.palette u).Stars b.slot :=
  ⟨_, _, mono l u⟩

lemma spans (l : b.swatch ≤ x) :
    Function.Surjective (x.polar.comp (b.face.route x.shape).vec) :=
  (has l).spans le_rfl l.1

lemma total (b : Spark g) :
    b.swatch.polar 1 = (b.star.scale : ℝ) • g.clock.len b.center :=
  (has (b := b) le_rfl).one

lemma relight (l : b.swatch ≤ x) (h : x.Rational) :
    ∃ a : x.shape → ℚ, (∀ i, 0 < a i) ∧ x.Length a = b.swatch.polar 1 := by
  have in_x (j) := l.1 (b.star.name_mem_face b.slot j)
  have t := h _ (in_x none)
  rw [(has l).color, ClockData.Star.color_none] at t
  have bracket : g.clock.Bracket (fun i : x.shape => x.color i) Finset.univ b.center :=
    ⟨_, b.star.pos, fun j => ⟨⟨_,in_x (some j)⟩, Finset.mem_univ _,(has l).color _⟩⟩
  obtain ⟨w,pw,_,ew⟩ := bracket.lift_rat t (fun _ _ => h _ (Subtype.property _))
  refine ⟨fun i => b.star.scale * w i,
    fun i => mul_pos b.star.scale_pos (pw i (Finset.mem_univ _)),?_⟩
  rw [Length, total b, ← show x.Length w = g.clock.len b.center from funext ew, Length, ← map_smul]
  exact congrArg x.polar (funext (fun i => Rat.cast_mul _ _))

/-- A ray relighting spark b in swatch x. -/
structure Beam (b : Spark g) (x : Swatch g) where
  vector : x.shape → ℚ
  pos (i) : 0 < vector i
  length : x.Length vector = b.swatch.polar 1

lemma exists_beam (l : b.swatch ≤ x) (h : x.Rational) : Nonempty (Beam b x) :=
  let ⟨a,p,q⟩ := relight l h
  ⟨⟨a,p,q⟩⟩

namespace Beam

def unit (b : Spark g) : Beam b b.swatch :=
  ⟨1, fun _ => one_pos, congrArg b.swatch.polar (funext (fun _ => Rat.cast_one))⟩

variable (r : Beam b x)

/-- Width n. -/
def width (n : ℚ) : x.shape → ℚ := n • r.vector

lemma positive {n : ℚ} (hn : 0 < n) (i : x.shape) : 0 < r.width n i :=
  mul_pos hn (r.pos i)

lemma full (n : ℚ) :
    x.Length (r.width n) = (n : ℝ) • b.swatch.polar 1 := by
  rw [← r.length,Length,Length,← map_smul]
  exact congrArg x.polar (funext (fun _ => Rat.cast_mul _ _))

end Beam

end Swatch
end OAI.NumberTheory.Langlands.ArithmeticShtukas
