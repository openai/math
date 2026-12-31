module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist

/-! Emitter-side slot system for the substring/reception argument. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ}

structure Radii (B : Base) where
  obj : ℝ → B.R.Bundle
  rad (p : Nat.Primes) (u w : ℝ) : Mor (obj w).obj (obj u).obj

namespace Radii

abbrev gen (t : Radii B) (p u w) := (t.obj w).map _ (t.rad p u w)

structure Square (t : Radii B) (σ : Set Nat.Primes) : Prop where
  refl {p u} : p ∈ σ → 0 ≤ u → t.gen p u u = aid _
  trans {p u v w} : p ∈ σ → 0 ≤ u → u ≤ v → v ≤ w →
    t.gen p v w ≫ₐ t.gen p u v = t.gen p u w
  comm {p q u v z w} : p ∈ σ → q ∈ σ → 0 ≤ u → u ≤ v → u ≤ z → v - u = w - z →
    t.gen q v w ≫ₐ t.gen p u v = t.gen p z w ≫ₐ t.gen q u z

structure Spine (t : Radii B) (σ : Set Nat.Primes) (c : ℝ) : Prop extends t.Square σ where
  rank {w} : 0 ≤ w → (t.obj w).rank = c * w
  neutral {w} : 0 ≤ w → (t.obj w).Neutral

  pair {p q u v w} : p ∈ σ → q ∈ σ → p ≠ q → 0 ≤ u → 0 ≤ v → u + v = w →
    Disjoint (t.gen p u w).ker (t.gen q v w).ker

end Radii

/-- A generic iso controlled in both directions. -/
structure Damped (A C : B.R.Bundle) (f : Mor A.gen C.gen)
    (p : Nat.Primes) (lo hi : ℝ) : Prop where
  down : A.Budget C f ((B.prime p).twist (-lo))
  up : ∃ g, f ≫ₐ g = aid _ ∧ g ≫ₐ f = aid _ ∧ C.Budget A g ((B.prime p).twist hi)

lemma Damped.iso {A C : B.R.Bundle} {f : Mor A.gen C.gen} {p lo hi} (d : Damped A C f p lo hi) :
    f.IsIso := d.up.imp (fun _ ⟨a,b,_⟩ => ⟨a,b⟩)

structure Reed (B : Base) (L : ℝ) where
  g : ℝ
  c : ℝ
  split : Set Nat.Primes
  wire : Radii B
  slot : Box L → Radii B
  emit (I w) : Mor ((slot I).obj w).obj (wire.obj w).obj
  res (I K w) : Mor ((slot K).obj w).obj ((slot I).obj w).obj
  cross (p : Nat.Primes) (I K w a b) :
    Mor (B.P.reduce p a b ((slot K).obj w).obj) (B.P.reduce p a b ((slot I).obj w).obj)

namespace Reed
variable (t : Reed B L)

abbrev T := t.wire.obj
abbrev S (I) := (t.slot I).obj
abbrev emitG (I w) := (t.S I w).map _ (t.emit I w)
abbrev resG (I K w) := (t.S K w).map _ (t.res I K w)
def mass (I : Box L) := I.mass / t.g

structure Laws : Prop where
  spine : t.wire.Spine t.split t.c
  square (I) : (t.slot I).Square t.split
  pos : 0 < L
  g_pos : 0 < t.g
  c_pos : 0 < t.c
  pulse : Pulse t.split t.g
  rank (I) {w} : 0 ≤ w → (t.S I w).rank = t.c * t.mass I
  emit_rad {p} (I) {u w} : p ∈ t.split → 0 ≤ u → u ≤ w →
    t.emitG I w ≫ₐ t.wire.gen p u w = (t.slot I).gen p u w ≫ₐ t.emitG I u
  res_emit {I K w} : K ≤ I → 0 ≤ w →
    t.resG I K w ≫ₐ t.emitG I w = t.emitG K w
  cross_emit {p j I K a b w} : p ∈ t.split → Cross p j I K a b → 0 ≤ w →
    t.cross p I K w a b ≫ₐ (B.P.reduce p a b).map (t.emit I w) =
      (B.P.reduce p a b).map (t.emit K w)
  together {s : Finset (Box L)} {w} :
    (s : Set (Box L)).PairwiseDisjoint (·.band.region) → ∑ I ∈ s, t.mass I ≤ w →
    rk (s.sup fun I => (t.emitG I w).range) = t.c * ∑ I ∈ s, t.mass I
  damped {p} (I) {u w} : p ∈ t.split → 0 ≤ u → u ≤ w →
    Damped (t.S I w) (t.S I u) ((t.slot I).gen p u w) p (I.lowerDepth p (w-u)) (I.upperDepth p (w-u))
  price (ℓ) : ∃ C, ∀ (I : Box L) w, I.band.len = ℓ → 0 ≤ w →
    -(t.S I w).deg ≤ t.c * t.mass I * I.band.upper * (w + C * I.age)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed
