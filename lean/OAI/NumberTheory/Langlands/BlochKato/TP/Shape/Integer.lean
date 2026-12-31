module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Fill
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Integer shape data and real-depth inflator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {B : Budget R U} {E : Point} [Module E.R R]

/-- Inflate an integer shape, using power tests against integer levels
after all dilations. Only positive-band inputs are used.
Under the axioms `Integral`, this extends the given levels to a sound
shape. The subgroup closure then adds no new elements. -/
def inflate (A : Shape B ℕ) : Shape B ℝ :=
  fill {
    level := fun I p t => AddSubgroup.closure
      {x | ∀ (n : ℕ) (hn : 0 < n) (k : ℕ), (k : ℝ) ≤ n • t⁺ →
        x ^ n ∈ A.level (I.stretch n hn) (n • p) k} }

variable [Module ℝ U]

/-- Integer shape axioms on positive bands, with length rule D for
dilations. Band nesting suffices instead of slicing: the latter
will be forced by D's additivity. -/
structure Integral (A : Shape B ℕ) (E : Point) [Module E.R R]
    (D : Band → U → ℝ → ℝ) : Prop where
  zero {I : Band} (hi : I.Pos) (p : U) : A.level I p 0 = B.wire I p
  mono {I J : Band} {p q : U} {k l : ℕ} :
    J.Pos → I ≤ J → p ≤ q → l ≤ k → A.level I p k ≤ A.level J q l
  closed {I : Band} {p d : U} {k : ℕ} {x : R} :
    I.Pos → 0 ≤ d → (∀ ε : ℝ, 0 < ε → x ∈ A.level I (p + ε • d) k) →
      x ∈ A.level I p k
  mul {I J : Band} {p q : U} {k l : ℕ} {x y : R} :
    I.Pos → J.Pos → x ∈ A.level I p k → y ∈ A.level J q l →
      x * y ∈ A.level (I + J) (p + q) (k + l)
  mul_wire {I J : Band} {p q : U} {k : ℕ} {x y : R} :
    I.Pos → x ∈ A.level I p k → y ∈ B.wire J q →
      x * y ∈ A.level (I + J) (p + q) k
  compact {I : Band} (hi : I.Pos) (p : U) (k : ℕ) :
    E.Compact (A.level I p k : Set R)
  dime {I : Band} (hi : I.Pos) (p : U) (k n : ℕ) (hn : 0 < n) :
    E.dime (A.level (I.stretch n hn) (n • p) k) = D I p ((k : ℝ) / n)
  continuous {I : Band} (hi : I.Pos) (p : U) :
    ContinuousOn (D I p) (Set.Ici 0)
  add {I J K : Band} (hi : I.Pos) (hs : I.Split J K) (p : U) {t : ℝ} (ht : 0 ≤ t) :
    D I p t = D J p t + D K p t

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

structure Inflated (A : Shape B ℕ) (E : Point) [Module E.R R]
    (D : Band → U → ℝ → ℝ) : Prop where
  sound : A.inflate.Sound E
  level {I : Band} (hi : I.Pos) (p : U) (k : ℕ) :
    A.inflate.level I p k = A.level I p k
  dime {I : Band} (hi : I.Pos) (p : U) {t : ℝ} (ht : 0 ≤ t) :
    E.dime (A.inflate.level I p t) = D I p t

end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
