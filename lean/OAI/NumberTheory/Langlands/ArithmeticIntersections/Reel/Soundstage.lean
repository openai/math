module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Fountain

/-!
# API for the section kernel

Pole-vs-evaluation argument for P1 §65. A kernel `read pole sample` of square
matrices should have two analytic realizations:
* *performance*, varying the sample through the inner box (poles exterior
  or center);
* *audition*, varying the pole locally on the large box (terminal samples),
  with arbitrary changes of blocks whose colors match.

Analyticity means giving admissible fountains. The finitary matrices need
only agree with `read` on a dense set. Cost and behavior on tiny balls for
performance must have uniformity in the list of poles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p}

namespace Ink

variable {X Y : Block} {R : Type} {n : ℕ}

def row (M : Ink X (Y.copies n) R) (i : Fin n) : Ink X Y R :=
  fun l => Matrix.of fun y x => M l (i, y) x

def col (M : Ink (X.copies n) Y R) (i : Fin n) : Ink X Y R :=
  fun l => Matrix.of fun y x => M l y (i, x)

end Ink

abbrev copies (n : ℕ) := Block.short.copies n

def Fountain.film {X Y : Block} (F : Fountain p X Y) (v : Ground p) : Ink X Y (Cp p) :=
  F.entry (F.obs v)

/-- Finite- and infinite-sampling data, relative to a center and two boxes. -/
structure Soundstage (p : ℕ) [Fact p.Prime] where
  spots : Set (Ground p)
  exterior : Set (Ground p)
  terminals : Set (Ground p)
  cost : ℝ
  read : Ground p → Ground p → Ink .short .short (Cp p)

namespace Soundstage

variable (D : Soundstage p) {α : Type}

def Poles (x : Ground p) := insert x D.exterior

structure Accepted {X Y : Block} (S : StudyOf p) (V : Region p)
    (F : Fountain p X Y) : Prop where
  good : F.Good S V
  cost : F.cost ≤ D.cost
  blue {v} : v ∈ D.spots → pt v ∈ V → F.obs v ∈ F.blue

/-- Sample variable: stack columns for poles `v`. -/
def Performance (S : StudyOf p) (V : Region p) {n : ℕ}
    (v : Fin n → Ground p) (F : Fountain p (copies n) .short) : Prop :=
  D.Accepted S V F ∧
  ∀ w ∈ D.spots, pt w ∈ V → ∀ i, (F.film w).col i = D.read (v i) w

/-- Pole variable: stack rows for samples `w`, allowing changed readings when
the sample color matches. (But no changes at designated poles.) -/
def Audition (S : StudyOf p) (V : Region p) (x : Ground p) (color : Ground p → α)
    {n : ℕ} (w : Fin n → Ground p) (F : Fountain p .short (copies n)) : Prop :=
  D.Accepted S V F ∧
  ∀ v ∈ D.spots, pt v ∈ V → ∀ i,
    (v ∈ D.Poles x ∨ color v ≠ color (w i)) → (F.film v).row i = D.read v (w i)

/-- Work with a projected star (large box) and an inner box with margins.
Compact classical test set `K` in the inner box, avoiding `x`. -/
structure Good (A : S.Star) (b : Box (Ground p)) (x : Ground p) (K : Set (Ground p))
    (color : Ground p → α) : Prop where
  spots_subset : D.spots ⊆ pt ⁻¹' (interior A.dom.set)
  dense : pt ⁻¹' (interior A.dom.set) ⊆ closure D.spots
  center : x ∈ D.spots
  exterior_subset : D.exterior ⊆ D.spots
  collar : ∃ V, IsOpen V ∧ (↑A.dom.bd : Region p) ⊆ V ∧ D.spots ∩ pt ⁻¹' V ⊆ D.exterior
  terminals_subset : D.terminals ⊆ D.spots ∩ pt ⁻¹' (interior b.set)
  cover : K ⊆ closure D.terminals
  nonneg : 0 ≤ D.cost
  center_id : D.read x x = .id _
  center_zero : ∀ v ∈ D.exterior, D.read v x = 0
  -- Performances, with a uniform thin-variation modulus on neighborhoods
  -- chosen before any list of poles.
  perform (c ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (N : Ground p → Set (Ground p)),
      0 < δ ∧ (∀ w ∈ K, N w ∈ 𝓝 w) ∧
      ∀ n (v : Fin n → Ground p), (∀ i, v i ∈ D.Poles x) →
        ∃ F, D.Performance S (interior b.set) v F ∧ F.Thin δ c ε ∧
          ∀ w ∈ K, ∀ z ∈ N w, F.sep (F.obs z) (F.obs w) ≤ δ
  audition {n} (w : Fin n → Ground p) (hw : ∀ i, w i ∈ D.terminals)
      (y : BLine (Ground p)) (hy : y ∈ interior A.dom.set) :
    ∃ V F, IsOpen V ∧ y ∈ V ∧ V ⊆ interior A.dom.set ∧ D.Audition S V x color w F

end Soundstage

open Filter

/-- Kernel theorem for projected stars. -/
class SoundstageAPI : Prop where
  obtain_stage {p : ℕ} [Fact p.Prime] {S : StudyOf p}
    (A : S.Star) (b : Box (Ground p)) (hb : A.Covers b)
    (x : Ground p) (hx : pt x ∈ interior b.set)
    (K : Set (Ground p)) (hK : IsCompact K) (hsub : K ⊆ pt ⁻¹' (interior b.set))
    (avoid : x ∉ K)
    {α : Type} (color : Ground p → α)
    (hc : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, color w = color z) :
    ∃ D : Soundstage p, D.Good A b x K color

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
