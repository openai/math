module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Cell
public import OAI.NumberTheory.Langlands.Search.PayloadApi
public import OAI.NumberTheory.Langlands.ScoreRealize
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# A common grid for a frame of opposite jet sites

Interface. `Canvas` expresses what is needed regarding the measure,
events and simplex scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Search.Payload MeasureTheory Set

variable {ι S L : Type}

def box (b : Block) (u v : ι → ℝ) : Cell ι :=
  ⟨b.x, b.x + b.ℓ, b.h, u, v⟩

lemma box_event (b : Block) (u v : ι → ℝ) (p : Pt ι) :
    point p ∈ (box b u v).event ↔
    p.1 ∈ b.band ∧ p.2.1 ≤ b.h ∧ ∀ i, p.2.2 i ∈ Ioc (u i) (v i) := by
  rw [Cell.point_mem_event, Cell.jets, mem_univ_pi]
  rfl

variable [Fintype ι]

def face (h : ℝ) (r : ι → ℝ) (z : ℝ × (ι → ℝ)) : ℝ :=
  max (affine h r (max z.1 0) z.2) 0

def drawing (b : Block) (r : ι → ℝ) : Ω ι → ℝ :=
  ((box b 0 1).event).indicator (Search.Payload.cases 0 (fun p => face b.h r p.2))

variable [CompleteLattice L] [Ranked L]

def Painted (w : ℝ) (P : Pavement ι S L) (d : Block) (s t : ι → S) (G : Grid (Ω ι) L) :
    Prop :=
  ∀ ⦃b : Block⦄, b.Weak w → b ≤ d → ∀ {u v : ι → ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
    G.cut (box b u v).event = P.cell b s t u v

structure Canvas (w : ℝ) (P : Pavement ι S L) (d : Block) (s t : ι → S) (G : Grid (Ω ι) L) :
    Prop where
  law : G.law = Search.Payload.law (box d 0 1) (rk (⊤ : L) / w) (rk (⊤ : L))
  paint : Painted w P d s t G
  realizes {b : Block} {r : ι → ℝ} :
    b.Weak w → b ≤ d → 0 ≤ r → G.Realizes (P.simplex b s r) (drawing b r)

lemma Painted.tile {P : Pavement ι S L} {w : ℝ} {d : Block} {s t : ι → S} {G : Grid (Ω ι) L}
    (A : Painted w P d s t G) (R : P.Valid w)
    {b : Block} (hb : b.Weak w) (le : b ≤ d) {y : ι → ℝ} (hy : y ∈ Icc 0 1) :
    G.cut (box b 0 y).event = P.tile b s y :=
  (A hb le le_rfl hy.1 hy.2).trans (R.cell_zero hb ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

/-!
# Pavement theory: common frame grid and simplex moments

Used in the Gaussian search instantiation. Normalizations use rank of top,
not width, as the total measure. `tail` integrals are over jet coordinates
only, already integrated over age.
-/


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Set MeasureTheory

def tail {ι : Type} [Fintype ι] (n : ℕ) (r : ι → ℝ) (a : ℝ) : ℝ :=
  ∫ y in Icc (0 : ι → ℝ) 1, (max (1 - a - ∑ i, r i * y i) 0) ^ (n+1)

variable {ι S L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]

structure Results (w : ℝ) (P : Pavement ι S L) : Prop where
  canvas {d : Block} : d.Weak w → ∀ {s t : ι → S}, (∀ i, s i ≠ t i) →
    ∃ G, Canvas w P d s t G
  complement {b : Block} : b.Weak w → ∀ s r a, IsComplemented ((P.simplex b s r).ge a)
  rank {b : Block} : b.Weak w → ∀ s {r}, 0 ≤ r → ∀ {a}, 0 ≤ a →
    rk ((P.simplex b s r).gt a) = rk (⊤ : L) / w * b.ℓ * b.h * tail 0 r a
  mean {b : Block} : b.Weak w → ∀ s {r}, 0 ≤ r →
    (P.simplex b s r).mean = rk (⊤ : L) / w * b.ℓ * b.h * tail 1 r 0 / 2
  call {b : Block} : b.Weak w → ∀ s {r}, 0 ≤ r → ∀ {a}, 0 ≤ a →
    (∫ x, max (x - a) 0 ∂(P.simplex b s r).law) =
      rk (⊤ : L) / w * b.ℓ * b.h * tail 1 r a / 2
  pair {d b c : Block} : d.Weak w → b.Weak w → c.Weak w → b ≤ d → c ≤ d → b.h = c.h →
    ∀ s {r}, 0 ≤ r →
    (P.simplex b s r).pair (P.simplex c s r) =
      rk (⊤ : L) / w * volume.real (b.band ∩ c.band) * b.h * tail 2 r 0 / 3

class Theory : Prop where
  results {ι S L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
      {P : Pavement ι S L} {w : ℝ} : P.Valid w → Results w P

lemma Pavement.Valid.results [Theory] [CutOK L]
    {P : Pavement ι S L} {w : ℝ} (R : P.Valid w) : Results w P :=
  Theory.results R

lemma Block.Weak.volume_real_band {w : ℝ} {b : Block} (hb : b.Weak w) :
    volume.real b.band = b.ℓ := by
  simp [Block.band, Real.volume_real_Ioc, hb.ℓ_nonneg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
