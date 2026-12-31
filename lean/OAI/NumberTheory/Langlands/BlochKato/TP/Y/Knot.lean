module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Both
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Phantom

/-!
# Braided tests for ghost kernels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {B : Budget R (Cost P)}

variable {σ : Type}

/-- Triangulate with a list of extra marks. -/
def knot (S : Shape B ℝ) (T : σ → Shape B ℝ) : List σ → Shape B ℝ
  | [] => S
  | j :: l => (T j).triangle (knot S T l)

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable [RadAPI] [IsReduced R]
variable {S : Shape B ℝ} {T : σ → Shape B ℝ}

lemma knot_sound (h : Excellent A w B E) (hs : S.Sound E)
    (ht : ∀ j, (T j).Sound E) (l : List σ) : (knot S T l).Sound E := by
  induction l with
  | nil => exact hs
  | cons j _ ih => exact (ht j).triangle h.radial ih

variable {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {read : Shape B ℝ → Mark (Cost P) (Submodule E.R G)}
variable (h : Screen A w B E W c read)

include h

lemma Screen.knot_eq (hs : S.Sound E) (ht : ∀ j, (T j).Sound E) (l : List σ) :
    read (knot S T l) = Mark.braid (read S) (fun j => read (T j)) l := by
  induction l with
  | nil => rfl
  | cons j _ ih =>
    rw [knot, h.tri (ht j) (knot_sound h.ex hs ht _), ih]
    rfl

namespace Lot

variable {L : Lot P} {D : Set (Cost P)} {ι κ : Type}
variable {q : P} (hp : 0 ≤ L.p) (hq : 0 ≤ q)
variable {X : ι → κ → σ → Shape B ℝ} (ht : ∀ i n j, (X i n j).Sound E)

include hp hq ht

lemma knot_spell (l : List σ) (i n) :
    read (knot (both B L.x L.y L.p q) (X i n) l) =
      L.spell W (nick W L.y q) (fun i n j => read (X i n j)) l i n := by
  rw [h.knot_eq (both_sound h.ex hp hq) (ht i n), h.both_eq hp hq]
  rfl

lemma tile_knot
    (ph : L.Phantom D W (nick W L.y q) (fun i n j => read (X i n j)))
    {l : List σ} (hall : ∀ j, j ∈ l) :
    L.Tile D W (nick W L.y q)
      (fun i n => read (knot (both B L.x L.y L.p q) (X i n) l)) := by
  simp only [knot_spell h hp hq ht]
  exact ph.tile (nick_valid h.mono _ hp) (nick_valid h.mono _ hq) hall

end Lot

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
