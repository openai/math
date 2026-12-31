module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Tile

/-!
# Shape of the front of a lot
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (B : Budget R (Cost P))

def Lot.front (L : Lot P) : Shape B ℝ :=
  (unary B (poi L.x L.a)).triangle (unary B (poi L.y L.b))

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B}
variable {E : Point} [Module E.R R] [B.FiniteLength E]
variable {L : Lot P}

variable {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {read : Shape B ℝ → Mark (Cost P) (Submodule E.R G)}

lemma screen_front (h : Screen A w B E W c read) (hl : L.Proper A w) :
    read (L.front B) = L.left W := by
  rw [Lot.front, h.tri
    (unary_sound h.ex.radial (poi_nonneg.mpr hl.pa.snd))
    (unary_sound h.ex.radial (poi_nonneg.mpr hl.nn)),
    h.unary _ hl.pa.snd, h.unary _ hl.nn]
  rfl

variable [B.toSpectrum.Resonates E] [RadAPI] [IsReduced R]

lemma front_sound (h : Excellent A w B E) (hl : L.Proper A w) : (L.front B).Sound E :=
  (unary_sound h.radial (poi_nonneg.mpr hl.pa.snd)).triangle h.radial
    (unary_sound h.radial (poi_nonneg.mpr hl.nn))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
