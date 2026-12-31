module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Front

/-!
# Targeting two pins
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (B : Budget R (Cost P))

def both (x y : ℕ) (p q : P) : Shape B ℝ :=
  (unary B (poi x p)).triangle (unary B (poi y q))

variable {B}
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {E : Point} [Module E.R R] [B.FiniteLength E]
variable {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {read : Shape B ℝ → Mark (Cost P) (Submodule E.R G)}
variable {x y : ℕ} {p q : P}

lemma Screen.both_eq (h : Screen A w B E W c read) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    read (both B x y p q) = (nick W x p).triM (nick W y q) := by
  rw [both, h.tri (unary_sound h.ex.radial (poi_nonneg.mpr hp))
    (unary_sound h.ex.radial (poi_nonneg.mpr hq)), h.unary _ hp, h.unary _ hq]

variable [B.toSpectrum.Resonates E] [RadAPI] [IsReduced R]

lemma both_sound (h : Excellent A w B E) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (both B x y p q).Sound E :=
  (unary_sound h.radial (poi_nonneg.mpr hp)).triangle h.radial
    (unary_sound h.radial (poi_nonneg.mpr hq))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
