module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Bazaar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dock.Single

/-!
# A unary packing problem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (B : Budget R (Cost P))

variable {ι : Type}

def harp (x : ℕ) (d : Cost P) (p a : ι → P) : Bazaar B ι Unit where
  L := flat B ℝ
  T i _ := unary B (poi x (p i))
  d := d
  m i := d + poi x (a i)
  D i := {d + poi x (a i)}

variable {B} [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

lemma harp_valid [Fintype ι] {x : ℕ} {d : Cost P} {p a : ι → P}
    (h : Excellent A w B E) (hp : Fan p)
    (hw : A.width (∑ i, p i) = A.wide w (.inl x) d)
    (ha : ∀ i, Apart (p i) (a i)) :
    (harp B x d p a).Valid A w E where
  ex := h
  left := flat_sound h.radial
  test i _ := unary_sound h.radial (poi_nonneg.mpr (hp.nonneg i))
  bound i := le_add_of_nonneg_right (poi_nonneg.mpr (ha i).snd)
  reaches _ := rfl
  dir _ := directedOn_singleton _
  positive hi := by
    have hd := screen_aura h hi
    simp only [harp, hd.flat, hd.unary x (hp.nonneg _)]
    exact hd.unaryTable hp hw ha

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
