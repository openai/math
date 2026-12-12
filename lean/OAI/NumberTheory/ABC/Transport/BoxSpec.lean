module

public import OAI.NumberTheory.ABC.Decoder.GroupDefs
public import OAI.NumberTheory.ABC.Transport.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Geometry of expansion (§7): interface

`Box s L` indexes the masks for a given length s and scale L. We vary
slightly from the paper by taking coordinate side intervals
`[0, exp(wL))`, instead of `[-exp(wL),exp(wL)]`, where `w` is distance from
the diagonal. Box cardinality and boundary estimates work equally well.

`BoxTheorems` packages all facts used later about these boxes. In
particular `exists_word` builds words of elementary moves for any mask
in the larger box. The matching guarantee on word prefixes supplies
the vertical arrows in the figure in “Expansion by elementary moves.”
The matches `match_mul` and `match_central` are used at the end of one
step of expansion and at the central translation of §8 respectively.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport

open Decoder Real

/-- Width of the interval of entries at a given root. -/
def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊

/-- Masks in a box of logarithmic scale `L`. -/
structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)

namespace Box

variable {s : ℕ} {L : ℝ}

def equivCoord : Box s L ≃ ((r : Root s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm

instance : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩

/-- The mask as a unitriangular matrix. -/
def val (g : Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val

end Box

/-- Number of elementary moves sufficient to construct any one mask. -/
def wordLength (s : ℕ) : ℕ := (s + 1) ^ 2 * 8 ^ s

/-- Quantitative geometry of the boxes used for expansion in §7. -/
structure BoxTheorems : Prop where
  wordLength_le {s : ℕ} (hs : 1000 ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2)
  log_card {s : ℕ} {L : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L
  match_central {s : ℕ} [NeZero s] {L : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) (y : ℤ) (hy : |(y : ℝ)| ≤ exp (L / 2)) :
    Match (fun g : Box s L => g.val) (fun g => central s y * g.val)
      (exp (-L / (16 * s)))
  match_mul {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (g : Box s L) :
    Match (fun u : Box s L' => g.val * u.val) (fun u => u.val)
      (exp (-L / (16 * s)))
  /-- There is a word (padded indefinitely), represented here by its prefix products
  `F k`, reaching `u.val` in `wordLength s` elementary moves. Also, the list of
  masks `g.val * F k` at each prefix is approximately invariant, up to permutation,
  under elementary moves of sufficiently small size. -/
  exists_word {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (u : Box s L') :
    ∃ F : ℕ → G s ℤ, F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp (2 * L) ∧
        F (k + 1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j : ℝ)| ≤ exp (L / 4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j)
          (exp (-L / (16 * s)))

end OAI.NumberTheory.ABC.Transport
