module
public import OAI.NumberTheory.BSD.C12.Amp.LineDegree
public import OAI.NumberTheory.BSD.C12.Amp.Subquot
import OAI.NumberTheory.BSD.AG.VB.Triv

/-!
# Affine degree

A degree on vector bundles adds on SES and is monotone for covers.
Under HasLines, it induces a line degree after subtracting its value
at the trivial line.

Indeed the increment on twisting by a generated line is additive on
SES and nonnegative, hence satisfies rank formula. Every line is a
difference of generated lines, so this works for all line increments.
On lines this means the degree is affine.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

variable {X : Space}

structure IsDegree (d : VB X → ℝ) : Prop where
  ses {U V W : VB X} {f : U ⟶ᵥ V} {g : V ⟶ᵥ W} :
    SES f g → d V = d U + d W
  mono {V W : VB X} : Covers V W → d V ≤ d W

def delta (d : VB X → ℝ) (L : Line X) : ℝ :=
  d L.vb - d (0 : Line X).vb

namespace IsDegree

variable {d : VB X → ℝ} {L : Line X} (h : IsDegree d)
include h

theorem iso {V W : VB X} (e : V ≃ᵥ W) : d V = d W :=
  le_antisymm (h.mono (.of_iso e)) (h.mono (.of_iso e.symm))

theorem delta_nonneg (hg : L.Generated) : 0 ≤ delta d L := by
  refine sub_nonneg.mpr ?_
  have := h.mono (hg.covers (0 : Line X).vb)
  rwa [line_twist, zero_add] at this

variable (hX : X.HasLines)
include hX

private theorem twist_gen (hg : L.Generated) (V : VB X) :
    d (V.twist L) = d V + V.rank * delta d L := by
  have he := growth_rank_of_ses (v := fun W => d (W.twist L) - d W) hX
    (fun W => sub_nonneg.mpr (h.mono (hg.covers W)))
    (fun hs => by rw [h.ses (hs.twist L), h.ses hs]; ring) V
  rw [line_twist, zero_add] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem twist (V : VB X) (L : Line X) :
    d (V.twist L) = d V + V.rank * delta d L := by
  obtain ⟨M,N,hM,hN,hL⟩ := hX.diff_gen L
  have e : L + N = M := by rw [hL, sub_add_cancel]
  have ed : delta d M = delta d L + delta d N := by
    have he := h.twist_gen hX hN L.vb
    rw [line_twist, e, Line.rank_vb, Nat.cast_one, one_mul] at he
    unfold delta at *
    linarith only [he]
  have he := h.twist_gen hX hN (V.twist L)
  rw [twist_twist, e, rank_twist, h.twist_gen hX hM, ed, mul_add, ← add_assoc] at he
  exact add_right_cancel he.symm

theorem line : Line.IsDegree (delta d) where
  add L M := by
    have he := h.twist hX L.vb M
    rw [line_twist, Line.rank_vb, Nat.cast_one, one_mul] at he
    unfold delta at *
    linarith only [he]
  iso e := by rw [delta, delta, h.iso e.vb]
  nonneg := h.delta_nonneg

end BSD.AG.VB.IsDegree
