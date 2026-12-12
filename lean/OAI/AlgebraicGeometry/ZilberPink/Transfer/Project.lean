module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.AffineCorrespondence
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties
public import OAI.AlgebraicGeometry.ZilberPink.AG.CPPatch

/-!
# Projection to projective space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)
open OAI.NumberTheory.Transcendence.Analytic _root_.AlgebraicGeometry.PSpace

variable {S : Type} [Var S] {special : Set S → Prop}
variable {n : ℕ} {j : S → CP (Fin n)}

namespace Tile

abbrev Room (T : Tile) (n : ℕ) := T.Ext 1 (FI.of (Fin n))

def ofVec (i : Fin n) (v : Fin n → ℂ) : CP (Fin n) :=
  ofChart i (fun k => v k.val)

lemma ofVec_eq {p : CP (Fin n)} {i : Fin n} {v : Fin n → ℂ}
    (hc : InChart p i) (hn : normVec i p = v) :
    ofVec i v = p := by rw [← hn]; exact hc.ofChart_normVec

variable (T : Tile)

/-- Interpret the extra coordinates (ignoring the ith one) as a projective point. -/
def toCP (i : Fin n) (x : T.Room n) : CP (Fin n) := ofVec i (T.snd x)

lemma qmorph_ofVec (i : Fin n) : QMorph (ofVec i) := by
  unfold ofVec
  apply (qmorph_ofChart i).comp
  fun_prop

lemma qmorph_toCP (i : Fin n) : QMorph (T.toCP i) := by
  unfold toCP
  exact (qmorph_ofVec i).comp T.qmorph_snd

end Tile

namespace AffineCorrespondence
variable (b : AffineCorrespondence special j)

lemma toCP {x} (hx : x ∈ b.Q) : b.T.toCP b.i x = j (b.f x) :=
  Tile.ofVec_eq (b.chart hx) (b.norm hx)

lemma qconj_apply [QForm S] (hj : Imm j) (qj : QMorph j) (hd : Defined b.Q)
    (σ : QGal) {x} (hx : x ∈ b.Q) :
    qconj σ (b.f x) = b.f (qconj σ x) := by
  apply hj.injective
  rw [← qj.qconj_apply, ← b.toCP hx, (b.T.qmorph_toCP _).qconj_apply, b.toCP (hd σ hx)]
