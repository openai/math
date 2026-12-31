module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic

/-! Reversing Gaussian orientation: interface for the standard comparison over a fixed field. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
open CategoryTheory

variable {k : Type} [Field k]
variable (P Q : Points k)


open scoped ComplexConjugate
section
variable {R : CommAlgCat.{0} k}
abbrev val (d : Deco R) := letI := P; d.O
abbrev send {S d d'} {f : R ⟶ S} (h : Deco.Hom d d' f) : P.val d →ₗ[ℂ] P.val d' :=
  letI := P; h.omap
abbrev perform (d : Deco R) := letI := P; d.act
abbrev small (d : Deco R) := letI := P; d.Small
end

structure Passage where
  hymn {R} (d : Deco R) : P.val d ≃ₗ[ℝ] Q.val d
  send_hymn {R S d d'} {f : R ⟶ S} (h : Deco.Hom d d' f) (x) :
    Q.send h (hymn d x) = hymn d' (P.send h x)
  hymn_smul {R} {d : Deco R} (x) (z : ℂ) :
    hymn d (z • x) = conj z • hymn d x
  hymn_act {R} {d : Deco R} {a b : Complexes R} (h : ∀ p, b p = conj (a p)) (x) :
    hymn d (P.perform d a x) = Q.perform d b (hymn d x)
  small_iff {R} {d : Deco R} (x) :
    Q.small d (fun i => hymn d (x i)) ↔ P.small d x

namespace Passage
variable {P Q} (e : P.Passage Q)

def symm : Q.Passage P where
  hymn d := (e.hymn d).symm
  send_hymn h _ := (e.hymn _).injective (by rw [← e.send_hymn]; simp)
  hymn_smul _ _ := (e.hymn _).injective (by rw [e.hymn_smul]; simp)
  hymn_act {R d a b} h _ := (e.hymn _).injective (by
    have g : ∀ p, a p = conj (b p) := fun p => by rw [h]; simp
    rw [e.hymn_act g]; simp)
  small_iff x := by rw [← e.small_iff]; simp

lemma hymn_hymn {R} {d : Deco R} (x) : e.symm.hymn d (e.hymn d x) = x :=
  (e.hymn d).symm_apply_apply x

end Passage
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
