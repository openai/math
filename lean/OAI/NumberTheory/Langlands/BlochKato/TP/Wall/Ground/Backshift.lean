module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Ground
public import OAI.NumberTheory.Langlands.BlochKato.TP.CalibrationShift

/-!
# Variable background via backward shift
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Wall

open ED ED.Torsion ED.Code
variable [Division] [TorsionData] [Phases]
variable {R U : Type} [CommRing R] [Algebra K0 R]
variable [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {w : Wall R} {B : Budget R U} {E : Point} [Module E.R R]

variable [RadAPI] [IsReduced R] [B.Resonates E] [B.FiniteLength E]

/-- Shift trick: to prove ground laws for a varying implicit budget,
prove them for a suitable background shift (where active axes have
flat reference width). -/
theorem Ground.backshift (hr : B.Radial E) {s : U}
    (h : w.Ground (B.shift hr.closed s) E) :
    w.Ground B E := by
  have e (I : Band) (p : U) :
      (B.shift hr.closed s).family I (fun r => r • -s + p) = B.wire I p := by
    rw [B.shift_family _ _ (I.lip_affine ..)]
    simp only [smul_neg, add_neg_cancel, ← add_assoc,zero_add,Budget.family_const]
  let X (η) := (w.shape (B.shift hr.closed s) η).backshift
  have vs (η) : (X η).Sound E := (h.sound η).backshift (hr.shift s)
  have vl (η) {I : Band} (hi : I.Pos) (p : U) (k : ℕ) :
      (X η).level I p k = (w.integerShape B η).level I p k := by
    unfold X
    rw [ Shape.backshift,Shape.slide_level,
      h.family η hi (I.lip_affine ..), e]
    rfl
  have ve (η) : (X η).fill = w.shape B η := (vs η).eq_inflate hr (vl η)
  have vp (η) {I : Band} (hi : I.Pos) (p : U) (t : ℝ) :
      (w.shape B η).level I p t = (X η).level I p t := by
    rw [← ve, (vs η).onPos.fill_level hi]
  refine ⟨h.slice, ?_, ?_, ?_, ?_⟩
  · intro I hi p
    rw [← e]
    exact h.clean_family hi (I.lip_affine ..)
  · intro η; rw [← ve]; exact (vs η).fill hr.closed
  · intro η I hi p k
    rw [vp η hi,vl η hi]
  · intro I hi p ι _ f η v hv rel c hc
    rw [vp _ hi]
    rw [← e] at hv
    exact h.column_family hi f η v hv rel c hc

end OAI.NumberTheory.Langlands.BlochKato.TP.Wall
