module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment

/-! Restricting a penalty to an interval just projects its endpoints, up to an additive
constant (so giving the very same interval degree). -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [ValLat L] [IsModularLattice L]
variable {l r : L}

private lemma project_len (a x : L) (lo : l ≤ x) (hi : x ≤ r) :
    len (x ⊓ (l ⊔ r ⊓ a)) = len (x ⊓ a) + len l - len (l ⊓ a) := by
  rw [sup_comm, ← inf_sup_assoc_of_le _ lo, sup_comm, ← inf_assoc, inf_of_le_left hi]
  have p := len_val l (x ⊓ a)
  rw [← inf_assoc, inf_of_le_left lo] at p
  linarith

omit [IsModularLattice L] in
lemma penalizeSeg_deg' (D : Deg L ℝ) (a b : L) (i : ℝ) (x : L) :
    (D.penalizeSeg a b i).deg x =
      D.deg x + i * (len (x ⊓ a) + len (x ⊓ b) - len x) := by
  rw [penalizeSeg_deg, gap, gap, inf_comm a x]
  ring

lemma seg_penalizeSeg_project (D : Deg L ℝ) (l r a b : L) (i : ℝ) :
    (D.penalizeSeg a b i).seg l r =
      (D.penalizeSeg (l ⊔ r ⊓ a) (l ⊔ r ⊓ b) i).seg l r := by
  unfold seg
  congr 1
  ext x
  · rfl
  rcases x with ⟨x,lo,hi⟩
  simp only [deg_interval, penalizeSeg_deg']
  rw [project_len a x lo hi, project_len b x lo hi,
    project_len _ l le_rfl (lo.trans hi), project_len b l le_rfl (lo.trans hi)]
  ring

end OAI.NumberTheory.BSD.RADCOM.Deg
