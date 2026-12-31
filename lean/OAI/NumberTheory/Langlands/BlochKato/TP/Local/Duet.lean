module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Double
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gap
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalBasic

/-!
# Duets

Universal joint scalar algebra. Symbols for left/right Witt scalars,
sector projectors, etc. This lets one do commutative algebra before
evaluating in endomorphism rings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

abbrev Duet (p : ℕ) [Fact p.Prime] := R.Double (Light p)

namespace Duet

open BKF

variable {p : ℕ} [Fact p.Prime]

abbrev L : Light p →+* Duet p := R.Double.left
abbrev R : Light p →+* Duet p := R.Double.right

variable (p) in
def x : AinfC p →+* Duet p := L.comp Light.const

variable (p) in
def y (i : ℤ) : AinfC p →+* Duet p :=
  (R.comp Light.const).comp (phi p i).toRingHom

def box (A B : Sector p) : Duet p :=
  L A.ind * R B.ind

def gap (I J : Gap p) : Duet p :=
  box I.zone J.zone

variable (p) in
def tag (F : GField) (r s : F.G) : Duet p :=
  box (badge p F r) (badge p F s)

lemma box_box (A B C D : Sector p) :
    box A B * box C D = box (A ⊓ C) (B ⊓ D) := by
  simp only [box,Sector.ind_inf,map_mul]
  exact mul_mul_mul_comm ..

@[simp] lemma box_mul_self (A B : Sector p) :
    box A B * box A B = box A B := by simp [box_box]

@[simp] lemma gap_mul_self (I J : Gap p) :
    gap I J * gap I J = gap I J := box_mul_self ..

variable (p) {F E : GField}

@[simp] lemma tag_mul_self (F : GField) (r s : F.G) :
    tag p F r s * tag p F r s = tag p F r s := box_mul_self ..

lemma tag_res (h : E ≤ F) (r s : F.G) :
    tag p F r s * tag p E (GField.res h r) (GField.res h s) = tag p F r s := by
  unfold tag
  rw [box_box, inf_eq_left.mpr (badge_res p h r), inf_eq_left.mpr (badge_res p h s)]

lemma tag_tag {r s r' s' : F.G} (h : (r,s) ≠ (r',s')) :
    tag p F r s * tag p F r' s' = 0 := by
  rw [tag,tag,box_box]
  rw [Ne,Prod.mk.injEq] at h
  rcases not_and_or.mp h with h|h <;>
    rw [(badge_disjoint p h).eq_bot] <;> simp [box]

lemma sum_tag (F : GField) :
    ∑ r, ∑ s, tag p F r s = 1 := by
  simp [tag,box,← Finset.mul_sum,← map_sum,sum_badge]

end Duet
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
