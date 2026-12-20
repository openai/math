module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace ACT.Ink

/-- Extra label and fine subdivision index; the latter picks close knots
in the X and Z boxes (relative coordinates) by coarse subdivisions. -/
abbrev Color (H U V : ℕ) := Fin H × Fin (U*V)

variable {H U V : ℕ}

def swap (w : Fin (U*V)) : Fin (V*U) := Fin.cast (Nat.mul_comm ..) w

variable (c : Color H U V)

def x := (finProdFinEquiv.symm c.2).1
def z := (finProdFinEquiv.symm (swap c.2)).1

/-- Column batch label. Paired with X knot index recovers color. -/
def left : Fin H × Fin V := (c.1,(finProdFinEquiv.symm c.2).2)

/-- Row batch label. Paired with Z knot index recovers color. Determines
score slope by incorporating X knot index into first component. -/
def right : Fin (H+U) × Fin U :=
  (⟨c.1.val + (x c).val,Nat.add_lt_add c.1.isLt (x c).isLt⟩,
    (finProdFinEquiv.symm (swap c.2)).2)

lemma fine {r : ℝ} (hr : 0 < r) (w : Fin (U*V)) :
    |knot r (finProdFinEquiv.symm w).1 - knot r w| ≤ r/U/2 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective w
  rw [Equiv.symm_apply_apply]
  simp [knot,finProdFinEquiv]
  have hu : 0 < (U:ℝ) := by cash [i.isLt]
  have hv : 0 < (V:ℝ) := by cash [j.isLt]
  rw [abs_le]
  constructor <;> field_simp <;> cash [j.isLt]

lemma close {r : ℝ} (hr : 0 < r) :
    |knot r (x c) - knot r (z c)| ≤ r/U/2 + r/V/2 := by
  have h := fine hr (swap c.2)
  rw [show knot r (swap c.2) = knot r c.2 by simp [knot,swap,mul_comm]] at h
  exact (abs_sub_le _ (knot r c.2) _).trans (add_le_add (fine hr _) ((abs_sub_comm ..).trans_le h))

variable (r : ℝ)

def slope := 2 * (knot r (x c) + c.1.val * (r/U))
def fee := knot r (x c) ^ 2
def score (p : ℝ) := slope c r * p - fee c r

variable {r c} {d : Color H U V}

lemma slope_eq (e : right c = right d) : slope c r = slope d r := by
  have repr (a : Color H U V) :
      slope a r = 2 * (((right a).1.val + 1/2) * (r/U) - r/2) := by
    simp [slope,knot,right]
    ring
  rw [repr,repr,e]

lemma left_ext (e : left c = left d) (w : x c = x d) : c = d :=
  Prod.ext (by have h := congrArg Prod.fst e; exact h)
    (finProdFinEquiv.symm.injective (Prod.ext w (by have h := congrArg Prod.snd e; exact h)))

lemma right_ext (e : right c = right d) (w : z c = z d) : c = d := by
  have t : swap c.2 = swap d.2 :=
    finProdFinEquiv.symm.injective (Prod.ext w (by have h := congrArg Prod.snd e; exact h))
  have u : c.2 = d.2 := Fin.ext (show (swap c.2).val = (swap d.2).val by rw [t])
  have v := congrArg (fun p => p.1.val) e
  dsimp [right,x] at v
  rw [u] at v
  exact Prod.ext (Fin.ext (Nat.add_right_cancel v)) u

/-- With left label fixed the score detects the color by nearest X knot. -/
lemma select {p : ℝ} (e : left c = left d) (hp : |p - knot r (x c)| < r/U/2) :
    score d r p ≤ score c r p ∧
    (score d r p = score c r p → c = d) := by
  have repr (a : Color H U V) :
      score a r p = tangent (knot r (x a)) p + 2 * (left a).1.val * (r/U) * p := by
    dsimp [score,tangent,fee,slope,left]
    ring
  rw [repr,repr,e,add_le_add_iff_right,add_left_inj]
  exact (tangent_knot hp (x d)).imp_right fun f h => left_ext e (f h)

end ACT.Ink
end OAI.NumberTheory.EllipticRank.Apex
