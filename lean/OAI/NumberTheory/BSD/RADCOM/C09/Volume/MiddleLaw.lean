module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.BaseLaw

/-!
# Centered projection interfaces
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


namespace Sky

variable {G : QGroup} {a : ℕ}

/-- Projection inequalities after passing to centered volumes. -/
class MiddleLaw (S : Sky G a) : Prop extends BaseLaw S where
  center_proj {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (i : ι)
      {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    S.center (B.aug 0) (D'.aug x (T/a)) - S.center (B.aug 0) (D.aug x (T/a)) ≤
      (T-t) * (S.center B D' - S.center B D) +
        s * S.center ((B.erase i).aug 0)
          ((D.select f).aug (QMat.select f * x) (t/a))
  loss_aug {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x y : QCol ι)
      {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    S.loss (B.aug 0) (D.aug x (t/a)) (y.vcat 0) u ≤ t * S.loss B D y u
  center_three {ι : Type} [Finite ι]
      (D : HMat ι) (hD : ∀ i, 0 < widths a D i)
      (x : QCol ι) (i j : ι) (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    widths a D j * (S.center 0 (D'.aug x (t/a)) - S.center 0 (D.aug x (t/a))) ≤
      (S.center 0 D' - S.center 0 D) *
        S.center 0 ((D.select f).aug (QMat.select f * x) (t/a))
  center_internal {ι κ : Type} [Finite ι] [Finite κ]
      (D : HMat (ι ⊕ κ)) (hD : ∀ i, 0 < widths a D i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (x : QCol (ι ⊕ κ)) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
      (hzero : S.center 0 (D.lr.aug x.bot (b/a)) = 0) :
    let D' := D - wdiag a (Sum.elim d 0)
    let B : Edges (ι ⊕ κ) Packet := A.block 0 0
    S.center 0 (D.aug x (t/a)) - S.center (B.aug 0) (D'.aug x (t/a)) ≤
      (t-b) * (S.center 0 D - S.center B D')

export MiddleLaw (center_proj loss_aug center_three center_internal)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
