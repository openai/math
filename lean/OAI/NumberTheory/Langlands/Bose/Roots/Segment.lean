module

public import OAI.NumberTheory.Langlands.Bose.Relocate
public import OAI.NumberTheory.Langlands.Bose.SegmentFee

/-! # Common-segment gains

The doubling identity: translating the polynomial model to the far edge
of an added segment and comparing increments gives one side. Convexity
gives the other. The asymptotic slope, up to bounded errors from both
ends, is the diagonal price of the segment in isolation. We don't need
positive homogeneity of price.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

open MvPolynomial Panel
namespace Roots

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K] {ι : Type} [Fintype ι]
    (R : Roots E ι) (σ : Stage E K)


theorem price_add_le (hok : CutOK K R.q) (P Q : Panel E ι) :
    R.price σ (P+Q) ≤ R.price σ P + R.price σ Q := by
  rw [price, sheet_add]
  exact R.increment_empty σ _ hok Q (R.base_hidden _ _) (R.roots_avail σ _)

private theorem moved_increment (hok : CutOK K R.q) (P Q Z : Panel E ι)
    (hq : R.panel ≤ Q) (w : AffineEnd E) :
    R.price σ (P+Z.move w) + R.price σ Q ≤
    R.price σ (P+Q.move w) + R.price σ (Q+Z) := by
  have inc : (Q.move w).Available σ (R.base K σ.b)
      ((P+Q.move w).sheet σ.b X) X := Available.self.mono le_add_right
  have h := (R.move w).increment σ _ hok (Z.move w)
    (R.base_hidden _ _) (inc.mono (move_mono hq w)) inc
  rw [← sheet_add, price_move, ← move_add, price_move] at h
  refine le_trans (add_le_add (R.price_mono σ ?_) le_rfl) h
  exact Panel.add_le (le_add_left.trans le_add_left) le_add_right

def gain (w : AffineEnd E) := Fintype.card ι * σ.toll R.q w

theorem price_panel_move {w : AffineEnd E} (h : w.2 < 0) :
    R.price σ (R.panel.move w) = ↑(R.gain σ w) := by
  have he := R.coords_price σ (fun _ => w) (fun _ => h)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact he

variable (hok : CutOK K R.q) (P : Panel E ι) (hp : R.panel ≤ P)
include hok hp

private theorem bounds {w : AffineEnd E} (h : w.2 < 0) :
    ↑(R.gain σ w) ≤ R.price σ (P+P.move w) ∧
    R.price σ (P+P.move w) ≤ R.price σ P + R.gain σ w + R.price σ P := by
  rw [← R.price_panel_move σ h]
  refine ⟨R.price_mono σ ((move_mono hp w).trans le_add_right), ?_⟩
  have hm := R.moved_increment σ hok P R.panel P le_rfl w
  rw [price_panel, add_zero] at hm
  exact hm.trans (add_le_add (R.price_add_le σ hok _ _)
    (R.price_mono σ (Panel.add_le hp le_rfl)))

theorem segment {w : AffineEnd E} (hw : w.2 < 0) :
    R.price σ (P+P.move w) = R.price σ P + R.gain σ w := by
  rcases (le_top (a := R.price σ P)).eq_or_lt with he|h
  · have hm := R.price_mono σ (le_add_left (P := P) (Q := P.move w))
    rw [he] at hm ⊢
    simp [top_le_iff.mp hm]
  let p := (R.price σ P).toReal
  let f (x) := (R.price σ (P+P.move x)).toReal
  have pe : R.price σ P = ↑p := (R.price_cast σ h).symm
  have fe {x : AffineEnd E} (hx : x.2 < 0) : R.price σ (P+P.move x) = ↑(f x) := by
    symm
    apply R.price_cast σ
    apply ((R.bounds σ hok P hp hx).2).trans_lt
    rw [pe, ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  let D (x) := f x - (p+R.gain σ x)
  have bd {x : AffineEnd E} (hx : x.2 < 0) : |D x| ≤ p := by
    have hs := R.bounds σ hok P hp hx
    rw [pe, fe hx, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at hs
    unfold D
    rw [abs_le]
    constructor <;> linarith
  have double {x : AffineEnd E} (hx : x.2 < 0) : D (x+x) = 2*D x := by
    have hxx : (x+x).2 < 0 := add_neg hx hx
    have upper := R.moved_increment σ hok P P (P.move x) hp x
    rw [move_move, pe, fe hxx, fe hx, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at upper
    have ha : 0 ≤ (1/2 : ℝ) := by norm_num
    have lower := R.blend_move σ P P ha ha (by norm_num) 0 (x+x)
    have dup : R.price σ (P+P) = R.price σ P :=
      le_antisymm (R.price_mono σ (Panel.add_le le_rfl le_rfl)) (R.price_mono σ le_add_left)
    rw [smul_zero, zero_add, smul_add, ← add_smul, show 1/2+(1/2 : ℝ) = 1 by norm_num,
      one_smul, move_zero, dup, pe, fe hx, fe hxx, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at lower
    have eq : R.gain σ (x+x) = 2*R.gain σ x := by
      rw [← two_smul ℝ, gain, gain, σ.toll_smul _ (by norm_num)]
      ring
    unfold D
    linarith
  have iter (n : ℕ) {x : AffineEnd E} (hx : x.2 < 0) : 2^n * |D x| ≤ p := by
    induction n generalizing x with
    | zero => simpa using bd hx
    | succ n ih =>
      simpa [double hx, pow_succ, mul_assoc] using
        ih (x := x+x) (add_neg hx hx)
  rw [pe, fe hw, ← EReal.coe_add]
  congr 1
  by_contra! ne
  have pos : 0 < |D w| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p / |D w|) (by norm_num : (1:ℝ)<2)
  exact ((div_lt_iff₀ pos).mp hn).not_ge (iter n hw)


omit hp

private theorem cover (s : Finset (AffineEnd E)) :
    ∃ Q, R.price σ Q < ⊤ ∧
      ∀ w ∈ s, w.2 < 0 → R.panel.move w ≤ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert w s _ ih =>
    obtain ⟨Q, h, hQ⟩ := ih
    by_cases hw : w.2 < 0
    · refine ⟨Q+R.panel.move w, ?_, ?_⟩
      · refine (R.price_add_le σ hok ..).trans_lt ?_
        rw [← R.price_cast σ h, R.price_panel_move σ hw, ← EReal.coe_add]
        exact EReal.coe_lt_top _
      · intro u hu h0
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact le_add_right
        · exact (hQ u hu h0).trans le_add_left
    · refine ⟨Q, h, fun u hu h0 => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl|hu
      · contradiction
      · exact hQ u hu h0

theorem price_lt_top (h : ∀ j i, P.L j i ≠ 0 →
    P.e j = R.o i ∨ (P.e j).2 < (R.o i).2) : R.price σ P < ⊤ := by
  classical
  obtain ⟨Q, hQ, H⟩ := R.cover σ hok (Finset.univ.image fun ij : P.J × ι =>
    P.e ij.1 - R.o ij.2)
  refine (R.price_le σ ?_).trans_lt hQ
  intro j
  apply Taps.sum
  intro i _
  by_cases hn : P.L j i = 0
  · rw [hn, zero_smul]
    exact Taps.zero
  apply Taps.zsmul
  rcases h j i hn with he|he
  · rw [he]
    exact R.base_taps σ _ i
  have has : Q.Has (coord i) (R.o i + (P.e j - R.o i)) :=
    H _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
      (sub_neg.mpr he) ((R.panel.has i).move _)
  rw [add_sub_cancel] at has
  rw [← dot_coord i X]
  exact Available.self.taps has

end Roots
end OAI.NumberTheory.Langlands.Bose
