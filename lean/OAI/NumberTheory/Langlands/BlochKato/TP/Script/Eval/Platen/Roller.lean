module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.Sampling
public import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Sb.SbTensorLength

/-!
# Product sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C] [OpenSea C]
variable {d e : Type} [Fintype d] [Fintype e] {Y Z : C}
variable [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw]

namespace Platen

open CategoryTheory.Langlands

variable (p : Platen d Y) (q : Platen e Z)

@[instance_reducible] def duo : Platen (d ⊕ e) (Y ⊗ₒ Z) where
  D := p.D ⊗ₒ q.D
  J := p.J × q.J
  B a := p.B a.1 ⊗ₒ q.B a.2
  cut := (p.cut.data.tensor q.cut.data).toOn
  first a := p.first a.1 ⊗ₐ q.first a.2
  x a := (p.x a.1).duo (q.x a.2)
  y a := (p.y a.1).duo (q.y a.2)

variable [Abel C] [Measured C] [TensorMeasured C]

omit [TorsionData] [TorsionLaws] in
lemma Stock.duo {a : Platen d Y → Prop} {b : Platen e Z → Prop}
    {c : Platen (d ⊕ e) (Y ⊗ₒ Z) → Prop}
    (ha : Stock a) (hb : Stock b) (hc : ∀ p q, a p → b q → c (p.duo q)) : Stock c := by
  intro F I _ S
  obtain ⟨s,hs,ls,as',rs⟩ := ha ((tRight Z).seq F) I S
  let W (i : I) (j : s.J) := (F.map (s.first j ▷ₐ Z)).push (S i)
  obtain ⟨t,ht,lt,bt,rt⟩ := hb ((tLeft s.D).seq F) (I × s.J) (Function.uncurry W)
  have e : len C (s.duo t).D = len C s.D * len C t.D := len_tObj ..
  refine ⟨s.duo t, by rw [e]; exact mul_pos hs ht, ?_, hc s t as' bt, ?_⟩
  · rw [e]
    exact (mul_le_of_le_one_right hs.le lt).trans ls
  rintro i ⟨j,k⟩
  have pair : (s.duo t).first (j,k) =
      s.first j ▷ₐ Z ≫ₐ s.D ◁ₐ t.first k := (wr_seq_wl ..).symm
  rw [e, pair, F.map_seq, Mor.seq_push, len_tObj, ← mul_assoc]
  calc
    _ ≤ rk (W i j) * len C Y * len C t.D :=
      mul_le_mul_of_nonneg_right (rs i j) ht.le
    _ = rk (W i j) * len C t.D * len C Y := mul_right_comm ..
    _ ≤ rk ((F.map (s.D ◁ₐ t.first k)).push (W i j)) * len C Z * len C Y :=
      mul_le_mul_of_nonneg_right (rt (i,j) k) ((len C).nonneg _)
    _ = _ := by rw [mul_assoc, mul_comm (len C Z)]

omit [TorsionData] [TorsionLaws] [Abel C] [Measured C] [TensorMeasured C] in
lemma turn {i : p.J} {j : q.J} :
    (tInterchange p.D q.D Y Z).hom ≫ₐ
      (p.D ◁ₐ p.cut.proj i) ⊗ₐ (q.D ◁ₐ q.cut.proj j) =
    (p.duo q).D ◁ₐ (p.duo q).cut.proj (i,j) ≫ₐ (tInterchange ..).hom := by
  rw [← tInterchange_nat, tMap_aid]
  rfl

omit [TorsionData] [TorsionLaws] [Abel C] [Measured C] [TensorMeasured C] in
lemma mu_duo :
    (p.duo q).grid.mu ≫ₐ (tInterchange p.D q.D Y Z).hom =
      (tInterchange ..).hom ≫ₐ p.grid.mu ⊗ₐ q.grid.mu := by
  apply ((p.across p.D).data.tensor (q.across q.D).data).toOn.ext_in
  rintro ⟨i,j⟩
  change _ ≫ₐ ((p.D ◁ₐ p.cut.proj i) ⊗ₐ (q.D ◁ₐ q.cut.proj j)) =
    _ ≫ₐ ((p.D ◁ₐ p.cut.proj i) ⊗ₐ (q.D ◁ₐ q.cut.proj j))
  rw [Mor.seq_assoc, turn, ← Mor.seq_assoc, mu_proj]
  rw [Mor.seq_assoc, tMap_seq_tMap, mu_proj, mu_proj, ← tInterchange_nat]
  rfl

section
omit [Scalar C] [Sea C] [OpenSea C] [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw]

lemma shuffle {X R : C} (A : Sb X) (B : Sb R) (U : Sb Y) (V : Sb Z) :
    (tInterchange ..).hom.push ((A.tensor B).tensor (U.tensor V)) =
      (A.tensor U).tensor (B.tensor V) := by
  have h := congrArg Mor.range (tInterchange_nat A.incl B.incl U.incl V.incl)
  rw [Mor.range_seq, Mor.range_seq, (IsoA.hom_epic _).range, Mor.push_top] at h
  simpa [Mor.range_tensor] using h

lemma tray {X R : C} (A : Sb Y) (B : Sb Z) :
    (tInterchange ..).hom.push ((tLeft (X ⊗ₒ R)).sub (A.tensor B)) =
      ((tLeft X).sub A).tensor ((tLeft R).sub B) := by
  rw [← Sb.top_tensor, ← Sb.top_tensor_top X R, shuffle, Sb.top_tensor, Sb.top_tensor]

omit [Tensor C] [TensorMeasured C] in
lemma gap_unwind (e : IsoA Y Z) (A B : Sb Y) :
    gap A B ≤ gap (e.hom.push A) (e.hom.push B) := by
  simpa only [← Mor.seq_push, e.hom_inv, Mor.aid_push] using
    e.inv.gap_push (e.hom.push A) (e.hom.push B)

lemma rk_pair (A : Sb Y) (B : Sb Z) :
    rk (A.tensor B) = rk A * rk B := Sb.len_sb_tensor ..

lemma gap_roll (A B : Sb Y) (U V : Sb Z) :
    gap (A.tensor U) (B.tensor V) ≤ gap A B * len C Z + len C Y * gap U V := by
  refine (gap_triangle _ (B.tensor U) _).trans (add_le_add ?_ ?_)
  · calc
      _ = gap A B * rk U := by
        rw [gap_eq, ← Sb.sup_tensor, rk_pair, rk_pair, ← sub_mul, gap_eq]
      _ ≤ _ := by
        rw [← Sb.rk_top]
        exact mul_le_mul_of_nonneg_left (rk_mono le_top) (gap_nonneg ..)
  · calc
      _ = rk B * gap U V := by
        rw [gap_eq, ← Sb.tensor_sup, rk_pair, rk_pair, ← mul_sub, gap_eq]
      _ ≤ _ := by
        rw [← Sb.rk_top]
        exact mul_le_mul_of_nonneg_right (rk_mono le_top) (gap_nonneg ..)

end

def RollSmall (Y Z : C) (δ ε : ℝ) : Prop :=
  0 ≤ δ ∧ δ * (len C Y + len C Z) ≤ ε

omit [Tensor C] [Scalar C] [Sea C] [OpenSea C] [TensorMeasured C]
  [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw] in
lemma rollSmall (Y Z : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, RollSmall Y Z δ ε := by
  have h := add_pos_of_nonneg_of_pos (add_nonneg ((len C).nonneg Y) ((len C).nonneg Z))
    zero_lt_one
  refine ⟨_, div_pos hε h, (div_pos hε h).le, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (div_pos hε h).le) (div_mul_cancel₀ _ h.ne').le

lemma merge_pair {δ ε : ℝ} (h : RollSmall Y Z δ ε)
    {m : ℕ} {A U B : Sb Y} {A' U' B' : Sb Z}
    (hp : p.Focused m A U B δ) (hq : q.Focused m A' U' B' δ) :
    gap ((p.duo q).grid.mu.push ((A.tensor A').tensor (U.tensor U')))
        ((tLeft (p.duo q).D).sub (B.tensor B')) ≤ ε * len C (p.duo q).D := by
  apply (gap_unwind (tInterchange p.D q.D Y Z) ..).trans
  rw [← Mor.seq_push, mu_duo, Mor.seq_push, shuffle, Sb.push_tensor]
  dsimp only [duo]
  rw [tray]
  apply (gap_roll ..).trans
  refine (add_le_add (mul_le_mul_of_nonneg_right hp.merge ((len C).nonneg _))
    (mul_le_mul_of_nonneg_left hq.merge ((len C).nonneg _))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right h.2 ((len C).nonneg _))
  rw [len_tObj, len_tObj, len_tObj p.D q.D]
  exact le_of_eq (by ring)

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
