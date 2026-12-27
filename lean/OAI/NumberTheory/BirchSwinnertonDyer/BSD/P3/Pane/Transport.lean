module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Allows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.TransportImpl

/-!
# Action on panes by locally varying motions

`transport` is specified under `Allows` only.
`transport_add/mul` permit symbolic calculations with sums/products
under purely local fee bounds; no compatibility of paid fees between
different points is required.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Pane
open SharedCat P2 Rect

variable {C : Type*} [Category* C] {W : Pole ⥤ C}
variable {v : Place ℚ} {S T U : Pane v} {k : Pole}
variable {a b : LocallyConstant (PlaceOver v) (Motion W W)}

/-- The indicated motion acts at each point, under `Allows`. -/
noncomputable def transport [Preadditive C] (S T : Pane v) (a : LocallyConstant (PlaceOver v) (Motion W W)) :
    S.obj W ⟶ T.obj W := by
  exact TransportImpl.arrow S T a

variable [Preadditive C] (hW : Binary 0 W)
include hW

lemma transport_add (ha : S.Allows T a) (hb : S.Allows T b) :
    S.transport T (a + b) = S.transport T a + S.transport T b := by
  exact TransportImpl.add hW ha hb

lemma transport_mul (hb : T.Allows U b) (ha : S.Allows T a) :
    S.transport U (b * a) = S.transport T a ≫ T.transport U b := by
  exact TransportImpl.mul hW hb ha

lemma transport_congr (ha : S.Allows T a) (e : ∀ x ∈ T.region, a x = b x) :
    S.transport T a = S.transport T b := by
  exact TransportImpl.congr hW ha e

lemma transport_const (h : S.CanMove k T) (f : Sat W W k) :
    S.transport T (LocallyConstant.const _ f.motion) = f.onPane S T := by
  exact TransportImpl.const hW h f

lemma transport_one (h : S.CanMove 0 T) : S.transport T 1 = S.move T W :=
  (transport_const hW h (Sat.id W)).trans Sat.onPane_id

lemma transport_one_self (S : Pane v) :
    S.transport (W := W) S 1 = 𝟙 _ := by
  rw [transport_one hW (.refl S), move_self hW]

lemma transport_zero (h : T.region ⊆ S.region) :
    S.transport (W := W) T 0 = 0 := by
  simpa using (transport_add hW (.zero h) (.zero h)).symm

lemma transport_neg (ha : S.Allows T a) :
    S.transport T (-a) = -S.transport T a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← transport_add hW ha.neg ha, neg_add_cancel, transport_zero hW ha.subset]

lemma transport_sub (ha : S.Allows T a) (hb : S.Allows T b) :
    S.transport T (a - b) = S.transport T a - S.transport T b := by
  rw [sub_eq_add_neg, transport_add hW ha hb.neg, transport_neg hW hb, sub_eq_add_neg]

lemma transport_nsmul (ha : S.Allows T a) (n : ℕ) :
    S.transport T (n • a) = n • S.transport T a := by
  induction n with
  | zero => simp [transport_zero hW ha.subset]
  | succ n ih => rw [succ_nsmul, transport_add hW (ha.nsmul _) ha, ih, succ_nsmul]

lemma transport_zsmul (ha : S.Allows T a) (z : ℤ) :
    S.transport T (z • a) = z • S.transport T a := by
  cases z with
  | ofNat => simpa using transport_nsmul hW ha _
  | negSucc n => rw [negSucc_zsmul, transport_neg hW (ha.nsmul _), transport_nsmul hW ha, negSucc_zsmul]

lemma transport_sum {ι : Type*} {s : Finset ι} {f : ι → LocallyConstant (PlaceOver v) (Motion W W)}
    (h : T.region ⊆ S.region) (ha : ∀ i ∈ s, S.Allows T (f i)) :
    S.transport T (∑ i ∈ s, f i) = ∑ i ∈ s, S.transport T (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [transport_zero hW h]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at ha
    rw [Finset.sum_insert hi, transport_add hW ha.1 (.sum h ha.2), ih ha.2, Finset.sum_insert hi]

@[reassoc]
lemma transport_transport (ha : S.Allows T a) (hb : T.Allows U b) :
    S.transport T a ≫ T.transport U b = S.transport U (b * a) :=
  (transport_mul hW hb ha).symm

@[reassoc]
lemma transport_move (ha : S.Allows T a) (h : T.CanMove 0 U) :
    S.transport T a ≫ T.move U W = S.transport U a := by
  rw [← transport_one hW h, transport_transport hW ha (.one h), one_mul]

@[reassoc]
lemma move_transport (h : S.CanMove 0 T) (ha : T.Allows U a) :
    S.move T W ≫ T.transport U a = S.transport U a := by
  rw [← transport_one hW h, transport_transport hW (.one h) ha, mul_one]

lemma transport_eq (f : Sat W W k) (h : S.CanMove k T) (e : ∀ x ∈ T.region, a x = f.motion) :
    S.transport T a = f.onPane S T := by
  rw [← transport_const hW h]
  exact (transport_congr hW (h.allows_motion _) (fun x hx => (e x hx).symm)).symm

end BSD.P3.Pane

end OAI.NumberTheory.BirchSwinnertonDyer
