module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Cross.CrossFees
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
public import OAI.NumberTheory.Langlands.Jensen.CellWeakFees
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.Rack.TransferAPI

/-!
# Charging across components

If P,F positive, N negative (possibly different cells), then
the row crop pays fee D(P,N), if finite (divide by row dim).
By framing as weak paid cell families and using row transport,
also on statically padded cells.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open LForm Jensen Rack BLine Filter Set
open scoped Ac ENNReal

namespace Cross

open CategoryTheory.Langlands Geometry.Langlands

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [LocalCore C]
    [SemTensor C] [TailTensor C] [GenericKit.{0}]
    {P : FG C} {L M N : LForm P} {A B : Row (FB C)}
variable [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

variable {x : K → Cell L} {y : K → Cell M} {w : K → Cell N}
  {V : Set (BLine K)} {g : Gens (FB.system C) K}

private lemma negative (h : CellSignedOn V g .neg x) :
    CellPaidOn V g x (fun z => -rk (x z)) where
  reg := h.reg
  fee := h.reg.rank.neg
  paid hb J p k := by
    have r := (h.signed hb J p k).run
    refine ⟨r.bounded,?_⟩
    rw [gap, inf_eq_right.mpr r.le, (p.T.cell L).rank r.bounded, Mean.neg]
    exact le_of_eq (by ring)

lemma negative_weak (h : CellWeakOn V g .neg x) :
    CellWeakPaidOn V g x (fun z => -rk (x z)) :=
  h.map_mul (fun _ t => (t,-rk t)) (fun _ _ h => negative h) (by norm_num : (0:ℝ)<2)
    (fun _ _ _ => by
      simp only [feeCost, ← neg_sub', abs_neg, two_mul]
      exact add_le_add le_rfl (abs_rk_sub_le_rdist ..))

lemma pinch_paid (p : CellWeakOn V g .pos x) (n : CellWeakOn V g .neg y) :
    CellWeakPaidOn V g (fun z => pinch (x z) (y z)) (fun z => fee (x z) (y z)) := by
  simp only [fee, merge, sub_eq_neg_add, pinch]
  simpa using (p.paid.sum (negative_weak n)).restrict (short_diag P)

lemma crop_paid (p : CellWeakOn V g .pos x) (n : CellWeakOn V g .neg y)
    (f : CellWeakOn V g .pos w) :
    CellWeakPaidOn V g (fun z => merge (pinch (x z) (y z)) (w z))
      (fun z => fee (x z) (y z)) := by
  simpa [merge] using ((pinch_paid p n).sum f.paid).project (short_diag P).epic

lemma earnings {d : K → ℝ} (a : L.Coord A)
    (h : CellPaidOn V g x d) (c : ℝ) :
    Theater.Earnings V g (fun z => a.place.symm (x z)) (fun z => A.dim⁻¹ * (d z + c)) where
  reg := h.reg.map a.lip_symm_place
  fee := (RegOn.const _).mul_real (h.fee.add (RegOn.const _))
  earns hb J p k := by
    obtain ⟨b,r⟩ := h.paid hb J p k
    refine ⟨b.afterLip a.lip_symm_place, ?_⟩
    rw [Mean.const_mul, Mean.add, Mean.const, ← mul_sub, add_sub_add_right_eq_sub,
      ← div_eq_inv_mul, le_div_iff₀' A.dim_pos, ← a.gap_place, a.place.apply_symm_apply]
    rwa [p.T.cell_eq a b] at r

variable [IsAlgClosed K] {T : Theater K (FB.system C)}
  (tv : T.Valid) {u : K → FB.system C A} {m d : K → ℝ}

include tv

lemma tender (a : M.Coord A) (c : ℝ) (h : CellWeakPaidOn T.U (T.gens T.U) x d)
    (val : ∀ z, pt z ∈ T.U → (a.place (u z)).val = (x z).val)
    (price : ∀ z, pt z ∈ T.U → A.dim * m z = d z + c) :
    T.Tender u m := by
  intro y hy
  have s : EBT.Same (Finish.mk L) (Finish.mk M) := by
    obtain ⟨z,hz⟩ := ((tendsto_pt_cn y).eventually (tv.isOpen.eventually_mem hy)).exists
    exact (x z).same.symm.trans (by rw [← val z hz]; exact (a.place (u z)).same)
  obtain ⟨b,v,j⟩ := exists_box (tv.isOpen.mem_nhds hy)
  have sub := interior_subset.trans j
  refine ⟨_, isOpen_interior,v,sub, fun ε he => ?_⟩
  obtain ⟨f,p,k⟩ := BoxClosure.approx (h.rebase s) b j _ (mul_pos A.dim_pos he)
  refine ⟨_,_, (earnings a p c).restrict interior_subset (tv.anti sub), fun z hz => ?_⟩
  have eq : EBT.Cell.rebase s (x z) = a.place (u z) :=
    EBT.Cell.ext (val z (sub hz)).symm
  have t : rdist (a.place (u z)) (f z).1 + |d z - (f z).2| ≤ A.dim * ε := by
    rw [← eq]; exact k z (interior_subset hz)
  have b₁ := (le_add_of_nonneg_right (abs_nonneg _)).trans t
  refine ⟨le_of_mul_le_mul_left ?_ A.dim_pos, le_of_mul_le_mul_left ?_ A.dim_pos,
    le_of_mul_le_mul_left ?_ A.dim_pos⟩
  · rw [← a.gap_place,a.place.apply_symm_apply]
    exact (gap_le_rdist ..).trans ((rdist_comm ..).trans_le b₁)
  · rw [← a.gap_place,a.place.apply_symm_apply]
    exact (gap_le_rdist ..).trans b₁
  · rw [← abs_of_pos A.dim_pos, ← abs_mul, abs_of_pos A.dim_pos,
      mul_sub, price z (sub hz), mul_inv_cancel_left₀ A.dim_ne_zero, add_sub_add_right_eq_sub]
    exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans t

variable {L M N : LForm (gen C A.obj)} {x : K → Cell L} {y : K → Cell M} {w : K → Cell N}
    (p : CellWeakOn T.U (T.gens T.U) .pos x)
    (n : CellWeakOn T.U (T.gens T.U) .neg y)
    (f : CellWeakOn T.U (T.gens T.U) .pos w)
    (val : ∀ z, pt z ∈ T.U → (A.asCell (u z)).val =
      (x z).val ⊓ (y z).val ⊔ (w z).val)

include p n f val

theorem crop_tender (c : ℝ) (price : ∀ z, pt z ∈ T.U → A.dim * m z = fee (x z) (y z) + c) :
    T.Tender u m :=
  tender tv (baseCoord A) c (crop_paid p n f)
    (fun z hz => by rw [place_baseCoord,val_merge,val_pinch,val z hz]) price

/-- Charging criterion; agrees with gap pricing when finite by `fee_egap`.
Premise `val` is exactly the crop equation on classical points.
Even when gap is infinite we can pay a (renormalized) finite fee. -/
theorem crop_money (c : ℝ) (price : ∀ z, pt z ∈ T.U → A.dim * m z = fee (x z) (y z) + c) :
    T.Money u m where
  tender := crop_tender tv p n f val c price
  pad {B} b := by
    let v := B.asCell b
    apply crop_tender tv (.tensor (.const v) p) (.tensor (.const v) n) (.tensor (.const v) f)
      _ (B.dim * c)
    · intro z hz
      have ap := (baseCoord A).len_eq_dim
      have bp := (baseCoord B).len_eq_dim
      rw [fee_tensor (by rw [bp]; exact B.dim_pos) (by rw [ap]; exact A.dim_pos),
        bp,Row.dim_mul,mul_assoc,price z hz,mul_add]
    · intro z hz
      rw [Row.val_asCell_mul, val z hz, CForm.tensor_sup, CForm.tensor_inf,
        Cell.val_tensor, Cell.val_tensor, Cell.val_tensor]

open EBT (egap)

/-- Charging with actual gap. -/
theorem crop (price : ∀ z, pt z ∈ T.U →
      egap (x z).val (y z).val ≠ ∞ ∧ A.dim * m z = (egap (x z).val (y z).val).toReal) :
    T.Money u m :=
  crop_money tv p n f val (egap (Finish.mk L) (Finish.mk M)).toReal (fun z hz =>
    (price z hz).2.trans (fee_egap _ _ (finite _ 0 _ 0 (price z hz).1)))

end Cross

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
