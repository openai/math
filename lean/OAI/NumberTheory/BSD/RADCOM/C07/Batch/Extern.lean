module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Kit
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Tag
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

/-!
# External factors of trial batches

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]

theorem test_edge_unit {J : PSys} (h : Test J) (e : Edge) :
    J {e} (.diagId (footprint {e})) = 2 := by
  have hu : footprint {e} = {e.a} ∪ ({e.b} : Finset ℕ) := by simp [Edge.supp]
  rw [hu, HMat.diagId_union (by simp [e.ne])]
  simpa [one_add_one_eq_two] using h.diag e 1 1

theorem test_unit {J : PSys} (h : Test J) {S} (hs : Batch S) :
    J S (.diagId (footprint S)) = 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [h.emp]
  | @insert e S he ih =>
    rw [Finset.card_insert_of_notMem he]
    rw [← Finset.singleton_union] at hs ⊢
    have hd : Disjoint ({e} : Finset Edge) S := by simp [he]
    rw [footprint_union, HMat.diagId_union (hs.disjoint_footprint hd),
      h.split (Batch.singleton _).fresh (hs.fresh.tail hd) (by rw [Finset.empty_union]; apply HMat.on_diagId)
        (HMat.on_diagId _),
      test_edge_unit h, ih (hs.subset Finset.subset_union_right), pow_succ']

namespace Kit

set_option linter.unusedSectionVars false
variable (k : Kit T W P) {D S : Finset Draw}

theorem test_valid : k.Y.c.Valid := k.tests.valid_c

theorem test_fine (h : Compatible D) : (k.testPen D).Fine := k.test_valid.fine h.batch

theorem test_supp (h : Compatible D) : (k.testPen D).supp = pins D := k.test_valid.supp h.batch

theorem test_diag (h : Compatible D) {r : ℚ} (hr : 0 < r) :
    r • pinBase D ∈ (k.testPen D).dom :=
  k.test_valid.diag_mem h.batch hr

theorem pinBase_mem (h : Compatible D) : pinBase D ∈ (k.testPen D).dom := by
  simpa using k.test_diag h one_pos

theorem test_union (hs : Compatible S) (hd : Compatible D) (sep : Separate S D) :
    (k.testPen (S ∪ D)).Product (k.testPen S) (k.testPen D) := by
  rw [testPen, edges_union]
  exact k.test_valid.product hs.batch hd.batch sep.pins

theorem test_neutral (D) (U) : W.Neutral ((k.testPen D).obj U) := k.Y.neutral _ _

theorem test_tint (h : Compatible D) {U} (hU : U ∈ (k.testPen D).dom) :
    Tint ((k.testPen D).obj U) (pins D) :=
  W.NIncl.colors_ob (k.tag.footprint h.batch hU)

theorem seat_tint (h : Compatible D) : Tint (k.testSeat D) (pins D) :=
  k.test_tint h (k.pinBase_mem h)

theorem seat_union (hs : Compatible S) (hd : Compatible D) (sep : Separate S D) :
    k.testSeat (S ∪ D) = k.testSeat S * k.testSeat D := by
  rw [testSeat, pinBase_union sep]
  exact (k.test_union hs hd sep).obj (k.pinBase_mem hs) (k.pinBase_mem hd)

theorem seat_empty : k.testSeat ∅ = 1 := by
  simp only [testSeat, testPen, edges_empty, pinBase, pins_empty, HMat.diagId_empty]
  exact k.test_valid.emp.obj

theorem seat_rate [T.Laws] (h : Compatible D) : W.r (k.testSeat D) = 16 ^ D.card := by
  refine (k.tests.r_c h.batch (k.pinBase_mem h)).trans ?_
  rw [pinBase, pins, test_unit k.tests.test h.batch, h.card_edges, mul_comm D.card,
    pow_mul]
  norm_num

section
variable [W.Scaled]

theorem passive_tint (h : Compatible D) : Tint (k.passive D) (region D) :=
  .mul ((k.seat_tint h).mono pins_region) ((h.spin_tint W).mono eyes_region)

theorem passive_neutral (h : Compatible D) : W.Neutral (k.passive D) :=
  (k.test_neutral _ _).mul (h.spin_neutral W)

theorem passive_empty : k.passive ∅ = 1 := by
  rw [passive, seat_empty, Compatible.spin_empty, one_mul]

theorem passive_union (hs : Compatible S) (hd : Compatible D) (sep : Separate S D) :
    k.passive (S ∪ D) = k.passive S * k.passive D := by
  have ha := Tint.apart (hs.spin_tint W) (k.seat_tint hd) (sep.mono eyes_region pins_region)
  rw [passive, passive, passive, k.seat_union hs hd sep, hs.spin_union W hd sep]
  exact ha.symm.commute.mul_mul_mul_comm _ _

end

variable [Coh.HorizontalAPI]

section
variable (T W)

theorem lit_empty : litSeat T W ∅ = 1 := by rw [litSeat, scan_empty, W.horiz_zero]

theorem lit_union (sep : Separate S D) :
    litSeat T W (S ∪ D) = litSeat T W S * litSeat T W D := by
  rw [litSeat, scan_union sep]
  exact W.horiz_add _ (scan_dp S).toPD (scan_dp D).toPD sep.legs

theorem lit_neutral (D) : W.Neutral (litSeat T W D) :=
  W.neutral_horiz _ (scan_dp D).toPD

theorem lit_tint (D) : Tint (litSeat T W D) (legs D) :=
  W.colors_horiz _ (scan_dp D).toPD

theorem lit_singleton (t : Draw) : W.r (litSeat T W {t}) = t.w.c := by
  rw [litSeat, W.r_horiz _ (scan_dp _).toPD, legs_singleton, scan_singleton,
    ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_restr, HMat.restr_diagId, HMat.det_smul,
    abs_of_pos (by exact_mod_cast t.w.c_pos)]
  simp

theorem lit_rate (h : Compatible D) : W.r (litSeat T W D) = ∏ t ∈ D, (t.w.c : ℝ) := by
  refine Compatible.build ?_ ?_ D h
  · rw [lit_empty, W.r_one, Finset.prod_empty]
  · intro t D _ sep ih
    rw [lit_union T W sep, W.r_mul, lit_singleton, ih,
      Finset.prod_union sep.disjoint, Finset.prod_singleton]

end

variable [W.Scaled]

theorem ext_tint (h : Compatible D) : Tint (k.ext D) (region D) :=
  .mul ((lit_tint T W D).mono legs_region) (k.passive_tint h)

theorem ext_empty : k.ext ∅ = 1 := by rw [ext, lit_empty, passive_empty, one_mul]

theorem ext_union (hs : Compatible S) (hd : Compatible D) (sep : Separate S D) :
    k.ext (S ∪ D) = k.ext S * k.ext D := by
  rw [ext, lit_union T W sep, passive_union k hs hd sep]
  have ha := Tint.apart (k.passive_tint hs) (lit_tint T W D) (sep.mono_right legs_region)
  exact ha.symm.commute.mul_mul_mul_comm _ _

theorem ext_neutral (h : Compatible D) : W.Neutral (k.ext D) :=
  (lit_neutral T W D).mul (k.passive_neutral h)

variable [T.Laws]

theorem ext_rate (h : Compatible D) : W.r (k.ext D) = ∏ t ∈ D, 1 / (t.w.a : ℝ) := by
  rw [ext, passive, W.r_mul, W.r_mul, lit_rate T W h, seat_rate k h, h.spin_rate W,
    ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have := t.w.a_pos
  have := t.w.c_pos
  unfold spinRate
  field_simp

theorem ext_pos (h : Compatible D) : 0 < W.r (k.ext D) := by
  rw [ext_rate k h]
  exact Finset.prod_pos fun t _ => one_div_pos.mpr (by exact_mod_cast t.w.a_pos)

theorem extern [T.CoreBridge] : k.engine.Extern where
  empty := k.ext_empty
  apart h hd := Tint.apart (k.ext_tint .singleton) (k.ext_tint h)
    (separate_singleton.mpr hd)
  insert h hd := by
    rw [← Finset.singleton_union]
    exact k.ext_union .singleton h (separate_singleton.mpr hd)
  neutral h := k.ext_neutral h
  pos h := k.ext_pos h
  rank t := (k.ext_rate .singleton).trans (Finset.prod_singleton _ _)

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
