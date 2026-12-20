module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Supply
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Clearance
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Lanes
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Twist
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneAPI
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Frame theorem inputs from pencil selection
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Energy OAI.NumberTheory.HeckeWeil.AR FrameBridge Filter
open scoped Topology

variable [SectionBasic]

section

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Ab] [C.Rectangle]
  {A : StageA C} {m : Mixed A} {K γ ε : ℝ} {β : Beta}
  (h : A.Valid β K γ ε) (hm : m.Valid) (good : m.JointGood β)

omit [SectionBasic] [C.Ab] [C.Rectangle] in
private lemma fin (hm : m.Valid) : (m.joint β).FinReg m.X :=
  (m.fin β _).mpr ⟨hm.h, hm.sectionReg⟩

include h hm good

private lemma valid : (m.frame β).Valid where
  r_pos := h.lane.pos
  idx_inj := Function.injective_id
  good := good.good
  total := h.total
  weight l := (A.len_block l).symm
  reg l := Mixed.Valid.block_reg h m l
  value _ _ _ := (hm.block_deg h ..).ge
  top b z := by
    change ((m.frame β).test b z).dot ((m.joint β).deg ⊤) ≤
      ∑ l, A.lane.w l * A.lane.c z l
    rw [h.sum_c]
    refine le_of_eq ?_
    cases b
    · rw [m.left_deg, A.primary_test_deg]
      have e := Words.ZeroTotal.letter h.raw.total (A.T z) A.W.oneCol
      rw [Quat.words_letter] at e
      exact e
    · rw [m.right_deg, show len (⊤ : A.W.Lat) = 1 from h.total, one_mul, sub_self]
  adm := (fin hm).adm_of_bot good.good.deg_bot

private lemma tr {Y} (hy : (m.joint β).FinReg Y) :
    (m.frame β).K.dot ((m.frame β).d.fd Y) =
      A.tr Y + (m.d.test m.p.tr).fd Y :=
  m.tr_eq β h good (A.paper.letter.top_of_zero hm.hits.tr_zero) hy

private lemma bounds [Clearance] {K' γ' δ} (hK' : 1 ≤ K') (hε : 0 ≤ ε) (hδ : ε ≤ δ)
    (b : m.Bounds K' γ' δ) :
    (m.frame β).Bounds (100 * K') γ' δ where
  e_error i j z u :=
    (hm.e_error h hε i j z u).trans (mul_le_mul_of_nonneg_right hδ
      (h.lane.errorScale_nonneg ..))
  lower := b.trace.trans_eq (tr h hm good (fin hm)).symm
  upper Y hy := by
    obtain ⟨hh,hd⟩ := (m.fin β Y).mp hy
    have hd' : (m.d.test m.p.tr).fd Y ≤ 0 :=
      A.paper.letter.price_nonpos m.p.tr_nonneg hm.hits.tr_zero
        ((Deg.finReg_map _).mpr hd)
    rw [tr h hm good hy]
    exact (add_le_of_nonpos_right hd').trans ((h.upper _ hh).trans
      (mul_le_mul_of_nonneg_right hδ (size_nonneg _)))
  width := by
    have w := b.width.width_ge
    change γ' * A.n * A.W.rk ≤ _ at w
    rw [h.raw.rk, mul_one] at w
    refine w.trans_eq (Finset.expect_congr rfl fun _ _ => A.P.X.width_eq m.X _)
  clear z := by
    obtain ⟨_,_,_,clear⟩ := Clearance.gives (C.noTwo_of_linear KB) hK' b.width
    obtain ⟨Y,_,_,d,w⟩ := clear z ⊤ (fun _ => trivial) (fun _ => trivial)
    change _ ≤ _ * Real.sqrt A.W.rk at d
    rw [h.raw.rk, Real.sqrt_one, mul_one] at d
    exact ⟨Y, d, (A.P.X.width_eq Y _).symm.trans (w.antisymm (A.P.X.width_nonneg ..))⟩
  size := by
    have s := b.width.bound.size_le_sqrt
    change _ ≤ _ * Real.sqrt (rate A.W.Flag) at s
    rw [← total_obj, show total (Obj A.W.Flag) = 1 from h.total, Real.sqrt_one, mul_one] at s
    exact s.trans (mul_le_mul_of_nonneg_right (by linarith only [hK']) (Real.sqrt_nonneg _))

end

public theorem supply [Pencil.Selection] [Clearance] [JointEI] : Supply where
  inputs {C} _ _ _ _ _ _ _ _ _ _ {β l A} hs := by
    obtain ⟨K, γ, ε, hK, hγ, small, h⟩ := hs.valid
    obtain ⟨K', N, hK', pick⟩ := Pencil.Selection.choose K γ hK hγ
    choose m hm b using fun n => pick (h n).1 (h n).2
    have good (n) : (m n).JointGood β :=
      JointEI.theorem_all (h n).2.raw ((h n).2.integral.select (A n).coords).letter _
    refine ⟨m, hm, good, fun n => valid (h n).2 (hm n) (good n), fun _ _ => rfl, hs.large, ?_⟩
    have hK'0 : 0 < K' := lt_of_lt_of_le zero_lt_one hK'
    refine ⟨100 * K', γ/2, fun n => K' * (ε n + 1 / Real.sqrt (A n).n),
      by positivity, by positivity, ?_, ?_⟩
    · have hl : Tendsto (fun n => Real.sqrt (A n).n) l atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hs.large)
      simpa only [add_zero, mul_zero] using
        (small.add (tendsto_const_nhds.div_atTop hl)).const_mul K'
    · filter_upwards [hs.large.eventually (eventually_ge_atTop N)] with n hn
      have hε := (h n).1
      refine ⟨by positivity, bounds (h n).2 (hm n) (good n) hK' hε ?_ (b n hn)⟩
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) hK')

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
