module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Reprice
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Scale freedom for arithmetic prices

Rescale all prices and times, preserving all arithmetic comparison laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Analysis.Langlands

open scoped Ac NNReal
open _root_.MeasureTheory
open Arith
open Tensor (Format)


variable {N : Type} {r : ℝ}

private theorem wmul (hr : 0 < r) (x : WithBot ℝ) :
    wExtend (↑r * x) = ↑r * wExtend x := by
  cases x
  · rw [WithBot.mul_bot (by simpa using hr.ne'), wExtend_bot, EReal.coe_mul_bot_of_pos hr]
  · rw [← WithBot.coe_mul, wExtend_coe, EReal.coe_mul, wExtend_coe]

namespace Price

variable {C : Ac.{0}} [Tensor C] {good : C → Prop}

theorem Colorless.reprice {p : Price C (RayStar N)}
    (h : p.Colorless good) (hr : 0 < r) :
    (p.reprice r).Colorless good where
  eq hf := congrArg (↑r * ·) (h.eq (hf.divide hr))

omit [Tensor C] in
private theorem comm (A : Ports C) (r : ℝ) (s : ℝ≥0) :
    (A.scale s).divide r = (A.divide r).scale s := by
  simp [Ports.scale, Ports.divide, Ports.mapTime, Ports.mapColor, Ports.retime,
    Ports.recolor, Ports.vectors_eq, mul_left_comm]

theorem Homogeneous.reprice {p : Price C (RayStar N)}
    (h : p.Homogeneous good) (hr : 0 < r) :
    (p.reprice r).Homogeneous good where
  eq := by
    intro A B L _ F s f hf q hq
    rw [reprice_val, reprice_val]
    conv_rhs => rw [mul_left_comm, ← h.eq (hf.divide hr) q hq]
    rw [Format.map_map, Format.map_map]
    have e : Book.dilate r⁻¹ ∘ Book.dilate (N := N) q = Book.dilate q ∘ Book.dilate r⁻¹ := by
      funext x
      simp only [Function.comp_apply]
      rw [Book.dilate_dilate (inv_nonneg.mpr hr.le), mul_comm]
      exact (Book.dilate_dilate q.prop ..).symm
    rw [e]
    congr 2
    · exact comm ..
    · exact comm ..
    · ext; exact mul_left_comm ..

theorem Regular.reprice {Ω : Type} [TopologicalSpace Ω] {p : Ω → Price C (RayStar N)}
    (h : Regular p good) (hr : 0 < r) :
    Regular (fun w => (p w).reprice r) good where
  bounded hf := by
    obtain ⟨c,hc⟩ := h.bounded (hf.divide hr)
    refine ⟨r*c, fun w => ?_⟩
    rw [reprice_val, WithBot.coe_mul]
    exact mul_le_mul_of_nonneg_left (hc w) (WithBot.coe_le_coe.mpr hr.le)
  lsc hf := by
    simp_rw [reprice_val, wmul hr]
    have hc : Continuous (fun x : EReal => ↑r * x) :=
      continuous_iff_continuousAt.mpr fun _ =>
        EReal.Tendsto.const_mul Filter.tendsto_id
          (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
    exact hc.comp_lowerSemicontinuous (h.lsc (hf.divide hr)) (fun _ _ h =>
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hr.le))

end Price

variable {R : Arith} [SlopeTensor R] {W : Set R.Place}
variable [∀ v : W, v.val.Central]

private theorem Tour.Accepts.shrink {ι : Type} [Fintype ι] {t : Tour W ι}
    {A B : Ports (R.boundCat W)} {S L : Type} {F : Format S L} {f z y x D b c}
    (h : t.Accepts r A B F f z y x D b c) (hr : 0 < r) :
    t.Accepts 1 A B F f (r⁻¹ • z) (r⁻¹ • y) (fun i => r⁻¹ • x i) D b (r⁻¹*c) where
  source := h.source
  target := h.target
  layout := by
    change t.total • (r⁻¹ • z.layout) =
      t.bonus • (r⁻¹ • y.layout) + ∑ i, t.wt i • (r⁻¹ • (x i).layout)
    rw [smul_comm, h.layout, smul_add, Finset.smul_sum, smul_comm _ t.bonus]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm ..
  zscores := h.zscores.mul _
  yscores := h.yscores.mul _
  xscores i := (h.xscores i).mul _
  zruns := h.zruns.smul (inv_nonneg.mpr hr.le)
  yruns hb := (h.yruns hb).smul (inv_nonneg.mpr hr.le)
  xruns i := (h.xruns i).smul (inv_nonneg.mpr hr.le)
  symmetric := h.symmetric
  budget := h.budget
  pays l := by
    have g := mul_le_mul_of_nonneg_left (h.pays l) (inv_nonneg.mpr hr.le)
    rw [mul_add, inv_mul_cancel_left₀ hr.ne', mul_add, mul_add, Finset.mul_sum,
      mul_left_comm r⁻¹ t.total, mul_left_comm r⁻¹ t.bonus] at g
    simp_rw [mul_left_comm r⁻¹ (t.wt _)] at g
    rwa [one_mul]

namespace System

variable (p : System W N)

def reprice (r : ℝ) : System W N where
  world := p.world
  gen := p.gen.reprice r
  loc v w := (p.loc v w).reprice r

set_option backward.isDefEq.respectTransparency.types false in
theorem reprice_expected (hr : 0 < r) (v : W) (A B : Ports (R.boundCat W))
    {S L : Type} [Finite L] (F : Format S L) (a : S → Apt N)
    (f : L → Mor A.obj B.obj) (x : Config A.pos B.pos S L) :
    (p.reprice r).expected v A B F a f x =
      ↑r * p.expected v A B F a f (r⁻¹ • x) := by
  simp only [expected, reprice, Price.reprice_placed _ hr, wmul hr, eIntegral_real_mul _ hr.le]
  rfl

private theorem scaled_pf {ι : Type} [Fintype ι] {M B : ℝ} {w : ι → ℝ} {c : ℝ}
    (hr : 0 < r) {l y : EReal} {x : ι → EReal}
    (h : ↑M * l ≤ ↑B * y + (∑ i, ↑(w i) * x i) + ↑(r⁻¹*c)) :
    ↑M * (↑r * l) ≤ ↑B * (↑r * y) + (∑ i, ↑(w i) * (↑r * x i)) + ↑c := by
  have hr' := EReal.coe_nonneg.mpr hr.le
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h hr').trans_eq ?_
  have dist := EReal.left_distrib_of_nonneg_of_ne_top hr' (EReal.coe_ne_top _)
  let g : EReal →+ EReal := ⟨⟨(↑r * ·), mul_zero _⟩, dist⟩
  rw [dist, dist, ← EReal.coe_mul, mul_inv_cancel_left₀ hr.ne',
    mul_left_comm (↑r : EReal) ↑B]
  congr 2
  exact (map_sum g _ _).trans (Finset.sum_congr rfl (fun i _ => mul_left_comm ..))

variable {p}

set_option backward.isDefEq.respectTransparency.types false in
theorem Core.reprice [Nontrivial N] (h : p.Core 1) (hr : 0 < r) :
    (p.reprice r).Core r where
  pos := hr
  gen := h.gen.reprice hr
  loc v w := (h.loc v w).reprice hr
  homogeneous := h.homogeneous.reprice hr
  colorless v w := (h.colorless v w).reprice hr
  regular v := (h.regular v).reprice hr
  width v w := by
    ext s
    simp only [System.reprice, Price.reprice_width, h.width]
  agree v w _ _ _ _ f hs := congrArg (↑r * ·) (h.agree v w f ((hs.mul _).map _))
  dom v w _ _ _ _ _ _ _ hf hint :=
    mul_le_mul_of_nonneg_left (h.dom v w (hf.divide hr) hint) (WithBot.coe_le_coe.mpr hr.le)
  pf := by
    intro ι _ t A B S L _ F f z y x D b c hok a
    simp only [reprice_expected _ hr]
    simp only [System.reprice, Price.reprice_placed _ hr, wmul hr]
    exact scaled_pf hr (h.pf (hok.shrink hr) a)

theorem Law.reprice [Nontrivial N] (h : p.Law 1) (hr : 0 < r) :
    (p.reprice r).Law r where
  toCore := h.toCore.reprice hr
  gen_zero hx hy f hf := by
    simp only [System.reprice, Price.reprice_size, h.gen_zero hx hy f hf, mul_zero]
  palette hx c d := by
    simp only [System.reprice, Price.reprice_size, WithBot.coe_mul]
    apply mul_le_mul_of_nonneg_left _ (WithBot.coe_le_coe.mpr hr.le)
    simpa only [one_mul] using h.palette hx c d
  size_le := by
    intro v w _ _ hx hy _ _ hf c d
    simp only [System.reprice, Price.reprice_size, WithBot.coe_mul]
    apply mul_le_mul_of_nonneg_left _ (WithBot.coe_le_coe.mpr hr.le)
    simpa only [one_mul] using h.size_le v w hx hy hf c d
  wire := by
    intro v w X hx hrk s t hst c d
    have hst' := mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hr.le)
    simp only [System.reprice, Price.reprice_cost]
    change ↑r * (p.loc v w).cost (.leaf X (r⁻¹ * s) c) (.leaf X (r⁻¹ * t) d) _ = _
    rw [h.wire v w hx hrk hst', ← WithBot.coe_mul, ← mul_sub, ← mul_assoc,
      mul_inv_cancel_left₀ hr.ne']
  seeks v w a f e hf := by
    simp only [System.reprice, Price.reprice_scalar]
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp (h.seeks v w a f e hf)
    rw [← hx, ← WithBot.coe_mul]
    exact WithBot.coe_ne_bot

end System

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
