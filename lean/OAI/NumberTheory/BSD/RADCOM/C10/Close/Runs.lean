module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Batch
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Base
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Normalized stage integrands for cursor quadrature

Run quantities continuous and lift without changing through extensions.
Also restrict probes from the whole word.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open MeasureTheory

variable {s : Kit} {Ω : Samples} {ι : Type} [Fintype ι] {C D : Type}

namespace Stage
variable {a : D → C} (S : Stage s Ω a)

theorem integral_runρ (U : S.Tpl) :
    ∫ ω, S.runρ U ω ∂Ω.μ = S.ρ 0 U :=
  integral_div ..

theorem integral_runW (x : QCol D) (p : Pens ι S.Tpl) (t : ℝ) :
    ∫ ω, S.runW x p t ω ∂Ω.μ = S.W 0 x p t :=
  integral_div ..

/-- The integral of runPay (with nonnegative penalty weights). -/
def payment (x : QCol D) (p : Pens ι S.Tpl) (t m : ℝ) (T : S.Tpl) : ℝ :=
  S.W 0 x ((p.push m T).push m T) (t+m) - m * S.ρ 0 T

variable {S} {p : Pens ι S.Tpl} {m : ℝ} {U : S.Tpl} {x : QCol D}

theorem Bare.obtain_hit {r d : ℝ} (h : S.Bare 0 U x r) (hd : d < r) :
    ∃ f : Ω → ℝ, Continuous f ∧ (∀ ω, S.hit x U ω (f ω)) ∧ d < ∫ ω, f ω ∂Ω.μ := by
  obtain ⟨f,hf,hR,hA⟩ := h d hd
  refine ⟨fun ω => f ω / S.r, hf.div_const _, fun ω => ?_, hA.trans_eq (integral_div ..).symm⟩
  rw [hit, div_mul_cancel₀ _ S.r_pos.ne']
  exact hR ω

theorem hit.lift {T} (e : S.Ext T) {ω d} (h : S.hit x U ω d) :
    T.hit x (e.lift U) ω d := by
  rw [hit, e.amp.r_eq, ← mul_assoc]
  exact reached_lift e h

variable [s.Law]
variable (S)

theorem continuous_runρ (U : S.Tpl) : Continuous (S.runρ U) :=
  (S.continuous_rk S.zero_mem_dom U).div_const _

variable {S}

theorem continuous_runW (hp : p.Nonneg) (t : ℝ) :
    Continuous (fun v : QCol D × Ω => S.runW v.1 p t v.2) :=
  ((Kit.locallyLipschitzOn_W hp).continuousOn.comp_continuous
    (((S.continuous_cov_right 0).comp continuous_snd).prodMk
      (((QMat.mulL S.B).continuous.comp continuous_fst).prodMk
        (continuous_const (y := t))))
    (fun _ => S.cov_legal S.zero_mem_dom _)).div_const _

theorem continuous_runW_right (x : QCol D) (hp : p.Nonneg) (t : ℝ) :
    Continuous (S.runW x p t) :=
  (continuous_runW hp t).comp (continuous_const.prodMk continuous_id)

theorem continuous_runPay (x : QCol D) (hp : p.Nonneg) (hm : 0 ≤ m) (t : ℝ) (U : S.Tpl) :
    Continuous (S.runPay x p t m U) :=
  (continuous_runW_right x ((hp.push hm U).push hm U) _).sub
    (continuous_const.mul (S.continuous_runρ U))

theorem integral_runPay (x : QCol D) (hp : p.Nonneg) (hm : 0 ≤ m) (t : ℝ) (U : S.Tpl) :
    ∫ ω, S.runPay x p t m U ω ∂Ω.μ = S.payment x p t m U := by
  simp only [runPay]
  rw [integral_sub, integral_runW, integral_const_mul, integral_runρ]
  · rfl
  · exact Samples.integrable (continuous_runW_right x ((hp.push hm U).push hm U) _)
  · exact (Samples.integrable (S.continuous_runρ U)).const_mul _

namespace Ext
variable {T : Stage s Ω a} (e : S.Ext T)

theorem runρ_lift (U : S.Tpl) :
    T.runρ (e.lift U) = S.runρ U := by
  funext ω
  rw [runρ, runρ, e.rk_lift T.zero_mem_dom, e.amp.r_eq,
    mul_div_mul_right _ _ e.amp.pos.ne']

theorem runW_lift (x : QCol D) (hp : p.Nonneg) (t : ℝ) :
    T.runW x (p.map e.lift) t = S.runW x p t := by
  funext ω
  rw [runW, runW, e.raw_W_lift T.zero_mem_dom _ hp, e.amp.r_eq,
    mul_div_mul_right _ _ e.amp.pos.ne']

theorem payment_lift (x : QCol D) (hp : p.Nonneg) (hm : 0 ≤ m) (t : ℝ) (U : S.Tpl) :
    T.payment x (p.map e.lift) t m (e.lift U) = S.payment x p t m U := by
  rw [payment, payment, e.ρ_lift T.zero_mem_dom, ← Pens.map_push, ← Pens.map_push,
    e.W_lift T.zero_mem_dom _ ((hp.push hm U).push hm U)]

end Ext
end Stage

namespace Prog
variable [Fintype C] [Fintype D]
  (g : Prog s Ω) (a : D ↪ C) (Y : s.N.Ob)

/-- Restriction in active slots preserves center covariance. -/
theorem cov_allStage :
    (g.allStage C Y).cov 0 = (g.stage a Y).cov 0 := by
  funext ω
  rw [Geo.cov, Geo.cov, Geo.base_zero, Geo.base_zero]

theorem B_allStage :
    (g.allStage C Y).B * (QMat.select a).adj = (g.stage a Y).B := by
  change (g.geo.word (.refl C)).B * _ = (g.geo.word a).B
  rw [Geo.word_B, Geo.word_B, QMat.mul_assoc, ← QMat.adj_mul, QMat.select_mul]; rfl

theorem ρ_allStage (U : g.Tpl C Y) :
    (g.allStage C Y).ρ 0 U = (g.stage a Y).ρ 0 U := by
  rw [Stage.ρ, Stage.ρ, cov_allStage g a Y]; rfl

theorem W_allStage (x : QCol D) (p : Pens ι (g.Tpl C Y)) (t : ℝ) :
    (g.allStage C Y).W 0 ((QMat.select a).adj * x) p t = (g.stage a Y).W 0 x p t := by
  rw [Stage.W, Stage.W, cov_allStage g a Y, ← QMat.mul_assoc, B_allStage]; rfl

theorem bare_allStage (U : g.Tpl C Y) (x : QCol D) (d : ℝ) :
    (g.allStage C Y).Bare 0 U ((QMat.select a).adj * x) d ↔
    (g.stage a Y).Bare 0 U x d := by
  rw [Stage.Bare, Stage.Bare, cov_allStage g a Y, ← QMat.mul_assoc, B_allStage]; rfl

end Prog

end OAI.NumberTheory.BSD.RADCOM.C10
