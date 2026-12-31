module

public import OAI.NumberTheory.Langlands.EN.PersistenceZoom
public import OAI.NumberTheory.Langlands.EN.EvalGood

/-! # Rescaling evaluated geometry -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN
open MeasureTheory

variable {K : LabelKit} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace Ω] [TopologicalSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {G : Geo K} {H : Ω → Geo K}
    {reg : ∀ {A}, State G A → Prop}
    {ev : ∀ ω {A}, State G A → State (H ω) A}
    {f : Ω' → Ω}

lemma EvalGood.zoom (h : EvalGood G μ H reg ev) (c : PosReal) (hc : Continuous f)
    (hs : Function.Surjective f)
    (hm : ∀ g : Ω → ℝ, (∫ x, g (f x) ∂ν) = ∫ x, g x ∂μ) :
    EvalGood (G.zoom c) ν (fun ω => (H (f ω)).zoom c)
      (fun x => reg (unzoom x)) (fun ω _ x => unzoom.symm (ev (f ω) (unzoom x))) where
  split_base := h.split_base.zoom c
  split_fiber ω := (h.split_fiber _).zoom c
  control_base := h.control_base.zoom c
  control_fiber ω := (h.control_fiber _).zoom c
  reg_zero A := h.reg_zero A
  reg_push e _ := h.reg_push e
  reg_tens := h.reg_tens
  reg_interp t hx hy := by rw [unzoom_interp]; exact h.reg_interp t hx hy
  reg_warm t := h.reg_warm t
  reg_split hx := by rw [unzoom_fst,unzoom_snd]; exact h.reg_split hx
  eval_zero _ A := unzoom.injective (h.eval_zero _ A)
  eval_push _ _ _ e _ hx := unzoom.injective (h.eval_push _ e hx)
  eval_tens _ _ _ _ _ hx hy := unzoom.injective (h.eval_tens _ hx hy)
  eval_interp _ _ _ _ t hx hy := by
    apply unzoom.injective
    rw [unzoom_interp,unzoom_interp]
    exact h.eval_interp _ t hx hy
  eval_warm _ _ _ t hx := unzoom.injective (h.eval_warm _ t hx)
  eval_split _ _ _ _ hx := by
    ext <;> apply unzoom.injective <;>
      simp only [unzoom_fst,unzoom_snd,Homeomorph.apply_symm_apply,h.eval_split _ hx]
  dist_continuous hx hy := by
    simp_rw [dist_zoom]
    exact continuous_const.mul ((h.dist_continuous hx hy).comp hc)
  integral_dist_sq {A x y} hx hy := by
    simp_rw [dist_zoom,Homeomorph.apply_symm_apply,mul_pow]
    rw [integral_const_mul, hm (fun ω => dist (ev ω (unzoom x)) (ev ω (unzoom y)) ^ 2),
      h.integral_dist_sq hx hy]
  dense_reg A := (h.dense_reg A).preimage unzoom.isOpenMap
  closed_box A M := by
    simp_rw [dist_zoom,Homeomorph.apply_symm_apply,unzoom_zero,
      ← le_div_iff₀' c.prop]
    have g := h.closed_box A (M/c)
    simp_rw [hs.forall] at g
    exact g.preimage unzoom.continuous
  dense_eval ω A := by
    refine ((h.dense_eval _ A).preimage unzoom.isOpenMap).mono ?_
    rintro y ⟨x,hx,eq⟩
    exact ⟨unzoom.symm x,hx,unzoom.injective eq⟩

end OAI.NumberTheory.Langlands.EN
