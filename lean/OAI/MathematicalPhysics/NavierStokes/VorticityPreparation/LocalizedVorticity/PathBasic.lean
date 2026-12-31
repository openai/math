module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-! # Path tools

Weather gradient charges, viscosity bounds and elementary
facts about successful evolutions.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastNormed FastVector ContDiff

/-! ## Gradient charges and adding winds -/

section

theorem linger_one_le {τ : ℝ} (h : 0 < τ) : 1 ≤ linger τ :=
  le_add_of_nonneg_right (Real.rpow_nonneg h.le _)

theorem linger_nonneg {τ : ℝ} (h : 0 < τ) : 0 ≤ linger τ :=
  zero_le_one.trans (linger_one_le h)

variable {B B' : Set R3} {w g w' g' : ℝ} {I J : Set ℝ}
  {f f' : ℝ → VF}

namespace Gentle

theorem enlarge (hf : Gentle B w g I f) (h : B ⊆ B') : Gentle B' w g I f where
  speed := hf.speed
  grad := hf.grad
  far hs ht hst x hx := hf.far hs ht hst x fun hx' => hx (h hx')

theorem weaken (hf : Gentle B w g I f) (hw : w ≤ w') (hg : g ≤ g') : Gentle B w' g' I f where
  speed t ht := (hf.speed t ht).mono hw
  grad hs ht hst x := (hf.grad hs ht hst x).trans
    (mul_le_mul_of_nonneg_right hg (linger_nonneg (sub_pos.mpr hst)))
  far hs ht hst x hx := (hf.far hs ht hst x hx).trans
    (mul_le_mul_of_nonneg_right hw (linger_nonneg (sub_pos.mpr hst)))

theorem congr (hf : Gentle B w g I f) (h : I.EqOn f' f) : Gentle B w g I f' where
  speed t ht := h ht ▸ hf.speed t ht
  grad hs ht hst := h ht ▸ hf.grad hs ht hst
  far hs ht hst := h ht ▸ hf.far hs ht hst

theorem zero : Gentle B 0 0 I 0 where
  speed _ _ := SupLe.zero
  grad _ _ _ _ := by simp
  far _ _ _ _ _ := by simp

theorem add (hf : Gentle B w g I f) (hf' : Gentle B w' g' I f')
    (hd : ∀ t ∈ I, Differentiable ℝ (f t)) (hd' : ∀ t ∈ I, Differentiable ℝ (f' t)) :
    Gentle B (w + w') (g + g') I (f + f') := by
  have both {t} (ht : t ∈ I) {x a b d} (h : ‖fderiv ℝ (f t) x‖ ≤ a * d)
      (h' : ‖fderiv ℝ (f' t) x‖ ≤ b * d) :
      ‖fderiv ℝ ((f + f') t) x‖ ≤ (a + b) * d := by
    rw [Pi.add_apply, fderiv_add (hd _ ht x) (hd' _ ht x), add_mul]
    exact (norm_add_le _ _).trans (add_le_add h h')
  exact ⟨fun _ ht => (hf.speed _ ht).add (hf'.speed _ ht),
    fun hs ht k x => both ht (hf.grad hs ht k x) (hf'.grad hs ht k x),
    fun hs ht k x h => both ht (hf.far hs ht k x h) (hf'.far hs ht k x h)⟩

theorem smul (hf : Gentle B w g I f) (c : ℂ) :
    Gentle B (‖c‖ * w) (‖c‖ * g) I (c • f) := by
  have both {t x a d} (h : ‖fderiv ℝ (f t) x‖ ≤ a * d) :
      ‖fderiv ℝ ((c • f) t) x‖ ≤ ‖c‖ * a * d := by
    rw [Pi.smul_apply, fderiv_const_smul_field, Pi.smul_apply _ (fderiv ℝ _), norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  exact ⟨fun _ ht => (hf.speed _ ht).smul c,
    fun hs ht k x => both (hf.grad hs ht k x), fun hs ht k x h => both (hf.far hs ht k x h)⟩

theorem neg (hf : Gentle B w g I f) : Gentle B w g I (-f) := by
  simpa using hf.smul (-1)

theorem of_bc {L : ℝ} (hL : 0 < L) (hf : ∀ t ∈ I, SpatiallyPeriodic 1 L (f t))
    (hb : ∀ t ∈ I, bcNorm 1 (f t) ≤ w) : Gentle B w w I f := by
  have speed (t) (ht : t ∈ I) : SupLe (f t) w := fun x =>
    (((hf t ht).jetOn hL).everywhere x).norm_le.trans (hb t ht)
  have grad {s t} (ht : t ∈ I) (hlt : s < t) (x) :
      ‖fderiv ℝ (f t) x‖ ≤ w * linger (t - s) := by
    refine le_trans ?_ (le_mul_of_one_le_right (speed _ ht).nonneg
      (linger_one_le (sub_pos.mpr hlt)))
    simpa using ((((hf t ht).jetOn hL).everywhere x).weaken (hb t ht)).fderiv_le
      zero_lt_one le_rfl
  exact ⟨speed, fun _ => grad, fun _ ht hst x _ => grad ht hst x⟩

end Gentle

namespace Env

variable {r : Room} {e e' e'' : Env} {δ δ' : ℝ}

theorem Regular.sol (he : e.Regular r I) (t) (ht : t ∈ I) : Sol (e.w t) :=
  ⟨(he.reg.slice t ht).smooth, he.div t ht⟩

theorem Regular.diff (he : e.Regular r I) (t) (ht : t ∈ I) : Differentiable ℝ (e.w t) :=
  (he.sol t ht).diff

theorem Charged.enlarge (he : e.Charged r B δ w g I) (h : B ⊆ B') :
    e.Charged r B' δ w g I :=
  ⟨he.toRegular, he.toGentle.enlarge h, he.viscosity⟩

theorem Charged.weaken (he : e.Charged r B δ w g I) (hd : δ ≤ δ') (hw : w ≤ w') (hg : g ≤ g') :
    e.Charged r B δ' w' g' I :=
  ⟨he.toRegular, he.toGentle.weaken hw hg, fun t => (he.viscosity t).trans hd⟩

theorem Small.charged (he : e.Small r δ I) (hL : 0 < r.L) :
    e.Charged r B δ (δ / r.V) (δ / r.V) I :=
  ⟨he.toRegular, Gentle.of_bc hL
    (fun t ht => (he.reg.slice t ht).of_le (nat_le_infty 1)) he.w, he.viscosity⟩

theorem ext (hw : e.w = e'.w) (hν : e.ν = e'.ν) : e = e' := by
  cases e; cases e'; cases hw; cases hν; rfl

@[simp] theorem line_zero (e e' : Env) : e.line e' 0 = e :=
  ext (by simp [line, blow]) rfl

theorem line_one (h : e'.ν = e.ν) : e.line e' 1 = e' :=
  ext (by simp [line, blow]) h.symm

theorem Regular.blow {f} (he : e.Regular r I)
    (hf : CxRPer ∞ r.L f I) (hd : ∀ t ∈ I, coordDivergence (f t) = 0) (hL : 0 < r.L) :
    (e.blow f).Regular r I where
  ν := he.ν
  reg := he.reg.add hf hL
  div t ht := ((he.sol t ht).add ⟨(hf.slice t ht).smooth, hd t ht⟩).div

theorem Regular.bias_blow {f} (he : e.Regular r I)
    (hf : CxRPer ∞ r.L f I) (hd : ∀ t ∈ I, coordDivergence (f t) = 0) (hL : 0 < r.L)
    (hg : Gentle B w g I f) : e.Bias r I B w g (e.blow f) :=
  ⟨by simpa [Env.blow] using hg, he.blow hf hd hL, rfl, he⟩

namespace Bias

theorem weaken (h : e.Bias r I B w g e') (hw : w ≤ w') (hg : g ≤ g') :
    e.Bias r I B w' g' e' :=
  ⟨h.toGentle.weaken hw hg, h.regular, h.ν, h.base⟩

theorem enlarge (h : e.Bias r I B w g e') (hB : B ⊆ B') :
    e.Bias r I B' w g e' :=
  ⟨h.toGentle.enlarge hB, h.regular, h.ν, h.base⟩

theorem mono (h : e.Bias r I B w g e') (hi : J ⊆ I) :
    e.Bias r J B w g e' :=
  ⟨h.toGentle.mono hi, h.regular.mono hi, h.ν, h.base.mono hi⟩

theorem refl (he : e.Regular r I) : e.Bias r I B 0 0 e :=
  ⟨by rw [sub_self]; exact Gentle.zero, he, rfl, he⟩

theorem symm (h : e.Bias r I B w g e') : e'.Bias r I B w g e :=
  ⟨by simpa only [neg_sub] using h.toGentle.neg, h.base, h.ν.symm, h.regular⟩

theorem delta (h : e.Bias r I B w g e') (t) (ht : t ∈ I) : Sol ((e'.w - e.w) t) :=
  (h.regular.sol t ht).sub (h.base.sol t ht)

theorem diff (h : e.Bias r I B w g e') (t) (ht : t ∈ I) :
    Differentiable ℝ ((e'.w - e.w) t) :=
  (h.delta t ht).diff

theorem trans (h : e.Bias r I B w g e') (k : e'.Bias r I B w' g' e'') :
    e.Bias r I B (w + w') (g + g') e'' where
  toGentle := by
    rw [← sub_add_sub_cancel e''.w e'.w e.w, add_comm (e''.w - _)]
    exact h.toGentle.add k.toGentle h.diff k.diff
  regular := k.regular
  ν := k.ν.trans h.ν
  base := h.base

theorem rebase (h : e.Bias r I B w g e') (he : e''.Regular r I) (hL : 0 < r.L) :
    e''.Bias r I B w g (e''.blow (e'.w - e.w)) :=
  he.bias_blow (h.regular.reg.sub h.base.reg hL) (fun t ht => (h.delta t ht).div) hL h.toGentle

theorem line (h : e.Bias r I B w g e') (hL : 0 < r.L) (z : ℂ) :
    e.Bias r I B (‖z‖ * w) (‖z‖ * g) (e.line e' z) :=
  h.base.bias_blow ((h.regular.reg.sub h.base.reg hL).smul_time (BRCOn.const z) hL)
    (fun t ht => ((h.delta t ht).smul z).div) hL (h.toGentle.smul z)

end Bias

theorem Bias.relax (h : e.Nudge r I w e') (hw : w ≤ w') : e.Nudge r I w' e' :=
  h.weaken hw hw

theorem Regular.self (h : e.Regular r I) (hw : 0 ≤ w) : e.Nudge r I w e :=
  (Bias.refl h).weaken hw hw

theorem Charged.bias (he : e.Charged r B δ w g I) (h : e.Bias r I B w' g' e') :
    e'.Charged r B δ (w + w') (g + g') I where
  toRegular := h.regular
  toGentle := by simpa using he.toGentle.add h.toGentle he.toRegular.diff h.diff
  viscosity := by unfold ζ; rw [h.ν]; exact he.viscosity

theorem Charged.nudge (he : e.Charged r B δ w g I) (h : e.Nudge r I w' e') :
    e'.Charged r B δ (w + w') (g + w') I :=
  he.bias (h.enlarge (empty_subset _))

end Env

end

/-! ## Viscosity -/

theorem near_of {V δ : ℝ} {ν : ℝ → ℂ} (hν : ContinuousOnR ν univ)
    (h : ∀ t, ‖(V : ℂ) ^ 2 * ν t - 1‖ ≤ δ) (hV : 0 < V) (hδ : δ ≤ 1 / 2) :
    Chamber.Near ν univ (V ^ 2)⁻¹ δ where
  cont := hν
  pos := by positivity
  nonneg := (norm_nonneg _).trans (h 0)
  small := hδ
  close t _ := by
    change ‖ν t - ((V ^ 2)⁻¹ : ℝ)‖ ≤ _
    have hne : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
    have hpos : 0 ≤ (V ^ 2)⁻¹ := by positivity
    have eq : ν t - ((V ^ 2)⁻¹ : ℝ) = (V ^ 2 * ν t - 1) * ((V ^ 2)⁻¹ : ℝ) := by
      push_cast
      field_simp
    rw [eq, norm_mul, Complex.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (h t) hpos

variable {r : Room} {e : Env}

theorem near_of_ζ {δ : ℝ}
    (hn : ContinuousOnR e.ν univ) (h : ∀ t, ‖e.ζ r t‖ ≤ δ)
    (hV : 0 < r.V) (hδ : δ ≤ 1 / 2) :
    Chamber.Near e.ν univ (r.V ^ 2)⁻¹ δ :=
  near_of hn h hV hδ

theorem Env.Small.near {δ I} (he : Env.Small r δ I e) (hV : 0 < r.V) (hδ : δ ≤ 1 / 2) :
    Chamber.Near e.ν I (r.V ^ 2)⁻¹ δ :=
  (near_of_ζ he.ν he.viscosity hV hδ).mono (subset_univ _)

theorem Env.Charged.near {δ B u g I} (he : Env.Charged r B δ u g I e)
    (hV : 0 < r.V) (hδ : δ ≤ 1 / 2) :
    Chamber.Near e.ν I (r.V ^ 2)⁻¹ δ :=
  (near_of_ζ he.ν he.viscosity hV hδ).mono (subset_univ _)

/-! ## Successful evolutions -/

theorem splice_reg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b b' c L : ℝ} {k : ℕ∞ω} {f g : ℝ → V d → E}
    (he : b = b') (hf : CxRPer k L f (Icc a b)) (hg : CxRPer k L g (Icc b' c)) :
    CxRPer k L (splice b f g) (Icc a c) := by
  subst b'
  exact .union_Ico ((hf.mono Ico_subset_Icc_self).congr fun _ ht => ite_eq_left ht.2)
    (hg.congr fun _ ht => ite_eq_right ht.1.not_gt)

variable {ι : Type*}

theorem run_start (r S e F) : run r S e F S.a = F := chamber_initial

theorem probe_start (r S e F f) : probe r S e F f S.a = f := vorts_initial

theorem tested_start [Fintype ι] (r S e) (w : Wire ι) (i) :
    tested r S e w i S.a = w.f i :=
  probe_start ..

namespace Advects

variable {L : ℝ} {ν ν' : ℝ → ℂ} {v v' w w' : ℝ → VF} {I J : Set ℝ} {a b c d t : ℝ}

theorem slice (h : Advects L ν v w I) (ht : t ∈ I) : WellField L (w t) :=
  .of_perX (h.reg.slice t ht) (h.sol t ht)

theorem reg₂ (h : Advects L ν v w I) : CxPer 2 L w I :=
  h.reg.of_le (WithTop.coe_le_coe.mpr le_top)

theorem smooth₂ (h : Advects L ν v w I) : ∀ t ∈ I, ContDiff ℝ 2 (w t) :=
  fun _ ht => (h.reg₂.slice _ ht).smooth

theorem mono (h : Advects L ν v w I) (hJ : J ⊆ I) : Advects L ν v w J :=
  ⟨h.reg.mono hJ, fun _ ht => h.sol _ (hJ ht), h.pde.mono hJ⟩

theorem restrict (h : Advects L ν v w (Icc a b)) (hc : a ≤ c) (hd : d ≤ b) :
    Advects L ν v w (Icc c d) :=
  h.mono (Icc_subset_Icc hc hd)

theorem congr (h : Advects L ν v w I)
    (hν : EqOn ν' ν I) (hv : EqOn v' v I) (hw : EqOn w' w I) :
    Advects L ν' v' w' I :=
  ⟨h.reg.congr hw, fun _ ht => hw ht ▸ h.sol _ ht,
    h.pde.congr hν hv (fun _ _ => rfl) hw⟩

theorem congr_Ico (h : Advects L ν v w (Icc a b)) (hν : EqOn ν' ν (Ico a b))
    (hv : EqOn v' v (Ico a b)) (hw : EqOn w' w (Icc a b)) :
    Advects L ν' v' w' (Icc a b) :=
  ⟨h.reg.congr hw, fun _ ht => hw ht ▸ h.sol _ ht,
    h.pde.congr_Ico hν hv (fun _ _ => rfl) hw⟩

end Advects

/-- Chamber solved through time `t` (with datum `F`). Includes the
conditions on the drifts and viscosity; no quantitative bounds. -/
structure RunPrefix (r : Room) (S : MotionSchedule) (e : Env) (F : VF) (t : ℝ) : Prop
    extends Advects r.L e.ν (wind r S e F) (run r S e F) (Icc S.a t) where
  L : 0 < r.L
  time : t ∈ S.I
  H : CxRPer ∞ r.L S.H (Icc S.a t)
  div_H : ∀ s ∈ Icc S.a t, coordDivergence (S.H s) = 0
  env : Env.Regular r e (Icc S.a t)
  visc : Chamber.Visc e.ν univ

/-- Successful chamber evolution of an array through a block without cuts. -/
structure ArrayRun [Fintype ι] (r : Room) (S : MotionSchedule) (e : Env) (w : Wire ι) (M : ℝ) : Prop
    extends RunPrefix r S e w.total S.b where
  bound : ∀ t ∈ S.I, SupLe (run r S e w.total t) M
  exit_well (i) : WellField r.L (tested r S e w i S.b)
  exit_jet (i) : JetBoundOn 1 1 1 (tested r S e w i S.b) univ M

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
