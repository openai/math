module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllKerrBLAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Fatou
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Maximum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interior estimates for the Schwarzschild operators

Application of elliptic Schauder. For time-independent fields we
correct the principal symbol by a pure time-time derivative. We
also prepare for the end estimate: dilating to unit scale there
gives coefficients tending to the flat ones, with smooth bounds.

The second half proves an estimate for values on the asymptotic
end (`EndData.decay`), using a vector-valued barrier argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Chart Engine Ell.Reg Filter Ultra

namespace Engine
open SmoothBranching.Extensions

section
variable {k : Rank} {α : ℝ} {m : ℕ}

section
variable {𝕜 : Type} [RCLike 𝕜]
  {x : Hy (V 4)}
  {g : Hy (V 4 → Reduced.Mx (Fin 4) 𝕜)} {G : Reduced.Mx (Fin 4) 𝕜}

private theorem LC_bounds (k : Rank) (ha : 0 < α) (hG : G.det ≠ 0)
    (hx : Halo G (g x)) (hg : HAt α (m+2) x g) :
    ∃ T : JetTwo (Reduced.Mx (Fin 4) 𝕜), T.1 = G ∧
      Near (𝓝 (LC k T)) (LC k (jetTwo g x)) ∧
      HAt α m x (fun y => LC k (jetTwo g y)) := by
  have h : HAt α m x (jetTwo g) := hg.state
  obtain ⟨T,hT⟩ : ∃ T : JetTwo (Reduced.Mx (Fin 4) 𝕜), Near (𝓝 T) (jetTwo g x) :=
    ⟨_, near_st (h.val _ (Halo.refl _))⟩
  have ht := hT.map continuous_fst.continuousAt
  have eq : T.1 = G :=
    tendsto_nhds_unique ht.tendsto ((halo_std ..).mp hx).tendsto
  have hd := analytic_LC k (g := T) (eq ▸ hG)
  refine ⟨T, eq, hT.map hd.continuousAt, h.postcomp_near (hd.of_le le_top) fun y hy => ?_⟩
  exact (halo_std ..).mp (((halo_std ..).mpr hT).trans (h.halo ha (Halo.refl _) hy hy))

private theorem boost_of_test [RegTheory] {C : Hy ℝ} {u f : Hy (V 4 → k.Ten 𝕜)}
    (ha : α ∈ Set.Ioo 0 1) (hG : G.det ≠ 0)
    (hx : Halo G (g x)) (hg : HAt α (m+2) x g)
    (hf : HC α m (Halo x) f C)
    (hu : ∃ D : Hy ℝ, HC α 2 (Halo x) u D)
    (hv : ∀ y : Hy (V 4), Halo x y → ‖u y‖ ≲ C)
    (he : ∀ y : Hy (V 4), Halo x y → Ev (L k g u y = f y))
    (N : Bulk 4 (k.Ten 𝕜) (k.Ten 𝕜)) {P : Mat 4 4} (hp : SPD P)
    (hP : ∀ H, Reduced.tr G⁻¹ H + N (0,0,H) = Reduced.tr P H)
    (hn : ∀ y : Hy (V 4), Halo x y → Ev (N (state u y) = 0)) :
    HC α (m+2) (Halo x) u C := by
  obtain ⟨T, eq, hT, hL⟩ := LC_bounds k ha.1 hG hx hg
  have test : BulkTest P (Reg.principal (LC k T + N)) := by
    intro H _ h
    change LC k T (0,0,H) + N (0,0,H) = 0 at h
    rw [LC_top, eq, hP] at h
    exact h
  refine schauder ha (test.stable hp ha) ?_
    (hL.add (HC.const (Bound.const ‖N‖))) hf hu hv ?_
  · exact (halo_std ..).mpr ((principalL.continuous.tendsto _).comp
      (hT.tendsto.add_const N))
  · intro y hy
    filter_upwards [he y hy, hn y hy] with i e n
    rw [add_apply, n, add_zero]
    exact e

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem trace_change_time {S T : Mat 4 4}
    (h : ∀ i j, i ≠ 0 ∨ j ≠ 0 → S i j = T i j) (H : Hess 4 E) :
    Reduced.tr T H + (S 0 0 - T 0 0) • H 0 0 = Reduced.tr S H := by
  rw [add_comm, ← eq_sub_iff_add_eq]
  symm
  simp only [Reduced.tr, ← Finset.sum_sub_distrib, ← sub_smul]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · intro j _ hj
    rw [h 0 j (.inr hj), sub_self, zero_smul]
  · simp
  · intro i _ hi
    apply Finset.sum_eq_zero; intro j _
    rw [h i j (.inl hi), sub_self, zero_smul]
  · simp

lemma stationary_hessian {u : V 4 → E} {x : V 4} (hu : ContDiffAt ℝ 2 u x)
    (h : StationaryAt u x) : hess u x 0 0 = 0 := by
  rw [← dir₂_single hu]
  simp [dir₂, ← dt_eq, ← shiftT_eq_add_smul, h _]

end

variable [RegTheory] {C : Hy ℝ}

theorem wick_boost [ChartTheory] {x : V 4} {u f : Hy (V 4 → k.C)} (hx : x ∈ wickDom)
    (ha : α ∈ Set.Ioo 0 1)
    (hf : HC α m (Halo x) f C)
    (hu : ∃ D : Hy ℝ, HC α 2 (Halo x) u D)
    (hv : ∀ y : Hy (V 4), Halo x y → ‖u y‖ ≲ C)
    (he : ∀ y : Hy (V 4), Halo x y → Ev (L k (model 0).2 u y = f y)) :
    HC α (m+2) (Halo x) u C := by
  let T := (model 0).2 x
  have hp : Positive (T⁻¹) := (wick_pos hx).inv
  refine boost_of_test ha (wick_nonzero (by norm_num) hx) (.refl _)
    (hAt_of_cd (Set.Ioo_subset_Icc_self ha) ((wick_cd (by norm_num) hx).of_le le_top))
    hf hu hv he 0 ((spd_iff _).mpr hp.posDef) ?_ (fun _ _ => .of_forall rfl)
  intro H
  rw [zero_apply, add_zero]
  nth_rw 1 [← hp.cast_re]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _).symm

end

/-! ## Standard limit helpers -/

/-- Convergence of an ultrapower quantity to a standard one. -/
abbrev Lim {E : Type} [PseudoMetricSpace E] (x : Hy E) (a : E) :=
  Near (𝓝 a) x

section
variable {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F] {x z : Hy E} {y : Hy F}
  {a : E} {b : F}

lemma Lim.const (a : E) : Lim a a := tendsto_const_nhds

lemma Lim.halo (h : Lim x a) : Halo a x :=
  (halo_std ..).mpr h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Halo.lim (h : Halo a x) : Lim x a :=
  (halo_std ..).mp h

protected lemma Lim.trans (h : Lim x a) (e : Halo x z) : Lim z a :=
  (h.halo.trans e).lim

lemma Lim.congr (h : Lim x a) (e : Ev (x = z)) : Lim z a :=
  h.tendsto.congr' e

lemma Lim.unique [T2Space E] (h : Lim x a) {a' : E} (h' : Lim x a') : a = a' :=
  tendsto_nhds_unique h h'

lemma Lim.prod (h : Lim x a) (g : Lim y b) : Lim (x,y) (a,b) :=
  h.tendsto.prodMk_nhds g

lemma Lim.map {f : E → F} (h : Lim x a) (hf : ContinuousAt f a) : Lim (f x) (f a) :=
  hf.tendsto.comp h

lemma Lim.dist (h : Lim x a) {a' : E} (g : Lim z a') : Lim (dist x z) (dist a a') :=
  h.tendsto.dist g.tendsto

end

lemma Lim.map₂ {A B C : Type} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [PseudoMetricSpace C] {x : Hy A} {y : Hy B} {a : A} {b : B}
    (hx : Lim x a) (hy : Lim y b) {f : A → B → C} (hf : ContinuousAt (Function.uncurry f) (a,b)) :
    Lim (f x y) (f a b) := (hx.prod hy).map hf

namespace Lim
open scoped Ultra.Grow

section

variable {E : Type} [NormedAddCommGroup E]
  {x y : Hy E} {a b : E}

lemma norm (h : Lim x a) : Lim ‖x‖ ‖a‖ := h.tendsto.norm

lemma add (h : Lim x a) (g : Lim y b) : Lim (x+y) (a+b) := h.tendsto.add g.tendsto

lemma sub (h : Lim x a) (g : Lim y b) : Lim (x-y) (a-b) := h.tendsto.sub g.tendsto

lemma smul [NormedSpace ℝ E] {c : Hy ℝ} {d : ℝ} (hc : Lim c d) (h : Lim x a) :
    Lim (c • x) (d • a) := hc.tendsto.smul h.tendsto

lemma bound (h : Lim x a) : ‖x‖ ≲ 1 :=
  h.halo.bnd (.const _)

lemma tiny (h : Lim x 0) : ‖x‖ ≺ 1 := by
  simpa only [Halo, dist_zero_right] using h.halo

lemma of_tiny (h : ‖x‖ ≺ 1) : Lim x 0 :=
  (show Halo 0 x by simpa only [Halo, dist_zero_right] using h).lim

lemma of_bound [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ a, Lim x a :=
  ⟨_, near_st h⟩

end

variable {x y : Hy ℝ} {a b : ℝ}

lemma le (h : Lim x a) (g : Lim y b) (hxy : Ev (x ≤ y)) : a ≤ b :=
  le_of_tendsto_of_tendsto h g hxy

lemma lt (h : Lim x a) (g : Lim y b) (hxy : a < b) : Ev (x < y) :=
  h.tendsto.eventually_lt g.tendsto hxy

lemma mul (h : Lim x a) (g : Lim y b) : Lim (x*y) (a*b) := h.tendsto.mul g.tendsto

lemma abs (h : Lim x a) : Lim |x| |a| := h.norm

lemma inv (h : Lim x a) (ha : a ≠ 0) : Lim x⁻¹ a⁻¹ := h.tendsto.inv₀ ha

lemma pow (h : Lim x a) (n : ℕ) : Lim (x^n) (a^n) := h.tendsto.pow n

lemma rpow (h : Lim x a) (p : ℝ) (hp : a ≠ 0 ∨ 0 ≤ p) : Lim (x^p) (a^p) :=
  h.tendsto.rpow_const hp

lemma bnd (h : Lim x a) : x ≲ 1 := (abs_same _).2.trans h.bound

lemma lit (h : Lim x 0) : x ≺ 1 := (abs_same _).2.trans_strict h.tiny

lemma of_bnd (h : x ≲ 1) : ∃ a, Lim x a := of_bound h.abs

lemma of_lit (h : x ≺ 1) : Lim x 0 := of_tiny ((abs_same _).1.trans_strict h)

lemma lower (h : Lim x a) (ha : a ≠ 0) : 1 ≲ x := by
  have hi := (h.inv ha).bnd
  have : Ev (x ≠ 0) := h.ev (eventually_ne_nhds ha)
  ugrow [hi, this]

end Lim

lemma norm_le_time_srad (x : V 4) : ‖x‖ ≤ max |x 0| (srad x) := by
  nth_rw 1 [← tx_sp x]
  rw [norm_tx]
  exact max_le_max le_rfl (norm_le_rad _)

lemma Lim.srad {x : Hy (V 4)} {a : V 4} (h : Lim x a) : Lim (srad x) (srad a) :=
  h.map continuous_srad.continuousAt

lemma Lim.zoom {x y : Hy (V 4)} {r : Hy ℝ} {a : V 4}
    (h : Lim x a) (hr : r ≲ 1) (hy : Halo 0 y) :
    Lim (Reg.zoom x r y) a := by
  obtain ⟨_,hr⟩ := Lim.of_bnd hr
  simpa [Reg.zoom] using h.add (hr.smul hy.lim)

lemma Lim.zoom_tiny {x y : Hy (V 4)} {r : Hy ℝ} {a : V 4}
    (h : Lim x a) (hr : r ≺ 1) (hy : ‖y‖ ≲ 1) :
    Lim (Reg.zoom x r y) a := by
  obtain ⟨_,hy⟩ := Lim.of_bound hy
  simpa [Reg.zoom] using h.add ((Lim.of_lit hr).smul hy)

/-! ## Dilated background -/

def reset (x : V 4) := shiftT (-x 0) x

lemma reset_time (x : V 4) : reset x 0 = 0 := by simp [reset, shiftT]

lemma reset_srad (x : V 4) : srad (reset x) = srad x := srad_shiftT ..

def direction (x : V 4) : V 4 :=
  (srad x)⁻¹ • reset x

lemma direction_time (x : V 4) : direction x 0 = 0 := by simp [direction, reset_time]

lemma direction_srad {x} (hx : 0 < srad x) : srad (direction x) = 1 := by
  rw [direction, srad_smul, reset_srad, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']

lemma direction_lim {x : Hy (V 4)} (hx : Ev (0 < srad x)) :
    ∃ n : V 4, Lim (direction x) n ∧ srad n = 1 := by
  have hb : ‖direction x‖ ≲ 1 := by
    apply Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [hx] with i h
    simpa [direction_time, direction_srad h] using norm_le_time_srad (direction x)
  obtain ⟨n,hn⟩ := Lim.of_bound hb
  exact ⟨n,hn,(hn.srad.congr (hx.mono direction_srad)).unique (.const 1)⟩

lemma scale_direction {x} (hx : 0 < srad x) (y) :
    srad x • (direction x + y) = shiftT (-x 0) (zoom x (srad x) y) := by
  rw [direction, smul_add, smul_inv_smul₀ hx.ne', reset, shiftT_eq_add_smul, shiftT_eq_add_smul,
    zoom, add_right_comm]

def dilated (x : V 4) : V 4 → Mat 4 4 :=
  fun y => Kerr.bl 0 (zoom x (srad x) y)

/-- Differentiably bounded error at positive reciprocal radius. -/
private lemma dilated_error [Kerr.BLTheory] [Kerr.BLExtraTheory] {x : Hy (V 4)}
    (hx : Near atTop (srad x)) {α : ℝ} (ha : α ∈ Set.Icc 0 1) (m : ℕ) :
    HC α m (Halo 0) (fun y => dilated x y - eta 4) (srad x)⁻¹ := by
  have hp : Ev (0 < srad x) := hx.ev (eventually_gt_atTop _)
  obtain ⟨n,hn,eq⟩ := direction_lim hp
  have hi : Lim (srad x)⁻¹ 0 := hx.map tendsto_inv_atTop_zero
  obtain ⟨f,hf⟩ := Kerr.normalised
  have hl : 2 * |(0:ℝ)| < srad n := by simp [eq]
  have h0 : |(0:ℝ)| < 1 := by norm_num
  have hdir (y : Hy (V 4)) (hy : Halo 0 y) : Lim (direction x + y) n := by
    simpa using hn.add hy.lim
  have hf' : HAt α m 0 (fun y => f (0,(srad x)⁻¹,direction x + y)) :=
    ((HC.const (Bound.const ‖(0:ℝ)‖)).prodMk
      ((HC.const hi.bound).prodMk ((HC.const hn.bound).add (HC.id ha fun _ h => h.lim.bound)))).postcomp_near
        ((hf 0 0 n h0 hl).1.of_le le_top)
        fun y hy => (Lim.const _).prod (hi.prod (hdir y hy))
  refine (hf'.const_smul (Bound.refl _)).of_mul_one.congrHalo fun y hy => ?_
  filter_upwards [hp, ((Lim.const 2).mul hi.abs).lt (hdir y hy).srad hl] with i h h'
  have e := (hf _ _ _ h0 h').2 (inv_pos.mpr h)
  rw [inv_inv, scale_direction h y, (Kerr.toric_bl 0 _).time _] at e
  rw [dilated, e, add_sub_cancel_left]

lemma eta_inv_four : (eta 4)⁻¹ = eta 4 := by
  apply Matrix.inv_eq_left_inv
  rw [eta, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext i
  split <;> norm_num

lemma static_eta : Static (eta 4) := by
  constructor
  · rw [eta, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> norm_num
  · refine ⟨1,spd_one 4, fun i j h => ?_⟩
    rw [eta_inv_four, eta, Matrix.diagonal_apply, Matrix.one_apply]
    split
    · subst j; have : i ≠ 0 := h.elim id id
      simp [this, Fin.val_eq_zero_iff]
    · rfl

lemma static_bl [Kerr.BLTheory] {x} (hx : 2 < srad x) : Static (Kerr.bl 0 x) := by
  have m := Kerr.metric_bl (show |(0:ℝ)| < 1 by norm_num) (by simpa using hx)
  refine ⟨m.det_ne, (riem x)⁻¹, (spd_iff _).mpr (riem_pos hx).inv, fun i j h => ?_⟩
  rw [riem_inv_eq hx, ite_eq_right]
  exact fun ⟨a,b⟩ => h.elim (· a) (· b)

section
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] {x : Hy (V 4)}

lemma dilated_hAt (hx : Near atTop (srad x)) {α : ℝ} (ha : α ∈ Set.Icc 0 1) (m : ℕ) :
    HAt α m 0 (dilated x) := by
  have hi : Lim (srad x)⁻¹ 0 := hx.map tendsto_inv_atTop_zero
  exact (((dilated_error hx ha m).mono hi.bnd).add
    (HC.const (.const ‖eta 4‖))).congrHalo (fun _ _ => .of_forall (sub_add_cancel _ _))

lemma dilated_flat (hx : Near atTop (srad x)) :
    Lim (jetTwo (dilated x) 0) (eta 4, 0, 0) := by
  have hi : Lim (srad x)⁻¹ 0 := hx.map tendsto_inv_atTop_zero
  have ha : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let v : Hy (V 4 → Mat 4 4) := fun y => dilated x y - eta 4
  have hb : Lim (jetTwo v 0) 0 :=
    Lim.of_tiny (((dilated_error hx ha (0+2)).state.val 0 (Halo.refl _)).trans_strict hi.lit)
  have h := hb.add (Lim.const (eta 4,0,0))
  rw [zero_add] at h
  apply h.congr
  filter_upwards [(dilated_hAt hx ha 2).cd 0 (Halo.refl _)] with i hd
  change jetTwo (dilated x - fun _ => eta 4) 0 + _ = _
  rw [jetTwo_sub hd contDiffAt_const, jetTwo_const, sub_add_cancel]

end

lemma center_cases (x : Hy (V 4)) (hx : Ev (x 0 = 0)) :
    Near atTop (srad x) ∨ ∃ a : V 4, Lim x a := by
  rw [or_iff_not_imp_left, near_atTop]
  intro h
  obtain ⟨r,hr⟩ := not_forall.mp h
  have hb : Ev (‖x‖ ≤ r) := by
    filter_upwards [hx,ev_not.mpr hr] with i h hr
    exact (norm_le_time_srad _).trans (by
      rw [h,abs_zero,max_eq_right (srad_nonneg _)]
      exact (lt_of_not_ge hr).le)
  exact ⟨_, near_st_of_le hb⟩

private def timeSlot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Bulk 4 E E :=
  (ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.proj 0).comp
    ((.snd .. : _ →L[ℝ] Hess 4 E).comp (.snd ..)))

theorem interior_theory [RegTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory] :
    InteriorTheory where
  static_bl := static_bl
  boost := by
    intro k m α x C G g u f ha hG hx hg hf hu hv hs he
    obtain ⟨nd,P,hp,h⟩ := hG
    refine boost_of_test ha nd hx hg hf hu hv he
      ((P 0 0 - G⁻¹ 0 0) • timeSlot k.R) hp (fun H => trace_change_time h H) ?_
    intro y hy
    obtain ⟨D, hd⟩ := hu
    filter_upwards [hd.cd y hy, hs y hy] with i hd hs
    change (_:ℝ) • hess u y 0 0 = _
    rw [stationary_hessian hd hs, smul_zero]
  far_bg := by
    intro m x α hα hx
    have ha := Set.Ioo_subset_Icc_self hα
    rcases center_cases (reset x) (.of_forall (reset_time _)) with h | ⟨a,h⟩
    · simp only [reset_srad] at h
      refine ⟨dilated_hAt h ha m, _, static_eta, ?_⟩
      have hd : Lim (dilated x 0) (eta 4) :=
        (dilated_flat h).map continuous_fst.continuousAt
      simpa [dilated, zoom] using hd.halo
    have hr : Lim (srad x) (srad a) := by simpa only [reset_srad] using h.srad
    have h3 := (Lim.const 3).le hr hx
    have h2 : 2 < srad a := lt_of_lt_of_le (by norm_num) h3
    have hd := (Kerr.metric_bl (show |(0:ℝ)| < 1 by norm_num) (by simpa using h2)).contDiffAt
    refine ⟨?_, _, static_bl h2, Lim.halo ((h.map hd.continuousAt).congr
      (.of_forall ((Kerr.toric_bl 0 _).time _)))⟩
    have hb : HAt α m a (Kerr.bl 0) :=
      hAt_of_cd ha (hd.of_le le_top)
    refine (hb.comp_zoom (U := Halo 0) (reset x) ha.1 hr.bnd
      (fun _ hy => (h.zoom hr.bnd hy).halo)).congrHalo fun y _ => .of_forall ?_
    intro i
    rw [zoom, reset, shiftT_eq_add_smul, add_right_comm, ← shiftT_eq_add_smul]
    exact (Kerr.toric_bl 0 _).time _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Engine.interior_theory

/-! ## A maximum test

Use a fixed Euclidean norm on the finite-dimensional fibres. At
a point of contact with a smooth upper barrier, test the Hessian in
two ways: against the supporting plane, and by squaring, to control
the first derivatives. The latter will allow us to handle first
order coupling terms, even right near a truncation boundary where
we lack interior estimates at a fixed scale.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
structure Fibre where
  size : E → ℝ
  inner : E →L[ℝ] E →L[ℝ] ℝ
  symm (x y) : inner x y = inner y x
  cauchy (x y) : inner x y ≤ size x * size y
  self (x) : inner x x = size x ^ 2
  cont : Continuous size
  size_smul (x) {r : ℝ} : 0 ≤ r → size (r • x) = r * size x
  nn (x) : 0 ≤ size x
  pos {x} : x ≠ 0 → 0 < size x

private def fibreOf {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : E ≃L[ℝ] H) : Fibre E where
  size x := ‖e x‖
  inner := (innerSL ℝ).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap
  symm _ _ := real_inner_comm _ _
  cauchy _ _ := real_inner_le_norm _ _
  self _ := real_inner_self_eq_norm_sq _
  cont := e.continuous.norm
  size_smul _ _ h := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
  nn _ := norm_nonneg _
  pos h := norm_pos_iff.mpr (by simpa only [map_zero] using e.injective.ne h)

variable (E) in
private def fibre [FiniteDimensional ℝ E] : Fibre E :=
  fibreOf (H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace, Fintype.card_fin])).toContinuousLinearEquiv

variable (B : E →L[ℝ] E →L[ℝ] ℝ) {u : V 4 → E} {x : V 4} {S : Mat 4 4}

private def energy (A : Mat 4 4) (d : Grad 4 E) : ℝ :=
  ∑ i, ∑ j, A i j • B (d i) (d j)

private lemma trLap_quad (hs : ∀ v w, B v w = B w v)
    (hu : ContDiffAt ℝ 2 u x) :
    trLap S (fun y => B (u y) (u y)) x =
      2 * (energy B S (grad u x) + B (u x) (trLap S u x)) := by
  have h (i j : Fin 4) : hess (fun y => B (u y) (u y)) x i j =
      2 * (B (grad u x i) (grad u x j) + B (u x) (hess u x i j)) := by
    have h : pd j (fun y => B (u y) (u y)) =ᶠ[𝓝 x] fun y => 2 * B (u y) (pd j u y) := by
      filter_upwards [hu.eventually (by simp)] with y hy
      have hd := hy.differentiableAt (by simp)
      rw [pd_clm_apply (f := fun y => B (u y)) (B.differentiableAt.comp _ hd) hd, pd_clm_comp _ hd,
        hs (pd j u y), two_mul]
    have hd := hu.differentiableAt (by simp)
    rw [hess, h.pd_eq, pd_const_mul,
      pd_clm_apply (f := fun y => B (u y)) (B.differentiableAt.comp _ hd)
        ((hu.pd (m := 1) j le_rfl).differentiableAt (by simp)), pd_clm_comp _ hd]
    rfl
  simp only [trLap, h, energy, map_sum, map_smul, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [← smul_add, smul_eq_mul, smul_eq_mul, mul_left_comm]

private lemma lap_mono (hs : SPD S) {u v : V 4 → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (e : u x = v x) (h : ∀ᶠ y in 𝓝 x, u y ≤ v y) :
    trLap S u x ≤ trLap S v x := by
  rw [← sub_nonpos, ← trLap_sub S hu hv]
  apply trLap_nonpos hs (hu.sub hv)
  exact h.mono fun y hy => by simpa [e] using sub_nonpos.mpr hy

namespace Fibre

variable (F : Fibre E)

private structure Contact (A : Mat 4 4) (a : E) (d : Grad 4 E) (t : E)
    (b : ℝ) (g : Grad 4 ℝ) (s : ℝ) : Prop where
  touch : F.size a = b
  plane : F.inner a t ≤ F.size a * s
  quad : energy F.inner A d + F.inner a t ≤ energy (.mul ℝ ℝ) A g + b * s

private lemma test {v : V 4 → ℝ} (hs : SPD S)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (e : F.size (u x) = v x) (h : ∀ᶠ y in 𝓝 x, F.size (u y) ≤ v y) :
    F.Contact S (u x) (grad u x) (trLap S u x) (v x) (grad v x) (trLap S v x) := by
  refine ⟨e, ?_, ?_⟩
  · rw [← trLap_map _ _ hu, ← smul_eq_mul, ← trLap_smul]
    refine lap_mono hs ((F.inner _).contDiff.contDiffAt.comp _ hu) (hv.const_smul (F.size (u x))) ?_ ?_
    · rw [Function.comp_apply, F.self, sq, Pi.smul_apply, smul_eq_mul, e]
    · exact h.mono fun y hy => (F.cauchy _ _).trans (mul_le_mul_of_nonneg_left hy (F.nn _))
  · apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
    change _ ≤ 2 * (_ + ContinuousLinearMap.mul ℝ ℝ (v x) (trLap S v x))
    rw [← trLap_quad _ F.symm hu, ← trLap_quad _ mul_comm hv]
    refine lap_mono hs (((F.inner.contDiff.contDiffAt.comp _ hu).clm_apply hu)) (hv.mul hv) ?_ ?_
    · rw [F.self, sq, e]; rfl
    · filter_upwards [h] with y hy
      rw [F.self]
      exact (pow_le_pow_left₀ (F.nn _) hy 2).trans (sq (v y)).le

private lemma size_zero : F.size 0 = 0 := by simpa using F.size_smul 0 le_rfl

private lemma energy_pos {d : Grad 4 E} (hd : d ≠ 0) : 0 < energy F.inner 1 d := by
  simp only [energy, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, F.self]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos (F.pos hi) _⟩

private lemma energy_lim {A : Hy (Mat 4 4)} {d : Hy (Grad 4 E)} {d₀ : Grad 4 E}
    (ha : Lim A S) (hd : Lim d d₀) :
    Lim (energy B A d) (energy B S d₀) :=
  ha.map₂ hd (f := energy B) (by
    unfold Function.uncurry energy
    fun_prop)

private lemma contact_lim {A : Hy (Mat 4 4)} {a t : Hy E} {d : Hy (Grad 4 E)}
    {b s : Hy ℝ} {g : Hy (Grad 4 ℝ)} {a₀ t₀ : E} {d₀ : Grad 4 E} {b₀ s₀ : ℝ} {g₀ : Grad 4 ℝ}
    (hA : Lim A S) (ha : Lim a a₀) (hd : Lim d d₀) (ht : Lim t t₀)
    (hb : Lim b b₀) (hg : Lim g g₀) (hs : Lim s s₀)
    (h : Ev (F.Contact A a d t b g s)) :
    F.Contact S a₀ d₀ t₀ b₀ g₀ s₀ := by
  have hv := ha.map F.cont.continuousAt
  have hi := (ha.prod ht).map (f := fun p => F.inner p.1 p.2) (by fun_prop)
  exact ⟨(hv.congr (h.mono Contact.touch)).unique hb, hi.le (hv.mul hs) (h.mono Contact.plane),
    ((energy_lim F.inner hA hd).add hi).le ((energy_lim _ hA hg).add (hb.mul hs)) (h.mono Contact.quad)⟩

private lemma scaled_contact {v : V 4 → ℝ} (hs : SPD S)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (e : F.size (u x) = v x) (h : ∀ᶠ y in 𝓝 x, F.size (u y) ≤ v y) {r : ℝ} (hr : 0 ≤ r) :
    F.Contact S (r • u x) (r • grad u x) (r • trLap S u x)
      (r * v x) (r • grad v x) (r * trLap S v x) := by
  have e' : F.size ((r • u) x) = (r • v) x := by rw [Pi.smul_apply, F.size_smul _ hr, e]; rfl
  have t := F.test (u := r • u) (v := r • v) hs (hu.const_smul r) (hv.const_smul r) e'
    (h.mono fun y hy => by rw [Pi.smul_apply, F.size_smul _ hr]; exact mul_le_mul_of_nonneg_left hy hr)
  rw [trLap_smul, trLap_smul, show grad (r • u) x = _ from funext fun _ => pd_const_smul _,
    show grad (r • v) x = _ from funext fun _ => pd_const_smul _] at t
  exact t

variable [ProperSpace E]

/- Limiting zero-source argument at a point of contact with
a strictly superharmonic barrier. The coefficient matrix tends to
the identity. Normalize for bounded first derivatives; then the
trace of the Hessian is infinitesimal by hypothesis (in application,
by the equation). Normalizing factor must be infinitesimal, or
the supporting plane test contradicts superharmonicity. But then
in the squared test we have a unit gradient of the normalized
field against an infinitesimal barrier, contradiction again. -/

private lemma no_touch {A : Hy (Mat 4 4)} {u : Hy (V 4 → E)} {v : Hy (V 4 → ℝ)}
    {a : E} {b s : ℝ} {g : Grad 4 ℝ}
    (h : Ev (SPD A ∧ ContDiffAt ℝ 2 u 0 ∧ ContDiffAt ℝ 2 v 0 ∧
      F.size (u 0) = v 0 ∧ ∀ᶠ y in 𝓝 0, F.size (u y) ≤ v y))
    (hA : Lim A 1) (ha : Lim (u 0) a) (hb : Lim (v 0) b) (pos : 0 < b)
    (hg : Lim (grad v 0) g) (hs : Lim (trLap A v 0) s) (neg : s < 0)
    (ht : ∀ (r : Hy ℝ) (c : ℝ) (d : Grad 4 E), Lim r c → Lim (r • grad u 0) d →
      Lim (r • trLap A u 0) 0) :
    False := by
  let r : Hy ℝ := (1 + ‖grad u 0‖)⁻¹
  have hr : Ev (0 ≤ r) := .of_forall (by intro i; unfold r; positivity)
  have eq : Ev (r + ‖r • grad u 0‖ = 1) := by
    filter_upwards [hr] with i hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, ← mul_one_add]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨c,hc⟩ := Lim.of_bnd (Bound.of_le hr (show Ev (r ≤ 1) from
    eq.mono fun e => e ▸ le_add_of_nonneg_right (norm_nonneg _)))
  have hb' : ‖r • grad u 0‖ ≲ 1 := by
    apply Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [hr,eq] with i hi he
    exact (le_add_of_nonneg_left hi).trans he.le
  obtain ⟨d,hd⟩ := Lim.of_bound hb'
  have tc := F.contact_lim hA (hc.smul ha) hd (ht _ _ _ hc hd)
    (hc.mul hb) (hc.smul hg) (hc.mul hs) (by
      filter_upwards [h,hr] with i hi hr
      exact F.scaled_contact hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2 hr)
  rcases ((Lim.const 0).le hc hr).eq_or_lt with rfl | hc'
  · have eqd := ((hc.add hd.norm).congr eq).unique (Lim.const _)
    have hpos := F.energy_pos (show d ≠ 0 by intro h; simp [h] at eqd)
    apply not_le_of_gt hpos
    simpa [energy] using tc.quad
  · have ht := tc.plane
    rw [map_zero, tc.touch] at ht
    exact (mul_neg_of_pos_of_neg (mul_pos hc' pos) (mul_neg_of_pos_of_neg hc' neg)).not_ge ht

end Fibre

end

/-! ## Radial barrier for the end -/

section
private def radialPower (q : ℝ) : V 4 → ℝ := fun x => srad x ^ q

variable {x : V 4}

private lemma radialPower_cd (q) (hx : 0 < srad x) :
    ContDiffAt ℝ 2 (radialPower q) x :=
  (contDiffAt_srad hx).rpow contDiffAt_const hx.ne'

private lemma radialPower_pd (q) (hx : 0 < srad x) (i : Fin 3) :
    pd i.succ (radialPower q) x = q * (radialPower (q-1-1) x * x i.succ) := by
  have h := ((contDiffAt_srad (k:=1) hx).differentiableAt (by simp)).hasFDerivAt
  unfold radialPower
  rw [pd, (h.rpow_const (p := q) (.inl hx.ne')).fderiv,
    smul_apply, smul_eq_mul, ← pd, pd_srad hx, dr, tx_succ,
    Pi.smul_apply, smul_eq_mul, Real.rpow_sub_one hx.ne' (q-1)]
  rw [mul_assoc, div_eq_mul_inv, mul_assoc]; rfl

private lemma flat_radial_lap (q) (hx : srad x = 1) :
    trLap 1 (radialPower q) x = q * (q+1) := by
  have hp : 0 < srad x := hx.symm ▸ zero_lt_one
  have h (i : Fin 3) : hess (radialPower q) x i.succ i.succ =
      q * ((q-1-1) * x i.succ ^ 2 + 1) := by
    have e : pd i.succ (radialPower q) =ᶠ[𝓝 x] fun y => q * (radialPower (q-1-1) y * y i.succ) :=
      (continuous_srad.continuousAt.eventually (lt_mem_nhds hp)).mono
        fun _ hy => radialPower_pd q hy i
    rw [hess, e.pd_eq, pd_const_mul,
      pd_fun_mul ((radialPower_cd _ hp).differentiableAt (by simp))
        (differentiableAt_apply ..), radialPower_pd _ hp, pd_proj, ite_eq_left rfl]
    simp only [radialPower, hx, Real.one_rpow, one_mul, sq, mul_assoc]
  have hs : StationaryAt (radialPower q) x := fun _ => by rw [radialPower, srad_shiftT]; rfl
  rw [trLap_one, Fin.sum_univ_succ, stationary_hessian (radialPower_cd _ hp) hs, zero_add]
  simp only [h, ← Finset.mul_sum, Finset.sum_add_distrib]
  have r : ∑ i : Fin 3, x i.succ ^ 2 = srad x ^ 2 := by rw [Fin.sum_univ_three, srad_sq]; rfl
  rw [r,hx,Fin.sum_univ_three]
  ring

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma jetTwo_translate (u : V 4 → E) (x z : V 4) :
    jetTwo (fun y => u (x+y)) z = jetTwo u (x+z) := by
  simpa [Reduced.scale] using jetTwo_zoom u x 1 z

variable {x : Hy (V 4)} {u : Hy (V 4 → E)} {s : JetTwo E}

lemma Lim.val (h : Lim (jetTwo u x) s) : Lim (u x) s.1 :=
  h.map continuous_fst.continuousAt

lemma Lim.grad (h : Lim (jetTwo u x) s) : Lim (Reg.grad u x) s.2.1 :=
  h.map continuous_snd.fst.continuousAt

lemma Lim.tr (h : Lim (jetTwo u x) s) {A : Hy (Mat 4 4)} {S} (ha : Lim A S) :
    Lim (trLap A u x) (Reduced.tr S s.2.2) := by
  have hd : Lim (hess u x) s.2.2 := h.map continuous_snd.snd.continuousAt
  exact ha.map₂ hd (f := Reduced.tr) (by unfold Function.uncurry Reduced.tr; fun_prop)

end

private def barrier (q a : ℝ) (x : V 4) (b : ℝ) : V 4 → ℝ :=
  a • (fun y => radialPower q (direction x + y)) + fun _ => b - a

private lemma barrier_base (q a b) {x} (hx : 0 < srad x) :
    barrier q a x b 0 = b := by
  simp [barrier, radialPower, direction_srad hx]

private lemma base_cd (q) {x} (hx : 0 < srad x) :
    ContDiffAt ℝ 2 (fun y => radialPower q (direction x + y)) 0 :=
  (radialPower_cd q (by simp [direction_srad hx])).comp _ (contDiffAt_const.add contDiffAt_id)

private lemma barrier_cd (q a b) {x} (hx : 0 < srad x) :
    ContDiffAt ℝ 2 (barrier q a x b) 0 :=
  ((base_cd q hx).const_smul a).add contDiffAt_const

private lemma barrier_limits (q a) {x : Hy (V 4)} (hx : Ev (0 < srad x))
    (b : Hy ℝ) {A : Hy (Mat 4 4)} (ha : Lim A 1) :
    (∃ g, Lim (grad (barrier q a x b) 0) g) ∧
    Lim (trLap A (barrier q a x b) 0) (a * (q*(q+1))) := by
  obtain ⟨n,hn,he⟩ := direction_lim hx
  let v : Hy (V 4 → ℝ) := fun y => radialPower q (direction x + y)
  have hj : Lim (jetTwo v 0) (jetTwo (radialPower q) n) :=
    (hn.map (cd_jetTwo (m:=0) (radialPower_cd q (by simp [he])) le_rfl).continuousAt).congr
      (.of_forall (by intro i; unfold v; rw [jetTwo_translate, add_zero]))
  have hd : Ev (ContDiffAt ℝ 2 (a • v) 0) := hx.mono fun h => (base_cd q h).const_smul a
  constructor
  · refine ⟨_, ((Lim.const a).smul hj.grad).congr ?_⟩
    filter_upwards [hd] with i h
    change _ = (jetTwo (a • v + fun _ => b-a) 0).2.1
    rw [jetTwo_add h contDiffAt_const, jetTwo_const, jetTwo_smul, Prod.snd_add, Prod.fst_add, add_zero]
    rfl
  · rw [← flat_radial_lap _ he]
    refine ((Lim.const a).mul (hj.tr ha)).congr ?_
    filter_upwards [hd] with i h
    change _ = trLap _ (a • v + fun _ => b-a) _
    rw [trLap_add _ h contDiffAt_const, trLap_smul, trLap_const, add_zero, smul_eq_mul]

/-! ## Asymptotic test -/

section
variable {𝕜 : Type} [RCLike 𝕜] {k : Rank}

lemma Lim.LC {G : Hy (Reduced.MS (Fin 4) 𝕜)} {u : Hy (JetTwo (k.Ten 𝕜))} {T w}
    (hg : Lim G T) (hu : Lim u w) (hd : T.1.det ≠ 0) :
    Lim (LC k G u) (LC k T w) :=
  (hg.map (analytic_LC k hd).continuousAt).map₂ hu (f := fun L v => L v) (by unfold Function.uncurry; fun_prop)

end

private lemma dilated_zero (x) : dilated x 0 = Kerr.bl 0 x := by simp [dilated, zoom]

private lemma inv_limit [Kerr.BLTheory] [Kerr.BLExtraTheory]
    {x : Hy (V 4)} (hx : Near atTop (srad x)) :
    Lim (riem x)⁻¹ 1 := by
  have hg : Lim (Kerr.bl 0 x) (eta 4) :=
    (dilated_flat hx).val.congr (.of_forall (dilated_zero _))
  have hi := hg.map (continuousAt_matrix_inv _ (by
    rw [funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ static_eta.1))
  rw [eta_inv_four] at hi
  let F (G : Mat 4 4) := Matrix.of fun i j => if i = 0 ∧ j = 0 then -G i j else G i j
  have hf : Continuous F := by
    apply continuous_matrix; intro i j
    by_cases h : i = 0 ∧ j = 0 <;> simp only [F, Matrix.of_apply, h, and_self, ite_true, ite_false] <;> fun_prop
  have e : F (eta 4) = 1 := by
    ext i j
    rw [eta, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      by_cases h : i = 0 <;> simp [F, h, Fin.val_eq_zero_iff]
    · simp [F,h]
  rw [← e]
  refine (hi.map hf.continuousAt).congr ?_
  filter_upwards [hx.ev (eventually_gt_atTop 2)] with i h
  exact Matrix.ext fun _ _ => (riem_inv_eq h _ _).symm

section
variable [Kerr.BLTheory] {k : Rank}

private lemma trLap_split (r : ℝ) {x} (hx : 2 < srad x) {u : V 4 → k.R}
    (hu : ContDiffAt ℝ 2 u 0) (hs : StationaryAt u 0) :
    r • L k (dilated x) u 0 -
      LC k (jetTwo (dilated x) 0) (r • u 0, r • grad u 0, 0) =
    r • trLap (riem x)⁻¹ u 0 := by
  have tr := trace_change_time (S := (riem x)⁻¹) (T := (Kerr.bl 0 x)⁻¹)
    (by
      intro i j h; rw [riem_inv_eq hx, ite_eq_right]
      exact fun ⟨a,b⟩ => h.elim (· a) (· b)) (hess u 0)
  rw [stationary_hessian hu hs, smul_zero, add_zero] at tr
  have e : jetTwo u 0 = (u 0,grad u 0,0) + (0,0,hess u 0) :=
    Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [L_eq, e, map_add, LC_top, show (jetTwo (dilated x) 0).1 = _ from dilated_zero x, tr,
    smul_add, ← map_smul, show r • (u 0, grad u 0, (0 : Hess 4 k.R)) =
      (r • u 0, r • grad u 0, 0) from Prod.ext rfl (Prod.ext rfl (smul_zero _)),
    add_sub_cancel_left]
  rfl

private lemma no_contact [Kerr.BLExtraTheory] (F : Fibre k.R) {p a : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (ha : 0 < a) {x : Hy (V 4)} (hx : Near atTop (srad x)) {u : Hy (V 4 → k.R)}
    (h : Ev (ContDiffAt ℝ 2 u 0 ∧ StationaryAt u 0 ∧ a ≤ F.size (u 0) ∧
      ∀ᶠ y in 𝓝 0, F.size (u y) ≤ barrier (-p) a x (F.size (u 0)) y))
    (hb : ‖u 0‖ ≲ 1)
    (ht : Lim (L k (dilated x) u 0) 0) :
    False := by
  have hx₀ := hx.ev (eventually_gt_atTop 0)
  have hx₂ := hx.ev (eventually_gt_atTop 2)
  obtain ⟨w,hw⟩ := Lim.of_bound hb
  have hw' := hw.map F.cont.continuousAt
  have hi := inv_limit hx
  obtain ⟨⟨g,hg⟩,hs⟩ := barrier_limits (-p) a hx₀ (F.size (u 0)) hi
  refine F.no_touch ?_ hi hw (hw'.congr ?_)
    (ha.trans_le ((Lim.const a).le hw' (h.mono fun h => h.2.2.1))) hg hs
    (mul_neg_of_pos_of_neg ha (mul_neg_of_neg_of_pos (neg_neg_of_pos hp.1) (by linarith [hp.2]))) ?_
  · filter_upwards [hx₀,hx₂,h] with i hx hx' h
    exact ⟨(spd_iff _).mpr (riem_pos hx').inv, h.1, barrier_cd _ _ _ hx,
      (barrier_base _ _ _ hx).symm, h.2.2.2⟩
  · exact hx₀.mono fun hx => (barrier_base _ _ _ hx).symm
  intro r c d hr hd
  have hL := (dilated_flat hx).LC ((hr.smul hw).prod (hd.prod (.const 0))) static_eta.1
  have hflat : LC k (eta 4,0,0) (c • w,d,0) = 0 := by simp [LC_flat, Reduced.tr]
  have hl := (hr.smul ht).sub hL
  rw [hflat, smul_zero, sub_self] at hl
  apply hl.congr
  filter_upwards [hx₂,h] with i hx h
  exact trLap_split _ hx h.1 h.2.1

end

/-! ## Small data on the asymptotic end -/

def band (b R : ℝ) : Set (V 4) :=
  {x | b ≤ srad x ∧ (R = 0 ∨ srad x ≤ R)}

section
variable {b R : ℝ} {x : V 4}

lemma band_closed : IsClosed (band b R) := by
  by_cases h : R = 0
  · simp only [band, h, true_or, and_true]
    exact isClosed_le continuous_const continuous_srad
  · simp only [band,h,false_or]
    exact (isClosed_le continuous_const continuous_srad).inter
      (isClosed_le continuous_srad continuous_const)

lemma band_nhds (hx : b < srad x) (hr : R = 0 ∨ srad x < R) :
    band b R ∈ 𝓝 x := by
  have hl := continuous_srad.continuousAt.eventually (lt_mem_nhds hx)
  rcases hr with h | h
  · exact hl.mono fun _ hy => ⟨le_of_lt hy,.inl h⟩
  · exact (hl.and (continuous_srad.continuousAt.eventually (gt_mem_nhds h))).mono
      fun _ hy => ⟨le_of_lt hy.1, .inr (le_of_lt hy.2)⟩

lemma band_reset (hx : x ∈ band b R) : reset x ∈ band b R := by
  simpa only [band,Set.mem_ofPred_eq,reset_srad]

lemma band_pos (h : 0 < b) (hx : x ∈ band b R) : 0 < srad x := h.trans_le hx.1

lemma end_pos (hx : x ∈ band 5 R) : 0 < srad x := band_pos (by norm_num) hx

lemma reset_ball {B : ℝ} (hx : srad x ≤ B) : reset x ∈ Metric.closedBall 0 B := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_time_srad _).trans ?_
  rw [reset_time, reset_srad, abs_zero, max_eq_right (srad_nonneg x)]
  exact hx

private lemma band_max {f : V 4 → ℝ} (hx : x ∈ band b R) (hc : ContinuousOn f (band b R))
    (he : ∀ y ∈ band b R, f (reset y) = f y)
    {B : ℝ} (h : ∀ y ∈ band b R, B ≤ srad y → f y < f x) :
    ∃ z ∈ band b R, z 0 = 0 ∧ IsMaxOn f (band b R) z := by
  have hB : srad x ≤ B := le_of_not_ge fun hy => lt_irrefl _ (h x hx hy)
  have hx' : reset x ∈ Metric.closedBall 0 B ∩ band b R := ⟨reset_ball hB, band_reset hx⟩
  obtain ⟨z,hz,hm⟩ := ((isCompact_closedBall _ _).inter_right band_closed).exists_isMaxOn
    ⟨_,hx'⟩ (hc.mono Set.inter_subset_right)
  refine ⟨_,band_reset hz.2,reset_time z,?_⟩
  intro y hy
  change f y ≤ f (reset z)
  rw [he z hz.2]
  rcases le_total (srad y) B with hb | hb
  · rw [← he y hy]
    exact hm ⟨reset_ball hb, band_reset hy⟩
  · exact (h y hy hb).le.trans ((he x hx).ge.trans (hm hx'))

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def enlarge (p : ℝ) (u : V 4 → E) (x : V 4) :=
  srad x ^ p • fun y => u (zoom x (srad x) y)

lemma enlarge_zero (p : ℝ) (u : V 4 → E) (x) :
    enlarge p u x 0 = srad x ^ p • u x := by simp [enlarge,zoom]

lemma zoom_shift (x : V 4) (r : ℝ) (y) (t) :
    zoom x r (shiftT t y) = shiftT (r*t) (zoom x r y) := by
  simp only [shiftT_eq_add_smul, zoom, smul_add, mul_smul, add_assoc]

lemma stationary_zoom {A : Type} {u : V 4 → A} {y x} {r : ℝ}
    (h : StationaryAt u (zoom x r y)) :
    StationaryAt (fun z => u (zoom x r z)) y :=
  fun _ => by dsimp only; rw [zoom_shift, h _]

lemma stationary_enlarge {u : V 4 → E} {p : ℝ} {y x}
    (h : StationaryAt u (zoom x (srad x) y)) :
    StationaryAt (enlarge p u x) y :=
  fun _ => congrArg (srad x ^ p • ·) (stationary_zoom h _)

end

lemma L_enlarge {k : Rank} (p) (u : V 4 → k.R) (x y) :
    L k (dilated x) (enlarge p u x) y =
      (srad x ^ p * srad x ^ 2) • schwarzOp k u (zoom x (srad x) y) := by
  rw [enlarge, L_smul, Pi.smul_apply, mul_smul]
  exact congrArg (srad x ^ p • ·) (L_zoom _ u x (srad x) y)

/-- The a priori problem restricted to the end. -/
structure EndData (k : Rank) (p R c : ℝ) (u : V 4 → k.R) : Prop where
  cd : ∀ x ∈ band 5 R, ContDiffAt ℝ 2 u x
  time : ∀ x ∈ band 5 R, StationaryAt u x
  val : ∀ x ∈ band 5 R, ‖srad x ^ p • u x‖ ≤ 1
  outer : Outer R u
  rhs : ∀ x ∈ band 5 R, ‖(srad x ^ p * srad x ^ 2) • schwarzOp k u x‖ ≤ c

namespace EndData

variable {k : Rank} (F : Fibre k.R) {p : ℝ}

section
variable {R c a : ℝ} {u : V 4 → k.R} {x : V 4}

private def excess (p a : ℝ) (u : V 4 → k.R) (x : V 4) :=
  F.size (u x) - a * radialPower (-p) x

private lemma scale_excess (hx : 0 < srad x) (y) :
    srad x ^ p * excess F p a u (zoom x (srad x) y) =
      F.size (enlarge p u x y) - a * radialPower (-p) (direction x + y) := by
  have e : srad (zoom x (srad x) y) = srad x * srad (direction x + y) := by
    simpa only [srad_smul, abs_of_pos hx, srad_shiftT] using congrArg srad (scale_direction hx y).symm
  unfold excess enlarge radialPower
  rw [mul_sub, e, Pi.smul_apply, F.size_smul _ (by positivity),
    Real.mul_rpow hx.le (srad_nonneg _), Real.rpow_neg hx.le,
    mul_left_comm _ a, mul_inv_cancel_left₀ (by positivity)]

private lemma scale_center (hx : 0 < srad x) :
    srad x ^ p * excess F p a u x = F.size (enlarge p u x 0) - a := by
  simpa [zoom, radialPower, direction_srad hx] using
    scale_excess (p:=p) (a:=a) (u:=u) F hx 0

private lemma pos_iff (hx : 0 < srad x) :
    0 < excess F p a u x ↔ a < F.size (enlarge p u x 0) := by
  symm
  rw [← sub_pos, ← scale_center F hx, mul_pos_iff_of_pos_left (by positivity)]

variable (h : EndData k p R c u)
include h

private lemma find_max (hp : 0 < p) (hx : x ∈ band 5 R)
    (he : a < F.size (enlarge p u x 0)) :
    ∃ z ∈ band 5 R, z 0 = 0 ∧ a < F.size (enlarge p u z 0) ∧
      IsMaxOn (excess F p a u) (band 5 R) z := by
  have he' := (pos_iff F (end_pos hx)).mpr he
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : k.R) 1).bddAbove_image F.cont.continuousOn
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hp).atTop_mul_const he').eventually (eventually_gt_atTop (C-a)))
  have hb (y) (hy : y ∈ band 5 R) (hr : B ≤ srad y) :
      excess F p a u y < excess F p a u x := by
    apply (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos (end_pos hy) p)).mp
    rw [scale_center F (end_pos hy)]
    apply lt_of_le_of_lt _ (hB _ hr)
    rw [enlarge_zero, sub_le_sub_iff_right]
    exact hC ⟨_, (mem_closedBall_zero_iff.mpr (h.val _ hy)), rfl⟩
  have hc : ContinuousOn (excess F p a u) (band 5 R) := fun _ hy =>
    ((F.cont.continuousAt.comp (h.cd _ hy).continuousAt).sub
      (continuousAt_const.mul (radialPower_cd _ (end_pos hy)).continuousAt)).continuousWithinAt
  obtain ⟨z,hz,zt,hm⟩ := band_max hx hc (by
    intro y hy
    unfold excess radialPower
    rw [reset_srad,reset,h.time y hy _]) hb
  exact ⟨_,hz,zt,(pos_iff F (end_pos hz)).mp (he'.trans_le (hm hx)),hm⟩

private lemma local_max (hx : x ∈ band 5 R) (hr : 5 < srad x)
    (he : 0 < F.size (enlarge p u x 0))
    (hm : IsMaxOn (excess F p a u) (band 5 R) x) :
    ∀ᶠ y in 𝓝 0, F.size (enlarge p u x y) ≤ barrier (-p) a x (F.size (enlarge p u x 0)) y := by
  have hl : R = 0 ∨ srad x < R := by
    refine or_iff_not_imp_left.mpr fun hn => (hx.2.resolve_left hn).lt_of_ne fun heq => ?_
    rw [enlarge_zero, h.outer hn _ heq, smul_zero, F.size_zero] at he
    exact lt_irrefl _ he
  have ht : Tendsto (zoom x (srad x)) (𝓝 0) (𝓝 x) := by
    convert (show Continuous (zoom x (srad x)) by unfold zoom; fun_prop).tendsto 0 using 2
    simp [zoom]
  filter_upwards [ht.eventually (band_nhds hr hl)] with y hy
  have hpos := end_pos hx
  have he' : excess F p a u (zoom x (srad x) y) ≤ excess F p a u x := hm hy
  have hm' := mul_le_mul_of_nonneg_left he' (Real.rpow_nonneg hpos.le p)
  rw [scale_excess F hpos, scale_center F hpos, sub_le_iff_le_add'] at hm'
  exact hm'

end

variable {u : Hy (V 4 → k.R)} {R c : Hy ℝ} {x : Hy (V 4)}

private lemma enlarge_bound (h : Ev (EndData k p R c u)) (hx : Ev (x ∈ band 5 R)) :
    ‖enlarge p u x 0‖ ≲ 1 := by
  apply Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [h,hx] with i h hx
  rw [enlarge_zero]
  exact h.val x hx

/-- A priori decay on the entire end, including arbitrarily close
to an artificial outer boundary. Assume decay with limited
constant, tiny source, and convergence to zero on compacta. Then
all weighted values are tiny.

Otherwise, for some standard constant a > 0 the excess over
a·r⁻ᵖ has a positive maximum. It must be at unlimited radius and
not on the boundary. Dilate to unit scale there; we have contact
with the power barrier (plus a constant) but the maximum test
forbids it. No control on the distance to the truncation is needed,
as in dilated variables the argument uses only the germ and small
coefficient errors right at the contact point. -/
theorem decay [Kerr.BLTheory] [Kerr.BLExtraTheory]
    (hp : p ∈ Set.Ioo 0 1) (h : Ev (EndData k p R c u)) (hc : c ≺ 1)
    (hl : ∀ (z : Hy (V 4)) (z₀ : V 4), Ev (z ∈ band 5 R) → Lim z z₀ → Lim (u z) 0)
    (hx : Ev (x ∈ band 5 R)) :
    Lim (srad x ^ p • u x) 0 := by
  obtain ⟨v,hv⟩ := Lim.of_bound (enlarge_bound h hx)
  suffices v = 0 by simpa [this,enlarge_zero] using hv
  by_contra hne
  let F := fibre k.R
  obtain ⟨a,ha,hv'⟩ := exists_between (F.pos hne)
  have he := (Lim.const a).lt (hv.map F.cont.continuousAt) hv'
  have hm : Ev (∃ z ∈ band 5 R, z 0 = 0 ∧ a < F.size (enlarge p u z 0) ∧
      IsMaxOn (excess F p a u) (band 5 R) z) := by
    filter_upwards [h,hx,he] with i h hx he
    exact find_max F h hp.1 hx he
  obtain ⟨z,hm⟩ := ev_exists.mp hm
  have hz := hm.mono fun h => h.1
  have hpz : Near atTop (srad z) := by
    rcases center_cases z (hm.mono fun h => h.2.1) with h | ⟨z₀,hz₀⟩
    · exact h
    have hr := hz₀.srad
    have ht := (hr.rpow p (.inr hp.1.le)).smul (hl z z₀ hz hz₀)
    have ht' : Lim (enlarge p u z 0) 0 := by simpa [enlarge_zero] using ht
    have hle := (Lim.const a).le (ht'.map F.cont.continuousAt) (hm.mono fun h => h.2.2.1.le)
    rw [F.size_zero] at hle
    exact False.elim (ha.not_ge hle)
  refine no_contact F hp ha hpz ?_ (enlarge_bound h hz) ?_
  · filter_upwards [h,hm,hpz.ev (eventually_gt_atTop 5)] with i h hm hz
    have hz' : zoom z (srad z) 0 ∈ band 5 R := by simpa [zoom] using hm.1
    refine ⟨?_, stationary_enlarge (h.time _ hz'), hm.2.2.1.le,
      local_max F h hm.1 hz (ha.trans hm.2.2.1) hm.2.2.2⟩
    exact ((h.cd _ hz').comp 0 (by unfold zoom; fun_prop)).const_smul (srad z ^ p)
  · refine Lim.of_tiny (Bound.trans_strict (Bound.of_le (.of_forall (norm_nonneg _)) ?_) hc)
    filter_upwards [h,hz] with i h hz
    rw [L_enlarge, zoom, smul_zero, add_zero]
    exact h.rhs z hz

end EndData
end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
