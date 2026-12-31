module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Insignia
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Dilation of the incoming data

`zoom L` for news and `zoomShear L` for shear when all lengths are
multiplied by a constant `L>0`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix
open Set Filter NP Insignia
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

@[expose] public def zoom (L : ℝ) (f : News) : News :=
  f ∘ old L

@[expose] public def zoomShear (L : ℝ) (σ : News) : News :=
  L • zoom L σ

variable {L : ℝ} {p : V 4} {f σ : News}

@[simp] public lemma old_tx (L t : ℝ) (x : V 3) :
    old L (tx t x) = tx (t / L) x := by simp [old]

@[simp] public lemma old_sp (L : ℝ) (p : V 4) : sp (old L p) = sp p := sp_tx ..

@[simp] public lemma old_time (L : ℝ) (p : V 4) : old L p 0 = p 0 / L := rfl

@[simp] public lemma old_mem : old L p ∈ cyl ↔ p ∈ cyl := by
  change rad (sp (old L p)) = 1 ↔ _
  rw [old_sp]
  rfl

public lemma old_mul (A B : ℝ) (p : V 4) : old B (old A p) = old (A * B) p := by
  simp [old, div_div]

public lemma zoom_mul (A B : ℝ) (f : News) :
    zoom A (zoom B f) = zoom (A * B) f :=
  funext fun p => congrArg f (old_mul A B p)

@[simp] public lemma zoom_one (f : News) : zoom 1 f = f := by
  funext p
  rw [zoom, Function.comp_apply, old_one]

public lemma zoom_sub (L : ℝ) (f g : News) : zoom L (f - g) = zoom L f - zoom L g := rfl

public lemma zoom_add (L : ℝ) (f g : News) : zoom L (f + g) = zoom L f + zoom L g := rfl

private def iso (hL : 0 < L) : V 4 ≃L[ℝ] V 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := old L
    map_add' := by
      intro x y
      rw [old, old, old, sp_add, Pi.add_apply, add_div, tx_add]
    map_smul' := by
      intro t x
      rw [old, old, sp_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, tx_smul]
      rfl
    invFun := old L⁻¹
    left_inv x := by rw [old_mul, mul_inv_cancel₀ hL.ne', old_one]
    right_inv x := by rw [old_mul, inv_mul_cancel₀ hL.ne', old_one]
  }

public lemma cd_old (hL : 0 < L) : ContDiff ℝ ∞ (old L) := (iso hL).contDiff

public lemma pd_old {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : 0 < L) (f : V 4 → E) (i : Fin 4) (p : V 4) :
    pd i (f ∘ old L) p = (if i = 0 then L⁻¹ else 1) • pd i f (old L p) := by
  have hv : iso hL (Pi.single i 1) =
      (if i = 0 then L⁻¹ else 1) • (Pi.single i 1 : V 4) := by
    change old L _ = _
    funext j
    induction j using Fin.cases <;> by_cases h : i = 0 <;> simp [h, Ne.symm, old, sp]
  change fderiv ℝ (f ∘ iso hL) p (Pi.single i 1) = _
  rw [(iso hL).comp_right_fderiv]
  change fderiv ℝ f (old L p) (iso hL _) = _
  rw [hv, map_smul]
  rfl

public lemma pds_zoom (hL : 0 < L) (f : News) (l : List (Fin 4)) :
    pds l (zoom L f) = (L⁻¹ ^ l.count 0) • zoom L (pds l f) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    funext p
    rw [pds_cons, ih, pd_const_smul, zoom, pd_old hL, smul_smul, pds_cons, zoom,
      List.count_cons, Pi.smul_apply, Function.comp_apply]
    congr 1
    by_cases h : i = 0 <;> simp [h, pow_succ]

public lemma AngularAt.zoom (hL : 0 < L) (h : AngularAt f (old L p)) :
    AngularAt (zoom L f) p where
  cd := h.cd.comp p (cd_old hL).contDiffAt
  symm := h.symm
  tangent := (old_sp L p) ▸ h.tangent
  trace := h.trace

public lemma Angular.zoom (h : Angular f) (hL : 0 < L) : Angular (zoom L f) :=
  fun _ hp => AngularAt.zoom hL (h _ (old_mem.mpr hp))

public lemma Smooth.zoom (h : Smooth f) (hL : 0 < L) : Smooth (zoom L f) where
  angular := h.angular.zoom hL
  degree p := by
    simpa only [News.zoom, Function.comp_apply, old_time, old_sp, old_tx] using
      h.degree (old L p)
  zero u := by simpa only [News.zoom, Function.comp_apply, old_tx] using h.zero (u / L)

public lemma AngularAt.zoomShear (hL : 0 < L) (h : AngularAt σ (old L p)) :
    AngularAt (zoomShear L σ) p := by
  have h := h.zoom hL
  refine ⟨h.cd.const_smul L, h.symm.smul L, ?_, ?_⟩
  · rw [News.zoomShear, Pi.smul_apply, Matrix.smul_mulVec, h.tangent, smul_zero]
  · rw [News.zoomShear, Pi.smul_apply, Matrix.trace_smul, h.trace, smul_zero]

public lemma Angular.zoomShear (h : Angular σ) (hL : 0 < L) : Angular (zoomShear L σ) :=
  fun _ hp => AngularAt.zoomShear hL (h _ (old_mem.mpr hp))

public lemma Smooth.zoomShear (h : Smooth σ) (hL : 0 < L) : Smooth (zoomShear L σ) where
  angular := h.angular.zoomShear hL
  degree p := congrArg (L • ·) ((h.zoom hL).degree p)
  zero p := by simp only [News.zoomShear, Pi.smul_apply, (h.zoom hL).zero, smul_zero]

public lemma Primitive.zoom (h : Primitive σ f) (hL : 0 < L) :
    Primitive (zoomShear L σ) (zoom L f) := by
  constructor
  · intro n hn
    have ht : Tendsto (fun u => u / L) atTop atTop := tendsto_id.atTop_div_const hL
    simpa only [zoomShear, Pi.smul_apply, News.zoom, Function.comp_apply, old_tx,
      smul_zero] using ((h.1 n hn).comp ht).const_smul L
  · intro p hp
    rw [zoomShear, pd_const_smul, News.zoom, News.zoom, pd_old hL, ite_eq_left rfl, smul_smul L,
      mul_inv_cancel₀ hL.ne', one_smul]
    exact h.2 _ (old_mem.mpr hp)

public lemma CompactTime.zoom (h : CompactTime f) (hL : 0 < L) : CompactTime (zoom L f) := by
  obtain ⟨R, h⟩ := h
  refine ⟨R * L, fun p hp => h _ ?_⟩
  rw [old_time, abs_div, abs_of_pos hL]
  exact (le_div_iff₀ hL).mpr hp

public lemma Parametrizes.zoom {z : V 4 → V 4} (h : Parametrizes z) (hL : 0 < L) :
    Parametrizes (z ∘ old L) where
  cd p hp := (h.cd _ (old_mem.mpr hp)).comp p (cd_old hL).contDiffAt
  bij := h.bij.comp
    ⟨fun _ hp => old_mem.mpr hp, (iso hL).injective.injOn,
      fun p hp => ⟨_, old_mem.mpr hp, (iso hL).apply_symm_apply p⟩⟩
  angle := by
    obtain ⟨ψ, hp, e⟩ := h.angle
    exact ⟨ψ, hp, fun _ h => by simpa using e _ (old_mem.mpr h)⟩
  decreasing p hp := by
    rw [pd_old hL, ite_eq_left rfl, Pi.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hL) (h.decreasing _ (old_mem.mpr hp))

public lemma Insignia.zoom [Insignia.API] {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z : V 4 → V 4}
    (h : Insignia g Ω z σ (old L p))
    (hL : 0 < L) (hp : p ∈ cyl) (hg : Coord.IsMetricAt 1 g (z (old L p)))
    (cΩ : ContDiffAt ℝ 1 Ω (z (old L p))) (hΩ : Ω (z (old L p)) = 0)
    (hz : ContDiffAt ℝ 2 z (old L p)) :
    Insignia g (fun y => Ω y / L) (z ∘ old L) (zoomShear L σ) p := by
  have hs : AngularAt σ (old L p) := by
    obtain ⟨_, _, _, hs, _⟩ := h
    exact hs
  refine (gauge hL hp (F := id) (a := fun _ => 1) hg hg (cΩ.div_const L) cΩ
    (hz.comp p (((cd_old hL).contDiffAt.of_le (by decide)))) hz contDiffAt_id ?_
    contDiffAt_const one_pos (by simp [hΩ]) ?_ (Eventually.of_forall fun _ => rfl)
    (hs.zoomShear hL) hs rfl).mpr h
  · simp [jacmat_id]
  · simp [Coord.pullback, jacmat_id, pull, mul_div_cancel₀, hL.ne']

private lemma ratio (hL : 0 < L) (p : V 4) :
    (1 + |p 0|) / (1 + |old L p 0|) ∈ Icc (min 1 L) (max 1 L) := by
  rw [old_time, abs_div, abs_of_pos hL]
  constructor
  · refine (le_div_iff₀ (by positivity)).mpr ?_
    rw [mul_add, mul_one]
    refine add_le_add (min_le_left ..) ((mul_le_mul_of_nonneg_right
      (min_le_right (1:ℝ) L) (by positivity)).trans ?_)
    rw [mul_div_cancel₀ _ hL.ne']
  · refine (div_le_iff₀ (by positivity)).mpr ?_
    rw [mul_add, mul_one]
    refine add_le_add (le_max_left ..) (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right (1:ℝ) L) (by positivity)))
    rw [mul_div_cancel₀ _ hL.ne']

private lemma bounded (hL : 0 < L) (k : ℕ) (w : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ k, ∀ x ∈ Icc (min 1 L) (max 1 L),
      L⁻¹ ^ n * x ^ (w + (n : ℝ)) ≤ C := by
  have hx (x : ℝ) (h : x ∈ Icc (min 1 L) (max 1 L)) : 0 < x :=
    (lt_min one_pos hL).trans_le h.1
  have b (n : Fin (k+1)) : ContinuousOn (fun x : ℝ => L⁻¹ ^ n.val * x ^ (w + n.val))
      (Icc (min 1 L) (max 1 L)) :=
    continuousOn_const.mul (continuous_id.continuousOn.rpow_const fun x h => Or.inl (hx x h).ne')
  choose C hC using fun n => isCompact_Icc.exists_bound_of_continuousOn (b n)
  obtain ⟨M, hM⟩ := _root_.Finite.exists_le C
  exact ⟨max 1 M, one_pos.trans_le (le_max_left ..), fun n hn x h =>
    (le_abs_self _).trans (((hC ⟨n, Nat.lt_succ_of_le hn⟩ x h).trans (hM _)).trans
      (le_max_right ..))⟩

public lemma control_zoom (hL : 0 < L) (k : ℕ) (w : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : News⦄ ⦃c⦄, Control k w f c → Control k w (zoom L f) (C * c) := by
  obtain ⟨C, hC, b⟩ := bounded hL k w
  refine ⟨C, hC, fun f c h l hl p hp => ?_⟩
  let n := l.count 0
  rw [pds_zoom hL, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    zoom, Function.comp_apply]
  let x := 1 + |p 0|
  let y := 1 + |old L p 0|
  let a := w + (n : ℝ)
  let z := ‖pds l f (old L p)‖
  have hy : 0 < y := by unfold y; positivity
  change L⁻¹ ^ n * z * x ^ a ≤ _
  calc
    _ = (L⁻¹ ^ n * (x / y) ^ a) * (z * y ^ a) := by
      rw [Real.div_rpow (by unfold x; positivity) hy.le]
      field_simp
    _ ≤ _ := mul_le_mul (b n (List.count_le_length.trans hl) _ (ratio hL p))
      (h l hl _ (old_mem.mpr hp)) (by unfold z; positivity) hC.le

public lemma Schwartz.zoom (h : Schwartz f) (hL : 0 < L) : Schwartz (zoom L f) where
  toSmooth := h.toSmooth.zoom hL
  rapid k w := by
    obtain ⟨_, _, hc⟩ := control_zoom hL k w
    obtain ⟨_, hf⟩ := h.rapid k w
    exact ⟨_, hc hf⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News
