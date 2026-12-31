module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Rays on the cylinder

Formulas and existence for the Hamilton paths of `WDZAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg Cyl Set Matrix Damping Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "P" => T × T

def velocity (g : Tensor) (z : P) : T :=
  (met g z.1)⁻¹ *ᵥ z.2

structure Road (g : Tensor) : Prop where
  cg : (cdGauge 2).mem g
  robust : Robust g

namespace Road
open SmoothBranching.Extensions

variable {g : Tensor} (h : Road g) {x : T} {z : P}

local notation "Dom" => Set.prod X X

include h

lemma sliced (hx : x ≠ 0) : Sliced (met g x) := h.robust.good _ hx

lemma cm : (cdGauge 2).mem (met g) :=
  let ⟨_, cg⟩ := h.cg; ⟨_, CdBall.clm_comp cg mat⟩

lemma cd (hx : x ≠ 0) : ContDiffAt ℝ 2 (met g) x :=
  let ⟨_, cm⟩ := h.cm; (CdBall.isCd cm).contDiffAt hx

lemma p_cd (hz : z ∈ Dom) : ContDiffAt ℝ 2 (pcar g) z :=
  (((contDiffAt_rad hz.1).comp z contDiffAt_fst).mul
    ((((h.cd hz.1).matrix_inv (h.sliced hz.1).det_ne).comp z contDiffAt_fst).bil
      contDiffAt_snd contDiffAt_snd)).div
        ((contDiffAt_rad hz.2).comp z contDiffAt_snd) (rad_pos_iff.mpr hz.2).ne'

lemma field_cd (hz : z ∈ Dom) : ContDiffAt ℝ 1 (hamVF (pcar g)) z := by
  have dp : ContDiffAt ℝ 1 (fderiv ℝ (pcar g)) z :=
    (h.p_cd hz).fderiv_right (by decide)
  exact (contDiffAt_pi.mpr fun _ => dp.clm_apply contDiffAt_const).prodMk
    (contDiffAt_pi.mpr fun _ => (dp.clm_apply contDiffAt_const).neg)

omit h in
lemma p_zero (hz : z ∈ Dom) :
    pcar g z = 0 ↔ bil (met g z.1)⁻¹ z.2 z.2 = 0 := by
  simp [pcar, (rad_pos_iff.mpr hz.1).ne', (rad_pos_iff.mpr hz.2).ne']

lemma fderiv_p (hz : z ∈ Dom) (hp : pcar g z = 0) (v : P) :
    fderiv ℝ (pcar g) z v =
      (rad z.1 / rad z.2) *
        (2 * (v.2 ⬝ᵥ velocity g z) -
          bil (fderiv ℝ (met g) z.1 v.1) (velocity g z) (velocity g z)) := by
  have d : DifferentiableAt ℝ (fun q : P => rad q.1 / rad q.2) z :=
    (((contDiffAt_rad hz.1 (k := 1)).comp z contDiffAt_fst).div
      ((contDiffAt_rad hz.2).comp z contDiffAt_snd)
      (rad_pos_iff.mpr hz.2).ne').differentiableAt one_ne_zero
  have hg := h.sliced hz.1
  have m := (h.cd hz.1).differentiableAt (by decide)
  have a : DifferentiableAt ℝ (fun q => met g q.1) z := m.comp z differentiableAt_fst
  have gi := a.matrix_inv hg.det_ne
  have b := gi.bil differentiableAt_snd differentiableAt_snd
  rw [show pcar g = (fun q => (rad q.1 / rad q.2) *
    bil (met g q.1)⁻¹ q.2 q.2) from funext fun _ => by unfold pcar; ring,
    fderiv_fun_mul d b, _root_.add_apply,
    _root_.smul_apply, fderiv_bil gi differentiableAt_snd differentiableAt_snd]

  have eq := bil_pull (fderiv ℝ (met g) z.1 v.1) (met g z.1)⁻¹ z.2 z.2
  rw [pull, hg.inv.isSymm.eq] at eq
  rw [(p_zero hz).mp hp,
    fderiv_fun_comp z (differentiableAt_matrix_inv hg.det_ne) a,
    fderiv_fun_comp z m differentiableAt_fst]
  simp only [ContinuousLinearMap.comp_apply, fderiv_matrix_inv hg.det_ne, fderiv_fst,
    fderiv_snd, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    neg_bil, zero_smul, _root_.zero_apply, add_zero, smul_eq_mul]
  rw [eq, bil_comm hg.inv.isSymm z.2]
  unfold bil velocity
  ring

lemma fst (hz : z ∈ Dom) (hp : pcar g z = 0) :
    (hamVF (pcar g) z).1 = (2 * (rad z.1 / rad z.2)) • velocity g z := by
  ext i
  unfold hamVF
  simp only [h.fderiv_p hz hp, map_zero, zero_bil, single_dotProduct,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma snd (hz : z ∈ Dom) (hp : pcar g z = 0) (i) :
    (hamVF (pcar g) z).2 i =
      (rad z.1 / rad z.2) * bil (pd i (met g) z.1) (velocity g z) (velocity g z) := by
  simp [hamVF, h.fderiv_p hz hp, pd]

omit h in
private lemma symp (p : P → ℝ) (z v : P) :
    fderiv ℝ p z v = v.2 ⬝ᵥ (hamVF p z).1 - v.1 ⬝ᵥ (hamVF p z).2 := by
  have eq : ∑ i, v.1 i • ((Pi.single i 1, 0):P) +
    ∑ i, v.2 i • ((0, Pi.single i 1):P) = v := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← eq]
  simp only [map_add, map_sum, map_smul]
  simp [hamVF, dotProduct, add_comm]

lemma snd_pair (hz : z ∈ Dom) (hp : pcar g z = 0) (u : T) :
    u ⬝ᵥ (hamVF (pcar g) z).2 = (rad z.1 / rad z.2) *
      bil (fderiv ℝ (met g) z.1 u) (velocity g z) (velocity g z) := by
  have e := symp (pcar g) z (u, 0)
  rw [h.fderiv_p hz hp] at e
  simpa using e.symm

lemma conserved {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → P} {c : ℝ}
    (dom : ∀ t ∈ s, f t ∈ Dom)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (c • hamVF (pcar g) (f t)) s t)
    {a b} (ha : a ∈ s) (hb : b ∈ s) :
    pcar g (f a) = pcar g (f b) := by
  have d (t) (ht : t ∈ s) : HasDerivWithinAt (pcar g ∘ f) 0 s t := by
    have e := ((h.p_cd (dom _ ht)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivWithinAt t (hf _ ht)
    rwa [map_smul, symp, dotProduct_comm, sub_self, smul_zero] at e
  simpa [sub_eq_zero] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le d
    (C := 0) (fun _ _ => by simp) hb ha

omit h in
private lemma ne {A : Mat 4 4} (ha : Sliced A) (hx : x ≠ 0)
    (hp : bil A⁻¹ x x = 0) : (A⁻¹ *ᵥ x) 0 ≠ 0 := by
  intro eq
  have neg : bil A⁻¹ (Pi.single 0 1) (Pi.single 0 1) < 0 := by simpa [bil] using ha.inv_neg
  exact (ha.inv.perp_pos neg (by simpa [bil] using eq) hx).ne' hp

lemma time_ne (hz : z ∈ Dom) (hp : pcar g z = 0) :
    velocity g z 0 ≠ 0 := ne (h.sliced hz.1) hz.2 ((p_zero hz).mp hp)

lemma speed_bounds :
    ∃ c > 0, ∃ C > 0, ∀ z ∈ Dom, pcar g z = 0 →
      c * rad z.2 ≤ |velocity g z 0| ∧ rad (velocity g z) ≤ C * rad z.2 := by
  obtain ⟨K, k, m, s⟩ := h.robust
  let L := K ×ˢ {ξ : T | rad ξ = 1}
  have l : IsCompact L := k.prod (isCompact_rad_eq _)
  let v (p : Ten ℝ × T) : T := (mat p.1)⁻¹ *ᵥ p.2
  let f (p : Ten ℝ × T) := |v p 0| + |bil (mat p.1)⁻¹ p.2 p.2|
  have ci : ContinuousOn (fun p : Ten ℝ × T => (mat p.1)⁻¹) L :=
    (mat.continuous.comp_continuousOn continuousOn_fst).matrix_inv fun _ hp => (s _ hp.1).det_ne

  have cv : ContinuousOn v L := ci.matrix_mulVec continuousOn_snd
  have cf : ContinuousOn f L :=
    (continuousOn_pi.mp cv 0).abs.add (ci.bil continuousOn_snd continuousOn_snd).abs
  have pf (p) (hp : p ∈ L) : 0 < f p := by
    have nx : p.2 ≠ 0 := rad_pos_iff.mp (hp.2.symm ▸ zero_lt_one)
    by_cases e : bil (mat p.1)⁻¹ p.2 p.2 = 0
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (ne (s _ hp.1) nx e)) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr e)
  obtain ⟨c, hc, lo⟩ := l.exists_forall_le' cf pf
  obtain ⟨C, up⟩ := l.exists_bound_of_continuousOn (continuous_rad.comp_continuousOn cv)
  refine ⟨c, hc, max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro z hz hp
  have hq : (g z.1, dir z.2) ∈ L := ⟨m hz.1, rad_dir hz.2⟩
  have p := rad_pos_iff.mpr hz.2
  constructor
  · rw [mul_comm, ← le_inv_mul_iff₀ p]
    simpa [f, v, velocity, dir, show EAlg.mat (g z.1) = met g z.1 from rfl, mulVec_smul,
      bil_smul_smul, (p_zero hz).mp hp, abs_of_pos p] using lo _ hq
  · rw [mul_comm, ← inv_mul_le_iff₀ p]
    apply le_trans _ (le_max_right ..)
    simpa [v, velocity, met, dir, mulVec_smul, rad_smul, abs_of_pos p] using
      (le_abs_self _).trans (up _ hq)

lemma bounds :
    ∃ C ≥ 0, ∀ z ∈ Dom, pcar g z = 0 →
      rad (hamVF (pcar g) z).1 ≤ C * rad z.1 ∧
      rad (hamVF (pcar g) z).2 ≤ C * rad z.2 := by
  obtain ⟨_, _, V₀, hV, hv⟩ := h.speed_bounds
  obtain ⟨M, cm⟩ := h.cm
  obtain ⟨A, hA, a⟩ := exists_cd_rpd_bound (n := 4) (E := Mat 4 4) 1
  let K := Metric.closedBall (0 : Fin 4 → Mat 4 4) (A*M) ×ˢ {w : T | rad w ≤ V₀}
  have hk : IsCompact K := (isCompact_closedBall ..).prod (isCompact_rad_le _)
  obtain ⟨B, b⟩ := hk.exists_bound_of_continuousOn
    (f := fun q => rad (fun i => bil (q.1 i) q.2 q.2))
    (continuous_rad.comp_continuousOn <| continuousOn_pi.mpr fun i =>
      (continuousOn_pi.mp continuousOn_fst i).bil continuousOn_snd continuousOn_snd)
  refine ⟨max (2*V₀) B, (by positivity), ?_⟩
  intro z hz hp
  have px := rad_pos_iff.mpr hz.1
  have p := rad_pos_iff.mpr hz.2
  have vw := (hv z hz hp).2
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) px.le)
    rw [h.fst hz hp, rad_smul, abs_of_pos (by positivity)]
    apply (mul_le_mul_of_nonneg_left vw (by positivity)).trans
    exact le_of_eq (by field_simp)

  · let q := (fun i => rpd i (met g) z.1, (rad z.2)⁻¹ • velocity g z)
    have hq : q ∈ K := by
      constructor
      · rw [Metric.mem_closedBall, dist_zero_right,
          pi_norm_le_iff_of_nonneg (mul_nonneg hA (CdBall.nonneg cm))]
        exact fun i => (norm_le_cnorm ..).trans ((a i _ _ cm).bound hz.1)
      · change rad ((rad z.2)⁻¹ • velocity g z) ≤ V₀
        rwa [rad_smul, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p, mul_comm]
    have eq : (hamVF (pcar g) z).2 =
        rad z.2 • fun i => bil (q.1 i) q.2 q.2 := by
      ext i
      rw [h.snd hz hp, Pi.smul_apply]
      dsimp only [q, smul_eq_mul]
      rw [bil_smul_smul, rpd, smul_bil]
      field_simp
    rw [eq, rad_smul, abs_of_pos p, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (b q hq)).trans (le_max_right ..)) p.le

omit h in
lemma log_motion {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → T} {C : ℝ}
    (nz : ∀ t ∈ s, f t ≠ 0)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t)
    (hb : ∀ t ∈ s, rad (f' t) ≤ C * rad (f t))
    {a b} (ha : a ∈ s) (hbo : b ∈ s) :
    |Real.log (rad (f b)) - Real.log (rad (f a))| ≤ C * |b - a| := by
  refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Real.log (rad (f t)))
    (f' := fun t => (dir (f t) ⬝ᵥ f' t) / rad (f t)) ?_ ?_ ha hbo
  · intro t ht
    rw [← fderiv_rad (nz t ht)]
    exact ((differentiableAt_rad (nz t ht)).hasFDerivAt.comp_hasDerivWithinAt t
      (hf _ ht)).log (rad_pos_iff.mpr (nz t ht)).ne'
  · intro t ht
    have p := rad_pos_iff.mpr (nz t ht)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos p, div_le_iff₀ p]
    apply (abs_dotProduct_le ..).trans
    rw [rad_dir (nz t ht), one_mul]
    exact hb t ht

lemma complete (hz : z ∈ Dom) (hp : pcar g z = 0) :
    ∃ f : ℝ → P, f 0 = z ∧ (∀ t, f t ∈ Dom) ∧
      (∀ t, HasDerivAt f (hamVF (pcar g) (f t)) t) ∧
      ∀ t, pcar g (f t) = 0 := by
  obtain ⟨C, hC, bound⟩ := h.bounds
  let e := ode (univ ×ˢ Dom) (fun q => hamVF (pcar g) q.2)
  have a : e.Good := ode_good_of_contDiffOn (isOpen_univ.prod (isOpen_X.prod isOpen_X))
    fun q hq => ((h.field_cd hq.2).comp q contDiffAt_snd).contDiffWithinAt
  let f := e.flow 0 z
  have f₀ : f 0 = z := e.flow_self ..
  let s := e.life 0 z
  have zs : 0 ∈ s := a.lives_refl ⟨trivial, hz⟩
  have cv : Convex ℝ s := (a.isPreconnected_life 0 z).ordConnected.convex
  have dom (t) (ht : t ∈ s) : f t ∈ Dom := (a.sol_flow 0 z t ht).1.2
  have hf (t) (ht : t ∈ s) : HasDerivWithinAt f (hamVF (pcar g) (f t)) s t :=
    (a.sol_flow 0 z t ht).2
  have pf (t) (ht : t ∈ s) : pcar g (f t) = 0 := by
    rw [h.conserved cv dom (c := 1) (fun t ht => by simpa using hf t ht) ht zs, f₀, hp]
  have live (t) : t ∈ s := by

    let K (x : T) := {y : T | rad y ≤ Real.exp (Real.log (rad x) + C * |t|)} ∩
      {y | Real.exp (Real.log (rad x) - C * |t|) ≤ rad y}
    have k x : IsCompact (K x) := (isCompact_rad_le _).inter_right
      (isClosed_le continuous_const continuous_rad)
    have kd x : K x ⊆ X := fun _ hy =>
      rad_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hy.2)
    refine a.subset_life_of_isCompact isPreconnected_Icc
      (show 0 ∈ Icc (-|t|) |t| by simp) ⟨trivial, hz⟩
      ((k (f 0).1).prod (k (f 0).2))
      (fun _ hy => ⟨trivial, kd _ hy.2.1, kd _ hy.2.2⟩) ?_ (abs_le.mp le_rfl)
    intro b hb hbs
    have mem x y (py : y ∈ X)
        (m : |Real.log (rad y) - Real.log (rad x)| ≤ C * |b - 0|) : y ∈ K x := by
      rw [sub_zero] at m
      have m' := abs_le.mp (m.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hb) hC))
      exact ⟨(Real.log_le_iff_le_exp (rad_pos_iff.mpr py)).mp (by linarith),
        (Real.le_log_iff_exp_le (rad_pos_iff.mpr py)).mp (by linarith)⟩
    exact ⟨mem _ _ (dom b hbs).1 (log_motion cv (fun u hu => (dom u hu).1)
      (fun u hu => (hf u hu).fst) (fun u hu => (bound _ (dom u hu) (pf u hu)).1) zs hbs),

      mem _ _ (dom b hbs).2 (log_motion cv (fun u hu => (dom u hu).2)
        (fun u hu => (hf u hu).snd) (fun u hu => (bound _ (dom u hu) (pf u hu)).2) zs hbs)⟩
  exact ⟨f, f₀, fun t => dom t (live t), fun t =>
    (hf t (live t)).hasDerivAt (Filter.Eventually.of_forall live), fun t => pf t (live t)⟩

lemma velocity_cont (hz : z ∈ Dom) : ContinuousAt (velocity g) z :=
  ((((h.cd hz.1).matrix_inv (h.sliced hz.1).det_ne).comp z
    contDiffAt_fst).continuousAt).matrix_mulVec continuousAt_snd

lemma oriented {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → P}
    (dom : ∀ t ∈ s, f t ∈ Dom) (pf : ∀ t ∈ s, pcar g (f t) = 0)
    (cf : ContinuousOn f s) {a b d : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (ha' : 0 ≤ d * velocity g (f a) 0) :
    0 ≤ d * velocity g (f b) 0 := by
  by_cases hd : d = 0
  · simp [hd]
  have c : ContinuousOn (fun t => d * velocity g (f t) 0) s :=
    continuousOn_const.mul (continuousOn_pi.mp (show ContinuousOn (velocity g ∘ f) s from
      fun _ ht => (h.velocity_cont (dom _ ht)).comp_continuousWithinAt (cf _ ht)) 0)
  by_contra! e
  obtain ⟨t, ht, eq⟩ := hs.intermediate_value hb ha c ⟨e.le, ha'⟩
  exact mul_ne_zero hd (h.time_ne (dom _ ht) (pf _ ht)) eq

lemma monotone {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → P} {c d : ℝ}
    (dom : ∀ t ∈ s, f t ∈ Dom) (pf : ∀ t ∈ s, pcar g (f t) = 0)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (c • hamVF (pcar g) (f t)) s t)

    {a} (ha : a ∈ s) (ha' : 0 ≤ d * c * velocity g (f a) 0) :
    MonotoneOn (fun t => d * (f t).1 0) s := by
  have cf : ContinuousOn f s := fun t ht => (hf t ht).continuousWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg hs
    (continuousOn_const.mul (continuousOn_pi.mp cf.fst 0))
    (fun t ht => ((hasDerivWithinAt_pi.mp
      (hf _ (interior_subset ht)).fst 0).const_mul d).mono interior_subset) ?_
  intro t ht
  replace ht := interior_subset ht
  have hx := rad_pos_iff.mpr (dom _ ht).1
  have hy := rad_pos_iff.mpr (dom _ ht).2
  rw [Prod.smul_fst, h.fst (dom _ ht) (pf _ ht), Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc d, mul_left_comm]
  exact mul_nonneg (by positivity)
    (h.oriented hs.isPreconnected dom pf cf ha ht ha')

end Road

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ
