module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Collar
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Projective
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools

/-!
# Geometry tools for the AP collar

* Polar geometry (including ray segments starting at scri, one-sided
  differentiation, and some lifts of vector fields from the sphere).
* Stability of depth signs under small, scri-preserving coordinate changes.
* Pulling back physical and conformal data (`transfer`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.KArith

open _root_.Filter _root_.Set SmoothBranching.Cartan Kerr SmoothBranching.Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open AP (depthVec)

/-!
## Radial segments and directional derivatives at past scri
-/
section
open scoped SmoothBranching.KArith.Vector

variable {z y : V 4} {t : ℝ} {k : ℕ∞ω}

lemma ev_lt (hz : x z < 2) : ∀ᶠ y in 𝓝 z, x y < 2 :=
  continuous_x.continuousAt.eventually (gt_mem_nhds hz)

lemma ev_pos (hz : 0 < x z) : ∀ᶠ y in 𝓝 z, 0 < x y :=
  continuous_x.continuousAt.eventually (lt_mem_nhds hz)

lemma ev_inside (hz : 0 < x z) : 𝓝[side] z = 𝓝 z :=
  nhdsWithin_eq_nhds.mpr ((ev_pos hz).mono fun _ h => h.le)

def ray (z : V 4) (t : ℝ) : V 4 := polar (z 0) t (ang z)

lemma ray_self (z : V 4) : ray z (x z) = z := polar_repr _

lemma ray_x (hz : x z < 2) (ht : t < 2) : x (ray z t) = t := x_polar _ ht (rad_ang hz)

lemma ray_ang (hz : x z < 2) (ht : t < 2) : ang (ray z t) = ang z := ang_polar _ ht (rad_ang hz)

lemma depthVec_ray (hz : x z < 2) (ht : t < 2) : depthVec (ray z t) = depthVec z := by
  unfold depthVec; rw [ray_ang hz ht]

lemma ray_ray (hz : x z < 2) (ht : t < 2) : ray (ray z t) = ray z := by
  funext u; rw [ray, ray_ang hz ht]; rfl

lemma ray_sub (z : V 4) (t : ℝ) : ray z t = z + (t - x z) • depthVec z := by
  conv => rhs; lhs; rw [← ray_self z]
  unfold ray polar depthVec
  rw [← tx_smul, ← tx_add, mul_zero, add_zero]
  congr 1
  kmodule ℝ

lemma seg_self_mem (hz : z ∈ side) : z ∈ seg z := ⟨x z, ⟨hz, le_rfl⟩, ray_self z⟩

lemma seg_ray_mem (hz : t ∈ Icc 0 (x z)) : ray z t ∈ seg z := ⟨_, hz, rfl⟩

lemma seg_x_mem (hz : x z < 2) (hy : y ∈ seg z) : x y ∈ Ico 0 2 := by
  obtain ⟨t, ⟨ht, htz⟩, rfl⟩ := hy
  change x (ray z t) ∈ _
  rw [ray_x hz (htz.trans_lt hz)]
  exact ⟨ht, htz.trans_lt hz⟩

lemma seg_subset (hz : x z < 2) (hy : y ∈ seg z) : seg y ⊆ seg z := by
  obtain ⟨t, ⟨_, htz⟩, rfl⟩ := hy
  have ht := htz.trans_lt hz
  change ray (ray z t) '' Icc 0 (x (ray z t)) ⊆ _
  rw [ray_x hz ht, ray_ray hz ht]
  exact image_mono (Icc_subset_Icc_right htz)

lemma cd_depthVec (hz : x z < 2) : ContDiffAt ℝ k depthVec z :=
  contDiffAt_const.tx (contDiffAt_ang hz).neg

lemma d_ray (z : V 4) (t : ℝ) : HasDerivAt (ray z) (depthVec z) t := by
  rw [show ray z = _ from funext (ray_sub z)]
  simpa only [one_smul] using
    (((hasDerivAt_id' t).sub_const (x z)).smul_const (depthVec z)).const_add z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cd_ray {f : E → V 4} {g : E → ℝ} {p : E} (hf : ContDiffAt ℝ k f p)
    (hg : ContDiffAt ℝ k g p) (hz : x (f p) < 2) :
    ContDiffAt ℝ k (fun y => ray (f y) (g y)) p := by
  simp only [ray_sub]
  exact hf.add ((hg.sub ((contDiffAt_x hz).comp p hf)).smul ((cd_depthVec hz).comp p hf))

lemma tendsto_ray {ι : Type*} {l : Filter ι} {f : ι → V 4} {g : ι → ℝ}
    (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 t)) (hz : x z < 2) :
    Tendsto (fun i => ray (f i) (g i)) l (𝓝 (ray z t)) :=
  without_expected_type
    (cd_ray (k := 0) (p := (z, t)) contDiffAt_fst contDiffAt_snd hz).continuousAt.tendsto.comp
      (hf.prodMk_nhds hg)

/-- An "always up to now" operator on the ray segment. -/
def Along (P : V 4 → Prop) (z : V 4) : Prop :=
  x z ∈ Ico 0 2 ∧ ∀ y ∈ seg z, ∀ᶠ q in 𝓝[side] y, P q

lemma puffWithin {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {s : Set X}
    {p : ι × X → Prop} {y : X} (h : ∀ᶠ q in l ×ˢ 𝓝[s] y, p q) :
    ∀ᶠ q in l ×ˢ 𝓝 y, ∀ᶠ z in 𝓝[s] q.2, p (q.1, z) := by
  obtain ⟨I, hI, S, hS, H⟩ := mem_prod_iff.mp h
  have h' := eventually_nhdsWithin_iff.mp (show ∀ᶠ x in 𝓝[s] y, x ∈ S from hS)
  filter_upwards [tendsto_fst hI, tendsto_snd.eventually h'.eventually_nhds] with q hq h'
  exact (eventually_nhdsWithin_iff.mpr h').mono fun _ hs => H ⟨hq, hs⟩

lemma ev_along {ι : Type*} {l : Filter ι} {P : ι → V 4 → Prop}
    (hz : x z ∈ Ico 0 2)
    (h : ∀ y ∈ seg z, ∀ᶠ p in l ×ˢ 𝓝[side] y, P p.1 p.2) :
    ∀ᶠ p in l ×ˢ 𝓝[side] z, Along (P p.1) p.2 := by
  let L := l ×ˢ 𝓝[side] z
  have tz : Tendsto Prod.snd L (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have A : ∀ᶠ p in L, ∀ t ∈ uIcc 0 (x p.2), ∀ᶠ q in 𝓝[side] (ray p.2 t), P p.1 q := by
    refine ev_uIcc tendsto_const_nhds (continuous_x.continuousAt.tendsto.comp tz) ?_
    rw [uIcc_of_le hz.1]
    intro t ht
    have H := puffWithin (h (ray z t) (seg_ray_mem ht))
    exact (((tendsto_fst.comp tendsto_fst).prodMk (tendsto_ray (tz.comp tendsto_fst)
      tendsto_snd hz.2)).eventually H).mono fun p hp _ => hp
  filter_upwards [A, tz.eventually (ev_lt hz.2), tendsto_snd.eventually eventually_mem_nhdsWithin]
    with p hp hlt hs
  refine ⟨⟨hs, hlt⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hp t (Icc_subset_uIcc ht)

variable {P : V 4 → Prop}

lemma Along.lt (h : Along P z) : x z < 2 := h.1.2

lemma Along.here (h : Along P z) : ∀ᶠ y in 𝓝[side] z, P y := h.2 z (seg_self_mem h.1.1)

lemma Along.self (h : Along P z) : P z := h.here.self_of_nhdsWithin h.1.1

lemma Along.earlier (h : Along P z) (hy : y ∈ seg z) : Along P y :=
  ⟨seg_x_mem h.lt hy, fun _ hq => h.2 _ (seg_subset h.lt hy hq)⟩

lemma Along.eventually (h : Along P z) : ∀ᶠ y in 𝓝[side] z, Along P y :=
  (tendsto_id.prodMk tendsto_id).eventually
    (ev_along (P := fun _ => P) h.1 fun y hy => tendsto_snd.eventually (h.2 y hy))

lemma uniq_side : UniqueDiffOn ℝ side := by
  apply uniqueDiffOn_convex
  · simp only [side, x, sub_nonneg]
    intro z hz y hy a b ha hb e
    change rad (sp _) ≤ 2
    rw [sp_add, sp_smul, sp_smul]
    apply (rad_add_le _ _).trans
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    apply (add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hy hb)).trans
    rw [← add_mul, e, one_mul]
  · have h : 0 < x 0 := by rw [x, sp_zero, rad_zero, sub_zero]; exact zero_lt_two
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (nhdsWithin_eq_nhds.mp (ev_inside h))⟩

variable {f g : V 4 → E} {a b : E} {v : V 4}

lemma side_deriv (hs : z ∈ side) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (e : f =ᶠ[𝓝[side] z] g) : fderiv ℝ f z = fderiv ℝ g z :=
  fderiv_within (uniq_side z hs) hs hf hg e

lemma side_tan (hs : z ∈ side) (hf : HasTan z v f a) (hg : HasTan z v g b)
    (e : f =ᶠ[𝓝[side] z] g) : a = b :=
  tan_within (uniq_side z hs) hs hf hg e

lemma side_close {X : Type*} [TopologicalSpace X] [T2Space X] {f g : V 4 → X}
    (hz : x z ∈ Ico 0 2) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (he : ∀ᶠ y in 𝓝[side] z, 0 < x y → f y = g y) : f z = g z := by
  have tz : Tendsto (ray z) (𝓝[>] x z) (𝓝 z) :=
    ((d_ray z (x z)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mono_right
      (by rw [ray_self])
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp tz) (hg.tendsto.comp tz) ?_
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hz.2),
    tz.eventually (eventually_nhdsWithin_iff.mp he)] with t ht ht2 e
  have h : 0 < x (ray z t) := (ray_x hz.2 ht2).symm ▸ hz.1.trans_lt ht
  exact e h.le h

lemma tan_ray0 (hz : x z = 0) :
    HasTan z v (fun q => ray q 0) (v - fderiv ℝ x z v • depthVec z) := by
  simp only [ray_sub]
  have hz' : x z < 2 := hz.trans_lt zero_lt_two
  refine tan_adjust ((HasTan.id z v).add
    (((HasTan.const z v 0).sub (.of_diff (differentiableAt_x hz'))).smul
      (.of_diff ((cd_depthVec hz').differentiableAt one_ne_zero)))) ?_
  rw [hz, sub_self, zero_smul, add_zero, zero_sub, neg_smul, sub_eq_add_neg]

lemma scri_tan (hz : x z = 0) (hv : fderiv ℝ x z v = 0)
    (hf : HasTan z v f a) (hg : HasTan z v g b)
    (e : ∀ᶠ q in 𝓝[side] z, x q = 0 → f q = g q) : a = b := by
  have hs : z ∈ side := hz.ge
  have hz' : x z < 2 := hz.trans_lt zero_lt_two
  have ht := tan_ray0 (v := v) hz
  rw [hv, zero_smul, sub_zero] at ht
  have h0 : ray z 0 = z := by rw [← hz, ray_self]
  have H : Tendsto (fun q => ray q 0) (𝓝 z) (𝓝 z) :=
    ht.diff.continuousAt.tendsto.mono_right (by rw [h0])
  refine side_tan hs (ht.comp (g := f) (by rw [h0]; exact hf))
    (ht.comp (g := g) (by rw [h0]; exact hg)) ?_
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [ev_lt hz', H.eventually (eventually_nhdsWithin_iff.mp e)] with q hq he
  have h := ray_x hq zero_lt_two
  exact he h.ge h

lemma x_depthVec (hz : x z < 2) : fderiv ℝ x z (depthVec z) = 1 := by
  rw [fderiv_x hz, depthVec, sp_tx, dotProduct_neg, neg_neg, ang_dot hz]

lemma ang_depthVec (hz : x z < 2) : fderiv ℝ ang z (depthVec z) = 0 := by
  rw [fderiv_ang hz, depthVec, sp_tx, dotProduct_neg, ang_dot hz, neg_one_smul,
    sub_self, smul_zero]

lemma depth_time (z : V 4) : depthVec z 0 = 0 := rfl

lemma tan_depthVec (hz : x z < 2) (v : V 4) :
    HasTan z v depthVec (tx 0 (-fderiv ℝ ang z v)) :=
  (HasTan.const z v 0).tx (HasTan.of_diff (differentiableAt_ang hz)).neg

lemma tan_radial (hz : x z < 2) : HasTan z (depthVec z) depthVec 0 :=
  tan_adjust (tan_depthVec hz _) (by rw [ang_depthVec hz, neg_zero, tx_zero_zero])

def e₀ : V 4 := Pi.single 0 1

lemma e₀_time : e₀ 0 = 1 := Pi.single_eq_same _ _

lemma xe₀ (hz : x z < 2) : fderiv ℝ x z e₀ = 0 := pd_zero_x hz

lemma ange₀ (hz : x z < 2) : fderiv ℝ ang z e₀ = 0 := pd_zero_ang hz

/-- Constant coefficient in polar coordinates (on a ray where n ⟂ ang). -/
def lift (a : ℝ) (n : V 3) (z : V 4) : V 4 := tx a ((2 - x z) • n)

variable {n : V 3}

lemma x_lift (hz : x z < 2) (hn : ang z ⬝ᵥ n = 0) (a : ℝ) :
    fderiv ℝ x z (lift a n z) = 0 := by
  rw [fderiv_x hz, lift, sp_tx, dotProduct_smul, hn, smul_zero, neg_zero]

lemma ang_lift (hz : x z < 2) (hn : ang z ⬝ᵥ n = 0) (a : ℝ) :
    fderiv ℝ ang z (lift a n z) = n := by
  rw [fderiv_ang hz, lift, sp_tx, dotProduct_smul, hn, smul_zero, zero_smul, sub_zero,
    inv_smul_smul₀ (sub_pos.mpr hz).ne']

lemma ang_orth (hz : x z < 2) (v : V 4) : ang z ⬝ᵥ fderiv ℝ ang z v = 0 := by
  rw [fderiv_ang hz, dotProduct_smul, dotProduct_sub, dotProduct_smul, ang_dot hz,
    smul_eq_mul (ang z ⬝ᵥ _), mul_one, sub_self, smul_zero]

lemma via_lift (hz : x z < 2) (v : V 4) :
    v = lift (v 0) (fderiv ℝ ang z v) z + fderiv ℝ x z v • depthVec z := by
  rw [lift, fderiv_ang hz, smul_inv_smul₀ (sub_pos.mpr hz).ne', fderiv_x hz,
    depthVec, ← tx_smul, ← tx_add, mul_zero, add_zero, neg_smul_neg, sub_add_cancel, tx_sp]

lemma comm_field (hz : x z < 2) {m : V 4 → V 3}
    (hm : HasTan z (depthVec z) m 0) (hn : ang z ⬝ᵥ m z = 0) (a : ℝ) :
    HasTan z (depthVec z) (fun q => lift a (m q) q) (fderiv ℝ depthVec z (lift a (m z) z)) := by
  rw [(tan_depthVec hz _).eq, ang_lift hz hn]
  refine tan_adjust ((HasTan.const z _ a).tx
    (((HasTan.const z _ 2).sub (.of_diff (differentiableAt_x hz))).smul hm)) ?_
  rw [x_depthVec hz, smul_zero, add_zero, zero_sub, neg_one_smul]

def axis (i : Fin 3) (z : V 4) : V 3 := Pi.single i 1 - ang z i • ang z

lemma axis_orth (hz : x z < 2) (i : Fin 3) : ang z ⬝ᵥ axis i z = 0 := by
  rw [axis, dotProduct_sub, dotProduct_single, dotProduct_smul, ang_dot hz]
  exact sub_self _

lemma axis_trace (hz : x z < 2) : ∑ i : Fin 3, axis i z ⬝ᵥ axis i z = 2 := by
  have e (i : Fin 3) : axis i z ⬝ᵥ axis i z = 1 - ang z i * ang z i := by
    conv => lhs; lhs; rw [axis]
    rw [sub_dotProduct,
      smul_dotProduct, axis_orth hz, smul_zero, sub_zero, single_dotProduct, one_mul,
      axis, Pi.sub_apply, Pi.single_eq_same]; rfl
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show ∑ i, ang z i * ang z i = 1 from ang_dot hz, nsmul_eq_mul,
    Nat.cast_ofNat]
  karith

lemma x_screen (hz : x z < 2) (i : Fin 3) : fderiv ℝ x z (screen i z) = 0 :=
  x_lift hz (axis_orth hz i) 0

lemma ang_screen (hz : x z < 2) (i : Fin 3) : fderiv ℝ ang z (screen i z) = axis i z :=
  ang_lift hz (axis_orth hz i) 0

lemma tan_screen (hz : x z < 2) (i : Fin 3) :
    HasTan z (depthVec z) (screen i) (fderiv ℝ depthVec z (screen i z)) := by
  refine comm_field hz ?_ (axis_orth hz i) 0
  have a : HasTan z (depthVec z) ang 0 := ⟨differentiableAt_ang hz, ang_depthVec hz⟩
  refine tan_adjust ((HasTan.const z _ (Pi.single i 1)).sub ((a.eval i).smul a)) ?_
  rw [smul_zero, Pi.zero_apply, zero_smul, add_zero, sub_zero]

lemma cd_screen (hz : x z < 2) (i : Fin 3) : ContDiffAt ℝ k (screen i) z :=
  contDiffAt_const.tx ((contDiffAt_const.sub (contDiffAt_x hz)).smul
    (contDiffAt_const.sub (((contDiffAt_pi.mp (contDiffAt_ang hz)) i).smul (contDiffAt_ang hz))))

lemma Admits.screen_trace {c : Cap} (h : Admits k c z) (hz : x z = 0) :
    ∑ i : Fin 3, bil (c.g z) (screen i z) (screen i z) = 2 := by
  refine Eq.trans ?_ (axis_trace h.lt)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.round hz _ _ (x_screen h.lt i) (x_screen h.lt i), ang_screen h.lt]

end

/-!
## Stable depth division
-/
section

open SmoothBranching.Division
variable {ι : Type} {z : V 4} {l : Filter ι} {k : ℕ∞ω}

lemma dx_ne (hz : x z < 2) : fderiv ℝ x z ≠ 0 :=
  fun h => one_ne_zero ((x_depthVec hz).symm.trans (DFunLike.congr_fun h _))

lemma quot_x (hz : x z < 2) : quot x x z = 1 := by
  by_cases h : x z = 0
  · exact quot_eq h (dx_ne hz) fun v => (mul_one _).symm
  rw [quot, ite_eq_right h, smul_eq_mul, inv_mul_cancel₀ h]

lemma depth_divide (hk : k ≤ ∞) (hz : x z < 2) {f : ι → V 4 → ℝ}
    (c : TendsCAt (k+1) l f x z)
    (e : ∀ᶠ p in l ×ˢ 𝓝 z, x p.2 = 0 → f p.1 p.2 = 0) :
    TendsCAt k l (fun i => quot x (f i)) 1 z :=
  ((contDiffAt_x hz).tendsCAt.quot c hk (fun _ => dx_ne hz) e (.of_forall fun _ => id)).congr
    (.of_forall fun _ => rfl) ((ev_lt hz).mono fun _ => quot_x)

lemma sign_stable (hz : x z < 2) {f : ι → V 4 → V 4} (c : TendsCAt 1 l f id z)
    (e : ∀ᶠ p in l ×ˢ 𝓝 z, x p.2 = 0 → x (f p.1 p.2) = 0) :
    ∀ᶠ p in l ×ˢ 𝓝 z,
      (0 ≤ x (f p.1 p.2) ↔ 0 ≤ x p.2) ∧ (x (f p.1 p.2) = 0 ↔ x p.2 = 0) := by
  have t := depth_divide (k := 0) (by decide) hz
    (c.andThen (contDiffAt_x hz).tendsCAt) e
  filter_upwards [e, t.tendsto.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
    with p e h
  have a := quot_mul (u := x ∘ f p.1) e
  rw [Function.comp_apply] at a
  rw [← a]
  exact ⟨mul_nonneg_iff_of_pos_left h, mul_eq_zero_iff_left h.ne'⟩

end

/-!
## Pull with constant physical unit change
-/
section

/-- Pull by `Y`, rescale the conformal factor by `L`, and change physical lengths by `ε`. -/
def transfer (ε : ℝ) (Y : V 4 → V 4) (L : V 4 → ℝ) (c : Cap) : Cap where
  g z := (ε * L z)^2 • pullback Y c.g z
  Ω z := L z * c.Ω (Y z)
  d z := (ε^2 * L z) • pull4 (c.d (Y z)) (jacmat Y z)

lemma transfer_one (σ : Change) (c : Cap) :
    transfer 1 σ.map σ.factor c = σ.cap c := by
  simp only [transfer, one_mul, one_pow]
  rfl

variable {c : Cap} {z : V 4} {Y : V 4 → V 4} {L : V 4 → ℝ} {ε : ℝ} {k : ℕ∞ω}

lemma regular_mul {g : V 4 → Mat 4 4} {u : V 4 → ℝ} (hg : IsMetricAt k g z)
    (hu : ContDiffAt ℝ k u z) (hne : u z ≠ 0) :
    IsMetricAt k (fun q => u q • g q) z where
  contDiffAt := hu.smul hg.contDiffAt
  eventually_isSymm := hg.eventually_isSymm.mono fun _ h => h.smul _
  det_ne := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hne) hg.det_ne

lemma regular_physical (hg : IsMetricAt k c.g z)
    (hu : ContDiffAt ℝ k c.Ω z) (hne : c.Ω z ≠ 0) :
    IsMetricAt k c.physical z :=
  regular_mul hg ((hu.inv hne).pow 2) (pow_ne_zero _ (inv_ne_zero hne))

lemma cd_transfer (ε : ℝ) (hY : ContDiffAt ℝ (k+1) Y z) (hL : ContDiffAt ℝ k L z)
    (h : ContDiffAt ℝ k (fields c) (Y z)) :
    ContDiffAt ℝ k (fields (transfer ε Y L c)) z :=
  let hY' : ContDiffAt ℝ k Y z := hY.of_le le_self_add
  (((contDiffAt_const.mul hL).pow 2).smul (contDiffAt_pullback h.fst hY)).prodMk
    ((hL.mul (h.snd.fst.comp z hY')).prodMk
      ((contDiffAt_const.mul hL).smul (cd_pull4 (h.snd.snd.comp z hY') (hY.jacmat le_rfl))))

lemma physical_transfer (ε : ℝ) (hne : L z ≠ 0) :
    (transfer ε Y L c).physical z = ε^2 • pullback Y c.physical z := by
  simp only [Cap.physical, transfer, pullback, smul_pull, smul_smul]
  rw [mul_inv, mul_pow, mul_pow, mul_comm ((L z)⁻¹ ^ 2), mul_mul_mul_comm,
    inv_pow (L z), inv_mul_cancel₀ (pow_ne_zero 2 hne), mul_one, mul_comm _ (ε^2)]

private lemma pull4_left_scale (r : ℝ) (d : T4 4) (A : Mat 4 4) :
    pull4 (r • d) A = r • pull4 d A := by
  funext i j a b
  simp only [pull4, eval4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable {y : V 4}

lemma Clear.Ω_diff (h : Clear k c z y) (hz : x z = 0) :
    DifferentiableAt ℝ c.Ω y :=
  (h.smooth hz).self_of_nhds.snd.fst.differentiableAt (by decide)

/-- Data of a source chart needed at z. -/
structure Ready (k : ℕ∞ω) (Y : V 4 → V 4) (L : V 4 → ℝ) (c : Cap) (z : V 4) : Prop
    extends Span k Y L z, Clear k c z (Y z)

lemma Ready.clear [CurvatureAPI] (hk : 2 ≤ k) (he : ε ≠ 0)
    (h : Ready k Y L c z) : Clear k (transfer ε Y L c) z z := by
  let : ConformalAPI := makeConformalAPI
  have m := h.metric.pullback h.chart h.det
  have f : ContDiffAt ℝ k (fun z => ε * L z) z := contDiffAt_const.mul h.factor
  have ne := mul_ne_zero he h.pos.ne'
  have g : IsMetricAt k (transfer ε Y L c).g z :=
    regular_mul m (f.pow 2) (pow_ne_zero _ ne)
  have cd := cd_transfer ε h.chart h.factor h.cd_fields
  refine ⟨g, cd.snd.fst, cd.snd.snd, fun hz => ?_, fun hz => mul_eq_zero_of_right _ (h.scri hz),
    fun hz => ?_⟩
  · have e : (transfer ε Y L c).physical =ᶠ[𝓝 z] ε^2 • pullback Y c.physical :=
      (h.factor.continuousAt.eventually_ne h.pos.ne').mono fun _ => physical_transfer ε
    have d := h.law hz
    have p := (regular_physical h.metric h.Ω d.pos.ne').of_le hk
    have y := h.chart.of_le (show 2+1 ≤ k+1 by gcongr)
    refine ⟨mul_pos h.pos d.pos, ?_, ?_⟩
    · rw [ricci_congr e, ricci_smul (pow_ne_zero _ he), p.ricci_pullback y h.det,
        pullback, d.ricci, zero_pull]
    · rw [(g.of_le hk).conformal_weyl (m.of_le hk) (f.of_le hk) ne (.of_forall fun _ => rfl),
        (h.metric.of_le hk).weyl_pullback y h.det, d.divided, pull4_left_scale]
      simp only [transfer, smul_smul]
      congr 1
      karith
  · filter_upwards [h.sm hz, h.chart.continuousAt.eventually (h.smooth hz)]
      with _ s h using cd_transfer ε s.1 s.2 h

lemma Ready.face (ε : ℝ) (h : Ready k Y L c z) (hz : x z = 0) :
    fderiv ℝ (transfer ε Y L c).Ω z =
      L z • (fderiv ℝ c.Ω (Y z)).comp (fderiv ℝ Y z) := by
  have d := (h.sm hz).self_of_nhds
  have dy := d.1.differentiableAt (by decide)
  have dl := d.2.differentiableAt (by decide)
  have dc := h.Ω_diff hz
  change fderiv ℝ (L * (c.Ω ∘ Y)) z = _
  rw [fderiv_mul dl (dc.comp z dy), Function.comp_apply, h.scri hz, zero_smul,
    add_zero, fderiv_comp z dc dy]

lemma Span.diff (h : Span k Y L z) : DifferentiableAt ℝ Y z :=
  (h.chart.of_le le_add_self).differentiableAt one_ne_zero

lemma Solved.link {σ : Change} {b : Cap} (s : Solved k σ b z)
    (h : Span k Y L (σ.map z)) (e : fields (transfer ε Y L c) (σ.map z) = fields b (σ.map z)) :
    Link k ε (Y ∘ σ.map) (fun q => σ.factor q * L (σ.map q)) c (σ.cap b).g z where
  chart := h.chart.comp z s.chart
  det := by
    rw [jacmat_comp h.diff s.diff, Matrix.det_mul]
    exact mul_ne_zero h.det s.det
  factor := s.factor.mul (h.factor.comp z (s.chart.of_le le_self_add))
  pos := mul_pos s.pos h.pos
  sm hz := by
    filter_upwards [s.sm hz, s.chart.continuousAt.eventually
      (h.sm (by rwa [(s.fixed hz).1]))] with q s h
    exact ⟨h.1.comp q s.1, s.2.mul (h.2.comp q s.1)⟩
  scale := by
    have eo : L (σ.map z) * c.Ω (Y (σ.map z)) = b.Ω (σ.map z) :=
      congrArg (Prod.fst ∘ Prod.snd) e
    rw [Function.comp_apply, mul_assoc, eo]
    exact s.omega
  metric := by
    have eg : (ε * L (σ.map z))^2 • pullback Y c.g (σ.map z) = b.g (σ.map z) :=
      congrArg Prod.fst e
    change (σ.factor z)^2 • pullback σ.map b.g z = _
    rw [pullback_comp h.diff s.diff, pullback, ← eg, smul_pull, smul_smul,
      ← mul_pow, mul_left_comm]
    rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar
