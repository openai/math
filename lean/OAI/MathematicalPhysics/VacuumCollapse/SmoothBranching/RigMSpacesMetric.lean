module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Cylinder setup

Annulus, masks, derivative bounds and slicing. Basic regularity, recentering,
separation. The smoothing operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Spaces
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open MeasureTheory _root_.Set Micro Cyl Gauge Ultra Zoom
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

open _root_.Filter Topology

/-! ## Annulus -/

variable {x : V 4}

lemma ring_ne (hx : x ∈ ringSet) : x ≠ 0 := by
  rintro rfl
  have := hx.1
  rw [rad_zero] at this
  exact (show (0:ℝ) < 1 / 128 by norm_num).not_ge this

lemma ring_norm (hx : x ∈ ringSet) : ‖x‖ ≤ 1/5 := (norm_le_rad _).trans hx.2

lemma ring_wrap (hx : x ∈ ringSet) : wrap x = x :=
  wrap_eq ((ring_norm hx).trans_lt (by norm_num))

lemma ring_compact : IsCompact ringSet :=
  (isCompact_closedBall 0 (1/5)).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ hx => mem_closedBall_zero_iff.mpr (ring_norm hx))

lemma ring_interior (hx : rad x ∈ Ioo (1/128) (1/5)) : x ∈ interior ringSet :=
  mem_interior.mpr ⟨rad ⁻¹' Ioo (1/128) (1/5), preimage_mono Ioo_subset_Icc_self,
    isOpen_Ioo.preimage continuous_rad, hx⟩

lemma spot_subset : spotBand ⊆ interior ringSet := by
  intro x hx
  obtain ⟨hl, hr⟩ := mem_spotBand.mp hx
  exact ring_interior ⟨lt_of_lt_of_le (by norm_num) hl, hr.trans_lt (by norm_num)⟩

namespace TestMask

variable {η θ : V 4 → ℝ}

private lemma of_spot (h : Mask η) (hs : Function.support η ⊆ spotBand) :
    TestMask η :=
  ⟨h, (closure_minimal hs isCompact_spotBand.isClosed).trans spot_subset⟩

lemma spot : TestMask spotMask := of_spot mask_spotMask support_spotMask
lemma spot_in : TestMask spotIn := of_spot mask_spotIn support_spotIn
lemma spot_out : TestMask spotOut := of_spot mask_spotOut support_spotOut

lemma isCompact (h : TestMask η) : IsCompact (tsupport η) :=
  h.toMask.annular.compact

lemma of_subset (h : TestMask η) (hθ : Mask θ) (hs : Function.support θ ⊆ tsupport η) :
    TestMask θ :=
  ⟨hθ, (closure_minimal hs (isClosed_tsupport _)).trans h.supp⟩

lemma mul_off (h : TestMask η) (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ θ x) :
    TestMask (η * θ) :=
  h.of_subset (h.toMask.mul_off hd)
    ((Function.support_mul_subset_left η θ).trans subset_closure)

lemma mul_rad (h : TestMask η) : TestMask (η * rad) :=
  h.mul_off fun _ => contDiffAt_rad

protected lemma pd (h : TestMask η) (i : Fin 4) : TestMask (pd i η) := by
  apply h.of_subset (h.toMask.pd i)
  intro x hx
  by_contra ht
  exact hx (by
    unfold SmoothBranching.pd
    rw [(notMem_tsupport_iff_eventuallyEq.mp ht).fderiv_eq, fderiv_zero]
    rfl)

lemma cut {K : Set (V 4)} (hc : IsCompact K) (hk : K ⊆ interior ringSet) :
    ∃ θ, TestMask θ ∧ ∀ᶠ x in 𝓝ˢ K, θ x = 1 := by
  obtain ⟨θ, h, _, hs, e, _⟩ := tile_cutoff hc isOpen_interior hk
  exact ⟨θ, ⟨⟨h, ringSet, ring_compact, fun _ hx =>
    ⟨ring_ne hx, (ring_norm hx).trans_lt (by norm_num)⟩,
    subset_closure.trans (hs.trans interior_subset)⟩, hs⟩, e⟩

lemma enlarge (h : TestMask η) :
    ∃ θ, TestMask θ ∧ ∀ᶠ x in 𝓝ˢ (tsupport η), θ x = 1 :=
  cut h.isCompact h.supp

end TestMask

/-! ## Mask and extension identities -/

lemma torMask_range (x : V 4) : torMask x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
     (Real.smoothTransition.le_one _)⟩

lemma torMask_one (hx : x ∈ ringSet) : torMask x = 1 := by
  unfold torMask
  rw [Real.smoothTransition.one_of_one_le (by rarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by rarith [hx.2]), one_mul]

lemma torMask_support (hx : torMask x ≠ 0) : rad x ∈ Icc (1/256) (9/40) := by
  unfold torMask at hx
  constructor
  · by_contra! h
    exact hx (by rw [Real.smoothTransition.zero_of_nonpos (by rarith [h]), zero_mul])
  · by_contra! h
    have e : 9 - 40 * rad x ≤ 0 := by rarith [h]
    exact hx (by rw [Real.smoothTransition.zero_of_nonpos e, mul_zero])

lemma torMask_annular : Annular torMask := by
  refine ⟨rad ⁻¹' Icc (1/256) (9/40), (isCompact_closedBall 0 (9/40)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) ?_, ?_, fun _ => torMask_support⟩
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans hx.2)
  · norm_num

lemma torMask_smooth : ContDiff ℝ ∞ torMask := by
  apply torMask_annular.smooth_off
  intro x hx
  unfold torMask
  have := contDiffAt_rad (k := ∞) hx
  fun_prop

lemma mask_torMask : Mask torMask := by
  refine ⟨torMask_smooth, rad ⁻¹' Icc (1/256) (9/40), (isCompact_closedBall 0 (9/40)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) ?_, ?_, fun _ => torMask_support⟩
  · exact fun _ hx => mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans hx.2)
  · intro x hx
    refine ⟨?_, ((norm_le_rad _).trans hx.2).trans_lt (by norm_num)⟩
    rintro rfl; norm_num at hx

lemma blend_zero (g : Mat 4 4) : blend 0 g = eta 4 := by simp [blend]
lemma blend_one (g : Mat 4 4) : blend 1 g = g := by
  have e : Real.smoothTransition 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp [blend, e]

lemma blend_smooth : ContDiff ℝ ∞ (Function.uncurry blend) := by
  unfold Function.uncurry blend
  fun_prop

lemma torMet_eq (g : Coeff) (j : ℤ) (hx : x ∈ ringSet) :
    torMet g j x = recenter j g x := by
  simp only [torMet, wrapFun, ring_wrap hx, torMask_one hx, blend_one]

lemma torInv_eq (g : Coeff) (j : ℤ) (hx : x ∈ ringSet) :
    torInv g j x = (recenter j g x)⁻¹ := by
  rw [torInv, torMet_eq _ _ hx]

lemma torMet_per (g : Coeff) (j : ℤ) : TPer (torMet g j) := tPer_wrapFun _

lemma torMet_recenter (g : Coeff) (i j : ℤ) :
    torMet (recenter i g) j = torMet g (j+i) := by
  simp [torMet, recenter_add]

/-- Metric extension in terms of look in a larger mask. -/
lemma torMet_via : ∃ θ : V 4 → ℝ, Mask θ ∧ ∀ g j x,
    torMet g j x = blend (wrapFun torMask x) (look j θ g x) := by
  obtain ⟨θ, h, e⟩ := mask_torMask.enlarge
  refine ⟨θ, h, fun g j x => ?_⟩
  rw [torMet, look_apply]
  simp only [wrapFun]
  by_cases hz : torMask (wrap x) = 0
  · rw [hz, blend_zero, blend_zero]
  · rw [e.self_of_nhdsSet _ (subset_closure (show wrap x ∈ Function.support torMask from hz)), one_smul]
    rfl

/-! ## Slicing -/

private lemma map_pos (u : ℝ) (hp : 0 ≤ u) (hq : u ≤ 1)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < u*x + (1-u)*y := by
  rcases hp.eq_or_lt with e|e
  · simpa [← e]
  exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg (sub_nonneg.mpr hq) hy.le)

private lemma spike (w : V 4) : bil (Matrix.single 0 0 1) w w = w 0 ^ 2 := by
  rw [bil, Matrix.single_mulVec, one_mul, pow_two]
  exact dotProduct_single _ _ _

lemma blend_sliced (t : ℝ) {g : Mat 4 4} (hg : Sliced g) :
    Sliced (blend t g) := by
  have hs : Matrix.IsSymm (blend t g) := by
    have hj : Matrix.IsSymm (Matrix.single 0 0 1 : Mat 4 4) := by simp [Matrix.IsSymm]
    exact ((hg.isSymm.sub (hj.smul _)).smul _).add ((sliced_eta 4).isSymm.smul _)
  have hn : ∃ w, bil (blend t g) w w < 0 := by
    rcases le_total 1 (2*t) with e|e
    · obtain ⟨w, h⟩ := hg.exists_neg
      refine ⟨w, ?_⟩
      simp only [blend, Real.smoothTransition.one_of_one_le e, one_smul, sub_self,
        zero_smul, add_zero, sub_bil, smul_bil, spike]
      exact sub_neg.mpr (h.trans_le (mul_nonneg
        (mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)) (sq_nonneg _)))
    · refine ⟨Pi.single 0 1, ?_⟩
      rw [← neg_pos]
      simp only [blend, add_bil, smul_bil, sub_bil, spike, bil_eta_single_zero,
        Pi.single_eq_same, one_pow, mul_one,
        Real.smoothTransition.one_of_one_le (show 1 ≤ 2*(1-t) by rarith [e]), one_mul]
      rw [bil_single, neg_add, ← mul_neg, ← mul_neg]
      apply map_pos _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      · rarith [sq_nonneg (g 0 0 - 1 / 2)]
      · norm_num
  obtain ⟨w, hn⟩ := hn
  refine sliced_of_pos hs hn ?_
  intro v hv hz
  simp only [blend, add_bil, smul_bil, sub_bil, spike, hv, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero]
  exact map_pos _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) _ _
    ((sliced_iff_pos.mp hg).2 v hv hz) ((sliced_iff_pos.mp (sliced_eta 4)).2 v hv hz)

/-- Uniform compact range for metric extension. -/
def extRange (K : Set (Mat 4 4)) :=
  insert (eta 4) (Function.uncurry blend '' (Icc 0 1 ×ˢ K))

lemma extRange_compact {K : Set (Mat 4 4)} (h : IsCompact K) : IsCompact (extRange K) :=
  ((isCompact_Icc.prod h).image blend_smooth.continuous).insert _

lemma extRange_sliced {K : Set (Mat 4 4)} (h : ∀ g ∈ K, Sliced g) :
    ∀ g ∈ extRange K, Sliced g := by
  rintro _ (rfl|⟨⟨t, g⟩, ⟨_, hg⟩, rfl⟩)
  · exact sliced_eta _
  · exact blend_sliced _ (h _ hg)

lemma torMet_mem {K : Set (Mat 4 4)} {g : Coeff} (h : ∀ x, x ≠ 0 → g x ∈ K) (j : ℤ) (x : V 4) :
    torMet g j x ∈ extRange K := by
  by_cases hz : wrap x = 0
  · simp [torMet, wrapFun, hz, mask_torMask.at_zero, blend_zero, extRange]
  exact Or.inr ⟨(_, _), ⟨torMask_range _, h _ ((dy_eq_zero j).not.mpr hz)⟩, rfl⟩

/-! ## Macroscopic fields -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jets of smooth standard functions on standard compacta. -/
lemma jet_on_compact {B : Budget} {j : ℕ} (hb : Budget.level j ≤ B)
    {K : Hy (Set E)} (hK : Std j K) (hc : Ev (IsCompact K))
    {f : Hy (E → F)} (hf : Std j f) (h : Ev (∀ x ∈ K, ContDiffAt ℝ ∞ f x))
    {x : Hy E} (hx : Ev (x ∈ K)) :
    AllJetAt B 1 f x := by
  intro n
  have hn : Ev (∀ x ∈ K, ContDiffAt ℝ n f x) :=
    h.mono fun h x hx => (h x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hbound := hK.map₂ hf fun K f => sSup (jnorm n f '' K)
  refine JetAt.of_bound (hbound.level_bound.mono hb) ?_
  filter_upwards [hn, hx, hc] with i h hx hc
  have hp : ContinuousOn (jnorm n f) K :=
    fun x hx => (h x hx).continuousAt_jnorm.continuousWithinAt
  exact ⟨h _ hx, le_csSup (hc.image_of_continuousOn hp).bddAbove (mem_image_of_mem _ hx)⟩

section

variable [Zoom] {u : Hy (V 4 → E)}

/-- Macroscopic fields on the cylinder. -/
def Mac (u : Hy (V 4 → E)) := ∀ n : ℕ, u ≲g[subp, cdGauge n] 1

lemma Mac.fine (h : Mac u) : Fine u := fun n => (h n).mem

lemma GoodMetric.mac {g : Hy Coeff} (h : GoodMetric g) : Mac g := h.bound

lemma Mac.isCd (h : Mac u) (n : ℕ) : Ev (IsCd n u) := by
  obtain ⟨a, h, _⟩ := h n
  exact h.mono fun e => e.isCd

omit [Zoom] in
lemma look_jet {B : Budget} {A : Hy ℝ} {η : V 4 → ℝ} {n : ℕ}
    (h : u ≲g[B, cdGauge n] A) (hη : Mask η) (j : Hy ℤ) (x : Hy (V 4)) :
    JetAt B n A (look j η u) x := by
  obtain ⟨a, h, ha⟩ := h
  obtain ⟨C, _, hc⟩ := look_cd_bound (E := E) hη n
  have hb : C*a ≲[B] A := by ugrow [ha]
  apply JetAt.of_bound hb
  filter_upwards [h] with i h using
    ⟨(contDiff_look hη (WithTop.coe_le_coe.mpr le_top) j h.isCd).contDiffAt, hc _ _ _ h x⟩

lemma Mac.lookField (h : Mac u) {η : V 4 → ℝ} (hη : Mask η) (j : Hy ℤ) :
    MacField (look j η u) :=
  ⟨.of_forall (tPer_look _ _ _), fun x n => look_jet (h n) hη j x⟩

lemma MacField.wrapped {η : V 4 → E} (hs : Short η) (hc : ContDiff ℝ ∞ η) :
    MacField (wrapFun η) := by
  refine ⟨.of_forall (tPer_wrapFun η), ?_⟩
  intro x n
  have h : AllJetAt subp 1 η (wrap x) :=
    .of_compact (isCompact_closedBall (0 : V 4) (1/2)) (fun _ _ => hc.contDiffAt)
      (.of_forall (mem_closedBall_zero_iff.mpr (norm_wrap _)))
  refine ⟨.of_forall ((hs.contDiff_wrap hc).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  simpa only [hs.jnorm_wrap] using (h n).bound

variable [Early] {g : Hy Coeff}

lemma GoodTor.inv (h : GoodTor g) : Macro g⁻¹ := by
  refine ⟨⟨h.per.mono fun hp => hp.map Inv.inv, fun x => ?_⟩, ?_⟩
  · obtain ⟨K, hK, hr⟩ := h.range
    exact (h.jet x).comp_left (jet_on_compact mac_subp hK (hr.mono And.left)
      (.const Inv.inv) (hr.mono fun e _ hx => contDiffAt_matrix_inv (e.2.1 _ hx).det_ne)
      (hr.mono fun e => e.2.2 x))
  · exact h.sliced.mono fun e x => (e x).isSymm.inv

lemma GoodMetric.torMet_good (hg : GoodMetric g) (j : Hy ℤ) :
    GoodTor (torMet g j) := by
  obtain ⟨K, hK, hr⟩ := hg.range
  refine ⟨⟨.of_forall (torMet_per _ _), ?_⟩, _, hK.map extRange, hr.mono fun e =>
    ⟨extRange_compact e.1, extRange_sliced e.2.1, torMet_mem e.2.2 _⟩⟩
  obtain ⟨θ, hθ, e⟩ := torMet_via
  intro x
  have hm := MacField.wrapped mask_torMask.short torMask_smooth
  have hlook := hg.mac.lookField hθ j
  let Q := Metric.closedBall (0 : V 4) (1/2)
  have hS := hK.map fun K => Icc (0:ℝ) 1 ×ˢ
    ((fun p => θ p.1 • p.2) '' (Q ×ˢ insert 0 K))
  refine ((hm.jet x).prodMk (hlook.jet x)).comp_left
    (jet_on_compact mac_subp hS ?_ (.const (Function.uncurry blend))
      (.of_forall (fun _ _ => blend_smooth.contDiffAt)) ?_) |>.congr
        (.of_forall (Eventually.of_forall (e g j)))
  · filter_upwards [hr] with i hr
    exact isCompact_Icc.prod (((isCompact_closedBall ..).prod (hr.1.insert _)).image
      ((hθ.smooth.continuous.comp continuous_fst).smul continuous_snd))
  · filter_upwards [hr, hg.mac.isCd 0] with i hr h
    refine ⟨torMask_range _, ⟨wrap x, g (dy j (wrap x))⟩, ⟨mem_closedBall_zero_iff.mpr (norm_wrap _), ?_⟩,
      (look_apply ..).symm⟩
    by_cases hz : dy j (wrap x) = 0
    · exact Or.inl ((congrArg g hz).trans h.at_zero)
    · exact Or.inr (hr.2.2 _ hz)

lemma GoodMetric.macroInv (hg : GoodMetric g) (j : Hy ℤ) :
    Macro (torInv g j) :=
  (hg.torMet_good j).inv

end

/-! ## Localization and regularity -/

lemma torInv_recenter (g : Coeff) (i j : ℤ) :
    torInv (recenter i g) j = torInv g (j+i) := by
  funext x
  simp only [torInv, torMet_recenter]

section

variable {u : V 4 → E} {w : ℝ → ℝ} {s A : ℝ} {g : Coeff}

lemma h_isCd (h : H s w u A) : IsCd 0 u :=
  (isCd_iff_spot (by decide)).mpr ⟨h.1, fun j => contDiff_zero.mpr (h.2 j).continuous⟩

lemma y_isCd (h : Y g w u A) : IsCd 0 u :=
  (isCd_iff_spot (by decide)).mpr ⟨h.1, fun j => contDiff_zero.mpr (h.2 j).continuous⟩

lemma x_isCd (h : X g w u A) : IsCd 2 u :=
  (isCd_iff_spot (by decide)).mpr ⟨h.1, fun j => (h.2 j).2.1⟩

lemma h_recenter (h : H s w u A) (i : ℤ) : H s w (recenter i u) A :=
  ⟨(h_isCd h |>.recenter i).at_zero, fun j => by rw [spot_recenter]; exact h.2 _⟩

lemma y_recenter (h : Y g w u A) (i : ℤ) : Y (recenter i g) w (recenter i u) A :=
  ⟨(y_isCd h |>.recenter i).at_zero, fun j => by simp only [spot_recenter, torInv_recenter]; exact h.2 _⟩

lemma x_recenter (h : X g w u A) (i : ℤ) : X (recenter i g) w (recenter i u) A :=
  ⟨(x_isCd h |>.recenter i).at_zero, fun j => by simp only [spot_recenter, torInv_recenter]; exact h.2 _⟩

/-- H minus-half is stronger than Y. -/
lemma ht_to_yt {a : Coeff} (h : Ht (-(1/2)) w u A) :
    Yt a w u A := by
  refine ⟨h.nonneg, h.per, h.continuous, ?_⟩
  intro k m z hz
  have hz' : Atom 0 4 k m z :=
    ⟨hz.m1, hz.mle, hz.band, hz.size, by
      rw [zero_wave]
      exact L_valid.mono L_valid.zero (Real.sqrt_nonneg _)⟩
  simpa using h.bound hz'

lemma h_to_y (h : H (-(1/2)) w u A) : Y g w u A :=
  ⟨h.1, fun j => ht_to_yt (h.2 j)⟩

variable [TorAPI] [FiniteDimensional ℝ E] (hw : ∀ k ≥ 1, 0 < w k)

include hw

lemma ht_separated : (Ht (E := E) s w).Separated :=
  bands.yt_separated (fun _ hk =>
    mul_pos (Real.rpow_pos_of_pos (one_pos.trans_le hk) _) (hw _ hk)) contDiff_const

lemma h_separated : (H (E := E) s w).Separated :=
  fun _ h => spot_ext h.1 rfl (fun j => by rw [map_zero]; exact ht_separated hw (h.2 j))

lemma x_separated : (X (E := E) g w).Separated :=
  fun _ h => spot_ext h.1 rfl (fun j => by rw [map_zero]; exact ht_separated hw (h.2 j).1)

lemma y_separated (hg : ∀ j, ContDiff ℝ 1 (torInv g j)) : (Y (E := E) g w).Separated :=
  fun _ h => spot_ext h.1 rfl (fun j => by rw [map_zero]; exact bands.yt_separated hw (hg j) (h.2 j))

end

section

variable {u : Hy (V 4 → E)} {w : Hy (ℝ → ℝ)} {s A : Hy ℝ} {g : Hy Coeff}
  {R : Hy ℝ → Hy ℝ → Prop}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hRecenter (h : GBound R (H s w) u A) (i : Hy ℤ) :
    GBound R (H s w) (recenter i u) A :=
  h.map (.of_forall (fun _ h => h_recenter h i))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hCd (h : GBound R (H s w) u A) :
    Ev (IsCd 0 u) := by
  obtain ⟨_, h, _⟩ := h
  exact h.mono h_isCd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xRecenter (h : GBound R (X g w) u A) (i : Hy ℤ) :
    GBound R (X (recenter i g) w) (recenter i u) A :=
  h.map (.of_forall (fun _ h => x_recenter h i))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.xCd (h : GBound R (X g w) u A) :
    Ev (IsCd 2 u) := by
  obtain ⟨_, h, _⟩ := h
  exact h.mono x_isCd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.yRecenter (h : GBound R (Y g w) u A) (i : Hy ℤ) :
    GBound R (Y (recenter i g) w) (recenter i u) A :=
  h.map (.of_forall (fun _ h => y_recenter h i))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.yCd (h : GBound R (Y g w) u A) :
    Ev (IsCd 0 u) := by
  obtain ⟨_, h, _⟩ := h
  exact h.mono y_isCd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.htToYt (h : GBound R (Ht (-(1/2)) w) u A) :
    GBound R (Yt g w) u A :=
  h.map (.of_forall (fun _ => ht_to_yt))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hToY (h : GBound R (H (-(1/2)) w) u A) :
    GBound R (Y g w) u A :=
  h.map (.of_forall (fun _ => h_to_y))

variable [Zoom]

lemma Moderate.positive (hw : Moderate w) : Ev (∀ k ≥ 1, 0 < w k) :=
  ev_forall.mpr fun _ => ev_imp.mpr hw.pos

variable [TorAPI] [FiniteDimensional ℝ E]

lemma Moderate.hSep (hw : Moderate w) : Ev ((H (E := E) s w).Separated) :=
  hw.positive.mono fun e => h_separated e

lemma Moderate.xSep (hw : Moderate w) : Ev ((X (E := E) g w).Separated) :=
  hw.positive.mono fun e => x_separated e

lemma Moderate.ySep [Early] (hw : Moderate w) (hg : GoodMetric g) :
    Ev ((Y (E := E) g w).Separated) := by
  have ht : Ev (∀ j, ContDiff ℝ 1 (torInv g j)) :=
    ev_forall.mpr fun j => (hg.macroInv j).cd 1
  exact (hw.positive.and ht).mono fun e => y_separated e.1 e.2

end

section

variable {u : Hy (V 4 → E)} {w v : Hy (ℝ → ℝ)} {s t A d : Hy ℝ}
  {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [hr : GRel R B]
include hr

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.htCompare (h : GBound R (Ht s w) u A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^t * v k ≲[B] d * k^s * w k) :
    GBound R (Ht t v) u (d*A) := by
  refine h.ytWeight ?_
  intro k hk
  ugrow [hk, hw k hk]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.htWeaken (h : GBound R (Ht s w) u A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^t * v k ≲[B] k^s * w k) :
    GBound R (Ht t v) u A := by
  refine h.ytMono ?_
  intro k hk
  ugrow [hk, hw k hk]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hCompare (h : GBound R (H s w) u A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^t * v k ≲[B] d * k^s * w k) :
    GBound R (H t v) u (d*A) :=
  h_iff.mpr ⟨(h_iff.mp h).1, fun j => (h.hSpot j).htCompare hw⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.hWeaken (h : GBound R (H s w) u A)
    (hw : ∀ k : Hy ℝ, Ev (1 ≤ k) → k^t * v k ≲[B] k^s * w k) :
    GBound R (H t v) u A :=
  h_iff.mpr ⟨(h_iff.mp h).1, fun j => (h.hSpot j).htWeaken hw⟩

end

/-! ## Smoothing operator -/

section

variable [FiniteDimensional ℝ E]

/-- Low pass smoothing on the cylinder (arbitrary real frequency ≥1). -/
def cylLow (L : ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  putSpots.comp (LinearMap.pi fun j => (low L).comp (spot j))

lemma cylLow_apply (L : ℝ) (u : V 4 → E) :
    cylLow L u = putSpots (fun j => low L (spot j u)) := rfl

attribute [irreducible] cylLow

lemma sub_cylLow (L : ℝ) {u : V 4 → E} (h : u 0 = 0) :
    u - cylLow L u = putSpots (fun j => spot j u - low L (spot j u)) := by
  rw [cylLow_apply]
  exact (congrArg (· - _) (putSpots_spot h).symm).trans (map_sub _ _ _).symm

lemma recenter_cylLow (i : ℤ) (L : ℝ) (u : V 4 → E) :
    recenter i (cylLow L u) = cylLow L (recenter i u) := by
  simp only [cylLow_apply, recenter_putSpots, spot_recenter]

lemma cylLow_echo (L : ℝ) {p : ℕ} {u : V 4 → E} (hu : Echo p u) :
    Echo p (cylLow L u) := by
  rw [echo_iff_recenter] at hu ⊢
  rw [recenter_cylLow, hu]

lemma cylLow_twists (L : ℝ) {p : ℕ} {z : Circle} {u : Fin 2 → V 4 → E} (hu : Twists p z u) :
    Twists p z (fun i => cylLow L (u i)) :=
  hu.map _ (fun _ => recenter_cylLow ..)

end

/-! ## Cd through patches -/

section

variable {u : Hy (V 4 → E)} {B : Budget} {n : ℕ} {A : Hy ℝ}

private lemma jets_uniform {v : Hy (ℤ → V 4 → E)}
    (h : ∀ (j : Hy ℤ) (x : Hy (V 4)), JetAt B n A (v j) x) :
    ∃ a : Hy ℝ, a ≲[B] A ∧ Ev (∀ j, ContDiff ℝ n (v j) ∧ ∀ x, jnorm n (v j) x ≤ a) := by
  have hc : Ev (∀ j, ContDiff ℝ n (v j)) := by
    simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun j => ev_forall.mpr fun x => (h j x).cd
  obtain ⟨C, hC, _, hb⟩ := B.uniform (fun _ => True)
    (fun p : ℤ × V 4 => jnorm n (v p.1) p.2) (fun _ => A)
    (fun _ _ => (h _ _).bound)
  refine ⟨C*|A|, by ugrow [B.bound_one.mpr hC], ?_⟩
  filter_upwards [hc, hb] with i hc hb using
    fun j => ⟨hc j, fun x => (le_abs_self _).trans (hb (j, x) trivial)⟩

lemma cd_patchSum {v : Hy (ℤ → V 4 → E)} {η : V 4 → ℝ}
    (hη : Mask η) (h : ∀ (j : Hy ℤ) (x : Hy (V 4)), JetAt B n A (v j) x) :
    patchSum η v ≲g[B, cdGauge n] A := by
  obtain ⟨C, _, hb⟩ := patchSum_cd_bound (E := E) hη.annular
    (hη.isCd.of_le (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  obtain ⟨a, ha, h⟩ := jets_uniform h
  exact ⟨C*a, h.mono fun e => hb _ _ (fun j => (e j).1) (fun j => (e j).2), by ugrow [ha]⟩

lemma cd_iff_spot :
    u ≲g[B, cdGauge n] A ↔ Ev (u 0 = 0) ∧
      ∀ (j : Hy ℤ) (x : Hy (V 4)), JetAt B n A (spot j u) x := by
  constructor
  · intro h
    refine ⟨?_, look_jet h mask_spotIn⟩
    obtain ⟨_, h, _⟩ := h
    exact h.mono fun e => e.isCd.at_zero
  · rintro ⟨hz, h⟩
    exact (cd_patchSum mask_spotOut h).congr (hz.mono putSpots_spot)

lemma Fine.isCd (h : Fine u) (n : ℕ) : Ev (IsCd n u) :=
  (h n).mono fun ⟨_, hu⟩ => hu.isCd

lemma Fine.recentered (h : Fine u) (j : Hy ℤ) : Fine (recenter j u) :=
  fun n => (h n).mono fun ⟨a, hu⟩ => ⟨a, hu.recenter _⟩

variable [Zoom]

lemma Mac.recentered (h : Mac u) (j : Hy ℤ) : Mac (recenter j u) :=
  fun n => (h n).map (.of_forall (fun _ hu => hu.recenter _))

lemma GoodMetric.recentered {g : Hy Coeff} (h : GoodMetric g) (j : Hy ℤ) :
    GoodMetric (recenter j g) := by
  obtain ⟨K, hK, e⟩ := h.range
  exact ⟨h.mac.recentered j, K, hK, e.mono fun h =>
    ⟨h.1, h.2.1, fun x hx => h.2.2 _ ((dy_eq_zero _).not.mpr hx)⟩⟩

end

lemma look_eventuallyEq {η : V 4 → ℝ} (j : ℤ) (u : V 4 → E)
    (hx : x ∈ ringSet) (hη : ∀ᶠ y in 𝓝 x, η y = 1) :
    look j η u =ᶠ[𝓝 x] recenter j u := by
  have hb : ∀ᶠ y in 𝓝 x, ‖y‖ < 1/2 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds ((ring_norm hx).trans_lt (by norm_num)))
  filter_upwards [hb, hη] with y hy e
  rw [look_eq _ _ _ hy, e, one_smul, recenter_apply]

lemma recenter_jet {B : Budget} {n : ℕ} {A : Hy ℝ} {u : Hy (V 4 → E)}
    (h : u ≲g[B, cdGauge n] A) (j : Hy ℤ) {x : Hy (V 4)} (hx : Ev (x ∈ ringSet)) :
    JetAt B n A (recenter j u) x := by
  obtain ⟨η, hη, e, _⟩ := exists_mask ring_compact (fun _ hx =>
    ⟨ring_ne hx, (ring_norm hx).trans_lt (by norm_num)⟩)
  refine (look_jet h hη j x).congr ?_
  exact hx.mono fun hx => (look_eventuallyEq j u hx (e.filter_mono (nhds_le_nhdsSet hx))).symm

end Rig.Spaces

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
