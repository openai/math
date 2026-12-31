module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Mistake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKAlignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# Compact gauges in the disk

Realization of gauges and pullback calculus near the background.

A map identity near the wall has a well-defined conformal gain. To
estimate its action to first order we divide its displacement by
the defining function; on that variable even the gain depends
smoothly near the background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

/-!
## Gauge representatives

We realize the alignment gauges by exactly periodic real fields with
the required reflection and support properties. At this stage the lab
phase is just a parameter. The construction over all phases admits
joint lifts; this lets us use different windows at the same time.
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

/-! ## Scales for window estimates -/

-- Price of M, coarse inverse width exponent (Jacobi fields),
-- and a finer one (alignment gauges)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.CanvasNotation] notation "Pₘ" => (SmoothBranching.ADS.Block.s 600 : ℝ)
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.CanvasNotation] notation "Uₘ" => ((SmoothBranching.ADS.Block.s 600 : ℝ) / 10^8)
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.CanvasNotation] notation "Fₘ" => (SmoothBranching.ADS.Design.c 150 : ℝ)

/-! ## Periodic blending -/

namespace Lining

def bias (t : ℝ) : ℝ := Real.smoothTransition t
def hop (n : ℤ) : V 4 := tx (n • (2*π)) 0
def lap (t : ℝ) : ℤ := -(toIcoDiv Real.two_pi_pos 0 t)
def tuck (x : V 4) : V 4 := x + hop (lap (x 0))

def join (f : V 4 → V 4) (x : V 4) : V 4 :=
  f x + bias (x 0) • (f (x + hop (-1)) - f x)

def blend (f : V 4 → V 4) (x : V 4) : V 4 := join f (tuck x)

lemma hop_add (n m) : hop (n+m) = hop n + hop m := by
  rw [hop,hop,hop,add_smul,← tx_add,add_zero]

lemma hop_time (n) (x : V 4) : (x + hop n) 0 = x 0 + n • (2*π) := by
  rw [Pi.add_apply,hop,tx_zero]

lemma lap_eq (n) (x : V 4) :
    lap (x 0) = n ↔ (x + hop n) 0 ∈ Set.Ico 0 (2*π) := by
  rw [lap, neg_eq_iff_eq_neg, toIcoDiv_eq_iff, neg_smul, sub_neg_eq_add,
    zero_add, hop_time]

lemma blend_period (f) (x) : blend f (x + tx (2*π) 0) = blend f x := by
  rw [blend,blend,tuck,tuck,Pi.add_apply,tx_zero,lap,lap,toIcoDiv_add_right]
  rw [show tx (2*π) 0 = hop 1 by rw [hop,one_smul],
    add_assoc,← hop_add,neg_add_rev,add_neg_cancel_left]

lemma range (x) : tuck x 0 ∈ Set.Ico 0 (2*π) := (lap_eq ..).mp rfl

lemma blend_germ (f) (x) :
    blend f =ᶠ[𝓝 x] fun y => join f (y + hop (lap (x 0))) := by
  let n := lap (x 0)
  have : Continuous (fun y : V 4 => (y + hop n) 0) :=
    (continuous_apply _).comp (continuous_id.add continuous_const)
  filter_upwards [this.continuousAt.eventually
    (Ioo_mem_nhds (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (range x).1) (range x).2)] with y hy
  rw [blend,tuck]
  rcases le_or_gt 0 ((y + hop n) 0) with h | h
  · rw [(lap_eq n y).mpr ⟨h,hy.2⟩]
  have he : (y + hop (n+1)) 0 = (y + hop n) 0 + 2*π := by
    rw [hop_add,← add_assoc,hop_time,one_smul]
  have hu : (y + hop (n+1)) 0 ∈ Set.Ico 1 (2*π) := by
    rw [he]
    exact ⟨by linarith only [hy.1, Real.two_le_pi], add_lt_of_neg_left _ h⟩
  rw [(lap_eq _ y).mpr ⟨zero_le_one.trans hu.1,hu.2⟩,join,join,bias,bias,
    Real.smoothTransition.one_of_one_le hu.1, Real.smoothTransition.zero_of_nonpos h.le,
    zero_smul, one_smul, add_sub_cancel, add_zero, add_assoc, ← hop_add, add_neg_cancel_right]

lemma defHop (x : V 4) (n) : defZ (x + hop n) = defZ x := by
  rw [defZ,defZ,sp_add,hop,sp_tx,add_zero]

end Lining

/-! ## Support and reflection -/

def ice : V 4 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap (-eta 4).mulVecLin

lemma ice_tx (t : ℝ) (x : V 3) : ice (tx t x) = tx t (-x) := by
  rw [show ice (tx t x) = WGeo.Yard.flip (tx t x) from (flip_eq _).symm,
    WGeo.Yard.flip, sp_tx, tx_zero]

lemma ice_ice (x) : ice (ice x) = x := by
  rw [← tx_sp x, ice_tx, ice_tx, neg_neg]

lemma defZ_ice (x) : defZ (ice x) = defZ x := by
  rw [← tx_sp x, ice_tx, defZ, defZ, sp_tx, sp_tx,
    sph.factor, sph.factor, neg_dotProduct, dotProduct_neg, neg_neg]

lemma reads_ice [Zoom] {x : KV 4} {y : Hy (V 4)} (h : Reads x y) :
    Reads (Lab.mirDisk *ᵥ x) (ice y) := by
  suffices Reads Lab.mirDisk (-eta 4) from this.mulVec h
  intro i j
  rw [Lab.mirDisk, eta, Matrix.diagonal_neg]
  dsimp only
  by_cases e : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp; exact .one
    · simp; exact Reads.one.neg
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ e]; exact .zero

open scoped CanvasNotation
set_option linter.unusedSectionVars false
variable [Request] [Design] [Block]

abbrev Brush := V 4 → V 4
abbrev KBrush := KV 4 → KV 4

structure Rag (f : Hy Brush) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  compact : Ev (∀ x, defZ x ≤ stepR Fₘ → f x = 0)

structure Hem (f : Hy Brush) : Prop extends Rag f where
  faint (x : Hy (V 4)) : Faint (-Fₘ) Fₘ f x
  period : Ev (Function.Periodic f (tx (2*π) 0))

structure Selvage (f : Hy Brush) : Prop extends Hem f where
  mirror : Ev (∀ x, f (ice x) = ice (f x))

/-- A periodic representative of a gauge. -/
structure Lining (X : KBrush) (f : Hy Brush) : Prop extends Selvage f where
  model : ModelsOn X f Set.univ

variable [Collar.Theory]

namespace Rag
variable {f : Hy Brush}

lemma global (hf : Rag f)
    (h : ∀ x : Hy (V 4), Ev (0 ≤ defZ x) → Faint (-Fₘ) Fₘ f x)
    (x : Hy (V 4)) : Faint (-Fₘ) Fₘ f x := by
  by_cases hx : Ev (0 ≤ defZ x)
  · exact h _ hx
  refine (Faint.const RPrice.zero).congr ?_
  filter_upwards [ev_not.mpr hx, hf.compact] with _ hx hf
  filter_upwards [Still.Z.smooth.continuous.continuousAt.eventually (gt_mem_nhds (not_le.mp hx))]
    with y hy using hf _ (hy.le.trans (stepR_pos _).le)

end Rag

namespace Lining
open Ultra.Extensions

variable {X : KBrush} {f : Hy Brush}

def frost (f : Brush) : Brush := fun x => (2:ℝ)⁻¹ • (f x + ice (f (ice x)))

lemma reflect (hf : Hem f) (h : ModelsOn X f Set.univ)
    (hx : ∀ x, X (Lab.mirDisk *ᵥ x) = Lab.mirDisk *ᵥ X x) :
    Lining X (frost f) where
  smooth := hf.smooth.mono fun h =>
    (contDiff_const (c := (2:ℝ)⁻¹)).smul (h.add (ice.contDiff.comp (h.comp ice.contDiff)))
  compact := hf.compact.mono fun h x hx => by
    rw [frost,h x hx,h _ (by rw [defZ_ice]; exact hx),map_zero,add_zero,smul_zero]
  period := hf.period.mono fun h x => by
    rw [frost,frost,h,map_add,ice_tx,neg_zero,h]
  mirror := .of_forall fun x => by rw [frost,frost,ice_ice,map_smul,map_add,ice_ice,add_comm]
  faint x := by
    simpa only [zero_add] using!
      (Faint.const (RPrice.const (2:ℝ)⁻¹)).smul
        ((hf.faint x).add (((hf.faint _).comp_sub (Faint.linear ice)).map ice))
  model x _ y hy := by
    have a := h (Set.mem_univ _) (reads_ice hy)
    rw [hx] at a
    -- apply mirror twice
    have d := reads_ice a
    have b := h (Set.mem_univ _) hy
    have e := reads_ice (reads_ice b)
    simp only [ice_ice] at e
    rw [e.eq b (.of_forall rfl)] at d
    have t : Reads ((2:K)⁻¹) ((2:ℝ)⁻¹) := (Reads.ofNat 2).inv (by norm_num)
    simpa only [← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]
      using! t.smul (b.add d)

def Cycles (X : KBrush) : Prop :=
  ∀ t x j, IntK j → X (ktx (t+2*K.pi*j) x) = X (ktx t x)

lemma across (h : ModelsOn X f Set.univ) (hc : Cycles X)
    {x} {y : Hy (V 4)} (hy : Reads x y) (n : Hy ℤ)
    (hm : Moderate ((y + hop n) 0)) : Reads (X x) (f (y + hop n)) := by
  let t := K.of ((y + hop n) 0)
  have hj : IntK ((t-x 0)/(2*K.pi)) := by
    refine ⟨n, ((hm.reads.sub (hy 0)).div ((Reads.ofNat 2).mul (Reads.real π))
      (mul_ne_zero (by norm_num) K.pi_ne_zero)).congr (.of_forall ?_)⟩
    intro
    rw [hop_time, add_sub_cancel_left, zsmul_eq_mul,
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have e := hc (x 0) (ksp x) _ hj
  rw [ktx_ksp, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_ne_zero), add_sub_cancel] at e
  rw [← e]
  apply h trivial
  refine (hm.reads.ktx hy.ksp).congr (.of_forall ?_)
  intro
  rw [← show sp (y + hop n) = sp y by rw [sp_add,hop,sp_tx,add_zero], tx_sp]

lemma blend_model (h : ModelsOn X f Set.univ) (hc : Cycles X) :
    ModelsOn X (blend f) Set.univ := by
  intro x _ y hy
  have ht : Moderate (tuck y 0) :=
    (Moderate.const (2*π)).of_bound (.of_le (.of_forall (range y).1) (.of_forall (range y).2.le))
  have hb : Moderate (bias (tuck y 0)) :=
    (Moderate.const 1).of_bound (.of_le (.of_forall (Real.smoothTransition.nonneg _))
      (.of_forall (Real.smoothTransition.le_one _)))
  have h₁ := across h hc hy _ ht
  have h₂ : Reads (X x) (f (tuck y + hop (-1))) := by
    simp only [tuck, add_assoc, ← hop_add]
    refine across h hc hy _ ?_
    simp only [hop_add, ← add_assoc, hop_time]
    simpa only [tuck, hop_time] using ht.add (Moderate.const ((-1:ℤ) • (2*π)))
  simpa only [sub_self,smul_zero,add_zero] using! h₁.add (hb.reads.smul (h₂.sub h₁))

lemma blend_rag (hf : Rag f) : Rag (blend f) where
  smooth := hf.smooth.mono fun h => by
    have j : ContDiff ℝ ∞ (join f) := h.add <|
      (Real.smoothTransition.contDiff.comp (contDiff_apply ..)).smul
        ((h.comp (contDiff_id.add contDiff_const)).sub h)
    exact contDiff_iff_contDiffAt.mpr fun x =>
      (j.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
        (blend_germ ..)
  compact := hf.compact.mono fun h x hx => by
    rw [blend,join,tuck,h _ (by rw [defHop]; exact hx),
      h _ (by rw [defHop,defHop]; exact hx),sub_self,smul_zero,add_zero]

lemma tuck_near (x : Hy (V 4)) (hx : Ev (0 ≤ defZ x)) :
    ∃ z, Near (𝓝 z) (tuck x) := by
  obtain ⟨s,hs⟩ := Veil.near_sp (show Ev (0 ≤ defZ (tuck x)) by simpa only [tuck,defHop])
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_near
    (.of_forall (Set.Ico_subset_Icc_self (range x)))
  refine ⟨tx t s, ?_⟩
  have : Near (𝓝 (tx t s)) (tx (tuck x 0) (sp (tuck x))) :=
    (ht.prodMk hs).map (txCLE 3).continuous.continuousAt
  simpa only [tx_sp] using this

lemma hem (hf : Rag f)
    (h : ∀ x : Hy (V 4), ∀ z, Near (𝓝 z) x → Faint (-Fₘ) Fₘ f x) :
    Hem (blend f) where
  toRag := blend_rag hf
  period := .of_forall (fun x => blend_period f x)
  faint := (blend_rag hf).global (fun x hx => by
    obtain ⟨z,hz⟩ := tuck_near x hx
    have hj : Faint (-Fₘ) Fₘ (join f) (tuck x) := by
      have hc : ContDiff ℝ ∞ (fun y : V 4 => bias (y 0)) :=
        Real.smoothTransition.contDiff.comp (contDiff_apply ..)
      refine (h _ _ hz).add ?_
      rw [← zero_add (-Fₘ)]
      exact ((Faint.of_near (.of_forall fun _ => hc.contDiffAt) hz).narrow
          (by price [])).smul (((h _ _ (hz.add (.const (hop (-1))))).comp_sub
            (f := fun y => y + hop (-1)) (x := tuck x) Faint.translate).sub (h _ _ hz))
    exact (hj.comp_sub (f := fun y => y + hop (lap (x 0))) (x := x) Faint.translate).congr
      (.of_forall (blend_germ ..)))

/-! ## Realization with exact cutoff -/

lemma reads_z {x : KV 4} {y : Hy (V 4)} (h : Reads x y) :
    Reads (kZ x) (defZ y) :=
  ((Reads.ofNat 2).div (Reads.one.add (Reads.sum fun i _ =>
    (h.ksp i).mul (h.ksp i))) (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).ne').sub .one

variable {p : ℝ}

def trim [UIdx] (p : ℝ) (f : Brush) : Brush :=
  fun x => if defZ x ≤ stepR p then 0 else f x

lemma trim_model (h : ModelsOn X f Set.univ) (hx : ∀ x, kZ x ≤ mon p → X x = 0) :
    ModelsOn X (trim p f) Set.univ := by
  intro x hx' y hy
  by_cases c : Ev (defZ y ≤ stepR p)
  · rw [hx x ((reads_z hy).le (Reads.mon p) c)]
    exact Reads.zero.congr (c.mono fun c => (ite_eq_left c).symm)
  exact (h hx' hy).congr ((ev_not.mpr c).mono fun c => (ite_eq_right c).symm)

lemma price_z_diff {x y : Hy (V 4)} (hy : Ev (0 ≤ defZ y))
    (hd : RPrice p (x - y)) (hp : 0 < p) :
    RPrice p (defZ x - defZ y) := by
  obtain ⟨_,h⟩ := Veil.near_sp hy
  have hc : ContDiff ℝ ∞ (fun z => defZ (tx 0 z)) :=
    Still.Z.smooth.comp ((txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hg : RPrice p (sp x - sp y) := (hd.map (spCLM 3)).congr (.of_forall (sp_sub ..))
  simpa only [defZ,sp_tx] using hg.smooth h hp (.of_forall fun _ => hc.contDiffAt)

lemma buffer (hp : p < Fₘ) :
    Ev (∀ x, defZ x ≤ stepR Fₘ → ∀ y ∈ Metric.closedBall x (stepR Fₘ),
      defZ y ≤ stepR p) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun y =>
    ev_imp.mpr fun hy => ?_
  by_cases h : Ev (0 ≤ defZ y)
  · have hd : RPrice Fₘ (x-y) := .of_le (hy.mono fun hy =>
      (dist_eq_norm' y x) ▸ Metric.mem_closedBall.mp hy)
    filter_upwards [hx, ((RPrice.step Fₘ).sub
      (price_z_diff h hd (by price []))).le hp] with _ hx he
    exact (le_sub_iff_add_le.mpr (by rwa [add_sub_cancel])).trans ((le_abs_self _).trans he)
  exact (ev_not.mpr h).mono fun h => (not_le.mp h).le.trans (stepR_pos _).le

def spoolRaw [UIdx] (p : ℝ) (f : Brush) : Brush := realizeRaw (stepR Fₘ) (trim p f)

variable [FilterTheory] [TransferTheory]

lemma rag (hp : p < Fₘ) : Rag (spoolRaw p f) where
  smooth := .of_forall (realizeRaw_spec ..).1
  compact := (buffer hp).mono fun h x hx => by
    calc
      _ = realizeRaw _ (0 : Brush) x :=
        realizeRaw_local fun y hy => ite_eq_left (h x hx y hy)
      _ = _ := by rw [realizeRaw_zero]; rfl

def sew [UIdx] (p : ℝ) (f : Brush) : Brush := frost (blend (spoolRaw p f))

lemma sew_lining (hp : p < Fₘ) (h : ModelsOn X f Set.univ)
    (hx : ∀ x, kZ x ≤ mon p → X x = 0)
    (hr : ∀ x, Hol X (disc p x)) (hs : Price (-p) X)
    (hc : Cycles X) (hi : ∀ x, X (Lab.mirDisk *ᵥ x) = Lab.mirDisk *ᵥ X x) :
    Lining X (sew p f) := by
  obtain ⟨hm, ht⟩ := (trim_model h hx).realizedOn
    (fun x _ => ⟨Set.subset_univ _, hr x⟩) (max_lt hp (by price []))
    (.of_forall (stepR_pos Fₘ)) ⟨.rfl,.rfl⟩
  refine reflect (hem (rag hp) ?_) (blend_model hm hc) hi
  intro x z hz
  obtain ⟨a,ha⟩ := (RPrice.via_near hz).moderate.exists_norm_value (A := KV 4)
  have r := ((hm.mono (Set.subset_univ _)).rate_of_hol
    (ht.mono (Set.subset_univ _)) (hr a) (fun x _ => hs.apply x)).weaken
      (neg_le_neg hp.le) hp.le
  exact ⟨(rag hp).smooth.mono fun h => .of_forall fun _ => h.contDiffAt,
    fun n => (r mem_disc_self ha n).2⟩

end Lining

variable [Loom]

abbrev RawPhase := ℝ → Clr → ℝ

lemma warp_hol {p : ℝ} {X} (h : Ward.Warp p X) (θ x) :
    Hol (X θ) (disc p x) := by
  intro t ht hd
  refine h.regular.hol (θ,x) trivial ((Arc.const θ).pair ht) ?_
  rw [kBall_eq_disc]
  intro u hu
  exact (show High p (θ-θ) by rw [sub_self]; exact .zero).pair (hd hu)

theorem warp_sew [FilterTheory] [TransferTheory] {p : ℝ} {X}
    (h : Ward.Warp p X) (hp : p < Fₘ) :
    ∃ f : Hy (RawPhase → Brush), ∀ {θ} {a : Hy RawPhase}, Reads θ a → Lining (X θ) (f a) := by
  obtain ⟨g,hg⟩ := h.regular.lifts
  exact ⟨fun a => Lining.sew p (fun y => g (a,y)), fun {θ _} ha =>
    Lining.sew_lining hp (fun _ _ _ hy => hg (subset_kThick trivial) (ha.pair hy))
      (h.compact θ) (warp_hol h θ) (h.price.apply _)
      (fun t x => h.per.time θ t x trivial) (h.invert θ)⟩

end

/-!
## Compact action
-/

open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

/-! ## Smooth functions of near-standard data -/
section
variable [Zoom] {s : Hy ℝ} {p r : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u v : Hy (V 4 → E)}

lemma RPrice.smooth2 {x y : Hy E} {a : E}
    (h : RPrice p (x - y)) (hy : Near (𝓝 a) y) (hp : 0 < p)
    {f : E → F} (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z) :
    RPrice (p + p) (f x - f y - fderiv ℝ f y (x-y)) := by
  have hz (z : Hy E) (hz : Ev (z ∈ segment ℝ y x)) : RPrice p (z - y) :=
    h.of_norm_le (hz.mono fun hz =>
      (mem_closedBall_iff_norm.mp (segment_subset_closedBall_left y x hz)).trans_eq (dist_eq_norm' ..))
  simpa only [sub_zero, zero_add] using
    Faint.deviation (fun z h => .of_near hf ((hz z h).near_of_sub hy hp))
      (.of_forall (fun [UIdx] => convex_segment ..))
      (.of_forall (left_mem_segment ..)) (.of_forall (right_mem_segment ..)) hz

def Stable (s : Hy ℝ) (r : ℝ) (f : E → F) (u : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Veil s x → ∃ a, Shade r u x a ∧ ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ f y

namespace Stable
variable {f : E → F}

lemma mist (h : Stable s r f u) : Mist s r 0 (fun x => f (u x)) := fun x hx =>
  let ⟨_,ha,hf⟩ := h x hx; (ha.comp hf).faint

lemma change (h : Stable s r f u) (hv : Mist s r p (v-u)) (hp : 0 < p) :
    Stable s r f v := fun x hx =>
  let ⟨_,ha,hf⟩ := h x hx; ⟨_,ha.of_sub (hv _ hx) hp,hf⟩

lemma gap (h : Stable s r f u) (hr : 0 ≤ r) (hv : Mist s r p (v-u)) (hp : 0 < p) :
    Mist s r p (fun x => f (v x) - f (u x)) :=
  ((h.change hv hp).mist.sub h.mist).interp hr fun x hx =>
    let ⟨_,ha,hf⟩ := h x hx; (hv.val hx).smooth ha.near hp hf

lemma deriv (h : Stable s r f u) : Stable s r (fderiv ℝ f) u := fun x hx =>
  let ⟨_,ha,hf⟩ := h x hx; ⟨_,ha,hf.mono fun _ h => h.fderiv_right (by simp)⟩

lemma taylor (h : Stable s r f u) (hr : 0 ≤ r) (hv : Mist s r p (v-u)) (hp : 0 < p) :
    Mist s r (p+p) (fun x => f (v x) - f (u x) - fderiv ℝ f (u x) (v x - u x)) :=
  ((h.gap hr hv hp).sub
    ((h.deriv.mist.bilinear hv (ContinuousLinearMap.id ℝ (E →L[ℝ] F))).mono
      (by rw [zero_add]))).interp hr fun x hx =>
    let ⟨_,ha,hf⟩ := h x hx; (hv.val hx).smooth2 ha.near hp hf

lemma disk {g : V 3 × E → F} (hr : 0 ≤ r)
    (hg : ∀ z, ∀ᶠ y in 𝓝 (z, (0:E)), ContDiffAt ℝ ∞ g y) :
    Stable s r g (fun x => (sp x, 0)) :=
  fun _ hx => let ⟨_,hz⟩ := Veil.near_sp hx.wall
              ⟨_,(Shade.space hz hr).pair (.const (.const _)),hg _⟩

end Stable

lemma Mist.grow (h : Mist s r p (u-v)) :
    Mist s r p ((fun x => (sp x, u x)) - (fun x => (sp x, v x))) := by
  refine (Mist.zero.pair h).eq (.of_forall (funext fun _ => Prod.ext (sub_self _).symm rfl))

lemma Mist.base (h : Mist s r p u) :
    Mist s r p ((fun x => (sp x, u x)) - (fun x => (sp x, 0))) :=
  Mist.grow (v:=0) (by simpa only [sub_zero])

end

/-! ## Exact formulas -/

namespace Dew
open SmoothBranching.Extensions

local notation "Ten" => Mat 4 4

def D (z : V 3) : ℝ := 1 + z ⬝ᵥ z
def Z (z : V 3) : ℝ := 2 / D z - 1
def loc (v : V 3 × V 4) : V 3 := v.1 + Z v.1 • sp v.2
def rate (v : V 3 × V 4) : ℝ :=
  1 - 2 * ((v.1 + loc v) ⬝ᵥ sp v.2) / D v.1 / D (loc v)

lemma d_ne (z) : D z ≠ 0 :=
  (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).ne'

lemma rate_eq (v) : Z (loc v) = rate v * Z v.1 := by
  have h : Z v.1 * ((v.1 + loc v) ⬝ᵥ sp v.2) = D (loc v) - D v.1 := by
    rw [← smul_eq_mul, ← dotProduct_smul, show Z v.1 • sp v.2 = loc v - v.1 by
      rw [loc, add_sub_cancel_left], D,D, dotProduct_sub, add_dotProduct, add_dotProduct,
      dotProduct_comm v.1 (loc v), add_sub_add_left_eq_sub,
      add_comm (v.1 ⬝ᵥ v.1), add_sub_add_left_eq_sub]
  rw [rate, mul_comm, mul_sub, mul_one, ← mul_div_assoc, ← mul_div_assoc,
    mul_left_comm, h, Z,Z]
  field_simp [d_ne]
  ring

lemma loc_zero (z) : loc (z, 0) = z := by simp [loc, sp_zero]
lemma rate_one (z) : rate (z, 0) = 1 := by simp [rate, sp_zero]

lemma cd_D : ContDiff ℝ ∞ D :=
  contDiff_const.add (contDiff_id.dotProduct contDiff_id)

lemma cd_loc : ContDiff ℝ ∞ loc :=
  have hz : ContDiff ℝ ∞ Z := (contDiff_const.div cd_D d_ne).sub contDiff_const
  contDiff_fst.add ((hz.comp contDiff_fst).smul (contDiff_sp.comp contDiff_snd))

lemma cd_rate : ContDiff ℝ ∞ rate :=
  contDiff_const.sub (((contDiff_const.mul ((contDiff_fst.add cd_loc).dotProduct
      (contDiff_sp.comp contDiff_snd))).div (cd_D.comp contDiff_fst) (fun _ => d_ne _)).div
    (cd_D.comp cd_loc) (fun _ => d_ne _))

abbrev Spot := V 3 × V 4 × Ten

def params (j : Spot) := (1 + j.2.2, rate (j.1, j.2.1))
def fee (j : Spot) : Ten :=
  lever (params j) (bg (tx 0 (loc (j.1, j.2.1))))

variable [Collar.Theory]

lemma fee_zero (x) : fee (sp x, 0) = bg x := by
  change lever (1 + 0, rate (sp x, 0)) (bg (tx 0 (loc (sp x, 0)))) = _
  rw [add_zero, rate_one, loc_zero, Still.background.eq (y := x) (sp_tx ..), lever_app]
  simp [pull]

lemma smooth_fee (z) : ∀ᶠ j in 𝓝 (z, 0), ContDiffAt ℝ ∞ fee j := by
  have h : ContDiff ℝ ∞ (fun j : Spot => (j.1, j.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hp : ContDiff ℝ ∞ params := (contDiff_const.add (contDiff_snd.comp contDiff_snd)).prodMk
    (cd_rate.comp h)
  have e : params (z, 0) = (1,1) := Prod.ext (add_zero _) (rate_one _)
  filter_upwards [hp.continuous.continuousAt.eventually (e.symm ▸ lever_smooth)] with j hj
  exact (hj.comp j hp.contDiffAt).clm_apply
    (Still.background.smooth.comp ((txCLE 3).contDiff.comp
      (contDiff_const.prodMk (cd_loc.comp h)))).contDiffAt

def trim (f : Brush) : Brush := fun x => (defZ x)⁻¹ • f x

def gain (f : Brush) : V 4 → ℝ := fun x => rate (sp x, trim f x)

def spot (f : Brush) (x : V 4) : Spot := (sp x, trim f x, jacmat f x)

structure Pristine (f : Brush) : Prop where
  smooth : ContDiff ℝ ∞ f
  collar (x) : defZ x = 0 → f =ᶠ[𝓝 x] 0

set_option linter.unusedSectionVars false
namespace Pristine

variable {f : Brush} (h : Pristine f)
include h

lemma trim_eq (x) : defZ x • trim f x = f x := by
  by_cases e : defZ x = 0
  · rw [e,zero_smul]; exact (h.collar x e).eq_of_nhds.symm
  exact smul_inv_smul₀ e _

lemma trim_cd : ContDiff ℝ ∞ (trim f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases e : defZ x = 0
  · refine contDiffAt_const (c := (0 : V 4)) |>.congr_of_eventuallyEq ?_
    filter_upwards [h.collar x e] with y hy
    rw [trim,hy,Pi.zero_apply,smul_zero]
  exact (Still.Z.smooth.contDiffAt.inv e).smul h.smooth.contDiffAt

lemma gain_cd : ContDiff ℝ ∞ (gain f) :=
  cd_rate.comp (contDiff_sp.prodMk h.trim_cd)

lemma loc_eq (x) : loc (sp x, trim f x) = sp ((id + f : Brush) x) := by
  change sp x + defZ x • sp (trim f x) = _
  rw [← sp_smul,h.trim_eq,← sp_add]
  rfl

lemma ratio (x) : defZ ((id + f : Brush) x) = gain f x * defZ x := by
  simpa only [h.loc_eq] using! rate_eq (sp x, trim f x)

lemma smul (a : ℝ) : Pristine (a • f) where
  smooth := contDiff_const.smul h.smooth
  collar x hx := (h.collar x hx).mono fun y e => by rw [Pi.smul_apply,e,Pi.zero_apply,smul_zero]

lemma jac_eq (x) : jacmat (id + f) x = 1 + jacmat f x := by
  rw [← jacmat_id (z:=x)]
  change jacLin _ = jacLin _ + jacLin _
  rw [fderiv_add differentiableAt_id (h.smooth.differentiable (by simp) x), map_add]

lemma tug_fee (x) : tug (id + f) (gain f) bg x = fee (spot f x) := by
  rw [tug,h.jac_eq,fee,spot]
  dsimp only
  rw [h.loc_eq,Still.background.eq (x:=tx 0 _) (y:= (id + f : Brush) x) (sp_tx ..)]
  rfl

lemma spot_line (x) (t : ℝ) : spot (t • f) x =
    (sp x, 0) + t • (spot f x - (sp x, 0)) := by
  have j : jacmat (t • f) x = t • jacmat f x := by
    change jacLin _ = t • jacLin _
    rw [fderiv_const_smul (h.smooth.differentiable (by simp) x),map_smul]
  simp [spot,trim,j,smul_comm _ t]

lemma slope (x) : sweep f x =
    fderiv ℝ fee (sp x,0) (spot f x - (sp x,0)) := by
  by_cases hx : defZ x = 0
  · have j : jacmat f x = 0 := by
      change jacLin _ = _
      rw [(h.collar x hx).fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]
    have : spot f x = (sp x,0) := Prod.ext rfl (Prod.ext (by simp [spot,trim,hx]) j)
    simp [this,sweep,hx]
  have eq (t : ℝ) :
      let g := id + t • f
      (defZ x / defZ (g x))^2 • pull (bg (g x)) (jacmat g x)
      = fee ((sp x,0) + t • (spot f x - (sp x,0))) := by
    dsimp only
    rw [← h.spot_line, ← (h.smul t).tug_fee, tug, lever_app, (h.smul t).ratio,
      mul_comm _ (defZ x), div_mul_eq_div_div, div_self hx, one_div, inv_pow]
  refine (congrArg (deriv · 0) (funext eq)).trans ?_
  exact (((smooth_fee _).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _).deriv

lemma sweep_smul (t : ℝ) : sweep (t • f) = t • sweep f := by
  funext x
  rw [(h.smul t).slope, Pi.smul_apply, h.slope, h.spot_line, add_sub_cancel_left, map_smul]

end Pristine

lemma gain_one {f : Brush} {x} (hx : f x = 0) : gain f x = 1 := by
  rw [gain,trim,hx,smul_zero,rate_one]

lemma gain_by {f : Brush} (hf : Pristine f) (x) :
    gain f x = if defZ x = 0 then 1 else defZ ((id + f : Brush) x) / defZ x := by
  split
  · exact gain_one (hf.collar _ ‹_›).eq_of_nhds
  rw [hf.ratio, mul_div_cancel_right₀ _ ‹_›]

/-! ## Estimates -/

variable [Zoom] {s : Hy ℝ} {r p : ℝ} {f g : Hy Brush}

lemma pristine_smooth (hf : Ev (Pristine f)) {x : Hy (V 4)} :
    Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (trim f) y) :=
  hf.mono fun h => .of_forall fun _ => h.trim_cd.contDiffAt

lemma trim_mist (hf : Ev (Pristine f)) (hr : 0 ≤ r) (h : Mist s r p f) :
    Mist s r (p-r) (trim f) := by
  simpa only [Nat.cast_one, one_mul] using h.strip hr (fun _ _ => pristine_smooth hf) 1
    (fun _ _ => hf.mono fun h => by rw [pow_one,h.trim_eq])

lemma gain_mist (hf : Ev (Pristine f)) (hr : 0 ≤ r) (h : Mist s r p f) (hp : r < p) :
    Mist s r (p-r) (gain f - 1) := by
  have hs := Stable.disk (s:=s) hr (fun _ => .of_forall fun _ => cd_rate.contDiffAt)
  simpa only [rate_one] using! hs.gap hr (trim_mist hf hr h).base (sub_pos.mpr hp)

lemma gain_gap {q} (hf : Ev (Pristine f)) (hg : Ev (Pristine g))
    (hr : 0 ≤ r) (hu : Mist s r p g) (hp : r < p)
    (h : Mist s r q (f-g)) (hq : r < q) :
    Mist s r (q-r) (gain f - gain g) := by
  have hs := Stable.disk (s:=s) hr (fun _ => .of_forall fun _ => cd_rate.contDiffAt)
  have hs := hs.change (trim_mist hg hr hu).base (sub_pos.mpr hp)
  refine hs.gap hr (Mist.grow (u:=trim f) ?_) (sub_pos.mpr hq)
  simpa only [Nat.cast_one, one_mul] using h.strip (g:=trim f - trim g) hr (fun _ _ =>
    ((pristine_smooth hf).and (pristine_smooth hg)).mono fun h =>
      (h.1.and h.2).mono fun _ h => h.1.sub h.2) 1
    (fun _ _ => (hf.and hg).mono fun h => by
      rw [pow_one, Pi.sub_apply, smul_sub, h.1.trim_eq, h.2.trim_eq]; rfl)

lemma sweep_err (hf : Ev (Pristine f)) (hr : 0 ≤ r) (h : Mist s r p f) (hp : r < p) :
    Mist s r (p-r+(p-r)) (tug (id+f) (gain f) bg - bg - sweep f) := by
  have hs := Stable.disk (s:=s) hr smooth_fee
  have hv : Mist s r (p-r) (spot f - (fun x => (sp x,0))) :=
    ((trim_mist hf hr h).pair (h.fderiv.map jacLin)).base
  refine (hs.taylor hr hv (sub_pos.mpr hp)).eq (hf.mono fun h => funext fun x => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, fee_zero, h.slope, h.tug_fee]

end Dew

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
