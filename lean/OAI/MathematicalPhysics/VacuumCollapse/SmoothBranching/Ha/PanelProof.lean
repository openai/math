module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Proof of panel geometry

Cone condition for stencil construction, projection to canonical
representatives, and causal properties of the spherical domains.
These proofs concern the two-region setup used with Ha.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelProof

set_option autoImplicit false

noncomputable section
section
open Cone.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith RealLinear

open _root_.Set _root_.Filter Micro Ground WJ EAlg
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 3

/-! ### Cone condition

Given a sign (inward or outward), use a small radial displacement.
We check that small perturbations are allowed, still moving by less
than a buffer width, and achieving strict progress in the specified
direction in the region of interest.
-/

namespace Sector

structure Step (s X₀ Z W : ℝ) : Prop where
  near_x : |W - X₀| < 0.02
  near : |W - Z| < 0.02
  advance : Z ∈ Icc 0.03 0.3 → 0 < s * (W - Z)

variable {s X₀ Z W r : ℝ}

theorem Step.down (h : Step (-0.01) X₀ Z W) (hr : r ∈ Icc 0.05 0.25) (hz : Z ≤ r) :
    W < r := by
  rlinear [hr, hz, h.near, h.advance]

theorem Step.up (h : Step 0.01 X₀ Z W) (hr : r ∈ Icc 0.05 0.25) (hz : r ≤ Z) :
    r < W := by
  rlinear [hr, hz, h.near, h.advance]

theorem cone (hs : |s| = 0.01) (x : X) :
    ∃ v ∈ 𝓝 x, ∃ c : X, ∃ ρ > 0,
      ∀ z ∈ v, ∀ y ∈ Metric.ball c ρ, ∀ t ∈ Ioc (0:ℝ) 1,
        Step s (torRad x) (torRad z) (torRad (z + t • y)) := by
  obtain ⟨k, hk, ek⟩ := torRad_cube x
  let b := grid k
  let c := s • (x+b)
  refine ⟨Metric.ball x 0.001, Metric.ball_mem_nhds x (by rlinear),
    c, 0.00001, by rlinear, fun z hz y hy t ht => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz hy
  let w := z + t • y
  have hzx : rad (z-x) ≤ 0.002 := (rad_le_two _).trans (by rlinear [hz])
  have he : rad (y-c) ≤ 0.00002 := (rad_le_two _).trans (by rlinear [hy])
  have hy : rad y ≤ 0.011 := by
    have hc : rad c ≤ 0.01 := by
      rw [rad_smul, hs]
      rlinear [rad_le_two (x+b), mem_cube.mp hk]
    rlinear [rad_sub_rad_le y c, he, hc]
  have hwz : rad (w-z) ≤ 0.011 := by
    dsimp [w]
    rw [add_sub_cancel_left, rad_smul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (rad_nonneg _) ht.2).trans hy
  have h1 := (abs_torRad_sub_le z x).trans hzx
  have h2 := (abs_torRad_sub_le w z).trans hwz
  refine ⟨(abs_sub_le _ (torRad z) _).trans_lt (by rlinear [h1, h2]),
    h2.trans_lt (by rlinear), fun h => ?_⟩
  have hz : rad (z+b) ≤ 0.31 := by
    have hp := rad_sub_rad_le (z+b) (x+b)
    rw [add_sub_add_right_eq_sub] at hp
    rlinear [hp, h.2, ek, hzx, (abs_le.mp h1).1]
  have hw : rad (w+b) ≤ 0.33 := by
    have hp := rad_sub_rad_le (w+b) (z+b)
    rw [add_sub_add_right_eq_sub] at hp
    rlinear [hp, hz, hwz]
  have ew : torRad w = rad (w+b) :=
    (torRad_per w k).symm.trans (torRad_eq (mem_cube_of_rad (by rlinear [hw])))
  have ez : torRad z = rad (z+b) :=
    (torRad_per z k).symm.trans (torRad_eq (mem_cube_of_rad (by rlinear [hz])))
  have hf : 0 < 1 + t*s := by
    rcases (abs_eq (by rlinear) |>.mp hs) with rfl | rfl <;> rlinear [ht.1, ht.2]
  have e := abs_rad_sub_rad_le (w+b) ((1+t*s) • (z+b))
  rw [rad_smul, abs_of_pos hf, ← ew, ← ez,
    show w+b - (1+t*s) • (z+b) = t • ((y-c) - s • (z-x)) by unfold w c; module,
    rad_smul, abs_of_pos ht.1] at e
  have herr : rad ((y-c) - s • (z-x)) ≤ 0.00004 := by
    refine (rad_sub_le _ _).trans ?_
    rw [rad_smul, hs]
    rlinear [he, hzx]
  rw [add_mul, one_mul, mul_comm t s, mul_assoc] at e
  have he := e.trans (mul_le_mul_of_nonneg_left herr ht.1.le)
  rcases (abs_eq (by rlinear) |>.mp hs) with rfl | rfl <;>
    rlinear [he, ht, mul_le_mul_of_nonneg_left h.1 ht.1.le]

end Sector

section
variable [ParaAPI]

theorem stencil (O : ℝ → Set X) (hO : ∀ r, TorOpen (O r))
    (R : Set ℝ)
    (h : ∀ X₀, ∃ s, |s| = 0.01 ∧ ∀ r ∈ R, ∀ z w,
      Sector.Step s X₀ (torRad z) (torRad w) → z ∈ closure (O r) → w ∈ O r) :
    ∃ st : Stencil 3, st.Narrow 0.00001 ∧ ∀ r ∈ R, st.Inward (O r) := by
  refine (exists_stencil_inward (O '' R)
    (by rintro _ ⟨_, _, rfl⟩; apply hO) ?_ (show 0 < 0.00001 by norm_num)).imp ?_
  · intro x
    obtain ⟨s, hs, h⟩ := h (torRad x)
    obtain ⟨v, hv, c, ρ, hρ, e⟩ := Sector.cone hs x
    refine ⟨v, hv, c, ρ, hρ, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ z ⟨hz, hc⟩ y hy t ht
    exact h r hr z _ (e z hz y hy t ht) hc
  · exact fun st h => ⟨h.1, fun r hr => h.2 _ ⟨r, hr, rfl⟩⟩

theorem forBall : ForBall ballStencil := by
  apply Classical.epsilon_spec
  refine stencil ball tor_ball _ (fun _ => ⟨-0.01, by norm_num, ?_⟩)
  intro r hr z w h hz
  rw [mem_closure_ball (by rlinear [hr.1]) (by rlinear [hr.2])] at hz
  exact mem_ball.mpr (h.down hr hz)

theorem forOuter : ForOuter outerStencil := by
  apply Classical.epsilon_spec
  refine stencil outer tor_outer _ (fun _ => ⟨0.01, by norm_num, ?_⟩)
  intro r hr z w h hz
  rw [mem_closure_outer (by rlinear [hr.1]) (by rlinear [hr.2])] at hz
  exact mem_outer.mpr (h.up hr hz)

theorem forBand : ForBand bandStencil := by
  apply Classical.epsilon_spec
  refine stencil band tor_band _ (fun x => ?_)
  rcases le_total x 0.15 with hx|hx
  · refine ⟨0.01, by norm_num, fun r hr z w h hz => mem_band.mpr ?_⟩
    rw [mem_closure_band (by rlinear [hr.1]) (by rlinear [hr.2])] at hz
    exact ⟨h.up ⟨by norm_num, by norm_num⟩ hz.1, by rlinear [hx, hr.1, (abs_lt.mp h.near_x).2]⟩
  · refine ⟨-0.01, by norm_num, fun r hr z w h hz => mem_band.mpr ?_⟩
    rw [mem_closure_band (by rlinear [hr.1]) (by rlinear [hr.2])] at hz
    exact ⟨by rlinear [hx, (abs_lt.mp h.near_x).1],
      h.down ⟨by rlinear [hr.1], hr.2⟩ hz.2⟩

theorem acceptsI : shopI.Accepts ballStencil where
  out := forBall.2 _ ⟨by norm_num, by norm_num⟩
  inner _ := Shop.inward_empty _

theorem acceptsE {r : ℝ} (hr : r ∈ Icc 0.18 0.25) : (shopE r).Accepts ballStencil where
  out := forBall.2 _ ⟨le_trans (by norm_num) hr.1, hr.2⟩
  inner _ := forBall.2 _ ⟨by norm_num, by norm_num⟩

end

/-! ### Canonical projections -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem five : (↑(3 : ℕ) : ℝ) + 2 ≤ 5 := by norm_num

theorem projects [ParaPhysAPI] [RegAPI] {O K : Set X} {st : Stencil 3}
    (h : st.Inward O) (hk : closure O = copies K) :
    Projects (E := E) K (st.extendPhys O) := by
  obtain ⟨_, _, hb⟩ := st.bd_extendPhys (E := E) five
  have ha {f : X → E} (hf : (torGauge (sob 5)).mem f) :
      EqOn (st.extendPhys O f) f K :=
    ((h.eqOn_extendPhys five hf).closure
      (hb h.torOpen.isOpen hf.choose_spec).continuous
      (TorBall.continuous hf.choose_spec)).mono (hk.ge.trans' (subset_copies K))
  refine ⟨ha, fun hf => h.extendPhys_extendPhys five hf, ?_, ?_⟩
  · intro f g hp hc hp' hc' e
    exact h.extendPhys_congr hp hc hp' hc' ((copies_eqOn hp hp' e).mono
      (subset_closure.trans hk.le))
  · rintro k u T ⟨r, hr⟩ hp
    obtain ⟨_, _, e⟩ := Iso_extendPhys (E := E) st k
    obtain ⟨_, _, et⟩ := Iso_tri (E := E) (k+5)
    have hm t (ht : t ∈ T) : (torGauge (sob 5)).mem (u t) :=
      ⟨_, WS_apply (Tri_ws (et hr hp) (by simp) (Nat.zero_le _)) ht⟩
    exact ⟨⟨_, e h.torOpen.isOpen hr hp⟩,
      fun t ht => (hb h.torOpen.isOpen (hm t ht).choose_spec).per,
      fun t ht => ha (hm t ht),
      fun t ht => h.extendPhys_extendPhys five (hm t ht)⟩

variable [ParaAPI] [ParaPhysAPI]

theorem fitsI {f : X → E} (hf : (torGauge (sob 5)).mem f)
    (hz : ∀ x ∈ cube, 0.132 < rad x → f x = 0) : shopI.Canon f := by
  have hs : ballStencil.Samples (outer 0.132) (ball 0.133)ᶜ := by
    refine forBall.1.samples (tor_outer _) ?_
    intro x hx y hy
    rw [mem_compl_iff, mem_ball, not_lt] at hx
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [mem_outer]
    rlinear [hx, hy, (abs_le.mp ((abs_torRad_sub_le y x).trans (rad_le_two _))).1]
  refine hs.extendPhys_eq five hf ?_
  intro x hx
  obtain ⟨k, hk, e⟩ := torRad_cube x
  rw [← TorBall.per hf.choose_spec x k]
  exact hz _ hk (by rw [← e]; exact mem_outer.mp hx)

theorem fitsOnI [RegAPI] {T : Set ℝ} {u : Ground E}
    (hs : Span T) (hu : (Iso 8 T).mem u) (hp : u.Per T) (hc : u.Class 1 T)
    (hz : ∀ t ∈ T, ∀ x ∈ cube, 0.132 < rad x → u t x = 0) :
    shopI.FitsOn T u := by
  obtain ⟨_, _, e⟩ := Iso_tri (E := E) 7
  have h := e hu.choose_spec hp
  have hm t (ht : t ∈ T) : (torGauge (sob 5)).mem (u t) :=
    ⟨_, WS_apply (Tri_ws h (by norm_num) (Nat.zero_le _)) ht⟩
  have he t (ht : t ∈ T) := fitsI (hm t ht) (hz t ht)
  intro t ht
  have hd : (torGauge (sob 5)).mem (u.dt t) :=
    ⟨_, WS_apply (Tri_ws (Tri_dt h hc hs) (by norm_num) (Nat.zero_le _)) ht⟩
  exact ⟨⟨he t ht, fun _ hx => hx.elim⟩,
    dt_extendPhys acceptsI.out hs hc hm he ht hd (fun _ _ => rfl), fun _ hx => hx.elim⟩

end

/-! ### The radial past step -/

local notation "Z" => V 4
local notation "Met" => Z → Mat 4 4
local notation "G" => Ten ℝ

def R (z : Z) := rad (sp z)

def tilt (σ δ : ℝ) (z : Z) := σ • grad R z - δ • (Pi.single 0 1 : Z)

variable {p v : Z} {g : Met} {T : Set ℝ} {r σ δ : ℝ}

theorem R_cont : Continuous R := continuous_rad.comp continuous_sp

theorem R_cd (hp : 0 < R p) : ContDiffAt ℝ 1 R p :=
  (contDiffAt_rad (rad_pos_iff.mp hp)).comp p (contDiffAt_id.sp)

theorem grad_cont (hp : 0 < R p) : ContinuousAt (grad R) p :=
  continuousAt_pi.mpr fun i => ((R_cd hp).pd (m := 0) i (by decide)).continuousAt

theorem grad_eq {q : Z} (h : sp p = sp q) : grad R p = grad R q := by
  have he (z : Z) : R (z + (q-p)) = R z := by simp [R, sp_add, sp_sub, h]
  have e := fderiv_comp_add_right (𝕜 := ℝ) (f := R) (x := p) (q-p)
  rw [show p + (q-p) = q by abel, funext he] at e
  funext i
  unfold grad pd
  rw [e]

theorem retreat (p v : Z) :
    Tendsto (fun h => p - h • v) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have hc : Continuous (fun h : ℝ => p - h • v) :=
    continuous_const.sub (continuous_id'.smul continuous_const)
  simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem step (hp : 0 < R p) (hv : 0 < tilt σ δ p ⬝ᵥ v) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), σ * R (p - h • v) <
      σ * R p - h * δ * (v 0) := by
  have hd : HasDerivAt (fun h : ℝ => p - h • v) (-v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub p
  have hf : HasDerivAt (fun h : ℝ => σ * R (p - h • v))
      (σ * fderiv ℝ R p (-v)) 0 := by
    exact (((R_cd hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hd (by simp)).const_mul σ
  have hn : σ * fderiv ℝ R p (-v) < -(δ * v 0) := by
    have e : fderiv ℝ R p v = grad R p ⬝ᵥ v := by
      rw [fderiv_apply_eq_sum_pd, dotProduct_comm]; rfl
    rw [tilt, sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct,
      one_mul, smul_eq_mul, smul_eq_mul] at hv
    rw [map_neg, e]
    rarith [hv]
  filter_upwards [hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with h hh (hh' : 0 < h)
  rw [zero_add, zero_smul, sub_zero, smul_eq_mul, inv_mul_lt_iff₀ hh'] at hh
  rarith [hh]

theorem past (hr : 0 < r) (hr' : r < 1/2)
    (hp : ∀ t, TPer (fun x => g (tx t x))) (he : Efflux g σ {r}) (hs : σ ≠ 0)
    (O : Set X) (ho : ∀ x, x ∈ closure O ↔ σ * torRad x ≤ σ * r) :
    Shop.Past g T (fun _ => O) := by
  refine ⟨isClosed_closure.preimage continuous_sp, ?_⟩
  intro p hm _ v hv hneg
  simp only [Shop.region, mem_ofPred_eq, ho] at hm ⊢
  rcases hm.lt_or_eq with hi|hb
  · exact ((tendsto_const_nhds (x := σ)).mul
      (((continuous_torRad.comp continuous_sp).tendsto p).comp (retreat p v))).eventually
      (ge_mem_nhds hi)
  obtain ⟨k, -, ek⟩ := torRad_cube (sp p)
  let q := tx (p 0) (sp p + grid k)
  have hq : R q = r := by
    rw [R, sp_tx, ← ek, mul_left_cancel₀ hs hb]
  have eg : g q = g p := by
    change g (tx _ _) = _
    exact (hp _ _ _).trans (congrArg g (tx_sp _))
  have hh : 0 < tilt σ 0 q ⬝ᵥ v := by
    rw [tilt, zero_smul, sub_zero]
    apply he.temporal q hq
    · rw [(he.sliced q hq).causal_iff, eg]
      exact ⟨hneg.le, hv.le⟩
    · rintro rfl
      exact lt_irrefl _ hv
  filter_upwards [step (by rwa [hq]) hh,
    (R_cont.tendsto q |>.comp (retreat q v)).eventually
      (ge_mem_nhds (hq.trans_lt hr'))] with h hstep hc
  rw [← torRad_per _ k, show sp (p - h • v) + grid k = sp (q - h • v) by
    rw [sp_sub, sp_sub, sp_tx]; abel, torRad_eq (mem_cube_of_rad hc)]
  rw [hq, mul_zero, zero_mul, sub_zero] at hstep
  exact hstep.le

theorem past_ball (hr : 0 < r) (hr' : r < 1/2)
    (hp : ∀ t, TPer (fun x => g (tx t x))) (he : Efflux g 1 {r}) :
    Shop.Past g T (fun _ => ball r) := by
  exact past hr hr' hp he one_ne_zero _ (fun _ => by simp [mem_closure_ball hr hr'])

variable {γ : ℕ} {u : Ground G} {J : Set ℝ} {P : ℝ}

theorem panel_smul [ClipAPI] (hr : Safe γ (u.uncurry p)) (hs : Sliced (met u p)) :
    ∃ c : ℝ, 0 < c ∧ panelMet γ u p = c • met u p := by
  refine ⟨_, neg_pos.mpr hs.inv_neg, ?_⟩
  rw [panelMet, (ClipAPI.clips γ).eq _ hr, Reduced.psym_decode, mat_inv_real_smul, inv_inv]
  exact congrArg _ (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_ne))

theorem efflux_panel [ClipAPI] (hr : Ready γ {x | rad x ∈ J} u) (he : Efflux (met u) σ J) :
    Efflux (panelMet γ u) σ J where
  sliced z hz := by
    obtain ⟨c, hc, e⟩ := panel_smul (hr _ _ hz) (he.sliced z hz)
    rw [e]; exact (he.sliced z hz).smul hc
  temporal z hz := by
    obtain ⟨c, hc, e⟩ := panel_smul (hr _ _ hz) (he.sliced z hz)
    rw [e, Cone.ofSlice_smul hc, Cone.scale_temporal _ hc]
    exact he.temporal z hz

theorem pastI [ClipAPI] (hout : Outflow (met u) (Icc 0.112 0.133)) (hr : Ready γ ki u)
    (hp : u.Per univ) : Shop.Past (panelMet γ u) T (fun _ => shopI.out) := by
  have h : Ready γ {x | rad x ∈ ({0.133} : Set ℝ)} u :=
    fun _ _ hx => hr _ _ (show _ ≤ (0.133:ℝ) from le_of_eq hx)
  refine past_ball (r := 0.133) (by norm_num) (by norm_num) ?_ (efflux_panel h ⟨?_, ?_⟩)
  · intro t x k
    simp only [panelMet, Ground.uncurry_tx, hp t trivial x k]
  · exact fun _ hz => (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (h _ _ hz))
  · intro z hz
    rw [one_smul]
    exact hout z (by rw [mem_singleton_iff.mp hz]; constructor <;> norm_num)

/-! ### Stability of the flux condition -/

theorem compact_box {s : Set ℝ} (hs : IsCompact s) (hj : IsCompact J) :
    IsCompact {z | z 0 ∈ s ∧ R z ∈ J} := by
  obtain ⟨b, hb⟩ := hj.bddAbove
  have h : IsCompact (rad (n := 3) ⁻¹' J) :=
    (isCompact_rad_le b).of_isClosed_subset (hj.isClosed.preimage continuous_rad)
      (fun _ hz => hb hz)
  exact (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (hs.prod h)

def ok : Set (G × Z) :=
  {w | Sliced (Reduced.decode w.1) ∧ (Cone.ofSlice (Reduced.decode w.1)).temporal w.2}

theorem isOpen_ok : IsOpen ok := by
  refine isOpen_iff_mem_nhds.mpr (fun w hw => ?_)
  have h := (Reduced.decode_cd (n := 0) (x := w) contDiffAt_fst).continuousAt.tendsto
  have hs : ∀ᶠ w' : G × Z in 𝓝 w, (Reduced.decode w'.1).IsSymm :=
    .of_forall fun _ => Reduced.decode_sym _
  exact (h.eventually_sliced hw.1 hs).and
    ((h.cone_ofSlice hw.1 hs).eventually_temporal (continuous_snd.tendsto w) hw.2)

theorem efflux_open (hj : IsCompact J) (hjn : J ⊆ Ioi 0)
    (hc : Continuous u.uncurry) (hp : 0 < P) (hper : Function.Periodic u P)
    (he : Efflux (met u) σ J) :
    ∃ ε > 0, ∀ v : Ground G, (∀ t x, rad x ∈ J → ‖v t x - u t x‖ < ε) →
      Efflux (met v) σ J := by
  let S := {z | z 0 ∈ Icc 0 (0+P) ∧ R z ∈ J}
  let f := fun z => (u.uncurry z, σ • grad R z)
  have h : IsCompact (f '' S) := (compact_box isCompact_Icc hj).image_of_continuousOn
    (fun z hz => (hc.continuousAt.prodMk
      ((continuousAt_const (y := σ)).smul (grad_cont (hjn hz.2)))).continuousWithinAt)
  obtain ⟨ε, hε, h⟩ := h.exists_thickening_subset_open isOpen_ok (by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨he.sliced z hz.2, he.temporal z hz.2⟩)
  refine ⟨ε, hε, fun v hv => ?_⟩
  have hh z (hz : R z ∈ J) : (v.uncurry z, σ • grad R z) ∈ ok := by
    apply h
    rw [Metric.mem_thickening_iff]
    obtain ⟨t, ht, e⟩ := (hper.image_Icc hp 0).ge (mem_range_self (z 0))
    refine ⟨f z, ⟨tx t (sp z), ⟨by rwa [tx_zero], by rwa [R, sp_tx]⟩, ?_⟩, ?_⟩
    · simp only [f, Ground.uncurry_tx, e, grad_eq (q := z) (sp_tx ..)]
      rfl
    · rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [dist_eq_norm]; exact hv _ _ hz, (dist_self _).trans_lt hε⟩
  exact ⟨fun z hz => (hh z hz).1, fun z hz => (hh z hz).2⟩

theorem outflow_open (hj : IsCompact J) (hjn : J ⊆ Ioi 0)
    (hc : Continuous u.uncurry) (hp : 0 < P) (hper : Function.Periodic u P)
    (hg : ∀ t x, rad x ∈ J → Reduced.Good (u t x)) (he : Outflow (met u) J) :
    ∃ ε > 0, ∀ v : Ground G, (∀ t x, rad x ∈ J → ‖v t x - u t x‖ < ε) →
      Outflow (met v) J := by
  have e : Efflux (met u) 1 J :=
    ⟨fun _ hz => (Reduced.sliced_decode _).mpr (hg _ _ hz),
     fun z hz => by rw [one_smul]; exact he z hz⟩
  obtain ⟨ε, hε, h⟩ := efflux_open hj hjn hc hp hper e
  exact ⟨ε, hε, fun v hv z hz => by simpa only [one_smul] using (h v hv).temporal z hz⟩

/-! ### A tilted wedge for radial dependence

We want a wave uniqueness domain going back only to a radial boundary.
For this, use a compact wedge: the signed radius `σ*R` runs from
`a` up to an affine function of time with small positive slope `δ`.
Bound above in time and this gives the compact set in the definition
of `Depends`. We can choose the slope small enough for spacelike
slices because the radial foliation is uniformly spacelike on account
of time periodicity. -/

theorem uniform (hp : 0 < P) (hper : Function.Periodic g (tx P 0)) (hj : IsCompact J)
    (hn : ∀ z, R z ∈ J → 0 < R z) (hc : ContinuousOn g (R ⁻¹' J))
    (he : Efflux g σ J) :
    ∃ δ > 0, ∀ z, R z ∈ J → (Cone.ofSlice (g z)).temporal (tilt σ δ z) := by
  let S := {z | z 0 ∈ Icc 0 (0+P) ∧ R z ∈ J}
  let f := fun z => (Cone.ofSlice (g z), grad R z)
  have h : IsCompact (f '' S) := (compact_box isCompact_Icc hj).image_of_continuousOn
    (((hc.cone_ofSlice he.sliced).mono (fun _ hz => hz.2)).prodMk
      (fun z hz => (grad_cont (hn z hz.2)).continuousWithinAt))
  have ho : IsOpen {w : ℝ × Cone 4 × Z |
      w.2.1.temporal (σ • w.2.2 - w.1 • (Pi.single 0 1 : Z))} :=
    Cone.isOpen_temporal.preimage (continuous_snd.fst.prodMk
      (((continuous_const (y := σ)).smul continuous_snd.snd).sub
        (continuous_fst.smul (continuous_const (y := (Pi.single 0 1 : Z))))))
  obtain ⟨U, V, hu, _, h0, hv, hs⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) h ho (by
      rintro ⟨_, _⟩ ⟨rfl, z, hz, rfl⟩
      simp [f]
      exact he.temporal z hz.2)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, δ ∈ U := by
    exact (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi (0:ℝ)) |>.and
      (nhdsWithin_le_nhds (hu.mem_nhds (h0 rfl)))).exists
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have hg : Function.Periodic (fun t => g (tx t (sp z))) P := by
    intro t
    simpa only [← tx_add, add_zero] using hper (tx t (sp z))
  obtain ⟨t, ht, e⟩ := (hg.image_Icc hp 0).ge (mem_range_self (z 0))
  rw [tx_sp] at e
  exact @hs (δ, f z) ⟨hδ', hv ⟨tx t (sp z), ⟨by rwa [tx_zero], by rwa [R, sp_tx]⟩,
    Prod.ext (congrArg Cone.ofSlice e) (grad_eq (sp_tx ..))⟩⟩

theorem depends_radial {a b : ℝ}
    (hT : IsLowerSet T) (hp : 0 < P) (hper : Function.Periodic g (tx P 0))
    (hs : σ ≠ 0) (hn : 0 ∉ Icc a b) (hc : ContinuousOn g (radialZone univ a b σ))
    (he : Efflux g σ {r | σ*r ∈ Icc a b}) :
    PDE.Depends g (radialZone T a b σ) {z | σ * R z = a} := by
  let J := {r | σ*r ∈ Icc a b}
  have hj : IsCompact J :=
    (Homeomorph.mulLeft₀ σ hs).isCompact_preimage.mpr isCompact_Icc
  have hn z (hz : R z ∈ J) : 0 < R z := by
    refine lt_of_le_of_ne (rad_nonneg _) (fun e => hn ?_)
    have h : σ * R z = 0 := by rw [← show _ = R z from e, mul_zero]
    exact h ▸ (show σ * R z ∈ Icc a b from hz)
  obtain ⟨δ, hδ, hu⟩ := uniform hp hper hj hn (hc.mono fun _ hz => ⟨trivial, hz⟩) he
  intro p hp
  let B (z : Z) := b - δ * (p 0 - z 0)
  let K := {z | z 0 ≤ p 0 ∧ σ * R z ∈ Icc a (B z)}
  let L := p 0 - (b-a)/δ
  have hK {z} (hz : z ∈ K) : z 0 ∈ Icc L (p 0) ∧ R z ∈ J := by
    rcases hz with ⟨ht, hlo, hhi⟩
    unfold B at hhi
    exact ⟨⟨sub_le_comm.mpr ((le_div_iff₀ hδ).mpr (by rarith [hlo, hhi])), ht⟩,
      hlo, by rarith [hhi, hδ*ht]⟩
  have hσ := (continuous_const (y := σ)).mul R_cont
  refine ⟨K, (compact_box isCompact_Icc hj).of_isClosed_subset ?_ (fun _ hz => hK hz),
    ⟨le_rfl, hp.2.1, ?_⟩,
    fun z hz => ⟨hT hz.1 hp.1, (hK hz).2⟩, L-1, ?_⟩
  · exact (isClosed_le (continuous_apply _) continuous_const).inter
      ((isClosed_le continuous_const hσ).inter (isClosed_le hσ
        (continuous_const.sub (continuous_const.mul
          (continuous_const.sub (continuous_apply _))))))
  · simpa [B, R] using hp.2.2
  intro z hz
  rcases hz.2.1.eq_or_lt with h|h
  · exact Or.inr h.symm
  refine Or.inl (Or.inl ⟨by rarith [(hK hz).1.1], ?_⟩)
  intro v hv hneg
  have hm := (hK hz).2
  have hd := hu z hm v ((he.sliced z hm).causal_iff.mpr ⟨hneg.le, hv.le⟩)
    (by rintro rfl; exact lt_irrefl _ hv)
  filter_upwards [step (hn z hm) hd, ((hσ.tendsto z).comp (retreat z v)).eventually
    (le_mem_nhds h), self_mem_nhdsWithin] with t hi lo (ht : 0 < t)
  refine ⟨?_, lo, hi.le.trans ?_⟩
  · change z 0 - t * v 0 ≤ _
    rarith [hz.1, ht*hv]
  · change _ ≤ b - δ * (p 0 - (z 0 - t * v 0))
    rarith [show _ ≤ b - δ * (p 0 - z 0) from hz.2.2]

/-! ### Assembly -/

public theorem provide [ParaAPI] [ParaPhysAPI] [RegAPI] [ClipAPI] : PanelAPI where
  forBall := forBall
  forOuter := forOuter
  forBand := forBand
  goodI := ⟨acceptsI.out, fun t => ⟨_, acceptsI.inner t⟩, fun _ => empty_subset _⟩
  acceptsI := acceptsI
  goodE hr := ⟨(acceptsE hr).out, fun t => ⟨_, (acceptsE hr).inner t⟩,
    fun _ => ball_mono ((show (0.130:ℝ) ≤ 0.18 by norm_num).trans hr.1)⟩
  acceptsE := acceptsE
  projects_ball hr := projects (forBall.2 _ hr)
    (closure_ball (by rlinear [hr.1]) (by rlinear [hr.2]))
  projectsI := projects acceptsI.out closure_ballI
  projectsE hr := projects (forBand.2 _ hr)
    (closure_band (by rlinear [hr.1]) (by rlinear [hr.2]))
  fitsI := fitsI
  fitsOnI := fitsOnI
  past_ball := past_ball
  past_outer hr hr' hp he :=
    past hr hr' hp he (by norm_num) _ (fun _ => by simp [mem_closure_outer hr hr'])
  efflux_panel := efflux_panel
  efflux_open := efflux_open
  pastI := pastI
  outflow_open := outflow_open
  depends_radial := depends_radial

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.PanelProof.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelProof
