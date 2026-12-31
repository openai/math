module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.NewsConeWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Continue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Realizing a wave solution with prepared characteristic jets

Proof of `ConeWaveAPI`. We embed in a periodic Cauchy problem, forcing the
exterior to coincide with the formal solution, by uniqueness. We then have a
genuine characteristic solution so the a priori criterion applies. This gives
continuation of that same Cauchy problem, with no need to estimate its inactive
linear component separately.

Only a single straight cone is needed here, in the regular chart; no control of
coefficients as the open end is approached is required. For application, the
nonlinearity may be cut off (the a priori estimates are what ensure the solution
ultimately solves the desired equation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ConeWave

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter PDE
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "I" => Iio topTime

/-! ## Orientation of the null normal -/

variable {x z : V 4}
local notation "η" => eta 4

lemma smul_scri (hz : z ∈ scri) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • z ∈ scri := by
  change rad (t • sp z) = t * z 0 ∧ t * z 0 < topTime
  rw [rad_smul, abs_of_nonneg ht.1, hz.1]
  exact ⟨rfl, (mul_le_of_le_one_left (hz.1 ▸ rad_nonneg _) ht.2).trans_lt hz.2⟩

local notation "e₀" => (Pi.single 0 1 : V 4)

/-- Nullity on the whole cone implies the outflow sign. Continuity toward the
tip lets us compare with the opposite generator. -/
lemma outflow (g : V 4 → Mat 4 4)
    (hs : ∀ z ∈ scri, Sliced (g z))
    (hc : ContinuousOn (fun z => (g z)⁻¹) scri)
    (hn : ∀ z ∈ scri, bil (g z)⁻¹ (η *ᵥ z) (η *ᵥ z) = 0)
    (hz : z ∈ scri) (hz0 : 0 < z 0) {v : V 4}
    (hv : (Cone.ofSlice (g z)).time v) :
    bil η v z < 0 := by
  have cc {w} (hw : w ∈ scri) (p q : V 4) :
      ContinuousOn (fun t => bil (g (t • w))⁻¹ p q) (Icc (0 : ℝ) 1) :=
    (hc.comp (continuousOn_id.smul continuousOn_const) (fun _ ht => smul_scri hw ht)).bil
      continuousOn_const continuousOn_const
  have nn {w} (hw : w ∈ scri) : ∀ t ∈ Icc (0 : ℝ) 1,
      bil (g (t • w))⁻¹ (η *ᵥ w) (η *ᵥ w) = 0 := by
    let p := η *ᵥ w
    have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ (fun t => bil (g (t • w))⁻¹ p p) ⁻¹' {0}) :=
      (cc hw p p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    suffices h : Ioc (0 : ℝ) 1 ⊆ _ from fun t ht =>
      (closure_minimal h hcl (show t ∈ closure _ by rwa [closure_Ioc zero_ne_one])).2
    intro t ht
    have h := hn _ (smul_scri hw (Ioc_subset_Icc_self ht))
    rw [Matrix.mulVec_smul, bil_smul_smul] at h
    exact ⟨Ioc_subset_Icc_self ht, (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht.1.ne')⟩
  let p := η *ᵥ z
  have p0 : p ≠ 0 := fun h =>
    hz0.ne' (by simpa [p, eta_mulVec_apply] using congrFun h 0)
  have pos0 : 0 < bil (g 0)⁻¹ e₀ p := by
    let w := (2 * z 0) • e₀ - z
    have wt : w 0 = z 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      rarith
    have ws : sp w = -sp z := by ext i; simp [sp, w]
    have hw : w ∈ scri := ⟨by rw [ws, rad_neg, hz.1, wt], by rw [wt]; exact hz.2⟩
    have ew : η *ᵥ w = (-2 * z 0) • e₀ - p := by
      have e : η *ᵥ e₀ = -e₀ := by ext i; by_cases h : i = 0 <;> simp [eta_mulVec_apply, h]
      unfold w
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, e, smul_neg, neg_mul, neg_smul]
    have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    have s0 := hs _ (smul_scri hz h0)
    have nw := nn hw 0 h0
    have nz := nn hz 0 h0
    rw [zero_smul] at s0 nw nz
    rw [ew, bil_sub_self s0.toLorentz.inv.isSymm, bil_smul_smul, bil_smul_left,
      show bil (g 0)⁻¹ p p = 0 from nz] at nw
    by_contra! he
    rarith [nw, s0.bil_neg_single * hz0 * hz0, he * hz0]
  have pos : 0 < bil (g z)⁻¹ e₀ p := by
    by_contra! hz'
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one (cc hz e₀ p)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rwa [one_smul], by rw [zero_smul]; exact pos0.le⟩)
    have st := hs _ (smul_scri hz ht)
    exact (st.toLorentz.inv.perp_pos st.bil_neg_single he p0).ne' (nn hz t ht)
  have sz := hs _ hz
  have mono := (sz.good.mono_or_neg (p := p) (hn z hz).le).resolve_left fun h =>
    pos.not_ge (sz.good.mono_bil sz.temporal.mono h)
  have h := sz.good.mono_dot_pos mono (neg_ne_zero.mpr p0) hv
  rwa [dotProduct_comm, dotProduct_neg, neg_pos] at h

/-! ## The periodic exterior and dependence -/

/-- Radius truncated in the flat torus. -/
def R (u : V 3) : ℝ := min 0.4 (rad (reduce u))

lemma continuous_R : Continuous R := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ‖reduce x‖ < 1 / 2
  · obtain ⟨n, hn⟩ := exists_reduce x
    rw [hn] at hx
    exact continuousAt_const.min (continuous_rad.continuousAt.comp
      ((continuousAt_id.add continuousAt_const).congr (reduce_eventuallyEq hx).symm))
  · have hx' : 0.4 < ‖reduce x‖ := lt_of_lt_of_le (by norm_num) (le_of_not_gt hx)
    refine (continuousAt_const (y := (0.4 : ℝ))).congr ?_
    filter_upwards [continuous_norm_reduce.continuousAt.eventually (lt_mem_nhds hx')] with y hy
    exact (min_eq_left (hy.le.trans (norm_le_rad _))).symm

def exterior : Set (V 4) := {x | x 0 ≤ R (sp x)}

lemma closed_exterior : IsClosed exterior :=
  isClosed_le (continuous_apply 0) (continuous_R.comp continuous_sp)

lemma per_exterior : IsPeriodicSet4 exterior := by
  intro x n
  simp [exterior, sp_add_latt4, R]

lemma small (hx : rad (sp x) ≤ x 0) (ht : x ∈ slab I) : ‖sp x‖ < 0.3 :=
  ((norm_le_rad _).trans hx).trans_lt
    ((show x 0 < topTime from ht).trans (by unfold topTime; norm_num))

lemma R_scri (hz : z ∈ scri) : R (sp z) = z 0 := by
  unfold R
  rw [reduce_eq ((small hz.1.le hz.2).trans (by norm_num)), hz.1,
    min_eq_right (hz.2.le.trans (by unfold topTime; norm_num))]

lemma scri_reduce (ht : x ∈ slab I) (h : x 0 = R (sp x)) : reduce4 x ∈ scri := by
  have ht' : x 0 < 0.4 := (show x 0 < topTime from ht).trans (by unfold topTime; norm_num)
  constructor
  · rcases min_choice (0.4 : ℝ) (rad (reduce (sp x))) with h'|h'
    · exact (ht'.ne (h.trans h')).elim
    · rw [sp_reduce4, reduce4_time]
      exact (h.trans h').symm
  · rw [reduce4_time]; exact ht

lemma eq_frontier (hx : x ∈ frontier exterior) : x 0 = R (sp x) := by
  apply eq_of_le_of_not_lt (closed_exterior.frontier_subset hx)
  intro h
  exact hx.2 (mem_interior_iff_mem_nhds.mpr <| mem_of_superset
    ((isOpen_lt (continuous_apply 0) (continuous_R.comp continuous_sp)).mem_nhds h)
    (fun y h' => (show y 0 < R (sp y) from h').le))

variable {v : V 4}

/-- Strict steps from the cone to the past stay in the exterior by the sign. -/
lemma step_scri (hz : z ∈ scri) (hn : bil η v z < 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), z - h • v ∈ exterior := by
  have ev : ∀ᶠ y in 𝓝 z, y 0 < 0.4 ∧ ‖sp y‖ < 1/2 :=
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt continuous_sp.norm continuous_const)).mem_nhds
      ⟨hz.2.trans (by unfold topTime; norm_num), (small hz.1.le hz.2).trans (by norm_num)⟩
  have hc : Tendsto (fun h : ℝ => z - h • v) (𝓝[>] 0) (𝓝 z) := by
    simpa [ContinuousWithinAt] using! ((continuous_const.sub (continuous_id.smul continuous_const) :
      Continuous (fun h : ℝ => z - h • v)).continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  filter_upwards [hc.eventually ev, self_mem_nhdsWithin] with h hh hp
  let y := z - h • v
  have bz : bil η z z = 0 := by rw [bil_eta, ← rad_sq, hz.1]; rarith
  have byz : 0 < bil η y z := by
    unfold y
    rw [bil_sub_left, bil_smul_left, bz, sub_pos]
    exact mul_neg_of_pos_of_neg hp hn
  change y 0 ≤ min 0.4 (rad (reduce (sp y)))
  rw [reduce_eq hh.2]
  apply le_min hh.1.le
  rw [bil_eta, ← hz.1] at byz
  by_contra! hle
  rarith [byz, dotProduct_le (sp y) (sp z), hle * rad_nonneg (sp z)]

/-- In a compact dependence set toward zero data, steps above time zero
are necessarily past steps. -/
lemma past_of_dep {g : V 4 → Mat 4 4} {k : Set (V 4)}
    (hk : IsCompact k) (hs : ∀ x ∈ k, Sliced (g x))
    {a : ℝ} (h : ∀ x ∈ k, SliceStep a g k x ∨ x 0 = 0)
    (hx : x ∈ k) (hx0 : 0 < x 0) : (a < x 0 ∧ PastStep g k x) := by
  rcases (h _ hx).resolve_right hx0.ne' with hp|hf
  · exact hp
  exfalso
  have hk' := hk.inter_right (isClosed_le (continuous_apply 0) (continuous_const (y := a)))
  obtain ⟨y, ⟨hy, hya⟩, hmax⟩ := hk'.exists_isMaxOn ⟨x, hx, hf.1.le⟩
    (continuous_apply 0).continuousOn
  have hy0 : 0 < y 0 := hx0.trans_le (hmax ⟨hx, hf.1.le⟩)
  obtain ⟨hy', hstep⟩ := ((h _ hy).resolve_right hy0.ne').resolve_left
    (fun hc => hc.1.not_ge hya)
  obtain ⟨w, hw, hw'⟩ := (hs y hy).good.exists_time
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (y + t • w) 0 < a := by
    have hc : Continuous (fun t : ℝ => y 0 + t * w 0) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (hc.continuousAt (x := 0)).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hy'))
  obtain ⟨t, ⟨ht, ht'⟩, ht0⟩ := (((hstep w hw' hw).and he).and self_mem_nhdsWithin).exists
  have : y 0 < (y + t • w) 0 := lt_add_of_pos_right _ (mul_pos ht0 hw')
  exact this.not_ge (hmax ⟨ht, ht'.le⟩)

lemma exterior_dep [FinitePropagation]
    (g : V 4 → Mat 4 4)
    (hs : ∀ z ∈ slab I, Sliced (g z))
    (hc : ContinuousOn g (slab I))
    (hn : ∀ z ∈ scri, bil (g z)⁻¹ (η *ᵥ z) (η *ᵥ z) = 0)
    (hp : PerOn I g)
    {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hJI : J ⊆ I) :
    Depends g (slab J ∩ exterior) {z | z 0 = 0} := by
  have sub : slab J ⊆ slab I := fun _ hz => hJI hz
  rintro x ⟨hx, he⟩
  obtain ⟨k, hk, hx', hsub, a, ha⟩ :=
    Depends.slab hJ h0 (hc.mono sub) (fun _ hz => hs _ (sub hz)) (hp.mono hJI) x hx
  refine ⟨k ∩ exterior, hk.inter_right closed_exterior, ⟨hx', he⟩,
    inter_subset_inter_left _ hsub, a, ?_⟩
  rintro z ⟨hz, hze⟩
  by_cases h : z 0 = 0
  · exact .inr h
  left
  have hstep := (ha z hz).resolve_right h
  by_cases hi : exterior ∈ 𝓝 z
  · exact hstep.imp (fun h => ⟨h.1, h.2.inter (.of_mem_nhds hi)⟩)
      fun h => ⟨h.1, h.2.inter (.of_mem_nhds hi)⟩
  have hzI := sub (hsub hz)
  have hr := scri_reduce hzI (eq_frontier
    ⟨subset_closure hze, mt mem_interior_iff_mem_nhds.mp hi⟩)
  have hr0 : 0 < reduce4 z 0 :=
    lt_of_le_of_ne (hr.1 ▸ rad_nonneg _) (by rw [reduce4_time]; exact Ne.symm h)
  obtain ⟨haz, hpz⟩ := past_of_dep hk (fun _ h => hs _ (sub (hsub h))) ha hz
    (by rwa [← reduce4_time z])
  refine .inl ⟨haz, hpz.inter ?_⟩
  intro v hv hv'
  have hs' : ∀ z ∈ scri, Sliced (g z) := fun _ hz => hs _ hz.2
  have hs'' := (hc.matrix_inv (fun _ hz => (hs _ hz).det_ne)).mono
    (show scri ⊆ slab I from fun _ hz => hz.2)
  have vt : (Cone.ofSlice (g (reduce4 z))).time v := by
    rw [hp.reduce4 hzI]
    exact ⟨hv', hv⟩
  obtain ⟨n, heq⟩ := exists_reduce4 z
  filter_upwards [step_scri hr (outflow g hs' hs'' hn hr hr0 vt)] with h hh
  rw [heq, add_sub_right_comm] at hh
  exact (per_exterior _ n).mp hh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pds_exterior {f g : V 4 → E} {U : Set (V 4)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (h : EqOn f g (U ∩ exterior)) (hx : x ∈ U ∩ exterior) (l) :
    pds l f x = pds l g x := by
  let φ := fun t : ℝ => tx t (sp x)
  have hp : Tendsto φ (𝓝[<] (x 0)) (𝓝 x) := by
    simpa [ContinuousWithinAt, φ] using
      ((continuous_id.tx continuous_const : Continuous φ).continuousAt (x := x 0)).continuousWithinAt
        (s := Iio (x 0))
  have nh := hU.mem_nhds hx.1
  have hm : (∞ : ℕ∞ω) + ↑l.length ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine tendsto_nhds_unique_of_eventuallyEq
    (((hf.contDiffAt nh).pds l hm).continuousAt.tendsto.comp hp)
    (((hg.contDiffAt nh).pds l hm).continuousAt.tendsto.comp hp) ?_
  filter_upwards [hp.eventually nh, self_mem_nhdsWithin] with t ht ht'
  refine Filter.EventuallyEq.pds_eq ?_
  have herr : (φ t) 0 < R (sp (φ t)) := by
    simpa [φ] using (show t < x 0 from ht').trans_le hx.2
  filter_upwards [hU.mem_nhds ht, (isOpen_lt (continuous_apply 0)
    (continuous_R.comp continuous_sp)).mem_nhds herr] with y hy hy'
  exact h ⟨hy, (show y 0 < R (sp y) from hy').le⟩

/-!
## Setting up the periodic problem

The periodic parameter `p` just folds spacetime onto a neighborhood of the central
cone; it controls all background coefficients of our periodic wave operator.
Outside this neighborhood we don't care what it is, except time-preserving.
E.g., it doesn't matter if exterior points also map inside the cone. The
nonlinear-buffer function gets periodically extended as `c ∘ p`.
-/

structure Extension (W : ConeWave E) where
  good : W.Good
  p : V 4 → V 4
  cd_p : ContDiffOn ℝ ∞ p (slab I)
  per_p : PerOn I p
  p_time (z : V 4) : p z 0 = z 0
  p_id (z : V 4) : ‖sp z‖ < 0.3 → p z = z
  /-- Formal solution extended. -/
  f : V 4 → E
  cd_f : ContDiffOn ℝ ∞ f (slab I)
  per_f : PerOn I f
  eq (z : V 4) : z ∈ scri → f =ᶠ[𝓝 z] W.v

lemma extension {W : ConeWave E} (h : W.Good) : Nonempty (Extension W) := by
  obtain ⟨φ, per, cd, -, eq⟩ := exists_contDiff_periodic_local_id_ball 0
    (show (0.3 : ℝ) < 1/2 by norm_num) zero_lt_one (by norm_num)
  let p (z : V 4) := tx (z 0) (φ (sp z))
  have sm : ContDiff ℝ ∞ p :=
    (contDiff_apply ℝ ℝ 0).tx (cd.comp contDiff_sp)
  have hp : PerOn I p := by
    refine PerOn.mk fun z hz n => ?_
    unfold p
    rw [sp_add_latt4, time_add_latt4, per.add_latt]
  have pid : ∀ z, ‖sp z‖ < 0.3 → p z = z := by
    intro z hz
    unfold p
    rw [eq (mem_closedBall_zero_iff.mpr hz.le), id_eq, tx_sp]
  obtain ⟨v, hv⟩ := exists_smooth_extension {z : V 4 | rad (sp z) = z 0} W.v
  have hcl : IsClosed {z : V 4 | rad (sp z) = z 0} :=
    isClosed_eq (continuous_rad.comp continuous_sp) (continuous_apply 0)
  rw [hcl.closure_eq] at hv
  have hvs z (hz : z ∈ slab I) := hv z (fun hs => h.sm_v z ⟨hs, hz⟩)
  refine ⟨⟨h, p, sm.contDiffOn, hp, fun _ => rfl, pid, v ∘ p, ?_, hp.comp v, ?_⟩⟩
  · intro z hz
    exact ((hvs (p z) hz).1.comp _ sm.contDiffAt).contDiffWithinAt
  · intro z hz
    refine EventuallyEq.trans ?_ ((hvs z hz.2).2 hz.1)
    filter_upwards [(isOpen_lt continuous_sp.norm continuous_const).mem_nhds
      (small hz.1.le hz.2)] with y hy using congrArg v (pid y hy)

lemma openSlab : IsOpen (slab I) := isOpen_slab isOpen_Iio

lemma tzero : 0 ∈ I := by show 0 < topTime; unfold topTime; norm_num

namespace Extension

variable {W : ConeWave E} (d : Extension W)

include d in
lemma lor (z : V 4) (hz : z ∈ slab I) (u : E) : Lorentz (W.B z u) :=
  lorentz_inv_iff.mp (d.good.sliced z hz u).toLorentz

def wave : Wave (V 4) E where
  dom := slab I ×ˢ univ
  g q := (W.B q.1 q.2)⁻¹
  F q := W.G q.1.1 q.1.2 q.2
  open_dom := openSlab.prod isOpen_univ
  smooth_g := by
    rintro ⟨z, u⟩ ⟨hz, -⟩
    exact ((d.good.sm_B z hz u).matrix_inv (d.lor z hz u).det_ne).contDiffWithinAt
  smooth_F := by
    rintro ⟨⟨z, u⟩, q⟩ ⟨⟨hz, -⟩, -⟩
    exact ((d.good.sm_G z hz u q).comp (f := fun x => (x.1.1, x.1.2, x.2)) ((z, u), q)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).contDiffWithinAt
  sliced := fun q h => d.good.sliced _ h.1 _

lemma pmem (hx : x ∈ slab I) : d.p x ∈ slab I := by
  change d.p x 0 ∈ I
  rwa [d.p_time]

lemma dom (hx : x ∈ slab I) (u) : (d.p x, u) ∈ d.wave.dom :=
  ⟨d.pmem hx, trivial⟩

lemma res_eq (hx : x ∈ cone) (ht : x ∈ slab I) (f : V 4 → E) :
    d.wave.resid d.p f =ᶠ[𝓝 x] W.residual f := by
  filter_upwards [openSlab.mem_nhds ht,
    (isOpen_lt continuous_sp.norm continuous_const).mem_nhds (small hx ht)] with y hy hy'
  change wavePrincipal (W.B (d.p y) (f y))⁻¹⁻¹ f y - W.G (d.p y) _ _ = _
  rw [d.p_id y hy', (d.lor y hy _).inv_inv]
  rfl

def force : V 4 → E := exterior.indicator (d.wave.resid d.p d.f)

lemma per_res : PerOn I (d.wave.resid d.p d.f) :=
  d.wave.perOn_resid isOpen_Iio d.per_p d.per_f

lemma per_force : PerOn I d.force := by
  refine PerOn.mk fun z hz n => ?_
  classical
  simp only [force, indicator, per_exterior z n, d.per_res.add_latt4 hz n]

lemma flat_res (hz : z ∈ scri) (l) : pds l (d.wave.resid d.p d.f) z = 0 := by
  have e := (d.wave.resid_congr (.refl _ d.p) (d.eq z hz)).trans
    (d.res_eq hz.1.le hz.2 W.v)
  rw [e.pds_eq]
  exact d.good.prep z hz l

lemma smooth_force :
    ContDiffOn ℝ ∞ d.force (slab I) ∧
      ∀ z ∈ slab I, z ∈ cone → ∀ l, pds l d.force z = 0 := by
  have sm : ContDiffOn ℝ ∞ (d.wave.resid d.p d.f) (slab I) := by
    intro z hz
    have h := openSlab.mem_nhds hz
    exact (d.wave.contDiffAt_resid le_rfl (d.cd_p.contDiffAt h)
      ((d.cd_f.contDiffAt h).of_le (WithTop.coe_le_coe.mpr le_top)) (d.dom hz _)).contDiffWithinAt
  have hv z (hz : z ∈ slab I ∩ frontier exterior) (l) :
      pds l (d.wave.resid d.p d.f) z = 0 := by
    rw [← (d.per_res.pds isOpen_Iio l).reduce4 hz.1]
    exact d.flat_res (scri_reduce hz.1 (eq_frontier hz.2)) l
  obtain ⟨hs, h⟩ := smooth_indicator openSlab sm hv
  refine ⟨hs, fun z hz hc l => ?_⟩
  unfold force
  rw [h z hz l]
  by_cases he : z ∈ exterior
  · rw [indicator_of_mem he]
    have he' : z 0 ≤ rad (sp z) := by
      change z 0 ≤ min _ _ at he
      rw [reduce_eq ((small hc hz).trans (by norm_num))] at he
      exact (le_min_iff.mp he).2
    exact d.flat_res ⟨le_antisymm hc he', hz⟩ l
  · exact indicator_of_notMem he _

lemma dep [FinitePropagation] {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hJI : J ⊆ I) :
    Depends (d.wave.metric d.p d.f) (slab J ∩ exterior) {z | z 0 = 0} := by
  refine exterior_dep _ ?_ ?_ ?_ ?_ hJ h0 hJI
  · exact fun z hz => d.wave.sliced _ (d.dom hz _)
  · intro z hz
    have h := openSlab.mem_nhds hz
    exact (d.wave.contDiffAt_metric le_rfl (d.cd_p.contDiffAt h)
      (d.cd_f.contDiffAt h) (d.dom hz _)).continuousAt.continuousWithinAt
  · intro z hz
    change bil (W.B (d.p z) (d.f z))⁻¹⁻¹ _ _ = _
    rw [d.p_id z (small hz.1.le hz.2), (d.eq z hz).eq_of_nhds, (d.lor z hz.2 _).inv_inv]
    exact d.good.null z hz
  · exact (d.per_p.prodMk d.per_f).comp d.wave.g

/-! ## Solving and continuing -/

lemma data : d.wave.PerData ∞ I 0 d.p d.force (slice d.f 0) (slice (pd 0 d.f) 0) := by
  have sl {g : V 4 → E} (hg : ContDiffOn ℝ ∞ g (slab I)) :
      ContDiff ℝ (∞ + 10) (slice g 0) :=
    (hg.comp_contDiff (contDiff_const.tx contDiff_id) (fun _ => tzero)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact {
    order := WithTop.coe_le_coe.mpr le_top
    top := le_rfl
    isOpen := isOpen_Iio
    ordConnected := ordConnected_Iio
    mem := tzero
    per_p := d.per_p
    per_r := d.per_force
    per_d := d.per_f _ tzero
    per_e := d.per_f.pd isOpen_Iio 0 _ tzero
    cd_p := d.cd_p.of_le (WithTop.coe_le_coe.mpr le_top)
    cd_r := d.smooth_force.1.of_le (WithTop.coe_le_coe.mpr le_top)
    cd_d := sl d.cd_f
    cd_e := sl fun _ hx => ((d.cd_f.contDiffAt (openSlab.mem_nhds hx)).pd 0
      (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
    dom := fun _ => d.dom tzero _
  }

variable [FiniteDimensional ℝ E]

lemma inactive (hx : x ∈ slab I) (hc : W.c (d.p x) ≠ 1) :
    d.wave.Inactive (d.p x) := by
  obtain ⟨hb, hg⟩ := d.good.inactive _ (d.pmem hx) hc
  refine ⟨d.dom hx, fun u => congrArg Inv.inv (hb u), ?_⟩
  have h0 : W.G (d.p x) 0 0 = 0 := by simpa using hg 0 0 0 0 1
  let A : E × (Fin 4 → E) →ₗ[ℝ] E := {
    toFun := fun p => W.G (d.p x) p.1 p.2
    map_add' := fun u v => by simpa using hg u.1 u.2 v.1 v.2 1
    map_smul' := fun a v => by simpa [h0] using hg 0 0 v.1 v.2 a }
  refine ⟨A.toContinuousLinearMap, fun u v => ?_⟩
  change _ = W.G (d.p x) 0 0 + _
  rw [h0, zero_add]; rfl

variable [FinitePropagation] {J : Set ℝ} {u : V 4 → E}
variable (s : d.wave.ContinuingSol ∞ I 0 d.p d.force
  (slice d.f 0) (slice (pd 0 d.f) 0) J u)
include s

lemma agree : ∀ x ∈ slab J ∩ exterior,
    d.f x = u x ∧ grad d.f x = grad u x := by
  have pf x (hx : x ∈ slab J) :=
    d.cd_f.contDiffAt (openSlab.mem_nhds (show x ∈ slab I from s.subset hx))
  have pu x (hx : x ∈ slab J) :=
    s.cd.contDiffAt ((isOpen_slab s.isOpen).mem_nhds hx)
  refine d.wave.unique (d.dep s.ordConnected s.mem s.subset)
    (fun x hx => (d.cd_p.contDiffAt (openSlab.mem_nhds
      (show x ∈ slab I from s.subset hx.1))).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hx => (pf _ hx.1).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hx => (pu _ hx.1).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hx => d.dom (s.subset hx.1) _) (fun _ hx => s.dom _ hx.1) ?_ ?_
  · exact fun _ hx => (indicator_of_mem hx.2 _).symm.trans (s.resid hx.1).symm
  · rintro x ⟨⟨hx, -⟩, ht⟩
    change x 0 = 0 at ht
    refine eq_jet_of_slice ((pf x hx).differentiableAt (by simp))
      ((pu x hx).differentiableAt (by simp))
      (by rw [ht, s.slice_val]) ?_
    simpa [slice, ← ht] using congrFun s.slice_der.symm (sp x)

lemma short {b : ℝ} (hb : b ∈ J) : W.Short b u := by
  have mem z (hz : z ∈ cone) (ht : z 0 ≤ b) : z ∈ slab J :=
    s.ordConnected.out s.mem hb ⟨(rad_nonneg _).trans hz, ht⟩
  have hopen := isOpen_slab s.isOpen
  refine ⟨fun z hz ht => ?_, fun z hz ht l => ?_, fun z hz ht l => ?_⟩
  · filter_upwards [hopen.mem_nhds (mem z hz ht)] with y hy
      using s.cd.contDiffAt (hopen.mem_nhds hy)
  · have mz := mem z hz ht
    have mz' : z ∈ slab I := s.subset mz
    have h := (d.res_eq hz mz' u).symm.trans
      (s.resid.eventuallyEq_of_mem (hopen.mem_nhds mz))
    rw [h.pds_eq]
    exact d.smooth_force.2 z mz' hz l
  · rw [← (d.eq z hz).pds_eq]
    exact pds_exterior hopen s.cd (d.cd_f.mono (fun _ hx => s.subset hx))
      (fun _ hx => (d.agree s _ hx).1.symm) ⟨mem z hz.1.le ht, (R_scri hz).ge⟩ l

/-- Apply continuation. Throughout the buffered zone we have compact containment:
either we are in the exterior with solution locked to a fixed smooth extension,
or we are inside with bounds inherited from shorter cone problems. -/
lemma through (bound : W.Bound) {b} (hb : b ∈ Ioo 0 topTime) : b ∈ J := by
  obtain ⟨C, hC⟩ := bound b hb
  have bs : Icc 0 b ⊆ I := fun _ hx => hx.2.trans_lt hb.2
  have bs' : slab (Icc 0 b) ⊆ slab I := fun _ hx => bs hx
  let ext := fun x => ((d.p x, d.f x), grad d.f x)
  have perGrad {J} (ho : IsOpen J) {v : V 4 → E} (hv : PerOn J v) : PerOn J (grad v) :=
    PerOn.pi fun i => hv.pd ho i
  have per : PerOn I ext := (d.per_p.prodMk d.per_f).prodMk (perGrad isOpen_Iio d.per_f)
  have ce : ContinuousOn ext (slab I) := by
    refine (d.cd_p.continuousOn.prodMk d.cd_f.continuousOn).prodMk ?_
    exact continuousOn_pi.mpr fun i _ hx =>
      ((d.cd_f.contDiffAt (openSlab.mem_nhds hx)).pd i (m := ∞)
        (WithTop.coe_le_coe.mpr le_top)).continuousAt.continuousWithinAt
  have ke := (per.mono bs).isCompact_image isCompact_Icc (ce.mono bs')
  have kp := (d.per_p.mono bs).isCompact_image isCompact_Icc
    (d.cd_p.continuousOn.mono bs')
  refine s.through hb.2 hb.1.le (d.per_p.comp W.c) ?_ (fun _ hx => d.inactive hx)
    (ke.union ((kp.prod (isCompact_closedBall 0 C)).prod (isCompact_closedBall 0 C))) ?_ ?_
  · intro x hx
    exact ((d.good.sm_c _ (d.pmem hx)).comp x
      (d.cd_p.contDiffAt (openSlab.mem_nhds hx))).contDiffWithinAt
  · rintro y (⟨x, hx, rfl⟩ | hy)
    · exact d.dom (bs' hx) _
    · obtain ⟨x, hx, he⟩ := hy.1.1
      exact ⟨he ▸ d.pmem (bs' hx), trivial⟩
  · rintro x ⟨hx, hxb⟩ hc
    by_cases he : x ∈ exterior
    · obtain ⟨he₀, he₁⟩ := d.agree s x ⟨hx, he⟩
      rw [← he₀, ← he₁]
      exact .inl ⟨x, hxb, rfl⟩
    · right
      have htime : x 0 < 0.4 := (show x 0 < topTime from s.subset hx).trans
        (by unfold topTime; norm_num)
      have hz : rad (sp (reduce4 x)) < x 0 := by
        rw [sp_reduce4]
        exact (min_lt_iff.mp (not_le.mp he)).resolve_left htime.asymm
      have hz' : reduce4 x ∈ cone := hz.le.trans_eq (reduce4_time x).symm
      have ht : reduce4 x ∈ slab I := by
        change reduce4 x 0 ∈ I
        rw [reduce4_time]
        exact s.subset hx
      have hc' : W.c (reduce4 x) ≠ 0 := by
        rw [← d.p_id _ (small hz' ht), d.per_p.reduce4 (show x ∈ slab I from s.subset hx)]
        exact hc
      have h := hC (x 0) ⟨(rad_nonneg _).trans_lt hz, hxb.2⟩ u (d.short s hx)
        _ hz' (reduce4_time x).le hc'
      rw [s.per.reduce4 hx, (perGrad s.isOpen s.per).reduce4 hx] at h
      exact ⟨⟨⟨x, hxb, rfl⟩, mem_closedBall_zero_iff.mpr h.1⟩,
        mem_closedBall_zero_iff.mpr h.2⟩

end Extension

public theorem coneWaveAPI [FinitePropagation] [Wave.ContinuationAPI] : ConeWaveAPI where
  solve W good bound := by
    obtain ⟨d⟩ := extension good
    obtain ⟨J, u, s⟩ := Wave.ContinuationAPI.solve d.data
    exact ⟨u, fun _ hb => d.short s (d.through s bound hb)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.ConeWave.coneWaveAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ConeWave
