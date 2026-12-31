module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build.Prolongation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Stress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Externally balanced accelerations

Chamber and overlap laws. Proof of `Bank.API`. See `Data` for
motivation (PRS laser construction and modulation across two charts)
and `Prolongation` for the single-equation and tensor tools. Key
result `overlap` here: one exterior acceleration including deletion,
linearization and cross-interaction, independent of the chamber used
to compute it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix WJ EAlg House
open Render (VField)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

open Filter
open Cyl hiding cut
open Render (grav gravLin rj1)
open scoped Topology

local notation "Cd" => ContDiffAt ℝ ∞

variable {m : Mint} {b : Bool} {y : V 4}

local notation "e" => putAt b
local notation "o" => putAt b y
local notation "J" => lensX (putAt b) y
local notation "P" => m.par b y
local notation "Ph" => (X → ℝ)

/-! ## Frame conversion

Apply `Transition` (fiber geometry) with the lens Jacobian, normalized
by Cartesian radius. The clock is precisely chosen such that this
transition identifies our time lapse with the weight in transforming
the principal symbol. Key commuting square `back_via`: convert the
exterior acceleration to Cartesian stress, then canonical acceleration,
or just apply `via` inverse. This is why `backing` can be made
independent of which chamber we work in.
-/

theorem put_grad {φ : Ph} (h : Cd φ o) :
    grad (φ ∘ e) y = Jᵀ *ᵥ (rj1 φ o).2 := by
  have a := (rad_pos_iff.mpr (putAt_ne b y)).ne'
  change _ = Jᵀ *ᵥ (rad o • grad φ o)
  rw [lensX, transpose_smul, smul_mulVec, mulVec_smul, inv_smul_smul₀ a]
  exact grad_comp (put_cd b y) h

theorem clock_time (h : (J).det ≠ 0) :
    Jᵀ *ᵥ clock b y = Pi.single 0 1 := by
  rw [clock, mulVec_transpose, ← single_one_vecMul, vecMul_vecMul, inv_mul_mat h, vecMul_one]

theorem resize_put {g B v T a}
    (h : Transition g B v (putJac b y) T a) :
    ∃ r, Transition g B v J T r := by
  have d := inv_ne_zero (rad_pos_iff.mpr (putAt_ne b y)).ne'
  have u := Real.exp_ne_zero (-y 0)
  have t := h.resize (div_ne_zero d u)
  rw [putJac, smul_smul, div_mul_cancel₀ _ u] at t
  exact ⟨_, t⟩

theorem coat_put {g : Fabric} (s : Sliced (gout b g y)) :
    ∃ r, Transition (g o) 1 (outU b g y) J (outL b g y) r :=
  resize_put (coat_transition s)

theorem clock_pos {g : Fabric} (s : Sliced (gout b g y)) :
    0 < lapse (clock b y) (g o) := by
  obtain ⟨_, h⟩ := coat_put s
  rw [← h.weight (clock_time h.det)]
  exact h.weight_pos

theorem base_transition (h : m.Here b y) :
    ∃ r, Transition (m.g o) 1 (m.base b y) J (m.T b y) r :=
  coat_put (h.domain.chamber b y h.radius)

theorem lorenz_cart (h : m.Here b y) {φ : Ph} (hφ : Cd φ o) (k) :
    lorenz (m.g o) (rj1 φ o).2 *ᵥ k = 0 ↔
      Reduced.sC (m.base b y) (grad (φ ∘ e) y) *ᵥ (m.T b y *ᵥ k) = 0 := by
  obtain ⟨_, t⟩ := base_transition h
  rw [put_grad hφ, t.constraint_iff, one_mulVec]

theorem put_transition {u} (s : Sound P u) :
    ∃ r, Transition (decode (m.cell o) u) (gradDecode (m.cell o) u)
      (encode (m.frame b y) u) J (link (m.frame b y) u) r := by
  obtain ⟨_, t⟩ := frame_transition s.sliced
  exact resize_put t

theorem bil_cart {u} (s : Sound P u) {φ ψ : Ph} (hφ : Cd φ o) (hψ : Cd ψ o) :
    bil (qform.a (P, u)) (grad (φ ∘ e) y) (grad (ψ ∘ e) y) =
      (den (charge o) (decode (m.cell o) u))⁻¹ *
        bil (mat (decode (m.cell o) u))⁻¹ (rj1 φ o).2 (rj1 ψ o).2 := by
  rw [put_grad hφ, put_grad hψ]
  obtain ⟨_, t⟩ := put_transition s
  exact symbol_square (p := P) t (clock_time t.det) ..

section

variable {u : Fabric}

theorem gout_decode (m : Mint) (u b y) :
    gout b (m.metric u) y = localMetric (m.frame b y) (u (putAt b y)) := by
  rw [gout, met, Mint.metric, puncture_eq _ (putAt_ne b y)]
  rfl

theorem outU_decode (m : Mint) (u b) :
    outU b (m.metric u) = fun z => encode (m.frame b z) (u (putAt b z)) := by
  funext z
  rw [outU, gout_decode]; rfl

theorem back_via (s : Sound P (u o)) :
    outM b (m.metric u) y * m.back u o = (via P (u o))⁻¹ := by
  obtain ⟨_, t⟩ := put_transition s
  rw [outM, outU_decode, Mint.back, puncture_eq _ (putAt_ne b y)]
  -- Avoid expensive backward inference.
  have h := back_square s t (clock_time t.det)
  exact h

theorem back_det (s : Sound P (u o)) :
    (m.back u o).det ≠ 0 := by
  have d : (outM b (m.metric u) y * m.back u o).det ≠ 0 := by
    rw [back_via s, det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (via_det s)
  rw [det_mul] at d
  exact (mul_ne_zero_iff.mp d).2

theorem coat (s : Sound P (u o)) (h : Fabric) :
    outL b (m.metric u) y *ᵥ m.dMetric u h o = link (m.frame b y) (u o) *ᵥ h o := by
  have ne := putAt_ne b y
  rw [outL, Mint.metric, Mint.dMetric, puncture_eq _ ne, puncture_eq _ ne,
    mulVec_mulVec, link_eq (f := m.frame b y) s.sliced]
  rfl

end

/-! ## Varying the Cartesian equation

Family derivatives, commuting with jets. `Family.residual`: varying
the gauge-fixed stress amounts to varying gravitational stress
and applying the gauge correction to the linear constraint —
except there is also a term multiplying the original gauge jet
(which matters when linearizing at an approximate solution).
-/

section

open Function
open Render (rj2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Field variation as germs. -/
structure Family (U : ℝ → X → E) (g h : X → E) (x : X) : Prop where
  joint : Cd (uncurry U) (0, x)
  near : ∀ᶠ z in 𝓝 x, Varies (fun t => U t z) (g z) (h z)

namespace Family

variable {U : ℝ → V 4 → E} {g h : V 4 → E} {x : V 4}

theorem eval (v : Family U g h x) :
    Varies (fun t => U t x) (g x) (h x) :=
  v.near.self_of_nhds

theorem base_cd (v : Family U g h x) : Cd g x :=
  (v.joint.comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
    (v.near.mono fun _ a => a.value.symm)

theorem add (v : Family U g h x) {U' g' h'} (w : Family U' g' h' x) :
    Family (fun t => U t + U' t) (g + g') (h + h') x :=
  ⟨v.joint.add w.joint, (v.near.and w.near).mono fun _ a => a.1.add a.2⟩

theorem line (hg : Cd g x) (hh : Cd h x) :
    Family (fun t => g + t • h) g h x :=
  ⟨(hg.comp _ contDiffAt_snd).add (contDiffAt_fst.smul (hh.comp _ contDiffAt_snd)),
    .of_forall fun _ => Varies.line ..⟩

theorem first (v : Family U g h x) (hx : x ≠ 0) :
    Family (fun t => rj1 (U t)) (rj1 g) (rj1 h) x := by
  constructor
  · have a : Cd (fun z => grad (U z.1) z.2) (0, x) :=
      contDiffAt_pi.mpr fun i => pd_joint v.joint i
    have d := (contDiffAt_rad (k := ∞) hx).comp ((0 : ℝ), x) contDiffAt_snd
    exact v.joint.prodMk (d.smul a)
  have d : ContDiffAt ℝ 2 (uncurry U) (0, x) := v.joint.of_le (by decide)
  have c : ContinuousAt (fun z => ((0 : ℝ), z)) x :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.tendsto.eventually (d.eventually (by decide)), v.near.eventually_nhds]
    with z a hz
  have k := vary_j1 a hz
  exact k.fst.prodMk (k.snd.const_smul _)

theorem second (v : Family U g h x) :
    Varies (fun t => rj2 (U t) x) (rj2 g x) (rj2 h x) := by
  have k := vary_j2 v.joint v.near
  exact (k.fst.fst.prodMk (k.fst.snd.const_smul _)).prodMk (k.snd.const_smul _)

theorem gravity {V : ℝ → Fabric} {f k} (v : Family V f k x)
    (hx : x ≠ 0) (hd : (mat (f x)).det ≠ 0) :
    Varies (fun t => grav (V t) x) (grav f x) (gravLin f k x) := by
  have a : Cd (ein 0) (rj2 f x) := ein_cd contDiffAt_const contDiffAt_id hd
  simp only [grav, gravLin, puncture_eq _ hx]
  exact v.second.map (a.differentiableAt (by decide))

theorem map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Family U g h x)
    (hx : x ≠ 0) (φ : X → E → F) (hc : Cd (uncurry φ) (x, g x)) :
    Family (fun t => puncture fun z => φ z (U t z))
      (puncture fun z => φ z (g z))
      (puncture fun z => fderiv ℝ (φ z) (g z) (h z)) x := by
  have hn := eventually_ne_nhds hx
  constructor
  · have d : Cd (uncurry φ) (x, U 0 x) := by rwa [v.eval.value]
    refine (d.comp (0, x) (contDiffAt_snd.prodMk v.joint)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.tendsto.eventually hn] with z hz using puncture_eq _ hz
  have ev := (continuousAt_id.prodMk v.base_cd.continuousAt).tendsto.eventually (near_diff hc)
  filter_upwards [hn, v.near, ev] with z hz w d
  simp only [puncture_eq _ hz]
  exact w.map (d.comp _ ((differentiableAt_const _).prodMk differentiableAt_id))

theorem metric {V : ℝ → Fabric} {f k} (v : Family V f k x)
    (hx : x ≠ 0) (hc : Cd m.cell x) :
    Family (fun t => m.metric (V t)) (m.metric f) (m.dMetric f k) x := by
  simp only [Mint.dMetric, gradDecode_mv]
  exact v.map hx (fun z => decode (m.cell z))
    (decode_cd (hc.comp (x, f x) contDiffAt_fst) contDiffAt_snd)

theorem vary_linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ℝ → E} {c : ℝ → F} {a h s r}
    (v : Varies f a h) (w : Varies c s r) (φ : E → F → E)
    (hl : IsLinearMap ℝ (φ a)) (hc : Cd (uncurry φ) (a, s)) :
    Varies (fun t => φ (f t) (c t)) (φ a s)
      (φ a r + fderiv ℝ (fun z => φ z s) a h) := by
  have d := hc.differentiableAt (by decide)
  have l : fderiv ℝ (uncurry φ) (a, s) (0, r) = φ a r :=
    (((Varies.const a).prodMk w).map d).unique (w.clm (hl.mk' _).toContinuousLinearMap)
  have dd : DifferentiableAt ℝ (fun z => φ z s) a :=
    d.comp a (f := fun z => (z, s)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have k := ((v.prodMk (Varies.const s)).map d).unique (v.map dd)
  rw [← l, ← k, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  exact (v.prodMk w).map d

theorem residual {V : ℝ → Fabric} {f k} (v : Family V f k x)
    (hx : x ≠ 0) (hd : (mat (f x)).det ≠ 0)
    {A : ℝ → VField} {a b} (w : Family A a b x)
    {d : VField} (hc : Cd d x) :
    Varies (fun t => res d (A t) (V t) x) (res d a f x)
      (gravLin f k x + cut d f (lin d f k + b) x +
        bend (dir x) (d x) (f x) (k x) (rj1 (gau d f + a) x)) := by
  have u : Family (fun t => gau d (V t)) (gau d f) (lin d f k) x :=
    (v.first hx).map hx (fun z => gaugeFiber (d z))
      (gaugeFiber_cd (hc.comp (x, rj1 f x) contDiffAt_fst) contDiffAt_snd hd)
  have dc := ((u.add w).first hx).eval
  rw [add_assoc]
  refine (v.gravity hx hd).add ?_
  simp only [cut, puncture_eq _ hx]
  exact vary_linear v.eval dc _ (cutFiber_linear ..)
    (cutFiber_cd contDiffAt_const contDiffAt_const contDiffAt_fst contDiffAt_snd hd)

end Family

end

/-! ## Switching the frame and normalization

`braid_pos`: either participating chamber reads off a spatial
metric component. `raw_sound` only needs the raw value components,
later relevant when shadowing parameters. On the core, there is
only one participant: the encoding change is exactly affine.
-/

section
open scoped SmoothAt

variable {g : Fabric} {x : V 4}

theorem both_pos {f : Bool → ℝ} (hs : outSlice g) (hx : x ≠ 0)
    (h₀ : ∀ c, tint c x = 0 → f c = 0)
    (h₁ : ∀ c z, putAt c z = x → Sliced (gout c g z) → 0 < tint c x → 0 < f c) :
    0 < ∑ c, f c := by
  have h c (hc : tint c x ≠ 0) : 0 < f c := by
    obtain ⟨hp, hr⟩ := mem_zone.mp (tint_zone hc)
    exact h₁ c _ (putAt_getAt hp) (hs c _ (hr.trans (by norm_num)))
      ((tint_nonneg c x).lt_of_ne hc.symm)
  apply Finset.sum_pos'
  · intro c _
    by_cases hc : tint c x = 0
    · exact (h₀ c hc).ge
    · exact (h c hc).le
  · have : ∃ c, tint c x ≠ 0 := by
      by_contra! hn
      have r := tint_add hx
      rw [hn, hn, zero_add] at r
      exact zero_ne_one r
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Finset.mem_univ c, h c hc⟩

public theorem braid_pos (hs : outSlice g) (hx : x ≠ 0) :
    0 < braid x ⬝ᵥ g x := by
  rw [braid, sum_dotProduct]
  apply both_pos hs hx
  · intro c h
    rw [h, zero_smul, zero_dotProduct]
  · rintro c z rfl sl ht
    rw [getAt_putAt, smul_dotProduct, strand_dot, smul_eq_mul]
    exact mul_pos ht (Reduced.sliced_entry sl)

theorem lapse_zero (k) : lapse 0 k = 0 := by
  rw [lapse, bil, zero_dotProduct, neg_zero]

theorem lapse_smul (a : ℝ) (ξ k) : lapse (a • ξ) k = a ^ 2 * lapse ξ k := by
  rw [lapse, lapse, bil, bil, smul_dotProduct, mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, pow_two, ← mul_assoc, mul_neg]

theorem den_pos (hs : outSlice g) (hx : x ≠ 0) :
    0 < den (charge x) (g x) := by
  unfold den charge
  apply both_pos hs hx
  · intro c h
    rw [h, zero_smul, lapse_zero]
  · rintro c z rfl sl ht
    rw [getAt_putAt, lapse_smul]
    exact mul_pos (pow_pos ht _) (clock_pos sl)

public theorem raw_sound (hg : Cyl.Good g) (hs : outSlice g)
    (hy : rad (sp y) ≤ 0.139) (p : Param)
    (h : p.cell.1 = g o) (hj : p.frame.2 = putJac b y)
    (ht : p.time = clock b y) (hq : p.charge = charge o) :
    Sound p 0 := by
  have ne := putAt_ne b y
  have sl := hs b y hy
  have sl' : Sliced (pull (mat p.frame.1.1) p.frame.2) := by
    rw [hj, show p.frame.1.1 = _ from h]
    exact sl
  constructor
  · rw [decode_zero, h]; exact hg _ ne
  · rw [localMetric, decode_zero]; exact sl'
  · rw [link_at_zero sl']; exact coatMat_det sl'
  · rw [decode_zero, h, ht]; exact clock_pos sl
  · rw [decode_zero, h, hq]; exact den_pos hs ne

theorem core (hy : rad (sp y) ≤ 0.121) :
    o ∈ zone b 0.122 :=
  putAt_mem_zone.mpr (hy.trans (by norm_num))

theorem bool_sum {E : Type*} [AddCommMonoid E] (f : Bool → E) (c : Bool) :
    ∑ t, f t = f c + f (!c) := by
  rw [Fintype.sum_bool]
  cases c
  · exact add_comm ..
  · rfl

theorem braid_core (hy : rad (sp y) ≤ 0.121) :
    braid o = strand (putJac b y) := by
  have h := core (b := b) hy
  rw [braid, bool_sum _ b, tint_one h, tint_other h, zero_smul, add_zero,
    one_smul, getAt_putAt]

theorem den_core (hy : rad (sp y) ≤ 0.121) (k) :
    den (charge o) k = lapse (clock b y) k := by
  have h := core (b := b) hy
  unfold den charge
  rw [bool_sum _ b, tint_one h, tint_other h, zero_smul, lapse_zero, add_zero,
    one_smul, getAt_putAt]

public theorem clock_cd (c z) : Cd (clock c) z := by
  have h : Cd (lensX (putAt c)) z := (contDiff_outX c).contDiffAt
  unfold clock row
  smooth_at
  exact outX_det _ _

theorem strand_cd (c z) :
    Cd (fun t => strand (putJac c t)) z := by
  have h : Cd (putJac c) z := (contDiff_putJac c).contDiffAt
  unfold strand row
  smooth_at [pullMat_cd]

public theorem clock_shift (c z a) : clock c (z + tx a 0) = clock c z := by
  rw [clock, outX_shift]; rfl

theorem zone_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (c) (hf : ∀ z, Cd f z) (hx : x ≠ 0) :
    Cd (fun t => tint c t • f (getAt c t)) x := by
  by_cases h : x ∈ zone c 0.127
  · exact ((tint_isCd c).contDiffAt hx).smul
      ((hf _).comp x (contDiffAt_getAt (zone_port h)))
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_diff_zone c 0.127).eventually_mem ⟨hx, h⟩] with z hz
  rw [tint_zero hz.2, zero_smul]

theorem zone_echo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ∀ z a, f (z + tx a 0) = f z) (p c) :
    Echo p (fun t => tint c t • f (getAt c t)) := by
  intro z
  simp only [tint_dy]
  by_cases h : tint c z = 0
  · rw [h, zero_smul, zero_smul]
  rw [getAt_dy (zone_port (tint_zone h)), hf]

public theorem braid_isCd : IsCd ∞ braid where
  at_zero := by simp only [braid, tint_at_zero, zero_smul, Finset.sum_const_zero]
  contDiffAt hx := ContDiffAt.sum fun c _ => zone_cd c (strand_cd c) hx

theorem charge_isCd : IsCd ∞ charge where
  at_zero := funext fun c => by rw [charge, tint_at_zero, zero_smul]; rfl
  contDiffAt hx := contDiffAt_pi.mpr fun c => zone_cd c (clock_cd c) hx

theorem charge_echo (p) : Echo p charge :=
  fun z => funext fun c => zone_echo (clock_shift c) p c z

public theorem braid_echo (p) : Echo p braid := by
  intro z
  unfold braid
  refine Finset.sum_congr rfl fun c _ => ?_
  exact zone_echo (f := fun w => strand (putJac c w))
    (fun w a => congrArg strand (putJac_shift c w a)) p c z

public theorem init_cd {l g} (h : 0 < l ⬝ᵥ g) : Cd (Function.uncurry init) (l, g) := by
  unfold Function.uncurry init
  smooth_at
  exact h.ne'

theorem cell_isCd (h : m.Domain) : IsCd ∞ m.cell where
  at_zero := by rw [Mint.cell, braid_isCd.at_zero, h.g_cd.at_zero, init, smul_zero]; rfl
  contDiffAt {z} hz :=
    (init_cd (braid_pos h.chamber hz)).comp z (f := fun z => (braid z, m.g z))
      ((braid_isCd.contDiffAt hz).prodMk (h.g_cd.contDiffAt hz))

theorem metric_zero (h : m.Domain) : m.metric 0 = m.g := by
  funext z
  by_cases hz : z = 0
  · rw [hz, Mint.metric, puncture_at_zero, h.g_cd.at_zero]
  · rw [Mint.metric, puncture_eq _ hz, Pi.zero_apply, decode_zero]; rfl

end

theorem echoes {p} (h : m.Echo p) : EchoLaws m p := by
  have hc : Echo p m.cell := by
    intro z
    rw [Mint.cell, braid_echo p z, h.g_echo z]; rfl
  have ha : Echo p m.calib :=
    fun z => congrArg Neg.neg (gau_echo h.d_echo h.g_echo z)
  have hw : Echo p m.baseStress := by
    have hp : 0 < (2 : ℝ) ^ (p : ℤ) := zpow_pos (by norm_num) _
    have hg : grav (recenter p m.g) = recenter p (grav m.g) := Render.grav_dilate hp m.g
    rw [(echo_iff_recenter ..).mp h.g_echo] at hg
    exact (echo_iff_recenter ..).mpr hg.symm
  have hf c z : m.frame c (z + tx (shift p) 0) = m.frame c z := by
    rw [Mint.frame, putAt_dy, hc _, putJac_shift]; rfl
  have hp c z : m.par c (z + tx (shift p) 0) = m.par c z := by
    rw [Mint.par, j2_translate (hf c), clock_shift, putAt_dy, charge_echo p _,
      Mint.canon, outParam_echo _ h.d_echo ha hw]; rfl
  exact ⟨hc, hf, hp, fun c z => congrArg (via · 0) (hp c z)⟩

theorem par_local {n : Mint} (hg : m.g =ᶠ[𝓝 o] n.g) (hd : m.d =ᶠ[𝓝 o] n.d) :
    m.par b y = n.par b y := by
  have t := (put_cd b y).continuousAt.tendsto
  have hf : m.frame b =ᶠ[𝓝 y] n.frame b := by
    filter_upwards [t.eventually hg] with z h
    rw [Mint.frame, Mint.cell, h]; rfl
  have ha : outS b m.d m.calib =ᶠ[𝓝 y] outS b n.d n.calib := by
    filter_upwards [t.eventually hg.eventually_nhds, t.eventually hd.eventually_nhds]
      with z g d
    have h : m.calib (e z) = n.calib (e z) := congrArg Neg.neg (gau_congr d g)
    rw [outS, lensS, h, d.self_of_nhds]; rfl
  have hw : m.baseStress o = n.baseStress o := Render.grav_congr hg
  rw [Mint.par, Mint.par, j2_congr hf, Mint.canon, Mint.canon,
    outParam_eq, outParam_eq, j1_congr ha, lensStress, hw]; rfl

/-! ## Pulses

`param_add`: pulling a Cartesian command increment changes the
chamber settings only through the pulled target. Thus the settings
jet plus stress changes by a pulse.
-/

section

variable {β γ : VField} {τ r : Fabric}

theorem dp_shift (c β τ z) (k : ℤ) :
    dp c β τ (z + tx (shift k) 0) = dp c (β ∘ dy k) (τ ∘ dy k) z := by
  rw [dp, j1_translate (fun z => outCov_dy c z k β), outStress_dy]; rfl

theorem dp_congr (h : β =ᶠ[𝓝 o] γ) (g : τ o = r o) : dp b β τ y = dp b γ r y := by
  have t : lensCov e β =ᶠ[𝓝 y] lensCov e γ := by
    filter_upwards [(put_cd b y).continuousAt.tendsto.eventually h] with z hz
    rw [lensCov, hz]; rfl
  rw [dp, j1_congr t, lensStress, g]; rfl

theorem dp_cd (h : Cd β o) (g : Cd τ o) : Cd (dp b β τ) y := by
  have f : Cd (j1 (lensCov e β)) y := j1_cd (contDiffAt_outCov le_rfl h) le_rfl
  exact pulseL.contDiff.comp_contDiffAt y (f.prodMk (contDiffAt_outStress le_rfl g))

theorem dp_scale (c β τ z) (t : ℝ) :
    dp c (t • β) (t • τ) z = t • dp c β τ z := by
  have h : lensCov (putAt c) (t • β) = t • lensCov (putAt c) β :=
    funext fun _ => by rw [lensCov, Pi.smul_apply, mulVec_smul]; rfl
  rw [dp, h, j1_smul, lensStress, Pi.smul_apply, mulVec_smul, pulse_smul]; rfl

theorem dp_zero (c z) : dp c 0 0 z = 0 := by
  simpa only [zero_smul] using dp_scale c 0 0 z 0

theorem cov_diff (h : Cd β o) : DifferentiableAt ℝ (lensCov e β) y :=
  (contDiffAt_outCov le_rfl h).differentiableAt (by decide)

theorem stress_add (c w τ z) :
    lensStress (putAt c) (w + τ) z =
      lensStress (putAt c) w z + lensStress (putAt c) τ z := by
  rw [lensStress, Pi.add_apply, mulVec_add]; rfl

theorem dp_add (h : Cd β o) (g : Cd γ o) (τ r) :
    dp b (β + γ) (τ + r) y = dp b β τ y + dp b γ r y := by
  have a : lensCov e (β + γ) = lensCov e β + lensCov e γ :=
    funext fun _ => by rw [lensCov, Pi.add_apply, mulVec_add]; rfl
  rw [dp, a, j1_add (cov_diff h) (cov_diff g), stress_add, pulse_add]
  rfl

theorem dp_line (h : Cd β o) (g : Cd γ o) (τ r) (t : ℝ) :
    dp b (β + t • γ) (τ + t • r) y = dp b β τ y + t • dp b γ r y := by
  rw [dp_add (γ := t • γ) h (g.const_smul t), dp_scale]

theorem par0 (m : Mint) (b y) : m.param b 0 0 y = m.par b y := by
  rw [Mint.param, dp_zero, add_zero]

open PDE.Ein (Settings target)

theorem param_add {d a : VField} (hd : Cd d o) (ha : Cd a o)
    (h : Cd β o) (w τ : Fabric) :
    House.outParam b d (a + β) (w + τ) y = House.outParam b d a w y +
      Reduced.pulse (j1 (lensCov e β) y) (lensStress e τ y) := by
  let L : X →L[ℝ] Settings := ContinuousLinearMap.inl ℝ X _
  have add : outS b d (a + β) = outS b d a + L ∘ lensCov e β := by
    funext z
    rw [Pi.add_apply, outS, lensS, pullS, Pi.add_apply, mulVec_add]
    exact Prod.ext rfl (add_zero _).symm
  let j := j1 (lensCov e β) y
  have jet : j1 (L ∘ lensCov e β) y = (target j.1, fun i => target (j.2 i)) := by
    refine Prod.ext rfl (funext fun i => ?_)
    change pd i _ _ = _
    rw [pd_comp L.differentiableAt (cov_diff h), L.fderiv]
    rfl
  have df := (contDiffAt_outS le_rfl hd ha).differentiableAt (by decide)
  rw [outParam_eq, outParam_eq, add,
    j1_add df (L.differentiableAt.comp y (cov_diff h)), jet, stress_add]
  exact Prod.ext rfl (Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm))

end

/-! ## Equation in either chamber

`residual`: use the commuting square to combine chamber covariance
with the change of variables of Prolongation. Differentiate to get
`dresidual`. At calibration we don't have to pay either the term from
varying the gauge correction or the term from varying the conversion
matrix; this gives `base_lin`. For `lc`, use instead the operator
identity at calibration (doesn't have to go through Cartesian).
-/

section
open SmoothBranching.Extensions

variable (H : m.Here b y)
include H

theorem sound : Sound P 0 :=
  raw_sound H.domain.cart H.domain.chamber H.radius P rfl rfl rfl rfl

theorem out_slice : Sliced (gout b m.g y) :=
  H.domain.chamber b y H.radius

theorem g_cd : Cd m.g o :=
  H.domain.g_cd.contDiffAt (putAt_ne b y)

theorem d_cd : Cd m.d o :=
  H.domain.d_cd.contDiffAt (putAt_ne b y)

theorem calib_cd : Cd m.calib o :=
  (contDiffAt_gau (putAt_ne b y) (met_det_of_sliced (out_slice H)) (d_cd H) (g_cd H)).neg

theorem cell_here : Cd m.cell o :=
  (cell_isCd H.domain).contDiffAt (putAt_ne b y)

theorem frame_here : Cd (m.frame b) y :=
  ((cell_here H).comp y (put_cd b y)).prodMk (contDiff_putJac b).contDiffAt

theorem T_cd : Cd (m.T b) y :=
  contDiffAt_outL le_rfl (out_slice H) (g_cd H)

theorem par_cd : Cd (m.par b) y := by
  have w : Cd m.baseStress o :=
    contDiffAt_grav (putAt_ne b y) (met_det_of_sliced (out_slice H)) (g_cd H)
  have c : Cd (m.canon b) y := contDiffAt_outParam le_rfl (d_cd H) (calib_cd H) w
  have q := (charge_isCd.contDiffAt (putAt_ne b y)).comp y (put_cd b y)
  exact (j2_cd (frame_here H) le_rfl).prodMk (((clock_cd b y).prodMk q).prodMk c)

variable [CovAPI] [Reduced.ReducedAPI]

theorem residual {u : Fabric} {β : VField} (hu : Cd u o) (hβ : Cd β o)
    (τ : Fabric) (s : Sound P (u o)) :
    m.back u o *ᵥ form.resid (m.param b β τ y, j2 (u ∘ e) y) =
      res m.d (m.calib + β) (m.metric u) o - m.baseStress o - τ o := by
  have sl : Sliced (gout b (m.metric u) y) := by rw [gout_decode]; exact s.sliced
  have g : Cd (m.metric u) o :=
    (decode_cd (cell_here H) hu).congr_of_eventuallyEq (puncture_ev _ (putAt_ne b y))
  have cov := out_resid (a := m.calib + β) sl (g.of_le (by decide))
    ((d_cd H).of_le (by decide)) (((calib_cd H).add hβ).of_le (by decide))
    (m.baseStress + τ)
  have cmd : House.outParam b m.d (m.calib + β) (m.baseStress + τ) y =
      (m.param b β τ y).canon :=
    param_add (d_cd H) (calib_cd H) hβ ..
  rw [cmd, outU_decode, Pi.add_apply, ← sub_sub] at cov

  apply mv_inj (outM_det sl)
  rw [← cov, mulVec_mulVec, back_via s]
  have t : Sound (m.param b β τ y) ((u ∘ e) y) := (m.sound_param ..).mpr s
  have via_eq : via (m.param b β τ y) ((u ∘ e) y) = via P (u o) := via_pulse ..
  have j : (m.param b β τ y).jet = j2 (m.frame b) y := add_zero _
  rw [change_frame (frame_here H) (hu.comp y (put_cd b y)) j t, via_eq, mulVec_mulVec,
    inv_mul_mat (via_det s), one_mulVec]
  rfl

theorem dresidual {u h : Fabric} {β γ : VField} (hu : Cd u o) (hh : Cd h o)
    (hβ : Cd β o) (hγ : Cd γ o) (τ r : Fabric) (s : Sound P (u o)) :
    let g := m.metric u
    let k := m.dMetric u h
    let z := (m.param b β τ y, j2 (u ∘ e) y)
    m.back u o *ᵥ fderiv ℝ form.resid z (dp b γ r y, j2 (h ∘ e) y) +
      (fderiv ℝ (backing (m.cell o) (charge o)) (u o) (h o)) *ᵥ form.resid z =
        gravLin g k o + cut m.d g (lin m.d g k + γ) o - r o +
          bend (dir o) (m.d o) (g o) (k o)
            (rj1 (gau m.d g + (m.calib + β)) o) := by
  have ne := putAt_ne b y
  have sl : Sliced (mat (m.metric u o)) := by rw [Mint.metric, puncture_eq _ ne]; exact s.cart

  have v := (Family.line hu hh).metric ne (cell_here H)
  have w := Family.line (g := m.calib + β) ((calib_cd H).add hβ) hγ
  have low := (((v.residual ne sl.det_ne w (d_cd H)).sub (Varies.const (m.baseStress o))).sub
    (Varies.line (τ o) (r o)))
  rw [sub_zero] at low

  have a : Varies (fun t => m.param b (β + t • γ) (τ + t • r) y)
      (m.param b β τ y) (dp b γ r y) :=
    (Varies.line ..).congr (.of_forall fun t => by simp only [Mint.param,
      dp_line hβ hγ, add_assoc])
  have j := vary_j2_line (hu.comp y (put_cd b y)) (hh.comp y (put_cd b y))
  have rvar := (a.prodMk j).map (resid_diff ((m.sound_param ..).mpr s))
  have d : Cd (backing (m.cell o) (charge o)) (u o) :=
    backing_cd contDiffAt_const contDiffAt_const contDiffAt_id s.cart
  have l := Varies.line (u o) (h o)
  have high := (l.map (d.differentiableAt (by decide))).mv rvar

  dsimp only
  rw [add_comm, Mint.back, puncture_eq _ ne, sub_add_eq_add_sub]
  refine high.unique (low.congr ?_)
  filter_upwards [((Varies.const P).prodMk l).tendsto.eventually
    (isOpen_sound.eventually_mem s)] with t st
  have eq := residual H (u := u + t • h) (β := β + t • γ)
    (hu.add (hh.const_smul t)) (hβ.add (hγ.const_smul t)) (τ + t • r) st
  rw [Mint.back, puncture_eq _ ne, ← add_assoc] at eq
  exact eq.symm

omit [Reduced.ReducedAPI] in
theorem canon_zero :
    Reduced.form.resid ((P).canon, j2 (fun z => encode (m.frame b z) 0) y) = 0 := by
  rw [funext (encode_zero m b)]
  exact out_resid_zero (out_slice H) ((g_cd H).of_le (by decide))
    ((d_cd H).of_le (by decide))

theorem raw_resid : form.resid (P, 0) = 0 := by
  have r := change_frame (u := 0) (p := P) (frame_here H) contDiffAt_const rfl (sound H)
  simp only [Pi.zero_apply, j2_zero, canon_zero H, mulVec_zero] at r
  exact r

theorem lc {u : Fabric} (hu : Cd u y) :
    (m.localOp b y).resid (j2 u y) =
      m.via b y *ᵥ (m.lc b y).resid (j2 (fun z => m.T b z *ᵥ u z) y) := by
  have r := lc_frame (u := 0) (p := P) (frame_here H) contDiffAt_const hu
    rfl (sound H) (canon_zero H)
  simp only [Pi.zero_apply, j2_zero, encode_zero] at r
  have germ : (fun z => m.T b z *ᵥ u z) =ᶠ[𝓝 y]
      (fun z => link (m.frame b z) 0 *ᵥ u z) :=
    (T_germ (sound H) (par_cd H)).mono fun z t => congrArg (· *ᵥ u z) t
  rw [j2_congr germ]
  exact r

theorem transport {φ : Ph} (hφ : Cd φ y) {u : Fabric} (hu : Cd u y) :
    (m.localOp b y).transport (jCov φ y) (j1 u y) =
      m.via b y *ᵥ (m.lc b y).transport (jCov φ y) (j1 (fun z => m.T b z *ᵥ u z) y) := by
  rw [transport_eq _ hφ hu, transport_eq _ hφ ((T_cd H).matrix_mulVec hu),
    lc H (u := fun z => (φ z - φ y) • u z) ((hφ.sub contDiffAt_const).smul hu)]
  simp only [mulVec_smul]

theorem base_lin {u : Fabric} {β : VField} (hu : Cd u o) (hβ : Cd β o) (τ) :
    fderiv ℝ form.resid (P, 0) (dp b β τ y, j2 (u ∘ e) y) = m.baseLin u β τ o := by
  have bend0 (ξ d g h) : bend ξ d g h (rj1 0 o) = 0 := by
    have j : j1 (0 : VField) o = 0 := congrArg Prod.fst (j2_zero o)
    have r : rj1 (0 : VField) o = 0 := by
      simp only [rj1, j, scaleJet1, Prod.fst_zero, Prod.snd_zero, smul_zero]; rfl
    rw [bend, r, funext (fun z => (cutFiber_linear ξ d z).map_zero),
      fderiv_const_apply]
    rfl
  have ne := putAt_ne b y
  have k : m.dMetric 0 u =ᶠ[𝓝 o] u := by
    filter_upwards [eventually_ne_nhds ne] with z hz
    rw [Mint.dMetric, puncture_eq _ hz, Pi.zero_apply, gradDecode_zero, one_mulVec]
  have lk : lin m.d m.g (m.dMetric 0 u) =ᶠ[𝓝 o] lin m.d m.g u :=
    k.eventually_nhds.mono fun _ h => lin_congr .rfl .rfl h
  have s : Sound P ((0 : Fabric) o) := sound H
  have d := dresidual H (u := 0) (β := 0) contDiffAt_const hu contDiffAt_const hβ 0 τ s
  dsimp only at d
  rw [par0, show (0 : Fabric) ∘ e = 0 from rfl, j2_zero, raw_resid H, mulVec_zero,
    add_zero, metric_zero H.domain, Render.gravLin_congr .rfl k,
    cut_congr .rfl .rfl (lk.add .rfl), add_zero, Mint.calib,
    add_neg_cancel, bend0, add_zero] at d
  rw [Mint.baseLin, puncture_eq _ ne, Pi.add_apply, ← d, mulVec_mulVec,
    inv_mul_mat (back_det s), one_mulVec]

theorem here : HereLaws m b y := by
  have sl := out_slice H
  have s := sound H
  have p := par_cd H
  have v : encode (P).frame 0 = m.base b y := encode_zero m b y
  have t : link (P).frame 0 = m.T b y := link_zero s
  exact {
    frame_cd := frame_here H
    base_cd := contDiffAt_outU le_rfl sl (g_cd H)
    par_cd := p
    T_cd := T_cd H
    via_cd := via_cd p contDiffAt_const s
    D_cd := ratio_cd p contDiffAt_const s
    lc_cd := contDiffAt_outP le_rfl sl (g_cd H) (d_cd H)
    localOp_cd := (lin_zero_cd s).comp y p

    sound := s
    good := good_outU sl
    T_det := outL_det sl
    via_det := via_det s
    back_det := back_det
    via_eq := by rw [Mint.via, via, t]; rfl
    D_pos := ratio_pos s
    link_zero := t
    encode_zero := v
    back_via := back_via
    coat := coat

    encode_core hy u := by
      rw [Mint.frame, Mint.cell, braid_core hy]; exact aligned sl u
    link_core hy u := by
      rw [Mint.frame, Mint.cell, braid_core hy]; exact aligned_link sl u
    ratio_core hy u su := by
      have k : den (P).charge (decode (P).cell u) = lapse (P).time (decode (P).cell u) :=
        den_core hy _
      rw [ratio, k, div_self su.time_pos.ne']

    raw_resid := raw_resid H
    resid := residual H
    dresid := dresidual H
    baseLin := base_lin H
    baseLin_zero hu := by
      rw [← base_lin H (β := 0) hu contDiffAt_const, dp_zero]
      exact (((smooth s).form 1).lin_resid (z := (P, 0)) _).symm
    lc := lc H
    transport := transport H

    a := by rw [← v]; rfl
    drift hp k := by
      rw [← v] at hp
      rw [drift s hp, t, v]; rfl
    lorenz_cart := lorenz_cart H
  }

end

/-! ## Exact overlap

On the overlap, we have to compare at the same Cartesian point,
for the same input fields. The principal symbol has an intrinsic
expression (`bil_cart`). `resid_both`: both accelerations agree by
Cartesian stress compatibility and invertibility of the converting
matrix. Thus deletion transfers as well, by first restoring the actual
equation operator (at any given angle), then extending to zero
wavelength. It's this last result we vary in `both_tangent`. Even
the cross-interaction transfers, by polarization on the zero
wavelength slice.
-/

theorem cart_transport (h : HereLaws m b y)
    {φ : Ph} (hφ : Cd φ o) {u : Fabric} (hu : Cd u o) :
    (m.localOp b y).transport (jCov (φ ∘ e) y) (j1 (u ∘ e) y) =
      m.baseLin (fun z => (φ z - φ o) • u z) 0 0 o := by
  rw [transport_eq _ (hφ.comp y (put_cd b y)) (hu.comp y (put_cd b y))]
  exact (h.baseLin_zero ((hφ.sub contDiffAt_const).smul hu)).symm

local notation "Wave" => (X × ℝ → G)

theorem del_cross (h : HereLaws m b y) (ξ : Cov) (v w : Fast G) :
    let d := fun k => qform.Del ((0, P, 0), ξ, k)
    qform.cross (P, 0) ξ.1 v w = d (v + w) - d v - d w := by
  rw [polarize]
  have hh := qform.Del_zero (P, 0) ξ
  simp only [hh _ (smooth h.sound), h.raw_resid, zero_add, Prod.fst_add, Prod.snd_add,
    ← LC.transportL_apply, map_add]
  abel

theorem wave_cross_eq (h : HereLaws m b y) (φ : Ph) {v w : Wave} {θ}
    (hv : Cd v (o, θ)) (hw : Cd w (o, θ)) :
    let d := fun k => qform.Del (m.args b 0 0 φ k 0 0 (y, θ))
    qform.cross (P, 0) (grad (φ ∘ e) y)
        (jFast (fun h => v (e h.1, h.2)) (y, θ))
        (jFast (fun h => w (e h.1, h.2)) (y, θ)) =
      d (v + w) - d v - d w := by
  have a := jFast_add ((wave_cd (put_cd b y) hv).of_le (by decide))
    ((wave_cd (put_cd b y) hw).of_le (by decide))
  simp only [Mint.args, par0, Function.comp_def, Pi.zero_apply, ← Pi.zero_def, j2_zero]
  refine (del_cross h (jCov (φ ∘ e) y) _ _).trans ?_
  rw [← a]; rfl

theorem raw_open (h : HereLaws m b y) (v θ) : m.Open b 0 0 v y θ := by
  simp only [Mint.Open, Pi.zero_apply, zero_smul, add_zero, and_self]
  exact h.sound

section

variable {c : Bool} {z : V 4} (eq : putAt b y = putAt c z)

local notation "e'" => putAt c
local notation "o'" => putAt c z
local notation "Q" => m.par c z

include eq

theorem bil_both {u} (s : Sound P u) (t : Sound Q u)
    {φ ψ : Ph} (hφ : Cd φ o) (hψ : Cd ψ o) :
    bil (qform.a (P, u)) (grad (φ ∘ e) y) (grad (ψ ∘ e) y) =
      bil (qform.a (Q, u)) (grad (φ ∘ e') z) (grad (ψ ∘ e') z) := by
  rw [bil_cart s hφ hψ, bil_cart t (eq ▸ hφ) (eq ▸ hψ), eq]

theorem symb_both {u} (s : Sound P u) (t : Sound Q u) {φ : Ph} (hφ : Cd φ o) :
    symb (qform.a (P, u)) (grad (φ ∘ e) y) =
      symb (qform.a (Q, u)) (grad (φ ∘ e') z) := by
  rw [symb_bil, symb_bil, bil_both eq s t hφ hφ]

theorem drift_both {u} (s : Sound P u) (t : Sound Q u)
    {φ : Ph} (hφ : Cd φ o) (k) :
    symb (fderiv ℝ qform.a (P, u) (0, k)) (grad (φ ∘ e) y) =
      symb (fderiv ℝ qform.a (Q, u) (0, k)) (grad (φ ∘ e') z) := by
  have f := (Varies.const P).prodMk (Varies.line u k)
  have g := (Varies.const Q).prodMk (Varies.line u k)
  have df := f.map ((smooth s).1.differentiableAt (by decide))
  have dg := g.map ((smooth t).1.differentiableAt (by decide))
  refine (vary_symb df _).unique ((vary_symb dg _).congr ?_)
  filter_upwards [f.tendsto.eventually (isOpen_sound.eventually_mem s),
    g.tendsto.eventually (isOpen_sound.eventually_mem t)] with r hr hr'
  exact (symb_both eq hr hr' hφ).symm

variable (hy : HereLaws m b y) (hz : HereLaws m c z)
include hy hz

theorem resid_both {u : Fabric} (s : Sound P (u o)) (t : Sound Q (u o'))
    (hu : Cd u o) {β : VField} (hβ : Cd β o) (τ) :
    form.resid (m.param b β τ y, j2 (u ∘ e) y) =
      form.resid (m.param c β τ z, j2 (u ∘ e') z) := by
  apply mv_inj (hy.back_det s)
  rw [hy.resid hu hβ τ s, eq, hz.resid (eq ▸ hu) (eq ▸ hβ) τ t]

theorem del_both {p u φ v β θ} (h : Regular u φ v β o θ)
    (s : m.Open b p u v y θ) (t : m.Open c p u v z θ) (τ) :
    let j := m.args b p u φ v β τ (y, θ)
    let j' := m.args c p u φ v β τ (z, θ)
    qform.Del j = qform.Del j' ∧ Eik j = Eik j' := by
  have ek (q) :
      Eik (m.args b q u φ v β τ (y, θ)) = Eik (m.args c q u φ v β τ (z, θ)) := by
    change symb (qform.a (m.param b β τ y, u o)) _ =
      symb (qform.a (m.param c β τ z, u o')) _
    rw [m.a_param, m.a_param, ← eq]
    exact symb_both eq s.1 (eq.symm ▸ t.1) h.φ_cd
  refine ⟨through_zero (del_cont s φ β τ) (del_cont t φ β τ) ?_, ek p⟩
  filter_upwards [open_wavelength s, open_wavelength t] with q r r' hq
  rw [restored m b y hq h, restored m c z hq (eq ▸ h), ek, ← eq]
  apply congrArg (· + _)
  apply resid_both eq hy hz _ _ (sample_cd hq h.u_cd h.φ_cd h.v_cd) h.β_cd
  · rw [sample_self hq]; exact r.2
  · rw [eq, sample_self hq]; exact r'.2

theorem both_tangent {p u φ v β θ} (h : Regular u φ v β o θ)
    (s : m.Open b p u v y θ) (t : m.Open c p u v z θ)
    {k ψ w γ} (g : Regular k ψ w γ o θ) (τ r) :
    let j := m.args b p u φ v β τ (y, θ)
    let j' := m.args c p u φ v β τ (z, θ)
    let d := dargs b k ψ w γ r (y, θ)
    let d' := dargs c k ψ w γ r (z, θ)
    qform.dDel j d = qform.dDel j' d' ∧ dEik j d = dEik j' d' := by
  have l := vary_args m b y p h g τ r (dp_line h.β_cd g.β_cd τ r)
  have l' := vary_args m c z p (eq ▸ h) (eq ▸ g) τ r
    (dp_line (eq ▸ h.β_cd) (eq ▸ g.β_cd) τ r)
  obtain ⟨dl, el⟩ := diff_args s φ β τ
  obtain ⟨dl', el'⟩ := diff_args t φ β τ
  have a := ((open_line s k w).and (open_line t k w)).mono fun q v =>
    del_both eq hy hz (regular_line h g q) v.1 v.2 (τ + q • r)
  exact ⟨(l.map dl).unique ((l'.map dl').congr (a.mono fun _ ha => ha.1.symm)),
    (l.map el).unique ((l'.map el').congr (a.mono fun _ ha => ha.2.symm))⟩

theorem overlap (h : m.Here b y) (g : m.Here c z) : MergeLaws m b y c z where
  transport hφ _ hu := by
    rw [cart_transport hy hφ hu, cart_transport hz (eq ▸ hφ) (eq ▸ hu), eq]
  bil := bil_both eq hy.sound hz.sound
  drift := drift_both eq hy.sound hz.sound
  pairTT A B := by
    obtain ⟨_, l⟩ := base_transition h
    obtain ⟨_, r⟩ := base_transition g
    rw [l.pair, r.pair, eq]
  lorOK hφ A := by
    obtain ⟨_, l⟩ := base_transition h
    obtain ⟨_, r⟩ := base_transition g
    rw [put_grad hφ, put_grad (eq ▸ hφ), l.lor_iff, r.lor_iff, eq]
  modulated := del_both eq hy hz
  dmodulated := both_tangent eq hy hz
  cross {θ φ} hφ {v w} hv hw := by
    have d {a : Wave} (ha : Cd a (o, θ)) :=
      (del_both eq hy hz (β := 0) ⟨contDiffAt_const, hφ, ha, contDiffAt_const⟩
        (raw_open hy a θ) (raw_open hz a θ) 0).1
    rw [wave_cross_eq hy φ hv hw, wave_cross_eq hz φ (eq ▸ hv) (eq ▸ hw)]
    exact congrArg₂ _ (congrArg₂ _ (d (hv.add hw)) (d hv)) (d hw)

end

/-! ## Radiation stress

Finally, work at any sound fiber (`p`, `u`). Transfer the collinear
stress law of GlobalK along the change of unknowns from canonical to
exterior coordinates. Both for quadratics and cross interactions we
can simply transform waves by the constant link at this fiber: the only
wave derivatives that enter are angular. Conversely, in matching
the hypotheses of the stress law as applied from different chambers,
one has available `MergeLaws` (testing Lorenz, measuring TT).
-/

section

open Stab.Laser
open scoped Real

theorem mean_mv (T : N) {f : ℝ → G} (h : Continuous f) :
    circleMean (fun θ => T *ᵥ f θ) = T *ᵥ circleMean f :=
  circleMean_clm T.mulVecLin.toContinuousLinearMap h

theorem harmon_mv (T : N) {f : ℝ → G} (h : Continuous f) (k : ℤ) :
    harmon k (fun θ => T *ᵥ f θ) = cmul T (harmon k f) := by
  let g := fun θ => T *ᵥ f θ
  have hg : Continuous g := T.mulVecLin.toContinuousLinearMap.continuous.comp h
  have eq (L : ℂ →L[ℝ] ℝ) :
      (fun i => L (harmon k g i)) = T *ᵥ (fun i => L (harmon k f i)) := by
    have hc : Continuous (fun θ => L (oscK (-k) θ) • f θ) :=
      (L.continuous.comp (continuous_oscK _)).smul h
    rw [← GlobalK.harmon_part _ hg, ← GlobalK.harmon_part _ h, ← mean_mv _ hc]
    exact congrArg _ (funext fun _ => (mulVec_smul ..).symm)
  funext j
  exact Complex.ext
    (congrFun ((eq Complex.reCLM).trans (reVec_cmul T (harmon k f)).symm) j)
    (congrFun ((eq Complex.imCLM).trans (imVec_cmul T (harmon k f)).symm) j)

theorem carrier_mv (T : N) (k A θ) :
    T *ᵥ carrier k A θ = carrier k (cmul T A) θ := by
  rw [GlobalK.carrier_re, GlobalK.carrier_re, mulVec_smul,
    ← reVec_cmul, map_smul]

def pushWave (T : N) (v : Wave) : Wave :=
  fun z => T *ᵥ v z

local notation "C₂" => ContDiffAt ℝ 2

theorem pushWave_carrier (T : N) {v : Wave} {A}
    (he : ∀ θ, v (y, θ) = carrier 1 A θ) (θ) :
    pushWave T v (y, θ) = carrier 1 (cmul T A) θ := by
  rw [pushWave, he, carrier_mv]

theorem pushWave_cd (T : N) {v : Wave} {z} (hv : C₂ v z) :
    C₂ (pushWave T v) z :=
  T.mulVecLin.toContinuousLinearMap.contDiff.comp_contDiffAt _ hv

theorem fast_cont {v : Wave} (hv : ∀ θ, C₂ v (y, θ)) :
    Continuous (fun θ => jFast v (y, θ)) := by
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  have h := reads_jFast.cd (m := 0) (hv θ)
  exact (h.comp θ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt

variable [Reduced.ReducedAPI]

variable {p : Param} {u : Ten ℝ}
variable {a : Ten ℝ} {T : Mat 10 10}
local notation "T₀" => link p.frame u

theorem circular_stress (s : Sound p u) (ha : encode p.frame u = a)
    (hl : link p.frame u = T)
    {ξ} (hp : symb (Reduced.psym a) ξ = 0) {A} (h : circular a ξ (cmul T A))
    {v : Wave} (he : ∀ θ, v (y, θ) = carrier 1 A θ) (θ) (hv : C₂ v (y, θ)) :
    qform.fastQuad (p, u) ξ (jFast v (y, θ)) =
      (-intensity a (cmul T A) (cmul T A) / 2) • (via p u *ᵥ Reduced.emit a ξ) := by
  subst a T
  have k := pushWave_cd T₀ hv
  have d := angles_mv T₀ hv k fun _ => rfl
  refine (fastQuad_transfer s hp (a := jFast v (y, θ))
    (b := jFast (pushWave T₀ v) (y, θ)) rfl d.1 d.2).trans ?_
  have hz := (GlobalK.eik_zero_iff s.good).mp hp
  rw [GlobalK.wave_fastQuad s.good hz _ h (pushWave_carrier T₀ he)
    θ (k.differentiableAt (by decide)), mulVec_smul]

theorem cross_stress (s : Sound p u) (ha : encode p.frame u = a)
    (hl : link p.frame u = T) {ξ} (hp : symb (Reduced.psym a) ξ = 0)
    {A} (h : lorOK a ξ (cmul T A))
    {v : Wave} (he : ∀ θ, v (y, θ) = carrier 1 A θ)
    {w : Wave} (g : lorOK a ξ (cmul T (harmon 1 (fun θ => w (y, θ)))))
    (hv : ∀ θ, C₂ v (y, θ)) (hw : ∀ θ, C₂ w (y, θ))
    (hper : Function.Periodic (fun θ => w (y, θ)) (2 * π)) :
    circleMean (fun θ => qform.cross (p, u) ξ (jFast v (y, θ)) (jFast w (y, θ))) =
      (-intensity a (cmul T A) (cmul T (harmon 1 (fun θ => w (y, θ))))) •
        (via p u *ᵥ Reduced.emit a ξ) := by
  subst a T
  have l θ := pushWave_cd T₀ (hv θ)
  have r θ := pushWave_cd T₀ (hw θ)
  let cross := Reduced.qform.cross (p.canon, encode p.frame u) ξ
  let F θ := cross (jFast (pushWave T₀ v) (y, θ)) (jFast (pushWave T₀ w) (y, θ))
  have cf : Continuous F :=
    (cross.continuous.comp (fast_cont l)).clm_apply (fast_cont r)
  have eq θ : qform.cross (p, u) ξ (jFast v (y, θ)) (jFast w (y, θ)) =
      via p u *ᵥ F θ := by
    have d := angles_mv T₀ (hv θ) (l θ) fun _ => rfl
    have d' := angles_mv T₀ (hw θ) (r θ) fun _ => rfl
    exact cross_transfer s hp rfl d.1 d.2 rfl d'.1 d'.2

  have c : Continuous (fun θ => w (y, θ)) := continuous_iff_continuousAt.mpr fun θ =>
    ((hw θ).comp θ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  have harm : GlobalK.firstHarmonic (pushWave T₀ w) y =
      cmul T₀ (harmon 1 (fun θ => w (y, θ))) := harmon_mv _ c _
  rw [← harm] at g ⊢
  rw [funext eq, mean_mv _ cf, ← mulVec_smul]
  have hz := (GlobalK.eik_zero_iff s.good).mp hp
  apply congrArg (via p u *ᵥ ·)
  exact GlobalK.wave_cross s.good hz p.canon h (pushWave_carrier T₀ he) g l
    (fun θ => (r θ).of_le (by decide)) (fun θ => congrArg (T₀ *ᵥ ·) (hper θ))

end

/-! ## Contract -/

public theorem makeAPI [CovAPI] [Reduced.ReducedAPI] : API where
  decode_zero := decode_zero
  gradDecode_zero := gradDecode_zero
  decode_cd := contDiff_iff_contDiffAt.mpr fun _ =>
    decode_cd contDiffAt_fst contDiffAt_snd
  gradDecode_cd := contDiff_iff_contDiffAt.mpr fun _ =>
    gradDecode_cd contDiffAt_fst contDiffAt_snd
  isOpen_sound := isOpen_sound
  smooth := smooth
  ratio_pos := ratio_pos
  via_det := via_det
  -- Barriers against expensive backward inference.
  encode_cd {f u} := by
    have h := encode_cd (x := (f, u)) contDiffAt_fst contDiffAt_snd
    exact h
  link_cd {f u} := by
    have h := link_cd (x := (f, u)) contDiffAt_fst contDiffAt_snd
    exact h
  via_cd {p u} := by
    have h := via_cd (x := (p, u)) contDiffAt_fst contDiffAt_snd
    exact h
  backing_cd {c u} s q := by
    have h := backing_cd (x := (c, q, u))
      contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
    exact h s
  laws h := here h
  merge h g w := overlap w (here h) (here g) h g
  echoes := echoes
  par_local := par_local
  cell_isCd := cell_isCd
  charge_isCd := charge_isCd
  charge_echo := charge_echo
  metric_zero := metric_zero
  dp_zero := dp_zero
  dp_cd := dp_cd
  dp_congr := dp_congr
  dp_add := dp_add
  dp_smul _ _ _ := dp_scale ..
  dp_shift := dp_shift
  wave_fastQuad {m b y} h :=
    circular_stress (sound h) (encode_zero m b y) (link_zero (sound h))
  wave_cross {m b y} h :=
    cross_stress (sound h) (encode_zero m b y) (link_zero (sound h))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Bank.Build.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build
