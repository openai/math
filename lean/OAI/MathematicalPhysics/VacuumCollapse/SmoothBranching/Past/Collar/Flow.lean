module

import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastCollarRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# Incoming coordinates; stability on scaling

We define the adjustment, and prove the
high regularity convergence on the adjustment region in scaled
coordinates. In these coordinates the reciprocal radius itself is
`l*Z`. The stationary limit may be evaluated even at vanishing `l`.
The incoming coordinates solve an ODE in which the reciprocal
radius is a constant parameter; its stability on scaling amounts
to standard smooth IVP dependence, using the far strip estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Ultra Far
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

sb_fix_matrix

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## IVP stability on the C¹ locus -/

section

variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "RHS" => B → ℝ × E → E

omit [CompleteSpace B] [CompleteSpace E] in
private theorem cd_slice {f : RHS} {p : B × ℝ × E}
    (h : ContDiffAt ℝ 1 (Function.uncurry f) p) :
    ContDiffAt ℝ 1 (f p.1) p.2 :=
  h.comp (f := fun x => (p.1, x)) p.2 (contDiffAt_const.prodMk contDiffAt_id)

private theorem flow_persistence
    {f : Hy (RHS)} {f₀ : RHS} {p : Hy (B × ℝ × E × ℝ)}
    {a : B} {s t : ℝ} {x : E} (hp : Near (𝓝 (a,s,x,t)) p)
    (hl : (odeC (f₀ a)).Lives s x t)
    (ht : ∀ r ∈ uIcc s t, TendsCAt 120 uf (fun i => Function.uncurry (@f i))
      (Function.uncurry f₀) (a,r,(odeC (f₀ a)).flow s x r)) :
    NearJet 120 (fun q => (odeC (f q.1)).flowMap q.2)
      (fun q => (odeC (f₀ q.1)).flowMap q.2) p (a,s,x,t) ∧
    Ev (p.2 ∈ (odeC (f p.1)).flowSet) := by
  obtain ⟨hj,he,_⟩ := tendsCAt_flowMap_param
    (D := fun b => {y | ContDiffAt ℝ 1 (f₀ b) y})
    (D' := fun i b => {y | ContDiffAt ℝ 1 (@f i b) y})
    hl (.of_forall fun _ => odeC_good _) (.of_forall fun _ => odeC_good _)
    (by decide) (by decide)
    (fun r hr => (((ht r hr).contDiffAt.of_le
      (by decide : (1 : ℕ∞ω) ≤ 120)).eventually (by decide)).mono fun _ hz => cd_slice hz)
    (fun r hr => ((ht r hr).eventually_contDiffAt (by decide : (1 : ℕ∞ω) ≤ 120)
      (by decide)).mono fun _ hz => cd_slice hz) ht
  exact ⟨hj.nearJet hp, hp.index_pair.ev he⟩

end

/-! ## Definition of the adjustment -/

/-- Unscale reciprocal radius in the z-chart: `z=(Z,u,a)`. -/
def recip (l : ℝ) (z : V 4) := l*z 0

/-- Angular coordinate. -/
def ang (z : V 4) := sp (sp z)

/-- Make a strip point with reciprocal radius `r`. -/
def pack (r : ℝ) (ζ : V 3) : V 4 := tx (rad ζ * r) ζ

/-- Mix directions, separately mix label radii, then combine. -/
def mix (t : ℝ) (x y : V 3) : V 3 :=
  ((1-t)*rad x + t*rad y) • dir ((1-t) • x + t • y)

namespace Params

variable (P : Params)

/-- ODE right hand side (on `ζ`, independent variable `u`). -/
def rhs (g : Field) (r : ℝ) (w : ℝ × V 3) : V 3 :=
  sp (Wedge.c P.m w.1 r • Coord.gradUp g y (pack r w.2))

def labelVec (u : ℝ) (θ : sph 2) := Wedge.Dof P.m u • sph.incl θ

def seed : Hy (sph 2 → V 3) := fun θ => P.labelVec P.seam (P.seamAngle θ)

def incoming : Hy (ℝ → ℝ → sph 2 → V 3) :=
  fun r u θ => (odeC (P.rhs P.g r)).flow P.seam (P.seed θ) u

/-- Width of a belt in `(u,r)` where the construction is controlled. -/
def width : ℝ := (1/25) / Wedge.Dof P.m (P.seam - 3)

def weight (r u : ℝ) :=
  Real.smoothTransition (2 - 4*r/P.width) * Real.smoothTransition (4 - (u-P.seam)^2)

def blend : Hy (ℝ → ℝ → sph 2 → V 3) :=
  fun r u θ => mix (P.weight r u) (P.labelVec u θ) (P.incoming r u θ)

/-- The Cartesian-to-strip map. -/
def pm : Hy (V 4 → V 4) :=
  fun q =>
    let p := Wedge.inv P.m P.T q
    pack (y p) (P.blend (y p) (Wedge.u P.m p) (sph.toSph (sp p)))

/-- Adjusted strip point, in scaled coordinates. -/
def adjust : Hy (ℝ → Bool → V 4 → V 4) :=
  fun l b z => pack (recip l z) (P.blend (recip l z) (z 1) (theta b (ang z)))

/-- Stationary strip point, in scaled coordinates. -/
def stat (l : ℝ) (b : Bool) (z : V 4) : V 4 :=
  Wedge.w P.m (z 1) (recip l z) (sph.param b (ang z))

/-- Open wider belt. The support of the adjustment stays in a closed sub-belt
(on the positive-`r` side). -/
structure Belt (u r : ℝ) : Prop where
  label : |u-P.seam| < 3
  radial : |r| < P.width

structure Zoom (l : ℝ) (z : V 4) : Prop where
  pos : 0 < z 0
  belt : P.Belt (z 1) (recip l z)

end Params

/-! ## Elementary identities and stationary geometry -/

theorem cd_ang {k : ℕ∞ω} : ContDiff ℝ k ang :=
  contDiff_sp.comp contDiff_sp

theorem cd_recip {k : ℕ∞ω} (l : ℝ) : ContDiff ℝ k (recip l) :=
  contDiff_const.mul (contDiff_apply ..)

theorem pd_recip (l : ℝ) (i : Fin 4) (z : V 4) :
    pd i (recip l) z = l * (Pi.single i (1:ℝ) : V 4) 0 := by
  unfold recip
  rw [pd_const_mul (f := fun z : V 4 => z 0)]
  congr 1
  exact (hasFDerivAt_apply 0 z).pd

theorem ang_putU (u : ℝ) (z : V 4) : ang (putU u z) = ang z := rfl

theorem recip_putU (l u : ℝ) (z : V 4) : recip l (putU u z) = recip l z := rfl

theorem sp_pack (r : ℝ) (ζ : V 3) : sp (pack r ζ) = ζ := rfl

theorem pack_zero (r : ℝ) (ζ : V 3) : pack r ζ 0 = rad ζ * r := rfl

theorem y_pack (r : ℝ) {ζ : V 3} (h : ζ ≠ 0) : y (pack r ζ) = r := by
  rw [Wedge.y_eq (by exact h), pack_zero, Wedge.D, sp_pack]
  exact mul_div_cancel_left₀ _ (rad_pos_iff.mpr h).ne'

theorem pack_sp {p : V 4} (h : sp p ≠ 0) : pack (y p) (sp p) = p := by
  rw [pack, ← Wedge.D, Wedge.D_mul_y h, tx_sp]

theorem mix_zero (x y : V 3) : mix 0 x y = x := by simp [mix, rad_smul_dir]

theorem mix_one (x y : V 3) : mix 1 x y = y := by simp [mix, rad_smul_dir]

theorem mix_self (t : ℝ) (x : V 3) : mix t x x = x := by
  rw [mix, ← add_smul, ← add_mul, sub_add_cancel, one_mul, one_smul, rad_smul_dir]

theorem rad_mix (t : ℝ) (x y : V 3) (h : rad x = rad y)
    (hne : mix t x y ≠ 0) : rad (mix t x y) = rad x := by
  unfold mix at *
  have hxy : (1-t) • x + t • y ≠ 0 := fun he =>
    hne (by rw [he, dir_zero, smul_zero])
  rw [rad_smul, rad_dir hxy, ← h, ← add_mul, sub_add_cancel, one_mul, mul_one,
    abs_of_nonneg (rad_nonneg _)]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cd_pack {k : ℕ∞ω} {x : E} {r : E → ℝ} {ζ : E → V 3}
    (hr : ContDiffAt ℝ k r x) (hζ : ContDiffAt ℝ k ζ x) (hne : ζ x ≠ 0) :
    ContDiffAt ℝ k (fun y => pack (r y) (ζ y)) x :=
  (((contDiffAt_rad hne).comp x hζ).mul hr).tx hζ

theorem scaled_pack {k : ℕ} {x : Hy E} {x₀ : E} {l : Hy ℝ} {l₀ : ℝ}
    {ζ : Hy (E → V 3)} {ζ₀ : E → V 3} {z : E → ℝ}
    (hl : Near (𝓝 l₀) l) (hlp : Ev (0 < l))
    (hζ : NearJet k ζ ζ₀ x x₀) (hne : ζ₀ x₀ ≠ 0)
    (hz : ContDiffAt ℝ k z x₀) (hp : 0 < z x₀) :
    Scaled k l (fun e => pack (l*z e) (ζ e))
      (fun e => pack (l₀*z e) (ζ₀ e)) x x₀ := by
  have hz' := hz.nearJet hζ.point
  have hr := hζ.post (contDiffAt_rad hne)
  exact ⟨hlp, (hr.mul ((NearJet.const hl hζ.point).mul hz')).pc_tx hζ,
    _, _, hr.mul hz', mul_pos (rad_pos_iff.mpr hne) hp,
    .of_forall (.of_forall fun _ => mul_left_comm ..)⟩

end

theorem cd_mix {k : ℕ∞ω} {t : ℝ} {x : V 3} (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun p : ℝ × V 3 × V 3 => mix p.1 p.2.1 p.2.2) (t,x,x) := by
  have h : (1-t) • x + t • x ≠ 0 := by rwa [← add_smul,sub_add_cancel,one_smul]
  unfold mix
  apply ContDiffAt.fun_smul
  · exact (((contDiffAt_const.sub contDiffAt_fst).mul
      ((contDiffAt_rad hx).comp (t,x,x) contDiffAt_snd.fst)).add
        (contDiffAt_fst.mul ((contDiffAt_rad hx).comp (t,x,x) contDiffAt_snd.snd)))
  exact (contDiffAt_dir h).comp (t,x,x)
    (((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd.fst).add
      (contDiffAt_fst.smul contDiffAt_snd.snd))

namespace Params

variable {P : Params} {u r : ℝ}

theorem Belt.eventually (h : P.Belt u r) :
    ∀ᶠ q in 𝓝 (u,r), P.Belt q.1 q.2 := by
  filter_upwards [
    (continuous_fst.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds h.label),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h.radial)]
    with q h1 h2 using ⟨h1,h2⟩

theorem Belt.upper (h : P.Belt u r) : u < P.seam + 4 := by
  linarith [(abs_lt.mp h.label).2]

theorem Belt.lower (h : P.Belt u r) : P.seam - 3 < u := by
  linarith [(abs_lt.mp h.label).1]

theorem Belt.cut (h : P.Belt u r) : u < Wedge.cut P.m :=
  h.upper.trans P.room

theorem belt_seam (hr : |r| < P.width) : P.Belt P.seam r :=
  ⟨by norm_num,hr⟩

theorem offset_mem {v c d : ℝ} (hu : |u-c| < d) (hv : v ∈ uIcc c u) :
    |v-c| < d := by
  have ht := (abs_nonneg _).trans_lt hu
  rw [abs_lt] at hu ⊢
  rcases mem_uIcc.mp hv with ⟨_,_⟩ | ⟨_,_⟩ <;> constructor <;> linarith

theorem Belt.segment (h : P.Belt u r) {v : ℝ} (hv : v ∈ uIcc P.seam u) :
    P.Belt v r :=
  ⟨offset_mem h.label hv,h.radial⟩

variable [Wedge.Chart]

theorem seamD (P : Params) : Wedge.DofFacts P.m P.seam :=
  Wedge.Chart.DofFacts P.mass (P.seam_lt.trans P.room)

omit [Wedge.Chart] in
theorem low_cut (P : Params) : P.seam-3 < Wedge.cut P.m :=
  (sub_lt_self _ (by norm_num)).trans (P.seam_lt.trans P.room)

theorem lowD (P : Params) : Wedge.DofFacts P.m (P.seam-3) :=
  Wedge.Chart.DofFacts P.mass P.low_cut

theorem wide (P : Params) : 0 < P.width := div_pos (by norm_num) P.lowD.pos

namespace Belt

variable (h : P.Belt u r)
include h

theorem d : Wedge.DofFacts P.m u := Wedge.Chart.DofFacts P.mass h.cut

theorem edge : Wedge.tA P.m u < P.edge :=
  Wedge.Chart.tA_strictMonoOn P.mass h.cut P.room h.upper

theorem height_abs : |Wedge.Dof P.m u * r| < 1/25 := by
  have hl := Wedge.Chart.tA_strictMonoOn P.mass P.low_cut h.cut h.lower
  rw [Wedge.tA,Wedge.tA, neg_lt_neg_iff, Real.log_lt_log_iff h.d.pos P.lowD.pos] at hl
  rw [abs_mul, abs_of_pos h.d.pos]
  exact (mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)).trans_lt
    ((lt_div_iff₀' P.lowD.pos).mp h.radial)

variable {θ : V 3}

theorem strip_w (hθ : rad θ = 1) : P.Strip (Wedge.w P.m u r θ) := by
  have hd : rad (sp (Wedge.w P.m u r θ)) = Wedge.Dof P.m u := h.d.w_D _ hθ
  refine ⟨rad_pos_iff.mp (hd.symm ▸ h.d.pos), ?_, ?_⟩
  · obtain ⟨hl,hr⟩ := abs_lt.mp h.height_abs
    exact ⟨lt_trans (by norm_num) hl, hr.trans (by norm_num)⟩
  · rw [t,hd]
    exact h.edge

private theorem axisFacts :
    Wedge.MetricFacts P.m (Wedge.w P.m u r (Pi.single 0 1)) :=
  (h.strip_w (rad_eq_one.mpr (by simp))).zone.metricFacts

theorem c_pos : 0 < Wedge.c P.m u r := h.axisFacts.f_pos

theorem c_cd : ContDiffAt ℝ ∞ (Function.uncurry (Wedge.c P.m)) (u,r) :=
  h.axisFacts.f_smooth.cd.comp (u,r)
    (((h.d.cd.comp (u,r) contDiffAt_fst).mul contDiffAt_snd).tx
      ((h.d.cd.comp (u,r) contDiffAt_fst).smul contDiffAt_const))

theorem pack_label (θ : sph 2) :
    pack r (P.labelVec u θ) = Wedge.w P.m u r (sph.incl θ) := by
  rw [pack, labelVec, rad_smul, abs_of_pos h.d.pos, sph.rad_incl, mul_one]
  rfl

theorem label_ne (θ : sph 2) : P.labelVec u θ ≠ 0 :=
  smul_ne_zero h.d.pos.ne' (sph.incl_ne_zero θ)

theorem label_strip (θ : sph 2) : P.Strip (pack r (P.labelVec u θ)) :=
  h.pack_label θ ▸ h.strip_w (sph.rad_incl θ)

private theorem label_deriv (θ : sph 2) :
    HasDerivAt (fun v => P.labelVec v θ) (P.rhs P.refg r (u,P.labelVec u θ)) u := by
  unfold rhs
  dsimp only
  rw [h.pack_label]
  exact (Wedge.Chart.w_deriv P.mass h.cut (sph.rad_incl θ)
    (h.strip_w (sph.rad_incl θ)).zone.2).sp

private theorem label_rhs_cd (θ : sph 2) :
    ContDiffAt ℝ 1 (P.rhs P.refg r) (u,P.labelVec u θ) := by
  have hs := h.label_strip θ
  have hm := hs.zone.metricFacts
  have hv : ContDiffAt ℝ 1 (Coord.gradUp P.refg y) (pack r (P.labelVec u θ)) :=
    ((hm.smooth.cd.of_le (by decide)).matrix_inv hm.dn.det_ne).matrix_mulVec (contDiffAt_dy hs.nz)
  have hc := h.c_cd.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)
  exact ((hc.comp (u,P.labelVec u θ) (contDiffAt_fst.prodMk contDiffAt_const)).smul
    (hv.comp (u,P.labelVec u θ)
      (cd_pack contDiffAt_const contDiffAt_snd (h.label_ne _)))).sp

private theorem label_sol (θ : sph 2) :
    (odeC (P.rhs P.refg r)).Sol (fun v => P.labelVec v θ) (uIcc P.seam u) :=
  fun _ hv => ⟨(h.segment hv).label_rhs_cd θ,
    ((h.segment hv).label_deriv θ).hasDerivWithinAt⟩

private theorem label_lives (θ : sph 2) :
    (odeC (P.rhs P.refg r)).Lives P.seam (P.labelVec P.seam θ) u :=
  ⟨_, h.label_sol θ, rfl⟩

private theorem label_flow (θ : sph 2) :
    (odeC (P.rhs P.refg r)).flow P.seam (P.labelVec P.seam θ) u = P.labelVec u θ :=
  (odeC_good _).eq_of_sol isPreconnected_Icc (h.label_sol θ) left_mem_uIcc right_mem_uIcc

end Belt

omit [Wedge.Chart] in
theorem cd_weight (P : Params) : ContDiff ℝ ∞ (Function.uncurry P.weight) :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_fst).div_const _))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_snd.sub contDiff_const).pow 2)))

theorem weight_zero (h : P.width/2 ≤ r ∨ 2 ≤ |u-P.seam|) :
    P.weight r u = 0 := by
  rcases h with hr | hu
  · apply mul_eq_zero_of_left
    exact Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((le_div_iff₀ P.wide).mpr (by linarith)))
  · apply mul_eq_zero_of_right
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ?_)
    have hh := pow_le_pow_left₀ (by norm_num) hu 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh

theorem weight_one (hr : r ≤ P.width/4) (hu : |u-P.seam| ≤ 3/2) :
    P.weight r u = 1 := by
  have h1 : 4*r/P.width ≤ 1 := (div_le_iff₀ P.wide).mpr (by linarith)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h2
  rw [weight,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),mul_one]

end Params

/-! ## Incoming stability -/

namespace Params

structure Shot (P : Params) (l : Hy ℝ) (l₀ : ℝ) (z : Hy (V 4)) (z₀ : V 4) : Prop where
  lp : Ev (0 < l)
  scale : Near (𝓝 l₀) l
  point : Near (𝓝 z₀) z
  zoom : P.Zoom l₀ z₀

variable {P : Params}

theorem Zoom.eventually₂ {l : ℝ} {z : V 4} (h : P.Zoom l z) :
    ∀ᶠ q in 𝓝 (l,z), P.Zoom q.1 q.2 := by
  have h0 : Continuous (fun q : ℝ × V 4 => q.2 0) :=
    (continuous_apply _).comp continuous_snd
  have hc : ContinuousAt (fun q => (q.2 1, recip q.1 q.2)) (l,z) :=
    (((continuous_apply _).comp continuous_snd).prodMk (continuous_fst.mul h0)).continuousAt
  filter_upwards [h0.continuousAt.eventually (lt_mem_nhds h.pos),
    hc.eventually h.belt.eventually] with q h1 h2 using ⟨h1,h2⟩

theorem Zoom.eventually {l : ℝ} {z : V 4} (h : P.Zoom l z) :
    ∀ᶠ y in 𝓝 z, P.Zoom l y :=
  (continuousAt_const.prodMk continuousAt_id).eventually h.eventually₂

namespace Shot

variable {l : Hy ℝ} {l₀ : ℝ} {z : Hy (V 4)} {z₀ : V 4} (h : P.Shot l l₀ z z₀)
include h

theorem again {y : Hy (V 4)} (hy : Near (𝓝 z₀) y) : P.Shot l l₀ y z₀ :=
  ⟨h.lp,h.scale,hy,h.zoom⟩

theorem zoom_ev : Ev (P.Zoom l z) :=
  (h.scale.prodMk h.point).ev h.zoom.eventually₂

theorem recip_pos : Ev (0 < recip l z) :=
  (h.lp.and h.zoom_ev).mono fun h => mul_pos h.1 h.2.pos

theorem recip_jet : NearJet 120 (recip l) (recip l₀) z z₀ :=
  (NearJet.const h.scale h.point).mul ((NearJet.id h.point).apply 0)

theorem stat_strip [Wedge.Chart] (b : Bool) : P.Strip (P.stat l₀ b z₀) :=
  h.zoom.belt.strip_w (sph.rad_incl (theta b (ang z₀)))

variable [Wedge.Chart]

theorem c_jet : NearJet 120 (fun v => Wedge.c P.m (v 1) (recip l v))
    (fun v => Wedge.c P.m (v 1) (recip l₀ v)) z z₀ :=
  (((NearJet.id h.point).apply 1).prodMk h.recip_jet).post
    (h.zoom.belt.c_cd.of_le (by decide))

-- Along the limiting path, get smooth convergence of the RHS. The
-- reciprocal radius is a parameter, rescaled as `r=l*Z`.

private theorem rhs_tends (θ : sph 2) (u : ℝ) (hu : u ∈ uIcc P.seam (z₀ 1)) :
    TendsCAt 120 uf (fun i q => P.rhs (@Params.g P i) (@l i*q.1) q.2)
      (fun q => P.rhs P.refg (l₀*q.1) q.2) (z₀ 0,u,P.labelVec u θ) := by
  apply TendsCAt.of_nearJet (n := 120)
  intro q hq
  have hb := h.zoom.belt.segment hu
  have hj := NearJet.id (n := 120) hq
  have hs := scaled_pack h.scale h.lp hj.snd.snd (hb.label_ne θ) contDiffAt_fst h.zoom.pos
  have hv := (hb.label_strip θ).jet_vec (x₀ := (z₀ 0,u,P.labelVec u θ)) hs
  have hc := (hj.snd.fst.prodMk ((NearJet.const h.scale hq).mul hj.fst)).post
    (hb.c_cd.of_le (by decide))
  exact (hc.smul hv).pc_sp

private theorem flow_jet (θ : sph 2) (q : Hy (ℝ × ℝ × V 3 × ℝ))
    (hq : Near (𝓝 (z₀ 0,P.seam,P.labelVec P.seam θ,z₀ 1)) q) :
    NearJet 120 (fun a => (odeC (P.rhs P.g (l*a.1))).flowMap a.2)
      (fun a => (odeC (P.rhs P.refg (l₀*a.1))).flowMap a.2)
      q (z₀ 0,P.seam,P.labelVec P.seam θ,z₀ 1) ∧
    Ev (q.2 ∈ (odeC (P.rhs P.g (l*q.1))).flowSet) := by
  refine flow_persistence (f := fun a => P.rhs P.g (l*a))
    (f₀ := fun a => P.rhs P.refg (l₀*a))
    hq (h.zoom.belt.label_lives θ) ?_
  intro u hu
  change TendsCAt _ _ _ _
    (_,_,(odeC (P.rhs P.refg (recip l₀ z₀))).flow _ _ _)
  rw [(h.zoom.belt.segment hu).label_flow]
  exact h.rhs_tends θ u hu

theorem label_jet (b : Bool) :
    NearJet 120 (fun v => P.labelVec (v 1) (theta b (ang v)))
      (fun v => P.labelVec (v 1) (theta b (ang v))) z z₀ :=
  (((NearJet.id h.point).apply 1).post (h.zoom.belt.d.cd.of_le (by decide))).smul
    (((sph.contDiff_param b _).comp cd_ang).contDiffAt.nearJet h.point)

variable [Wedge.RefAPI] [FarAPI]

theorem incoming_jet (b : Bool) :
    NearJet 120 (fun v => P.incoming (recip l v) (v 1) (theta b (ang v)))
      (fun v => P.labelVec (v 1) (theta b (ang v))) z z₀ ∧
    Ev ((odeC (P.rhs P.g (recip l z))).Lives P.seam (P.seed (theta b (ang z))) (z 1)) := by
  have hj := NearJet.id (n := 120) h.point
  have hs : NearJet 120 (fun v => P.seed (theta b (ang v)))
      (fun v => P.labelVec P.seam (theta b (ang v))) z z₀ :=
    (NearJet.fixed h.point).smul ((cd_ang.contDiffAt.nearJet h.point).post_family
      (P.seamAngle_tends _ _))
  have hq := (hj.apply 0).prodMk ((NearJet.fixed (c := P.seam) h.point).prodMk
    (hs.prodMk (hj.apply 1)))
  obtain ⟨ht,hl⟩ := h.flow_jet _ _ hq.near
  exact ⟨(hq.andThen ht).congr (.of_forall (.of_forall fun _ => rfl))
    (h.zoom.eventually.mono fun _ hv => hv.belt.label_flow _), hl⟩

theorem blend_jet (b : Bool) :
    NearJet 120 (fun v => P.blend (recip l v) (v 1) (theta b (ang v)))
      (fun v => P.labelVec (v 1) (theta b (ang v))) z z₀ := by
  have hw := (h.recip_jet.prodMk ((NearJet.id h.point).apply 1)).post
    (P.cd_weight.contDiffAt.of_le (by decide))
  exact ((hw.prodMk ((h.label_jet b).prodMk (h.incoming_jet b).1)).post
    (cd_mix (h.zoom.belt.label_ne _))).congr (.of_forall (.of_forall fun _ => rfl))
      (.of_forall fun _ => mix_self ..)

theorem adjust_scaled (b : Bool) :
    Scaled 120 l (P.adjust l b) (P.stat l₀ b) z z₀ := by
  have hs := scaled_pack h.scale h.lp (h.blend_jet b) (h.zoom.belt.label_ne _)
    (contDiff_apply ..).contDiffAt h.zoom.pos
  exact ⟨hs.pos, hs.jet.congr (.of_forall (.of_forall fun _ => rfl))
    (h.zoom.eventually.mono fun _ hv => hv.belt.pack_label _), hs.height⟩

theorem metric_jet (b : Bool) :
    NearJet 120 (fun v => P.g (P.adjust l b v)) (fun v => P.refg (P.stat l₀ b v)) z z₀ :=
  (h.stat_strip b).jet_g (h.adjust_scaled b)

theorem strip (b : Bool) : Ev (P.Strip (P.adjust l b z)) :=
  (h.adjust_scaled b).jet.near.ev (h.stat_strip b).eventually

end Shot
end Params

/-! ## Properties of the adjusted coordinates -/

namespace Params

variable {P : Params}

private theorem vec_ext {p a b : V 4} (hn : sp p ≠ 0) (hs : sp a = sp b)
    (ha : dy p ⬝ᵥ a = 0) (hb : dy p ⬝ᵥ b = 0) : a = b := by
  rw [dy_dot hn,mul_eq_zero, or_iff_right (Real.exp_ne_zero _),dt_dot hn] at ha hb
  rw [hs] at ha
  have he : a 0 = b 0 := add_right_cancel (ha.trans hb.symm)
  rw [← tx_sp a, he, hs, tx_sp]

theorem y_adjust [UIdx] {l : ℝ} {b : Bool} {z : V 4}
    (hn : sp (P.adjust l b z) ≠ 0) :
    y (P.adjust l b z) = recip l z :=
  y_pack _ hn

private theorem pd_adjust [UIdx] {l : ℝ} {b : Bool} {z : V 4}
    (hw : ∀ᶠ u in 𝓝 (z 1), P.weight (recip l z) u = 1)
    (hn : DN (P.g (P.adjust l b z)) (P.adjust l b z))
    (hc : DifferentiableAt ℝ (P.adjust l b) z)
    (hl : (odeC (P.rhs P.g (recip l z))).Lives P.seam (P.seed (theta b (ang z))) (z 1)) :
    pd 1 (P.adjust l b) z =
      Wedge.c P.m (z 1) (recip l z) • Coord.gradUp P.g y (P.adjust l b z) := by
  have hd : HasDerivAt (fun u => P.adjust l b (putU u z))
      (pd 1 (P.adjust l b) z) (z 1) := by
    simpa only [putU_self] using pd_putU (z := z) (u := z 1)
      (f := P.adjust l b) (by rwa [putU_self])
  apply vec_ext hn.sp_ne
  · have he : (fun u => sp (P.adjust l b (putU u z))) =ᶠ[𝓝 (z 1)]
        fun u => P.incoming (recip l z) u (theta b (ang z)) := by
      filter_upwards [hw] with u hu
      rw [adjust,sp_pack,recip_putU,ang_putU,putU_one, blend, hu,mix_one]
    have he0 := he.self_of_nhds
    simp only [putU_self] at he0
    have eq : P.adjust l b z = pack (recip l z)
        (P.incoming (recip l z) (z 1) (theta b (ang z))) := by rw [← he0]; rfl
    rw [eq]
    exact hd.sp.unique (((odeC_good _).hasDerivAt hl).congr_of_eventuallyEq he)
  · have hd' := ((differentiableAt_y (show sp (P.adjust l b (putU (z 1) z)) ≠ 0 by
      rw [putU_self]; exact hn.sp_ne)).hasFDerivAt.comp_hasDerivAt _ hd)
    rw [putU_self, fderiv_y] at hd'
    refine hd'.unique ((hasDerivAt_const _ (recip l z)).congr_of_eventuallyEq ?_)
    have he := hd.sp.continuousAt.eventually_ne (y := 0) (by simpa only [putU_self] using hn.sp_ne)
    exact he.mono fun _ hu => y_adjust hu
  · rw [dotProduct_smul, show dy _ ⬝ᵥ Coord.gradUp P.g y (P.adjust l b z) = 0 from hn.null_y,
        smul_zero]

variable [Wedge.Chart]

theorem adjust_seam_label [UIdx] {z : V 4} (hz : z 1 = P.seam) {l : ℝ} {b : Bool}
    (hn : sp (P.adjust l b z) ≠ 0) : Wedge.u P.m (P.adjust l b z) = P.seam := by
  suffices rad (sp (P.adjust l b z)) = Wedge.Dof P.m P.seam by
    rw [Wedge.u, Wedge.D, this]
    exact P.seamD.star
  have h (θ : sph 2) : rad (P.labelVec P.seam θ) = Wedge.Dof P.m P.seam := by
    rw [labelVec, rad_smul, abs_of_pos P.seamD.pos, sph.rad_incl, mul_one]
  rw [adjust,sp_pack,hz,blend,incoming,Evolution.flow_self] at hn ⊢
  exact (rad_mix _ _ _ ((h _).trans (h _).symm) hn).trans (h _)

theorem adjust_seam_stereo [UIdx] {z : V 4} (hz : z 1 = P.seam) {l : ℝ} (b : Bool)
    (hw : P.weight (recip l z) (z 1) = 1) :
    sp (toStereo b (P.adjust l b z)) = tx P.τ (P.move b (ang z)) := by
  have hd := P.seamD.pos
  rw [toStereo, sp_tx, t, adjust,sp_pack,blend,hw,mix_one,hz,incoming,
    Evolution.flow_self, seed, labelVec, rad_smul, abs_of_pos hd, sph.rad_incl,
    mul_one, dir_smul hd, dir_eq (sph.rad_incl _)]
  rfl

end Params

theorem thicken {E : Type} [TopologicalSpace E] [FirstCountableTopology E]
    {x : Hy E} {x₀ : E} (hx : Near (𝓝 x₀) x) {Q : Hy (E → Prop)}
    (h : ∀ y : Hy E, Near (𝓝 x₀) y → Ev (Q y)) :
    Ev (∀ᶠ y in 𝓝 x, Q y) := by
  obtain ⟨_,hs,h⟩ := exists_set_of_near Q h
  filter_upwards [hx.ev (eventually_mem_set.mpr hs).eventually_nhds,h] with i hs h
  exact hs.mono h

namespace Params.Shot

variable {P : Params} {l : Hy ℝ} {l₀ : ℝ} {z : Hy (V 4)} {z₀ : V 4}
    (h : P.Shot l l₀ z z₀)
include h

theorem germ {Q : Hy (V 4 → Prop)}
    (hq : ∀ y : Hy (V 4), P.Shot l l₀ y z₀ → Ev (Q y)) :
    Ev (∀ᶠ y in 𝓝 z, Q y) :=
  thicken h.point (fun _ hy => hq _ (h.again hy))

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI]

theorem vac (b : Bool) : Ev (StripVac 185 P.g (P.adjust l b z)) :=
  P.vac ((h.strip b).mono fun h => h.nz)
    (((h.adjust_scaled b).pos_height.and (h.strip b)).mono fun h => ⟨h.1,h.2.height.2.le⟩)
    ((h.strip b).mono fun h => h.label)

theorem y_eq (b : Bool) :
    Ev (∀ᶠ v in 𝓝 z, y (P.adjust l b v) = recip l v) :=
  h.germ fun _ h => (h.strip b).mono fun h => y_adjust h.nz

theorem velocity (b : Bool) (hw : Ev (recip l z ≤ P.width/4))
    (hu : Ev (|z 1-P.seam| < 3/2)) :
    Ev (pd 1 (P.adjust l b) z =
      Wedge.c P.m (z 1) (recip l z) • Coord.gradUp P.g y (P.adjust l b z)) := by
  filter_upwards [hw,hu,h.vac b,(h.adjust_scaled b).jet.cd,(h.incoming_jet b).2]
    with i hw hu hv hc hl
  exact pd_adjust (((continuous_id.sub continuous_const).abs.continuousAt.eventually
    (gt_mem_nhds hu)).mono fun _ hu => weight_one hw hu.le)
      hv.dn.self_of_nhds (hc.differentiableAt (by decide)) hl

theorem label_jet_adjust (b : Bool) :
    NearJet 120 (fun v => Wedge.u P.m (P.adjust l b v)) (fun v => v 1) z z₀ :=
  ((h.adjust_scaled b).jet.post
    ((h.stat_strip b).zone.1.retFacts.cd.of_le (by decide))).congr
    (.of_forall (.of_forall fun _ => rfl))
    (h.zoom.eventually.mono fun v hv =>
      hv.belt.d.w_u _ (sph.rad_incl (theta b (ang v))))

omit [Wedge.Chart] [Wedge.RefAPI] [FarAPI] in
theorem relabel {u : Hy ℝ} {u₀ : ℝ} (hu : Near (𝓝 u₀) u) (hb : |u₀-P.seam| < 3) :
    P.Shot l l₀ (putU u z) (putU u₀ z₀) :=
  ⟨h.lp, h.scale,
    ((NearJet.const hu h.point).putU (NearJet.id (n := 0) h.point)).near,
    h.zoom.pos, hb, h.zoom.belt.radial⟩

private theorem incr (b : Bool) {u : Hy ℝ} {u₀ : ℝ} (hu : Near (𝓝 u₀) u)
    (hb : |u₀-P.seam| < 3) :
    Ev (0 < deriv (fun a => Wedge.u P.m (P.adjust l b (putU a z))) u) := by
  have hj := (h.relabel hu hb).label_jet_adjust b
  have hd : pd 1 (fun v : V 4 => v 1) (putU u₀ z₀) = 1 :=
    (hasFDerivAt_apply _ _).pd.trans (by simp)
  have hp := (hj.pd 1 (by decide : 0+1 ≤ 120)).near.ev_pos (hd.symm ▸ zero_lt_one)
  filter_upwards [hp,hj.cd] with i hp hc
  exact lt_of_lt_of_eq hp
    (pd_putU (hc.differentiableAt (by decide))).deriv.symm

/-- The label remains strictly on the correct side of the seam. -/
theorem seam_side (b : Bool) :
    Ev ((t (P.adjust l b z) ≤ P.τ ↔ z 1 ≤ P.seam) ∧
        (t (P.adjust l b z) = P.τ ↔ z 1 = P.seam)) := by
  obtain ⟨d,hz,hd⟩ := exists_between h.zoom.belt.label
  let I := Metric.closedBall P.seam d
  have ha : P.seam ∈ I := Metric.mem_closedBall_self ((abs_nonneg _).trans hz.le)
  have hn : Ev (z 1 ∈ I) :=
    (h.point.apply 1).mem (Metric.closedBall_mem_nhds_of_mem (show z₀ 1 ∈ _ from hz))
  have hs := (h.relabel (.const P.seam) (by norm_num)).strip b
  have hv : Ev (∀ u ∈ I, 0 < deriv (fun a => Wedge.u P.m (P.adjust l b (putU a z))) u) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨u₀,hu₀,hnear⟩ := near_of_isCompact (isCompact_closedBall ..) hu
    exact h.incr b hnear ((show |u₀-P.seam| ≤ d from hu₀).trans_lt hd)
  filter_upwards [hv,hs,hn,h.strip b] with i hv hs hn hz
  have hm := strictMonoOn_of_deriv_pos (convex_closedBall P.seam d)
    (fun a ha => (differentiableAt_of_deriv_ne_zero (hv a ha).ne').continuousAt.continuousWithinAt)
    (fun a ha => hv a (interior_subset ha))
  have he := adjust_seam_label (putU_one ..) hs.nz
  have hr := hz.zone.1.retFacts
  have hc : P.seam < Wedge.cut P.m := P.seam_lt.trans P.room
  have ht := Wedge.Chart.tA_strictMonoOn P.mass
  rw [hr.t, τ, ht.le_iff_le hr.cut hc, ht.eq_iff_eq hr.cut hc]
  simpa only [he, putU_self] using And.intro (hm.le_iff_le hn ha) (hm.eq_iff_eq hn ha)

end Params.Shot

/-! ## Positivity of the Cartesian time differential

Here is the differential test in scaled coordinates. We show that on
nonzero vectors with causal image, one has

`-v[Z] + l Z² v[u]/2 > 0`,

i.e. the strict sign for Cartesian time. We allow even zero image in
this test, so this also verifies local invertibility. This argument
works with any scale limit; note that for vanishing scale we have to
allow degeneracy of the limiting Jacobian.
-/

namespace Params

/-- Inverse of the stationary map. -/
def read (P : Params) (l : ℝ) (b : Bool) (p : V 4) : V 4 :=
  tx (y p / l) (tx (Wedge.u P.m p) (sph.proj b (dir (sp p))))

variable {P : Params}

namespace Zoom

variable [Wedge.Chart] {l : ℝ} {z : V 4} (h : P.Zoom l z) (b : Bool)
include h

theorem cd_stat : ContDiffAt ℝ ∞ (P.stat l b) z :=
  let hd := h.belt.d.cd.comp z (contDiff_apply ..).contDiffAt
  (hd.mul (cd_recip l).contDiffAt).tx
    (hd.smul ((sph.contDiff_param ..).comp cd_ang).contDiffAt)

theorem strip : P.Strip (P.stat l b z) :=
  h.belt.strip_w (sph.rad_incl (theta b (ang z)))

theorem y_stat : y (P.stat l b z) = recip l z :=
  h.belt.d.w_y _ (sph.rad_incl (theta b (ang z)))

theorem u_stat : Wedge.u P.m (P.stat l b z) = z 1 :=
  h.belt.d.w_u _ (sph.rad_incl (theta b (ang z)))

theorem dir_stat : dir (sp (P.stat l b z)) = sph.param b (ang z) :=
  h.belt.d.w_dir _ (sph.rad_incl (theta b (ang z)))

theorem stereo_mem : P.stat l b z ∈ stereoDom b := by
  refine ⟨(h.strip b).nz, ?_⟩
  rw [h.dir_stat b, sph.denom_param]
  exact (sph.factor_pos _).ne'

theorem cd_read : ContDiffAt ℝ ∞ (P.read l b) (P.stat l b z) :=
  let hs := h.strip b
  ((contDiffAt_y hs.nz).div_const _).tx (hs.zone.1.retFacts.cd.tx
    ((sph.contDiffAt_proj _ _ (h.stereo_mem b).2).comp (P.stat l b z)
      ((contDiffAt_dir hs.nz).comp _ contDiff_sp.contDiffAt)))

theorem read_eq :
    P.read l b (P.stat l b z) = tx (recip l z / l) (sp z) := by
  rw [read,h.y_stat b,h.u_stat b,h.dir_stat b,sph.proj_param]
  exact congrArg (tx _) (tx_sp (sp z))

theorem read_stat (hl : l ≠ 0) : P.read l b (P.stat l b z) = z := by
  rw [h.read_eq,recip,mul_div_cancel_left₀ _ hl, tx_sp]

-- For injectivity on the angular subspace.

private theorem inj {v : V 4} (hv : v 0 = 0)
    (hd : fderiv ℝ (P.stat l b) z v = 0) : v = 0 := by
  let f := sp ∘ P.read l b
  have he : f ∘ P.stat l b =ᶠ[𝓝 z] sp :=
    h.eventually.mono fun _ hy => (congrArg sp (hy.read_eq b)).trans (sp_tx ..)
  have hs : DifferentiableAt ℝ f (P.stat l b z) :=
    ((h.cd_read b).sp).differentiableAt (by decide)
  have hz : sp v = 0 := by
    change spCLM 3 v = 0
    conv_lhs => rw [← (spCLM 3).hasFDerivAt (x := z) |>.fderiv]
    rw [show (spCLM 3 : V 4 → V 3) = sp from rfl, ← he.fderiv_eq,
      fderiv_comp _ hs ((h.cd_stat b).differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply, hd, map_zero]
  rw [← tx_sp v,hv,hz,tx_zero_zero]

end Zoom

-- If reciprocal radius is preserved, causality implies `v[Z] ≤ 0`.

private theorem y_action {f : V 4 → V 4} {z : V 4} {l : ℝ}
    (hf : DifferentiableAt ℝ f z) (hn : sp (f z) ≠ 0)
    (he : y ∘ f =ᶠ[𝓝 z] recip l) (v : V 4) :
    dy (f z) ⬝ᵥ fderiv ℝ f z v = l * v 0 := by
  rw [← fderiv_y, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (differentiableAt_y hn) hf, he.fderiv_eq]
  unfold recip
  rw [((hasFDerivAt_apply 0 z).const_mul l).fderiv]
  rfl

private theorem sign_of_bad {f : V 4 → V 4} {z : V 4} {l : ℝ} {m : Mat 4 4}
    (hf : DifferentiableAt ℝ f z) (hd : DN m (f z)) (he : y ∘ f =ᶠ[𝓝 z] recip l)
    (hl : 0 < l) (hz : 0 < z 0)
    {v : V 4} (hv : (cone m (f z)).causal (fderiv ℝ f z v))
    (ht : -(v 0) + l * (z 0)^2 * v 1 / 2 ≤ 0) :
    v 0 ≤ 0 ∧ v 1 ≤ 0 := by
  have hy := hd.mono_neg_dy _ hv
  rw [neg_dotProduct, y_action hf hd.sp_ne he, neg_nonneg] at hy
  have hh : v 0 ≤ 0 := le_of_not_gt fun h => hy.not_gt (mul_pos hl h)
  refine ⟨hh, le_of_not_gt fun h => ?_⟩
  linarith only [hh,ht,mul_pos (mul_pos hl (pow_pos hz 2)) h]

private theorem static_kernel [Wedge.Chart] {l : ℝ} {z v : V 4}
    (h : P.Zoom l z) (b : Bool)
    (hc : (cone (P.refg (P.stat l b z)) (P.stat l b z)).causal
      (fderiv ℝ (P.stat l b) z v))
    (ht : -(v 0) + l * (z 0)^2 * v 1 / 2 ≤ 0) (hz : v 0 ≤ 0) (hu : v 1 ≤ 0) :
    v = 0 := by
  have hp := h.strip b
  have hr := hp.zone.1.retFacts
  have hd := hp.zone.metricFacts.dn
  have hf := (h.cd_stat b).differentiableAt (by decide)
  have he : Wedge.u P.m ∘ P.stat l b =ᶠ[𝓝 z] fun w => w 1 :=
    h.eventually.mono fun _ hw => hw.u_stat b
  have hdv := hr.d_u (fderiv ℝ (P.stat l b) z v)
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (hr.cd.differentiableAt (by decide)) hf, he.fderiv_eq,
    (hasFDerivAt_apply _ _).fderiv] at hdv
  change v 1 = _ at hdv
  have hb := div_pos (mul_pos (by norm_num : (0:ℝ)<2) hp.zone.D_pos) hr.H_pos
  have hu' : v 1 = 0 := le_antisymm hu (hdv.symm ▸ mul_nonneg hb.le (hd.mono_dt _ hc))
  have hd0 := (mul_eq_zero.mp (hdv.symm.trans hu')).resolve_left hb.ne'
  rw [hu',mul_zero,zero_div,add_zero,neg_nonpos] at ht
  have hz' := le_antisymm hz ht
  apply h.inj b hz'
  by_contra hn
  have hpos := hd.temporal _ hc hn
  have hy : y ∘ P.stat l b =ᶠ[𝓝 z] recip l :=
    h.eventually.mono fun _ hw => hw.y_stat b
  rw [sub_dotProduct, hd0, y_action hf hp.nz hy, hz',mul_zero,sub_zero] at hpos
  exact lt_irrefl _ hpos

-- Causality passes to limits between strip cones.

private theorem closed {p v : Hy (V 4)} {p₀ v₀ : V 4} {m : Hy (Mat 4 4)} {m₀ : Mat 4 4}
    (hp : Near (𝓝 p₀) p) (hv : Near (𝓝 v₀) v) (hm : Near (𝓝 m₀) m)
    (hd : Ev (DN m p)) (hd₀ : DN m₀ p₀)
    (hc : Ev ((cone m p).causal v)) :
    (cone m₀ p₀).causal v₀ := by
  have hb : Near (𝓝 (bil m₀ v₀ v₀)) (bil m v v) :=
    (hm.prodMk hv).map_nhds (continuousAt_fst.bil continuousAt_snd continuousAt_snd)
  have hp' := hp.map_nhds ((contDiffAt_dt (k := 0) hd₀.sp_ne).sub
    (contDiffAt_dy hd₀.sp_ne)).continuousAt
  have ht : Near (𝓝 ((dt p₀ - dy p₀) ⬝ᵥ v₀)) ((dt p - dy p) ⬝ᵥ v) :=
    (hp'.map_nhds (dotProductB (n := Fin 4)).continuous.continuousAt).clm_apply hv
  have he : Ev (bil m v v ≤ 0 ∧ 0 ≤ (dt p - dy p) ⬝ᵥ v) :=
    (hd.and hc).mono fun h => h.1.causal_iff.mp h.2
  exact hd₀.causal_iff.mpr ⟨hb.le (.const _) he.left, (Near.const _).le ht he.right⟩

def tick (l : ℝ) (z v : V 4) := -(v 0) + l * (z 0)^2 * v 1 / 2

private theorem tick_smul (l : ℝ) (z v : V 4) (a : ℝ) : tick l z (a • v) = a * tick l z v := by
  simp only [tick,Pi.smul_apply,smul_eq_mul]
  ring

namespace Shot

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI]
  {l : Hy ℝ} {l₀ : ℝ} {z : Hy (V 4)} {z₀ : V 4} (h : P.Shot l l₀ z z₀)
include h

private theorem test_unit (b : Bool) :
    Ev (∀ v : V 4, ‖v‖ = 1 →
      (cone (P.g (P.adjust l b z)) (P.adjust l b z)).causal (fderiv ℝ (P.adjust l b) z v) →
        0 < tick l z v) := by
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ev_imp.mpr fun hc => ?_
  by_contra ht
  have ht : Ev (tick l z v ≤ 0) :=
    (ev_not.mpr ht).mono fun h => not_lt.mp h
  obtain ⟨v₀,hv₀,hn⟩ := near_of_isCompact (isCompact_sphere (0 : V 4) 1)
    (hv.mono fun hv => by rwa [Metric.mem_sphere, dist_zero_right])
  have hd : Ev (DN (P.g (P.adjust l b z)) (P.adjust l b z)) :=
    (h.vac b).mono fun h => h.dn.self_of_nhds
  have hj := (h.adjust_scaled b).jet
  have hs : Ev (v 0 ≤ 0 ∧ v 1 ≤ 0) := by
    filter_upwards [hj.cd,hd,h.y_eq b,h.lp,h.zoom_ev,hc,ht] with i hf hd he hp hz hc ht
    exact sign_of_bad (hf.differentiableAt (by decide)) hd he hp hz.pos hc ht
  have hc' := closed hj.near ((hj.near_fderiv (by decide)).clm_apply hn)
    (h.metric_jet b).near hd (h.stat_strip b).zone.metricFacts.dn hc
  have ht' : Near (𝓝 (tick l₀ z₀ v₀)) (tick l z v) :=
    (hn.apply 0).neg.add (((h.scale.mul ((h.point.apply 0).pow 2)).mul (hn.apply 1)).div
      (.const _) (by norm_num))
  have he := static_kernel h.zoom b hc' (ht'.le (.const _) ht)
    ((hn.apply 0).le (.const _) hs.left) ((hn.apply 1).le (.const _) hs.right)
  rw [he, Metric.mem_sphere, dist_self] at hv₀
  exact zero_ne_one hv₀

theorem tick_pos (b : Bool) :
    Ev (∀ v : V 4, v ≠ 0 →
      (cone (P.g (P.adjust l b z)) (P.adjust l b z)).causal (fderiv ℝ (P.adjust l b) z v) →
        0 < tick l z v) := by
  filter_upwards [h.test_unit b] with i hi v hv hc
  have hp := norm_pos_iff.mpr hv
  have ha := inv_pos.mpr hp
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, inv_mul_cancel₀ hp.ne']
  have ht := hi _ hn (by rw [map_smul]; exact hc.smul ha.le)
  rwa [tick_smul, mul_pos_iff_of_pos_left ha] at ht

theorem det (b : Bool) :
    Ev ((jacmat (P.adjust l b) z).det ≠ 0) := by
  filter_upwards [h.tick_pos b] with i hi
  rw [← mulVec_injective_iff_det_ne, mulVec_injective_iff]
  intro v hv
  rw [jacmat_mulVec] at hv
  by_contra hn
  have hp := hi v hn (by rw [hv]; exact Cone.causal_zero _)
  have hq := hi ((-1:ℝ) • v) (smul_ne_zero (by norm_num) hn)
    (by rw [map_smul,hv,smul_zero]; exact Cone.causal_zero _)
  rw [tick_smul, neg_one_mul, neg_pos] at hq
  exact hp.not_gt hq

end Shot
end Params

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar
