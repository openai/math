module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EndpointDefinition
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
import OAI.Analysis.AsymptoticField.Flow.Representation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Endpoint.Projection
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Implicit
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.Analysis.ODE.CompleteFlow.Regularity
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Particle control, support geometry and final extraction -/

open OAI.Analysis.AsymptoticField Flow
open SmoothRepresentative OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Endpoint
open Analysis.AsymptoticField Function Set Filter Topology
open scoped ContDiff FastCol

/-!
## Stable trajectories

Use the chart for the fundamental matrix criterion, giving stability even
under Rapid perturbations. And descend flow jets quantitatively, through
the chart. No need for global injectivity of the Col chart post diagonal.
-/

section

variable [Scale]

/-- Chart, together with projection. -/
structure Atlas (T : RepresentativeSequence ℝ) (τ : 𝓡) (C : ℝ)
    (d : RepresentativeSequence Data) extends Global T τ C d where
  u : 𝓡 → E → E
  solution : Projected τ d u
  X : 𝓡
  repX : Represents (fun i => (d i).X) X
  y : 𝓡 → E → E
  tracks : Lift (fun i => (d i).Y) y (slab τ ×ˢ chart X C)

variable {T : RepresentativeSequence ℝ} {τ : 𝓡} {C : ℝ} {d : RepresentativeSequence Data}

theorem Global.atlas [KernelTheory] [NearlyInternal.ColKernelTheory] (h : Global T τ C d) :
    Nonempty (Atlas T τ C d) := by
  obtain ⟨u, hu⟩ := h.projected
  obtain ⟨X, hX⟩ := (poly_iff_represents (X := 𝓡)).mp h.length.polyGrowth
  have ht : TameOn (fun i => uncurry (d i).Y) (slab τ ×ˢ chart X C) := by
    intro p l hl rp
    have hw := wider.mem h.time rp.fst (narrower.sub _ hl.1)
    exact (h.Y _ _ hw (in_deck hX rp.snd hl.2)).tame (h.proper.mono fun _ hi => hi.Y)
  obtain ⟨y, hy⟩ := ht.exists_sMRepOn E
  exact ⟨⟨h, u, hu, X, hX, curry y, hy⟩⟩

namespace Atlas

variable (A : Atlas T τ C d)
abbrev labels := chart A.X C

variable {s t : 𝓡} {z : E}

theorem X_pos : 0 < A.X :=
  lt_of_lt_of_le (by norm_num)
    ((divN Represents.one 2).le A.repX (A.proper.mono fun _ h => h.length))

theorem open_labels : IsOpen A.labels := open_chart ..

def jacY (s) (z : E) :=
  jacobianWithin univ (fun x => (A.y s (CEu.ofVc x)).toVc) z.toVc

theorem det (hs : s ∈ slab τ) (hz : z ∈ A.labels) :
    Real.exp (-2 * C) ≤ ‖(A.jacY s z).det‖ := by
  obtain ⟨v, rv⟩ := exists_represents s
  obtain ⟨a, ra⟩ := exists_represents z
  have r := A.tracks.det isOpen_Ioo A.open_labels hs hz rv ra
  rw [← norm_cpowN, ← norm_abs_eq_norm (A.jacY s z).det]
  refine norm_mono (cpowN_pos _).le ((represents_cpowN _).le r.abs ?_)
  filter_upwards [A.proper, narrower.mem A.time rv hs, in_deck A.repX ra hz] with i hi hv ha
  exact (hi.good _ hv _ ha).1

theorem bijective (hs : s ∈ slab τ) (hz : z ∈ A.labels) :
    Bijective (fderiv 𝓡 (A.y s) z) :=
  bijective_fderiv_of_det (norm_pos_iff.mp ((Real.exp_pos _).trans_le (A.det hs hz)))

theorem jet (hs : s ∈ slab τ) (hz : z ∈ A.labels) :
    JetBound {v | ‖v‖ ≤ Real.exp (-C)} (A.y s) z (Real.exp C) := by
  have ho := (isOpen_Ioo (a := -(1 / 4)) (b := τ + 1 / 4)).prod A.open_labels
  obtain ⟨v, rv⟩ := exists_represents s
  obtain ⟨a, ra⟩ := exists_represents z
  have hj := (SMRepOn.cjet_iff_growth A.tracks ho ⟨hs, hz⟩ (rv.prod ra)).mpr
    (A.Y v a (wider.mem A.time rv (narrower.sub _ hs)) (in_deck A.repX ra hz))
  exact hj.right fun v hv =>
    show max ‖(0 : 𝓡)‖ ‖v‖ ≤ _ from max_le (by rw [norm_zero]; positivity) hv

open scoped Matrix.Norms.Elementwise

theorem inverse_bound (hs : s ∈ slab τ) (hz : z ∈ A.labels) (v : E) :
    ‖v‖ ≤ Real.exp (6 * C) * ‖dirDerivWithin univ v (A.y s) z‖ := by
  let M := A.jacY s z
  have hd := A.det hs hz
  have hu : M.det ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hd)
  have hm : ‖M‖ ≤ Real.exp (2 * C) := by
    refine (Matrix.norm_le_iff (Real.exp_pos _).le).mpr fun i j => ?_
    let w : E := CEu.ofVc (asymptoticUnitVec j)
    have hw : ‖w‖ = 1 := norm_asymptoticUnitVec _
    have hb := ((A.jet hs hz).map.dirDerivWithin_ball (Real.exp_pos _) w).norm
    rw [hw, one_mul, ← Real.exp_sub, sub_neg_eq_add, ← two_mul] at hb
    exact (norm_le_pi_norm (dirDerivWithin univ w (A.y s) z).toVc i).trans hb
  have hi : ‖M⁻¹‖ ≤ Real.exp (6 * C) := by
    refine (norm_inv_matrix_bound (Real.exp_pos _) hd hm).trans ?_
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by push_cast; ring))
  exact norm_le_mul_norm_dirDerivWithin hu hi v.toVc

theorem path_eq (hs : s ∈ slab τ) (hz : z ∈ A.labels) :
    HasDerivAt (A.y · z) (A.u s (A.y s z)) s := by
  obtain ⟨v, rv⟩ := exists_represents s
  obtain ⟨a, ra⟩ := exists_represents z
  have hp : (s, z) ∈ slab τ ×ˢ chart A.X C := ⟨hs, hz⟩
  have ho : IsOpen (slab τ ×ˢ chart A.X C) := isOpen_Ioo.prod A.open_labels
  have rp := rv.prod ra
  have hder := (A.tracks.deriv_fst ho).repOn hp rp
  have rw' := A.solution.w.repOn ⟨hs, trivial⟩ (rv.prod (A.tracks.repOn hp rp))
  have he : dirDerivWithin univ 1 (A.y · z) s = A.u s (A.y s z) :=
    (hder.eq_iff rw').mpr (A.path _ _ (narrower.mem A.time rv hs) (in_deck A.repX ra hz))
  have hd := A.tracks.regOn.regAt (ho.mem_nhds hp)
  rw [← he]
  exact hasDerivAt_dirDerivWithin (hd.comp (f := fun t => (t, z)) (RegularAt.id.prod (.const z))).diff

theorem stable (hs : s ∈ slab τ) (ht : t ∈ slab τ) (hz : z ∈ A.labels) :
    StableFlow A.u s t (A.y s z) ∧ cflow A.u s t (A.y s z) = A.y t z := by
  have hsub : uIcc s t ⊆ slab τ := ordConnected_Ioo.uIcc_subset hs ht
  exact StableFlow.of_chart
    (A.solution.b.regOn.mono (prod_mono hsub Subset.rfl))
    A.open_labels (A.tracks.regOn.mono (prod_mono hsub Subset.rfl))
    (fun _ hw _ hr => (A.path_eq (hsub hr) hw).hasDerivWithinAt)
    hz (fun _ hr => A.bijective (hsub hr) hz)

theorem flow_jet (hs : s ∈ slab τ) (ht : t ∈ slab τ) (hz : z ∈ A.labels) :
    JetBound {v | ‖v‖ ≤ Real.exp (-15 * C)} (cflow A.u s t) (A.y s z) (Real.exp C) := by
  have hj : JetBound {v | ‖v‖ ≤ Real.exp (-C)} (cflow A.u s t ∘ A.y s) z (Real.exp C) :=
    (A.jet ht hz).congr (eventually_of_mem (A.open_labels.mem_nhds hz)
      fun _ hw => (A.stable hs ht hw).2)
  rw [show Real.exp (-15 * C) = Real.exp (-8 * C) ^ 2 * Real.exp C from by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring]
  refine hj.descend_ball (A.jet hs hz).map (A.bijective hs hz) (A.inverse_bound hs hz)
    (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith [A.pos])) ?_
  rw [← Real.exp_add, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

variable [KernelTheory]

/-- Across any two times, the flow tracks paths even from points perturbed
by Rapid errors, and retains polynomial control of all derivatives there. -/
theorem transport {s' t' : RepresentativeSequence ℝ} {x : RepresentativeSequence R3}
    (hs : s ∈ slab τ) (ht : t ∈ slab τ) (hz : z ∈ A.labels)
    (rs : Represents s' s) (rt : Represents t' t) (rx : Represents x (A.y s z)) :
    Represents (fun i => flow (d i).b (s' i) (t' i) (x i)) (A.y t z) ∧
    ∀ k, (fun i => iteratedFDeriv ℝ k (flow (d i).b (s' i) (t' i)) (x i)) ≼
      scalePower (C - -15 * C * k) := by
  have hl : OpenRep A.labels := open_cbox ..
  have ho := (OpenRep.image_of_reg hl (A.tracks.slice hs rs).regOn
    (fun _ hw => A.bijective hs hw)).isOpen
  have hm : A.y s z ∈ A.y s '' A.labels := mem_image_of_mem _ hz
  have hflow : SMRepOn (fun i => flow (d i).b (s' i) (t' i)) (cflow A.u s t)
      (A.y s '' A.labels) := by
    refine (SMRepOn.cflow A.solution.b ordConnected_Ioo
      (A.sound.mono fun _ h => ⟨h.vc, h.smooth⟩)).comp
      ((SMRepOn.const rs).prodMk ((SMRepOn.const rt).prodMk SMRepOn.id)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨hs, ht, (A.stable hs ht hw).1⟩
  exact ⟨(A.stable hs ht hz).2 ▸ hflow.repOn hm rx,
    (SMRepOn.cjet_iff_growth hflow ho hm rx).mp (A.flow_jet hs ht hz)⟩

end Atlas

end

/-!
## Label layer

Embed the model torus layer into the chart. Keep angle, scale height, and
steeply map meridian radius around 5/2 across the working radial range.
-/

theorem fraction_lt {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x a b : F} (hx : 0 < x) (ha : 0 < a := by norm_num) (hab : a < b := by norm_num) :
    x / b < x / a :=
  div_lt_div_of_pos_left hx ha hab

theorem injective_fderiv {f g : R3 → R3} {x : R3}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hev : g ∘ f =ᶠ[𝓝 x] id) : Injective (fderiv ℝ f x) := by
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)), fderiv_id] at h
  exact LeftInverse.injective (fun v => DFunLike.congr_fun h v)

namespace Shell

def ρ (x : R3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

theorem ρ_sq (x) : ρ x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem continuous_ρ : Continuous ρ := by unfold ρ; fun_prop

theorem proj (i : Fin 3) : ContDiff ℝ ∞ (fun x : R3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem radial : ContDiff ℝ ∞ (fun x : R3 => x 0 ^ 2 + x 1 ^ 2) :=
  ((proj 0).pow 2).add ((proj 1).pow 2)

theorem smooth_ρ {x : R3} (hx : 0 < ρ x) : ContDiffAt ℝ ∞ ρ x := by
  unfold ρ
  exact ContDiffAt.sqrt radial.contDiffAt (by rw [← ρ_sq]; positivity)

theorem radius_eq (x : R3) : radius x = ρ x ^ 2 - 1 := by rw [ρ_sq]; rfl

theorem bounds {x : R3} (hx : x ∈ torusShell) :
    ρ x ∈ Icc 2 6 ∧ |x 2| ≤ 2 := by
  have : (ρ x - 4) ^ 2 + x 2 ^ 2 ≤ 4 := hx.2
  refine ⟨⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith

theorem compact : IsCompact torusShell := by
  have hc : Continuous (fun x => (ρ x - 4) ^ 2 + x 2 ^ 2) := by
    have := continuous_ρ; fun_prop
  refine (isCompact_closedBall 0 10).of_isClosed_subset
    (show IsClosed torusShell from isClosed_Icc.preimage hc) ?_
  intro x hx
  obtain ⟨⟨-, hu⟩, hz⟩ := bounds hx
  rw [mem_closedBall_zero_iff]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sq, ← ρ_sq]
  exact (add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2)
    (sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2)).trans (by norm_num)

/-- Change height and radial coordinate but preserve angle. -/
def place (x : R3) (r z : ℝ) : R3 :=
  !₂[r / ρ x * x 0, r / ρ x * x 1, z]

variable {x : R3} {r z : ℝ}

theorem ρ_place (hx : 0 < ρ x) (hr : 0 < r) : ρ (place x r z) = r := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hr.le).mp
  change ρ (place x r z) ^ 2 = _
  rw [ρ_sq]
  change (r / ρ x * x 0) ^ 2 + (r / ρ x * x 1) ^ 2 = _
  rw [mul_pow, mul_pow, ← mul_add, ← ρ_sq]
  field_simp

theorem replace (hx : 0 < ρ x) (hr : 0 < r) :
    place (place x r z) (ρ x) (x 2) = x := by
  rw [place, ρ_place hx hr]
  ext j; fin_cases j <;> simp [place] <;> field_simp

theorem smooth_place {r z : R3 → ℝ} (hx : 0 < ρ x)
    (hr : ContDiffAt ℝ ∞ r x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => place y (r y) (z y)) x := by
  have := hr.div (smooth_ρ hx) hx.ne'
  apply (contDiffAt_piLp _).mpr
  intro i
  fin_cases i
  · exact this.mul (proj 0).contDiffAt
  · exact this.mul (proj 1).contDiffAt
  · exact hz

def ramp (e : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  .univBall (1 / 2) (1 / 2 - e / 8)

def band (e : ℝ) := Icc (e / 4) (1 - e / 4)

/-- Amplify the slope, to sweep the whole band on a small interval. -/
def M (e : ℝ) := 4 * max 1 (sSup ((fun y => |(ramp e).symm y|) '' band e))

/-- Steep radial sigmoid. -/
def σ (e r : ℝ) := ramp e (M e * (r - 5 / 2))

/-- Radial map sends cylindrical radius to the prescribed radial
label; around radius 5/2 it already sweeps our whole target band.
Simply stretch the vertical coordinate. -/
def fwd (X e : ℝ) (x : R3) :=
  place x (Real.sqrt (σ e (ρ x) + 1)) (X / 8 * x 2)

def back (X e : ℝ) (a : R3) :=
  place a ((ramp e).symm (radius a) / M e + 5 / 2) (a 2 / (X / 8))

def skin (X e : ℝ) := fwd X e '' torusShell

variable {X e : ℝ}

theorem source (r : ℝ) : r ∈ (ramp e).source := by simp [ramp]

theorem target (he : e ∈ Ioc 0 1) : (ramp e).target = Ioo (e / 8) (1 - e / 8) := by
  rw [ramp, OpenPartialHomeomorph.univBall_target _ (by linarith [he.2]), Real.ball_eq_Ioo]
  ring_nf

theorem σ_mem (he : e ∈ Ioc 0 1) (r) : σ e r ∈ Ioo (e / 8) (1 - e / 8) :=
  (target he) ▸ (ramp e).map_source (source _)

theorem smooth_ramp : ContDiff ℝ ∞ (ramp e) :=
  OpenPartialHomeomorph.contDiff_univBall

theorem smooth_inv (he : e ∈ Ioc 0 1) :
    ContDiffOn ℝ ∞ (ramp e).symm (ramp e).target := by
  rw [ramp, OpenPartialHomeomorph.univBall_target _ (by linarith [he.2])]
  exact OpenPartialHomeomorph.contDiffOn_univBall_symm

theorem σ_pos (he : e ∈ Ioc 0 1) (r) : 0 < σ e r + 1 :=
  by linarith [(σ_mem he r).1, he.1]

theorem M_pos (e : ℝ) : 0 < M e := by unfold M; positivity

/-- Sweep the band on a meridian interval at height 0 (distance to center from
one to 7/4, towards smaller radii). -/
theorem σ_hit (he : e ∈ Ioc 0 1) {y} (hy : y ∈ band e) :
    ∃ w, 4 - w ∈ Icc 1 (7 / 4) ∧ σ e w = y := by
  have hm : band e ⊆ (ramp e).target := by
    rw [target he]
    exact Icc_subset_Ioo (fraction_lt he.1) ((sub_lt_sub_iff_left _).mpr (fraction_lt he.1))
  let δ := (ramp e).symm y / M e
  have hb : |δ| ≤ 1 / 4 := by
    have hi := (isCompact_Icc.image_of_continuousOn
      (((smooth_inv he).continuousOn.mono hm).abs)).bddAbove
    rw [abs_div, abs_of_pos (M_pos _), div_le_iff₀ (M_pos _)]
    rw [M, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), one_mul]
    exact le_max_of_le_right (le_csSup hi ⟨y, hy, rfl⟩)
  rw [abs_le] at hb
  refine ⟨δ + 5 / 2, ⟨by linarith only [hb.2], by linarith only [hb.1]⟩, ?_⟩
  rw [σ, add_sub_cancel_right, mul_div_cancel₀ _ (M_pos e).ne']
  exact (ramp e).right_inv (hm hy)

theorem ρ_fwd (he : e ∈ Ioc 0 1) (hx : 0 < ρ x) :
    ρ (fwd X e x) = Real.sqrt (σ e (ρ x) + 1) :=
  ρ_place hx (Real.sqrt_pos.mpr (σ_pos he _))

theorem radius_fwd (he : e ∈ Ioc 0 1) (hx : 0 < ρ x) :
    radius (fwd X e x) = σ e (ρ x) := by
  rw [radius_eq, ρ_fwd he hx, Real.sq_sqrt (σ_pos he _).le, add_sub_cancel_right]

theorem undo (he : e ∈ Ioc 0 1) (hX : 0 < X) (hx : 0 < ρ x) :
    back X e (fwd X e x) = x := by
  have h₂ : fwd X e x 2 / (X / 8) = x 2 := by
    exact mul_div_cancel_left₀ _ (show X / 8 ≠ 0 by positivity)
  rw [back, radius_fwd he hx, h₂, σ, (ramp e).left_inv (source _),
    mul_div_cancel_left₀ _ (M_pos e).ne', sub_add_cancel]
  exact replace hx (Real.sqrt_pos.mpr (σ_pos he _))

theorem shape (X : ℝ) (hX : 0 < X) (he : e ∈ Ioc 0 1) : IsToroidal (skin X e) := by
  have hs (x) (hx : 0 < ρ x) : ContDiffAt ℝ ∞ (fwd X e) x :=
    smooth_place hx (((smooth_ramp.contDiffAt.comp x (contDiffAt_const.mul
      ((smooth_ρ hx).sub contDiffAt_const))).add contDiffAt_const).sqrt (σ_pos he _).ne')
      (contDiffAt_const.mul (proj 2).contDiffAt)
  let U := {x | 0 < ρ x}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_ρ
  have hl : LeftInvOn (back X e) (fwd X e) U := fun _ => undo he hX
  refine ⟨U, fwd X e, ho, (fun x hx => lt_of_lt_of_le (by norm_num) (bounds hx).1.1),
    rfl, fun x hx => (hs x hx).contDiffWithinAt, hl.injOn, fun x hx => ?_⟩
  have hρ : 0 < ρ (fwd X e x) := by
    rw [ρ_fwd he hx]
    exact Real.sqrt_pos.mpr (σ_pos he _)
  have hm : radius (fwd X e x) ∈ (ramp e).target := by
    rw [radius_fwd he hx, target he]
    exact σ_mem he _
  have hb : ContDiffAt ℝ ∞ (back X e) (fwd X e x) :=
    smooth_place hρ (((((smooth_inv he).contDiffAt ((ramp e).open_target.mem_nhds hm)).comp _
      (radial.contDiffAt.sub contDiffAt_const)).div_const _).add contDiffAt_const)
      ((proj 2).contDiffAt.div_const _)
  exact injective_fderiv (hs x hx) hb (eventually_of_mem (ho.mem_nhds hx) hl)

theorem contained (hX : 0 < X) (he : e ∈ Ioc 0 1) :
    skin X e ⊆ rect (X / 4) (e / 8) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨⟨hl, hu⟩, hz⟩ := bounds hx
  refine ⟨?_, (radius_fwd he (by linarith)).symm ▸ Ioo_subset_Icc_self (σ_mem he _)⟩
  change |X / 8 * x 2| ≤ _
  rw [abs_mul, abs_of_pos (by positivity : 0 < X / 8)]
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by ring)

theorem cover (hX : 0 < X) (he : e ∈ Ioc 0 1) :
    box (X / 32) (e / 4) ⊆ skin X e := by
  have he' := he.1
  rintro a ⟨ha, hrad⟩
  let z := a 2 / (X / 8)
  have hz : |z| ≤ 1 / 4 := by
    have h : 0 < X / 8 := by positivity
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    exact ha.le.trans_eq (by ring)
  have hp : 0 < ρ a := by
    have ha' := hrad.1
    rw [radius_eq] at ha'
    have : 0 ≤ ρ a := Real.sqrt_nonneg _
    exact this.lt_of_ne (by intro h; rw [← h] at ha'; linarith only [ha', he'])
  obtain ⟨w, hw, hσ⟩ := σ_hit he (Ioo_subset_Icc_self hrad)
  have hwp : 0 < w := by linarith only [hw.2]
  let x := place a w z
  have hx : ρ x = w := ρ_place hp hwp
  refine ⟨x, ?_, ?_⟩
  · change (ρ x - 4) ^ 2 + z ^ 2 ∈ Icc (1 : ℝ) 4
    have hz' := abs_le.mp hz
    rw [hx, sub_sq_comm w]
    constructor
    · exact (one_le_pow₀ hw.1).trans (le_add_of_nonneg_right (sq_nonneg z))
    · exact (add_le_add (sq_le_sq' (by linarith only [hw.1]) hw.2) (sq_le_sq' hz'.1 hz'.2)).trans
        (by norm_num)
  · have h₂ : X / 8 * x 2 = a 2 := mul_div_cancel₀ _ (by positivity)
    rw [fwd, hx, hσ, h₂, radius_eq, sub_add_cancel, Real.sqrt_sq hp.le]
    exact replace hp hwp

end Shell

theorem open_box (x r : ℝ) : IsOpen (box x r) := by
  have : Continuous radius := by unfold radius; fun_prop
  exact (isOpen_lt (show Continuous (fun a : R3 => |a 2|) by fun_prop)
    continuous_const).inter (isOpen_Ioo.preimage this)

theorem toroidal_compact {S : Set R3} (h : IsToroidal S) : IsCompact S := by
  obtain ⟨U, F, _, hU, rfl, hF, _⟩ := h
  exact Shell.compact.image_of_continuousOn (hF.continuousOn.mono hU)

theorem toroidal_image {S V : Set R3} {f : R3 → R3}
    (h : IsToroidal S) (hv : IsOpen V) (hs : S ⊆ V) (hf : ContDiff ℝ ∞ f)
    (hi : InjOn f V) (hd : ∀ x ∈ V, Injective (fderiv ℝ f x)) :
    IsToroidal (f '' S) ∧ MapsTo f (interior S) (interior (f '' S)) := by
  have hm : MapsTo f (interior S) (interior (f '' S)) := by
    intro x hx
    have sur := LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap)
      (hd x (hs (interior_subset hx)))
    rw [mem_interior_iff_mem_nhds, ← (hf.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr sur)]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨?_, hm⟩
  obtain ⟨U, F, ho, hu, rfl, hc, hj, hk⟩ := h
  refine ⟨U ∩ F ⁻¹' V, f ∘ F, hc.continuousOn.isOpen_inter_preimage ho hv,
    (fun x hx => ⟨hu hx, hs ⟨x, hx, rfl⟩⟩), (image_comp ..).symm,
    hf.comp_contDiffOn (hc.mono inter_subset_left), hi.comp (hj.mono inter_subset_left)
      (fun _ hx => hx.2), ?_⟩
  intro x hx
  rw [fderiv_comp _ (hf.differentiable (by simp) _)
    ((hc.contDiffAt (ho.mem_nhds hx.1)).differentiableAt (by simp))]
  exact (hd _ hx.2).comp (hk _ hx.1)

/-! ## The material layer and its support guarantee -/

section

/-- Image of the embedded shell under chart at time 0, followed by
actual flow. -/
def Data.sheet (g : Data) (e : ℝ) (t : ℝ) :=
  flow g.b 0 t '' (g.Y 0 '' Shell.skin g.X e)

section
variable {T m e : ℝ} {g : Data}

theorem motion (hv : CompleteVelocity ∞ g.b univ) (s t : ℝ) :
    flow g.b s t '' g.sheet e s = g.sheet e t := by
  unfold Data.sheet
  have eqn : flow g.b s t ∘ flow g.b 0 s = flow g.b 0 t :=
    funext (hv.flow_comp trivial trivial trivial)
  rw [← image_comp, eqn]

/-- Sheet shape and coverage. -/
theorem geometry (hv : CompleteVelocity ∞ g.b univ) (h : Proper T m e g)
    (hT : 0 < T) (hm : 0 < m) (he : e ∈ Ioc 0 1) (t) :
    IsToroidal (g.sheet e t) ∧
    ∀ x a, a ∈ box (g.X / 32) (e / 4) → g.Y 0 a = flow g.b t 0 x → x ∈ interior (g.sheet e t) := by
  have hX : 0 < g.X := by linarith [h.length]
  have hY : ContDiff ℝ ∞ (g.Y 0) := h.Y.comp (contDiff_const.prodMk contDiff_id)
  have hd (a) (ha : a ∈ deck g.X e) : Bijective (fderiv ℝ (g.Y 0) a) := by
    have h₀ : 0 ∈ lane T := ⟨by norm_num, by linarith⟩
    exact ((fderiv ℝ (g.Y 0) a).toLinearMap.equivOfDetNeZero
      (abs_pos.mp (hm.trans_le (h.good _ h₀ a ha).1))).bijective
  have hs : Shell.skin g.X e ⊆ box (g.X / 2) (e / 16) := by
    intro a ha
    obtain ⟨hb, hc⟩ := Shell.contained hX he ha
    have gap : e / 16 < e / 8 := fraction_lt he.1
    exact ⟨hb.trans_lt (fraction_lt hX), Icc_subset_Ioo gap (by gcongr) hc⟩
  obtain ⟨initial, iy⟩ := toroidal_image (Shell.shape _ hX he) (open_box ..) hs hY
    (h.inj.mono (box_rect ..)) (fun a ha => (hd a (box_rect _ _ ha)).injective)
  let H := hv.homeo (mem_univ 0) (mem_univ t)
  have fwd : ContDiff ℝ ∞ H := hv.flow_contDiff trivial trivial
  have back : ContDiff ℝ ∞ H.symm := hv.flow_contDiff trivial trivial
  obtain ⟨shape, maps⟩ := toroidal_image initial isOpen_univ (subset_univ _) fwd
    H.injective.injOn (fun _ _ => injective_fderiv fwd.contDiffAt back.contDiffAt
      (.of_forall H.symm_apply_apply))
  refine ⟨shape, ?_⟩
  intro x a ha eqn
  have inside := (open_box ..).subset_interior_iff.mpr (Shell.cover hX he) ha
  change g.Y 0 a = H.symm x at eqn
  exact H.apply_symm_apply x ▸ maps (eqn ▸ iy inside)

end

variable [Scale] {T : RepresentativeSequence ℝ} {τ : 𝓡} {C : ℝ} {d : RepresentativeSequence Data}

def sheet (C : ℝ) (d : RepresentativeSequence Data) := fun i => (d i).sheet (scalePower (-C) i)

namespace Atlas
variable (A : Atlas T τ C d)
variable {t : RepresentativeSequence ℝ} {x : RepresentativeSequence R3} {s : 𝓡}
include A

theorem start : 0 ∈ slab τ := slab_contains _ ⟨le_rfl, A.duration.le⟩

theorem e_mem (i) : scalePower (-C) i ∈ Ioc 0 1 :=
  ⟨scalePower_pos .., by simpa using scalePower_mono (neg_nonpos.mpr A.pos.le) i⟩

variable [KernelTheory]

/-- The trajectory of any ordinary layer point. -/
theorem locate (hs : s ∈ slab τ) (rt : Represents t s)
    (hx : Ev i, x i ∈ sheet C d i (t i)) :
    ∃ z ∈ A.labels, Represents x (A.y s z) := by
  obtain ⟨x₀, hx₀⟩ := holds_exists.mp hx
  obtain ⟨hx₀, he⟩ := holds_and.mp hx₀
  obtain ⟨a, ha⟩ := holds_exists.mp hx₀
  obtain ⟨ha, he₀⟩ := holds_and.mp ha
  have hrect : Ev i, a i ∈ rect ((d i).X / 4) (scalePower (-C) i / 8) := by
    filter_upwards [ha, A.proper] with i hi hp
    exact Shell.contained (by linarith [hp.length]) (A.e_mem i) hi
  obtain ⟨z, hz, rz⟩ := capture_rect (divN A.repX 4) (divN (represents_cpowN (-C)) 8) hrect
  have hl : z ∈ A.labels :=
    cbox_sub (fraction_lt A.X_pos) (fraction_lt (cpowN_pos _)) hz
  have r₀ := ((A.tracks.slice A.start Represents.zero).repOn hl rz).congr he₀
  exact ⟨z, hl, (A.transport A.start hs hl Represents.zero rt r₀).1.congr he⟩

theorem particles {t' : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Icc 0 (T i)) (ht' : Ev i, t' i ∈ Icc 0 (T i))
    (hx : Ev i, x i ∈ sheet C d i (t i)) (k : ℕ) :
    (fun i => iteratedFDeriv ℝ k (flow (d i).b (t i) (t' i))
      (x i)) ≼ scalePower (C - -15 * C * k) := by
  obtain ⟨_, hs, rt⟩ := A.capture ht
  obtain ⟨_, hs', rt'⟩ := A.capture ht'
  obtain ⟨_, hz, rx⟩ := A.locate hs rt hx
  exact (A.transport hs hs' hz rt rt' rx).2 k

theorem extent (R : ℝ) (hr : C < R) :
    Ev i, ∀ t ∈ Icc 0 (T i), ∀ x ∈ sheet C d i t, ‖x‖ ∈ Ioc (1 / 2) (scalePower R i) := by
  refine holds_all.mpr fun t => holds_imp.mpr fun ht => holds_all.mpr fun x =>
    holds_imp.mpr fun hx => ?_
  obtain ⟨s, hs, rt⟩ := A.capture ht
  obtain ⟨z, hz, rx⟩ := A.locate hs rt hx
  have hu := rx.eventually_lt ((A.jet hs hz).norm.trans_lt (Real.exp_lt_exp.mpr hr))
  obtain ⟨a, ra⟩ := exists_represents z
  have ry := (A.tracks.slice hs rt).repOn hz ra
  have lower := (divN (Represents.ofNat 2) 3).le ry.cmag (by
    filter_upwards [A.proper, narrower.mem A.time rt hs, in_deck A.repX ra hz] with i h ht ha
    exact (h.good _ ht _ ha).2)
  have hl := (divN Represents.one 2).lt rx.cmag (lt_of_lt_of_le (by norm_num) lower)
  filter_upwards [hu, hl] with i hi h
  exact ⟨h, hi.le⟩

/-- Exact coverage at any point of the support. -/
theorem interior_at_front (ht : Ev i, t i ∈ Icc 0 (T i))
    (hf : Ev i, (t i, x i) ∈ (d i).front) :
    Ev i, x i ∈ interior (sheet C d i (t i)) := by
  -- Represent the point by a Col trajectory with label in the strict core.
  obtain ⟨p, a, -, ha, eqn, err⟩ := A.near (p := fun i => (t i, x i)) hf
  obtain ⟨z, hz, rz⟩ := capture_rect (divN A.repX 50) (divN (represents_cpowN (-C)) 2) ha
  have hl : z ∈ A.labels := cbox_sub (fraction_lt A.X_pos)
    (fraction_lt (cpowN_pos _)) hz
  obtain ⟨s, hs, rt⟩ := A.capture ht
  have rs : Represents (fun i => (p i).1) s := by
    apply rt.congr_rapid
    rw [← neg_sub]
    exact (err.mono (holds_of_all fun _ => norm_fst_le _)).neg
  have rp := ((A.tracks.slice hs rs).repOn hl rz).congr eqn
  have rx : Represents x (A.y s z) := (show Represents (fun i => (t i, x i)) (s, A.y s z) from
    (rs.prod rp).congr_rapid err).snd
  -- Track backwards; then lift the label to hit the backward point *exactly*.
  have rx₀ := (A.transport hs A.start hl rt Represents.zero rx).1
  have hsur : Surjective (fderivWithin 𝓡 (A.y 0) A.labels z) := by
    rw [fderivWithin_of_isOpen A.open_labels hl]
    exact (A.bijective A.start hl).surjective
  obtain ⟨b, rb, eqb⟩ := (A.tracks.slice A.start Represents.zero).surj_reps hl
    (A.open_labels.uniqueDiffOn _ hl) hsur rx₀
  have hin := in_box (divN A.repX 32) (divN (represents_cpowN (-C)) 4) rb
    (cbox_sub (fraction_lt A.X_pos) (fraction_lt (cpowN_pos _)) hz)
  filter_upwards [eqb, hin, A.proper, A.sound, A.time_pos] with i eqi hbi hi hv ht
  exact (geometry hv.vc hi ht (scalePower_pos ..) (A.e_mem i) _).2 _ _ hbi eqi

theorem layer : Ev i, Layer (Icc 0 (T i)) (d i).b (d i).f (sheet C d i) := by
  have hinside : Ev i, ∀ v ∈ Icc 0 (T i), ∀ y,
      (v, y) ∈ (d i).front → y ∈ interior (sheet C d i v) := by
    nonstandard
    intro v hv y hy
    exact A.interior_at_front hv hy
  filter_upwards [hinside, A.proper, A.sound, A.time_pos] with i hi hp hv ht
  have shape v := (geometry hv.vc hp ht (scalePower_pos ..) (A.e_mem i) v).1
  exact {
    compact := fun _ _ => toroidal_compact (shape _)
    shape := fun _ _ => shape _
    motion := fun _ _ _ _ => motion hv.vc _ _
    vort := fun _ h _ hx => hi _ h _ (by_contra fun hn => hx (hv.off_front hn).2)
    force := fun _ h _ hx => hi _ h _ (by_contra fun hn => hx (hv.off_front hn).1) }

end Atlas

end

/-!
## Extraction to ordinary fields
-/

/-- Extraction cost exponent for ordinary jet degree k. -/
@[expose] public def price (C : ℝ) (k : ℕ) := 10 * C + 15 * C * k

/-- Extract ordinary smooth flows from arbitrarily large truncations,
preserving the readings. -/
public theorem extract [KernelTheory] [NearlyInternal.ColKernelTheory]
    [Scale] {T : RepresentativeSequence ℝ} {τ : 𝓡} {C : ℝ}
    {ι : Type} [Countable ι] {index : ι → Fin 3} {word : ι → List (Fin 3)} {p : ι → 𝓡 → 𝓡}
    (hT : Represents T τ) (hτ : 0 < τ) (hC : 0 < C)
    (freq : ∃ᶠ R in atTop, ∃ S : Stage τ C R, Reads τ S.u index word p) :
    ∃ r : Raw (price C) T τ, Reads τ r.u index word p := by
  unfold price
  obtain ⟨d, h, read⟩ := Diagonal.diagonal hT hτ hC freq
  obtain ⟨A⟩ := h.atlas
  refine ⟨{
    U := fun i => (d i).U
    b := fun i => (d i).b
    P := fun i => (d i).P
    f := fun i => (d i).f
    S := sheet C d
    u := fun s z => (A.u s (CEu.ofVc z)).toVc
    solution := h.sound.mono fun _ hs => hs.solution _
    decays := h.sound.mono fun _ hs => hs.decays _
    layer := A.layer
    radius := A.extent _ (by push_cast; linarith)
    origin := h.U.mono_scalePower (by push_cast; linarith)
    cost := ?_
    force := fun k _ x ht => h.force A.solution k x ht
    particles := fun k _ _ _ hs ht hx => (A.particles hs ht hx k).mono_scalePower (by linarith)
    rep := SMRepOn.euclidean_joint.mp A.solution.b
  }, read _ A.solution.w⟩
  intro k t x ht
  obtain ⟨_, hs, rt⟩ := A.capture ht
  exact (h.cost (narrower.mem hT rt hs) x k).mono_scalePower (by nlinarith)

end HarmonicTransfer.Endpoint

end

end OAI.MathematicalPhysics.NavierStokes
