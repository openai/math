module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Diamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Early
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reading the common end in the literal cylinder coordinates

Consequences of `Diamond.Record`. Cf. the convention at spatial
infinity of PRS VI.A.1: the exact static solution in specified
coordinates (V.A.2) on a uniform end. Indeed in the closed cylinder
gauge (`Enclosure`), the claim can be read off from the end calibration,
the chain of chart changes leading to isotropic coordinates, and
`Static.InteriorFacts`. We make this direct in `Diamond.Record.exact_end`:

* mass-one Schwarzschild in the literal V.A.2 end coordinates;
* marking on Scri there given by the cylinder retarded time and
  angles; scale ratio from the cylinder gauge to the Bondi gauge
  exactly as in V.G.1.

For the transport equation of the marking see `Marked.transport`; for
the shear and news see `Marked`.

As in `Enclosure`, the V.A.2 formula on either half uses *outward*
orientation (past half time-reversed); equivalently, signed through
the diamond by the odd symmetry of the time formula and Schwarzschild
time-reflection. So we test the physical metric pulled to the outward
coordinates (via `orient`). This includes points on `S=0`,
where `T` and Killing time both vanish.

We also translate the regular diamond endpoint conclusion to the
closed cylinder coordinates; see `Diamond.Record.endpoint`.
And we record the critical zero and vertex Hessian identities in the
cylinder coordinates; see `Gauge.Enclosure.vertex_hessian`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open scoped RealArith

open Filter Set ADS Gauge
open scoped Topology ContDiff Matrix.Norms.Elementwise

local notation "π" => Real.pi

namespace Magnify
open SmoothBranching.Extensions

@[expose] public section

/-! ### Formulae of PRS V.A.2

In outward cylinder coordinates `q` with time coordinate `q 0`.
Use `r` (here called `areal`) for the areal radius, `T` for the
Minkowski time. Use `r⋆` normalized as `Static.Raw.star`; `c₊=c₋=0`.
-/

abbrev ρ (q : V 4) : ℝ := rad (sp q)

def retarded (q : V 4) : ℝ := Real.tan ((q 0 - ρ q) / 2)

def advanced (q : V 4) : ℝ := Real.tan ((q 0 + ρ q) / 2)

def areal (q : V 4) : ℝ := (advanced q - retarded q) / 2

def T (q : V 4) : ℝ := (advanced q + retarded q) / 2

def killing (q : V 4) : ℝ :=
  let r := areal q
  let ℓ := Static.Raw.star 1 r - r
  T q - flatCut (T q / r) * ℓ + flatCut (-T q / r) * ℓ

def toIso (q : V 4) : V 4 :=
  tx (killing q) (Static.isoRadius 1 (areal q) • dir (sp q))

/-- The metric in the interior. -/
structure Exact (q : V 4) (physical : Mat 4 4) : Prop where
  outer : 2 < areal q
  smooth : ContDiffAt ℝ ∞ toIso q
  det : (jacmat toIso q).det ≠ 0
  static : physical = Coord.pullback toIso (Static.iso 1) q

/-- The marking on the face, including the scale.
`u = u₀`, direction the obvious one; `c_B·sin ρ = 1` for `c_B`
the Bondi factor relative to the cylinder weight. Indeed
`weight·r = sin ρ`, so the Bondi weight starts as `1/r` on Scri
(ratio sense). Here `h` is cylinder weight relative to wing weight. -/
structure Labelled (q : V 4) (B : Box) (p : V 4) (h : ℝ) : Prop where
  cut : B.cut (retarded q) (dir (sp q)) = p
  scale : B.scale (retarded q) (dir (sp q)) / h = (Real.sin (ρ q))⁻¹

end

open CapWing Cabinet
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {q : V 4}

lemma cos_pair (h : q ∈ half) (hi : q 0 + ρ q < π) :
    0 < Real.cos ((q 0 + ρ q) / 2) ∧ 0 < Real.cos ((q 0 - ρ q) / 2) := by
  have hp : 0 ≤ ρ q := rad_nonneg _
  constructor <;> apply Real.cos_pos_of_mem_Ioo <;> constructor <;>
    rarith [h.1, hp, hi]

lemma weight_pos (h : q ∈ half) (hi : q 0 + ρ q < π) : 0 < weight q := by
  rw [weight, Real.cos_add_cos]
  exact mul_pos (mul_pos (by norm_num) (cos_pair h hi).1) (cos_pair h hi).2

lemma weight_zero (he : q 0 + ρ q = π) : weight q = 0 := by
  rw [weight, Real.cos_add_cos, he, Real.cos_pi_div_two, mul_zero, zero_mul]

public lemma weight_areal (h : q ∈ half) (hi : q 0 + ρ q < π) :
    weight q * areal q = Real.sin (ρ q) := by
  obtain ⟨ha, hb⟩ := cos_pair h hi
  conv_rhs =>
    rw [show ρ q = (q 0 + ρ q) / 2 - (q 0 - ρ q) / 2 by rarith, Real.sin_sub]
  change (Real.cos (q 0) + Real.cos (ρ q)) * _ = _
  rw [Real.cos_add_cos, areal, advanced, retarded, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp

lemma smooth (h : q ∈ half) (hi : q 0 + ρ q < π) (hn : sp q ≠ 0)
    (ho : 2 < areal q) :
    ContDiffAt ℝ ∞ toIso q := by
  have hρ : ContDiffAt ℝ ∞ ρ q := (contDiffAt_rad hn).comp q contDiff_sp.contDiffAt
  have ha : ContDiffAt ℝ ∞ advanced q := (Real.contDiffAt_tan.mpr
    (cos_pair h hi).1.ne').comp q ((t_cd.contDiffAt.add hρ).div_const _)
  have hb : ContDiffAt ℝ ∞ retarded q := (Real.contDiffAt_tan.mpr
    (cos_pair h hi).2.ne').comp q ((t_cd.contDiffAt.sub hρ).div_const _)
  have ht : ContDiffAt ℝ ∞ T q := (ha.add hb).div_const _
  have hr : ContDiffAt ℝ ∞ areal q := (ha.sub hb).div_const _
  have hχ : ContDiff ℝ ∞ flatCut := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl : ContDiffAt ℝ ∞ (fun z => Static.Raw.star 1 (areal z) - areal z) q :=
    ((hr.add (contDiffAt_const.mul
      ((hr.sub contDiffAt_const).log (show areal q - 2 * 1 ≠ 0 by rarith [ho])))).add
      contDiffAt_const).sub hr
  have hp : 0 < areal q := by rarith [ho]
  have hk : ContDiffAt ℝ ∞ killing q :=
    (ht.sub ((hχ.contDiffAt.comp q (ht.div hr hp.ne')).mul hl)).add
      ((hχ.contDiffAt.comp q (ht.neg.div hr hp.ne')).mul hl)
  have hne : 1 - 2 * 1 / areal q ≠ 0 :=
    (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by rarith [ho]))).ne'
  have hs : ContDiffAt ℝ ∞ (fun z => Static.isoRadius 1 (areal z)) q :=
    hr.mul (((contDiffAt_const.add ((contDiffAt_const.sub
      (contDiffAt_const.div hr hp.ne')).sqrt hne)).div_const _).pow 2)
  exact hk.tx (hs.smul ((contDiffAt_dir hn).comp q contDiff_sp.contDiffAt))

/-! ### Looking from the cylinder chart into the wing -/

/-- At a point in the end, fix the transition map `I` and a factor `c`
(cylinder weight relative to wing scale), both in outward coordinates.
No family dependence needed here. -/
structure View (w : CapWing) (R : ℝ) (I : V 4 → V 4) (c : V 4 → ℝ) (q : V 4) : Prop where
  sound : w.Sound R
  side : q ∈ half
  far : 0 < ρ q
  tail : I q ∈ wedge R
  endChart : EndChart R (I q) q
  cd : ContDiffAt ℝ ∞ I q
  det : (jacmat I q).det ≠ 0
  pos : 0 < c q
  cont : ContinuousAt c q
  scale : weight q = c q * w.c.Ω (I q)

variable {w : CapWing} {R : ℝ} {I : V 4 → V 4} {c : V 4 → ℝ}
namespace View

lemma bulk (v : View w R I c q) (hi : q 0 + ρ q < π) :
    I q ∈ w.bulk R :=
  ⟨Or.inr v.tail, (mul_pos_iff_of_pos_left v.pos).mp (v.scale ▸ weight_pos v.side hi)⟩

lemma face (v : View w R I c q) (he : q 0 + ρ q = π) :
    I q ∈ w.face R :=
  ⟨Or.inr v.tail,
    (mul_eq_zero.mp (v.scale.symm.trans (weight_zero he))).resolve_left v.pos.ne'⟩

variable [Static.API] [Quiet.EdgeAPI]

lemma clear (v : View w R I c q) (hi : q 0 + ρ q < π) :
    Clear R (I q) :=
  bulk_clear v.sound (v.bulk hi) v.tail

lemma iso (v : View w R I c q) (hi : q 0 + ρ q < π) :
    areal q = Static.r 1 (Static.bend 1 R (I q)) ∧
    toIso q = isoChart R (I q) := by
  have he := v.endChart.2
  rw [ite_eq_right (v.clear hi).pos.ne'] at he
  obtain ⟨t, ht, ha, hb⟩ := he
  let e := Static.bend 1 R (I q)
  have ha' : advanced q = t + Static.r 1 e := by
    rw [advanced, ha, mul_div_cancel_left₀ _ (by norm_num), Real.tan_arctan]
  have hb' : retarded q = t - Static.r 1 e := by
    rw [retarded, hb, mul_div_cancel_left₀ _ (by norm_num), Real.tan_arctan]
  have hr : areal q = Static.r 1 e := by rw [areal]; rarith [ha', hb']
  have ht' : T q = t := by rw [T]; rarith [ha', hb']
  have hk : killing q = Static.Ξ 1 e 0 := by
    simp only [killing, hr, ht', e]
    rarith [ht]
  refine ⟨hr, ?_⟩
  rw [toIso, hr, hk, v.endChart.1]
  simp [isoChart, Static.Ξ, Static.Raw.ang, e]

lemma outer (v : View w R I c q) (hi : q 0 + ρ q < π) : 2 < areal q := by
  rw [(v.iso hi).1]
  have h := v.clear hi
  simpa using (h.zone.interiorFacts h.pos).r_lower

/-- At an interior point, `toIso` and `isoChart ∘ I` agree to first order:
they agree locally in the outward half. -/
lemma interior (v : View w R I c q) (hi : q 0 + ρ q < π)
    (hv : ∀ᶠ z in 𝓝 q, z ∈ half → View w R I c z) :
    Exact q (Coord.pullback I w.c.physical q) := by
  let S : Set (V 4) := {z | 0 ≤ z 0}
  have unique : UniqueDiffWithinAt ℝ S q := by
    have hx : S ∈ 𝓝 (tx 1 0) :=
      t_cd.continuous.continuousAt (le_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    refine uniqueDiffOn_convex ?_ ⟨_, mem_interior_iff_mem_nhds.mpr hx⟩ q v.side.1
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have ev : toIso =ᶠ[𝓝[S] q] isoChart R ∘ I := by
    have hc : Continuous (fun z => z 0 + ρ z) :=
      t_cd.continuous.add (continuous_rad.comp continuous_sp)
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hv, hc.continuousAt.eventually (gt_mem_nhds hi)]
      with z hz (hi : z 0 + ρ z < π) (h : 0 ≤ z 0)
    exact ((hz ⟨h, hi.le, by change ρ z < π; rarith [hi, h]⟩).iso hi).2

  have cd := smooth v.side hi (rad_pos_iff.mp v.far) (v.outer hi)
  have he : toIso q = (isoChart R ∘ I) q := (v.iso hi).2
  have d₁ := v.cd.differentiableAt (by simp)
  have d₂ := (v.clear hi).cd.differentiableAt (by simp)
  have jac := ev.jacmatWithin_eq he
  rw [jacmatWithin_eq_jacmat unique (cd.differentiableAt (by simp)),
    jacmatWithin_eq_jacmat unique (d₂.comp q d₁)] at jac
  refine ⟨v.outer hi, cd, ?_, ?_⟩
  · rw [jac, jacmat_comp d₂ d₁, Matrix.det_mul]
    exact mul_ne_zero (v.clear hi).det v.det
  · have hp := (bulk_iso v.sound (v.bulk hi) v.tail).self_of_nhds
    rw [pull_eq hp, ← Coord.pullback_comp d₂ d₁]
    simp only [Coord.pullback, he, jac]

/-- Wing scale relative to inverse areal radius, with formula through Scri. -/
def ratio (R : ℝ) (p : V 4) : ℝ :=
  let e := Static.bend 1 R p
  Quiet.edgeWeight R (Far.y e) * Static.L 1 e

lemma sin_interior (v : View w R I c q) (hi : q 0 + ρ q < π) :
    c q * ratio R (I q) = Real.sin (ρ q) := by
  have h := v.clear hi
  have hp : 0 < Far.y (Static.bend 1 R (I q)) := by
    rw [y_bend R h.outer]
    exact div_pos h.pos h.outer.rad_pos
  rw [← weight_areal v.side hi, v.scale,
    (v.sound.edge v.tail).self_of_nhds.2, (v.iso hi).1]
  simp only [ratio, Quiet.edge, Quiet.edgeΩ, Static.r]
  field_simp

omit [Static.API] [Quiet.EdgeAPI] in
lemma face_bend (v : View w R I c q) (he : q 0 + ρ q = π) :
    Static.bend 1 R (I q) 0 = 0 := by
  have h := (v.sound.early.mp ⟨v.face he, v.tail.2.1⟩).2
  rw [Static.bend_zero, h, sub_self]

lemma sin_face (v : View w R I c q) (he : q 0 + ρ q = π)
    (hv : ∀ᶠ z in 𝓝 q, z ∈ half → View w R I c z) :
    c q * R = Real.sin (ρ q) := by
  have hz := wedge_zone v.sound.radius v.tail
  have ho := outer_of_le v.sound.radius v.tail.1
  have hc : ContinuousAt (fun z => c z * ratio R (I z)) q := by
    have cy := (Far.contDiffAt_y (k := ∞) hz.sp_ne).continuousAt
    have ce := (Quiet.EdgeAPI.contDiff_edgeWeight R).continuous
    have cb := (Static.API.bend_cd R ho).continuousAt
    have ci := ((ce.continuousAt.comp cy).mul
      hz.zoneFacts.L_smooth.cd.continuousAt).comp cb
    exact v.cont.mul (ci.comp v.cd.continuousAt)
  have hR : ratio R (I q) = R := by
    have h := v.face_bend he
    have ht : Real.smoothTransition (0 - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [ratio, hz.zoneFacts.L_scri h, Quiet.edgeWeight,
      y_bend R ho, h, zero_div, mul_zero, ht, zero_mul, add_zero, div_one, mul_one]

  have hlt : ρ q < π := v.side.2.2
  have ht : (0 : ℝ) < q 0 := by rarith [hlt, he]
  let f (t : ℝ) := tx t (sp q)
  have tf : Tendsto f (𝓝[<] (q 0)) (𝓝 q) := by
    have hc : Continuous f := continuous_id.tx continuous_const
    simpa [f] using ((hc.tendsto (q 0)).mono_left
      (nhdsWithin_le_nhds (s := Iio (q 0))))
  rw [← hR]
  apply tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp tf) tendsto_const_nhds
  filter_upwards [tf.eventually hv, Ioo_mem_nhdsLT ht] with t hv ht
  have hi : f t 0 + ρ (f t) < π := by
    simp only [f, ρ, tx_zero, sp_tx]
    exact (add_lt_add_left ht.2 _).trans_eq he
  have hf : f t ∈ half := ⟨ht.1.le, hi.le, by simpa [f]⟩
  exact ((hv hf).sin_interior hi).trans (by simp [f, ρ])

lemma label (v : View w R I c q) (he : q 0 + ρ q = π)
    (hv : ∀ᶠ z in 𝓝 q, z ∈ half → View w R I c z)
    {B : Box} (hr : R = B.R) (m : Marked B) :
    Labelled q B (I q) (c q) := by
  subst R
  obtain ⟨hs, ht⟩ := v.sound.early.mp ⟨v.face he, v.tail.2.1⟩
  have hu : retarded q = Report.ret (rad (sp (I q))) := by
    have h := v.endChart.2
    rw [ite_eq_left (v.face_bend he)] at h
    rw [retarded, h, mul_div_cancel_left₀ _ (by norm_num), Real.tan_arctan]
    rfl
  have hr : 20000 < 10 * B.R := by rarith [v.sound.radius]
  have hearly : retarded q ≤ B.early :=
    hu.trans_le (Report.ret_anti.antitoneOn hr (hr.trans_le hs) hs)
  have hn : dir (sp q) ≠ 0 := by
    rw [← rad_pos_iff, rad_dir (rad_pos_iff.mp v.far)]
    norm_num
  obtain ⟨y, hys, hyd, hyu, cut, scale⟩ := m.early hearly hn
  have hyr := Report.ret_anti.injOn (hr.trans_le hys) (hr.trans_le hs)
    (hyu.symm.trans hu)
  rw [dir_dir, v.endChart.1] at hyd
  have hy : y = sp (I q) := by rw [← rad_smul_dir y, hyr, ← hyd, rad_smul_dir]
  constructor
  · rw [cut, hy, ← ht, tx_sp]
  · rw [scale, ← v.sin_face he hv, mul_inv, div_eq_inv_mul]

end View

/-! ### Returning to the cylinder fields -/

lemma oriented {b : Bool} {G W : Cartan.Cap} {h : V 4 → ℝ}
    (hw : G.Ω = weight) (di : DifferentiableAt ℝ I q)
    (hh : 0 < h (orient b q))
    (he : CapEq (orient b q) G (W.pull (I ∘ orient b) h)) :
    weight q = h (orient b q) * W.Ω (I q) ∧
    Coord.pullback (orient b) G.physical q = Coord.pullback I W.physical q := by
  obtain ⟨hm, hs, -⟩ := (show ∀ᶠ _ in 𝓝 (orient b q), _ from he).self_of_nhds
  constructor
  · change G.Ω _ = _ * W.Ω (I (orient b (orient b q))) at hs
    rw [hw, orient_twice] at hs
    rw [← hs]
    cases b <;> simp [weight, orient, sign]
  · have hp := phys_eq hm hs
    rw [W.pull_physical _ hh.ne', Coord.pullback_comp
      (by rwa [orient_twice]) (orient_da b _)] at hp
    rw [pull_eq hp, orient_pull_twice]

end Magnify

/-- Transport of the cut label map and factor, in the wing chart.
For the factor `c` relative to that chart: `dc/du = s = - □Ω / 4`;
i.e., `N log c = s`, since the cut velocity is `c⁻¹N`. -/
public lemma Marked.transport {B : Box} (m : Marked B) (u : ℝ) {x : V 3} (hn : x ≠ 0) :
    let p := B.cut u x
    HasDerivAt (fun t => (B.cut t x, B.scale t x))
      ((B.scale u x)⁻¹ • Coord.gradUp B.c.g B.c.Ω p,
        -((B.c.g p)⁻¹ * Coord.hessian B.c.g B.c.Ω p).trace / 4) u := by
  have hg : B.gen.Good := odeC_good _
  exact (hg.sol_flow _ _ _ (m.life u hn)).2.hasDerivAt
    ((hg.isOpen_life _ _).mem_nhds (m.life u hn))

namespace Diamond.Record

open Magnify Cabinet

variable {X : Type} [TopologicalSpace X] {C : Cor.Canvas} {D : Diamond X}
variable {G : X → Cartan.Cap} {F : V 4 → V 4} {I : Bool → X → V 4 → V 4}

/-- Given *any* closed cylinder gauge as in `d.closed`: uniform end,
with metric and marking directly in V.A.2 coordinates.
`h` as in `Enclosure.conformal`. -/
public theorem exact_end [Static.API] [Quiet.EdgeAPI] (d : D.Record C)
    (e : Enclosure D.R D.regular D.g D.cap D.psi G F I) :
    ∃ ε ∈ Ioc (0 : ℝ) π, ∀ b x, ∃ h : V 4 → ℝ,
      (∀ q ∈ half, q ≠ 0 ∨ x ∈ D.regular →
        0 < h (orient b q) ∧ ContDiffAt ℝ ∞ h (orient b q) ∧
        CapEq (orient b q) (G x) ((D.cap b x).c.pull (I b x ∘ orient b) h)) ∧
      ∀ q ∈ half, π - ε < ρ q →
        (q 0 + ρ q < π → Exact q (Coord.pullback (orient b) (G x).physical q)) ∧
        (q 0 + ρ q = π → Labelled q (D.box b x) (I b x q) (h (orient b q))) := by
  obtain ⟨u, hu, tail⟩ := e.tail
  let ε := min u π
  have hε : ε ∈ Ioc (0 : ℝ) π := ⟨lt_min hu Real.pi_pos, min_le_right ..⟩
  refine ⟨ε, hε, fun b x => ?_⟩
  obtain ⟨h, trans⟩ := e.conformal b x
  have at_end q (hq : q ∈ half) (hend : π - ε < ρ q) :
      View (D.cap b x) D.R (I b x) (h ∘ orient b) q ∧
      Coord.pullback (orient b) (G x).physical q =
        Coord.pullback (I b x) (D.cap b x).c.physical q := by
    have hf := (sub_nonneg.mpr hε.2).trans_lt hend
    have hn : q ≠ 0 := by rintro rfl; simp [ρ] at hf
    have hend' : π - u < ρ q := by rarith [hend, show ε ≤ u from min_le_left ..]
    obtain ⟨ht, he, -⟩ := tail q hq hend' b x
    obtain ⟨hpos, hcd, hc⟩ := trans q hq (Or.inl hn)
    have hd := (e.smooth b x q hq).cd
    obtain ⟨hw, hm⟩ := oriented (e.scale x) (hd.differentiableAt (by simp)) hpos hc
    exact ⟨⟨d.sound b x, hq, hf, ht, he, hd, e.det b x q hq, hpos,
      hcd.continuousAt.comp (orient_cd b).continuous.continuousAt, hw⟩, hm⟩

  refine ⟨h, trans, fun q hq hend => ?_⟩
  obtain ⟨v, hm⟩ := at_end q hq hend
  have hv : ∀ᶠ z in 𝓝 q, z ∈ half → View (D.cap b x) D.R (I b x) (h ∘ orient b) z := by
    have hr : Continuous ρ := continuous_rad.comp continuous_sp
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hend)]
      with z he hz using (at_end z hz he).1
  rw [hm]
  exact ⟨fun hi => v.interior hi hv, fun he => v.label he hv rfl (d.marked b x)⟩

/-- Regular diamonds: inextendible causal curves have endpoints on
the respective closed faces (vertex allowed), never spatial infinity.
Cf. PRS V.F.1, as used. -/
public theorem endpoint (d : D.Record C)
    (e : Enclosure D.R D.regular D.g D.cap D.psi G F I)
    (b : Bool) {x} (hx : x ∈ D.regular)
    {l} (hl : (Lor.ofSlice (D.g x)).Line univ l) :
    ∃ q ∈ half, q 0 + ρ q = π ∧
      Tendsto (F ∘ l) (if b then atTop else atBot) (𝓝 (orient b q)) := by
  obtain ⟨late, p, hp, tends⟩ := (d.arrives b x hx).endpt l hl
  obtain ⟨q, hq, rfl⟩ := (e.bij b x).surjOn hp.1
  refine ⟨q, hq, ?_, ?_⟩
  · obtain ⟨_, trans⟩ := e.conformal b x
    obtain ⟨hpos, -, hc⟩ := trans _ hq (Or.inr hx)
    have hw := (oriented (e.scale x)
      ((e.smooth b x q hq).cd.differentiableAt (by simp)) hpos hc).1
    rw [hp.2, mul_zero] at hw
    exact hq.2.1.eq_or_lt.resolve_right (fun hi => (weight_pos hq hi).ne' hw)
  · obtain ⟨L, smooth, inv⟩ := e.reverse b
    have th := (smooth x _ hp.1).cd.continuousAt.tendsto.comp tends
    rw [inv x q hq] at th
    apply Tendsto.congr' _ ((orient_cd b).continuous.continuousAt.tendsto.comp th)
    filter_upwards [late] with t ht
    have maps (z : V 4) (hz : 0 < z 0) : F z ∈ half := by
      obtain ⟨τ, hτ, hp⟩ := e.chart.time
      have he : τ 0 = 0 := by simpa [e.chart.near.self_of_nhds] using (hτ 0).symm
      have hs : 0 < F z 0 := by
        rw [hτ, ← he]
        exact strictMono_of_deriv_pos hp hz
      have h : |F z 0| + ρ (F z) < π := e.chart.bij.mapsTo (mem_univ z)
      rw [abs_of_pos hs] at h
      exact ⟨hs.le, h.le, by change ρ (F z) < π; rarith [h, hs]⟩
    simp only [Function.comp_apply]
    rw [e.compatible b x _ ht.le, inv x _ (maps _ ht), e.chart.orient, orient_twice]

end Diamond.Record
end

namespace Gauge

open Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

private lemma scale_critical {x : V 4} {f h w : V 4 → ℝ}
    (hw : w =ᶠ[𝓝 x] h * f) (hh : ContDiffAt ℝ 2 h x)
    (hf : ContDiffAt ℝ 2 f x) (h0 : f x = 0) (hd : fderiv ℝ f x = 0) :
    fderiv ℝ w x = 0 ∧
    fderiv ℝ (fderiv ℝ w) x = h x • fderiv ℝ (fderiv ℝ f) x := by
  have ne : (2 : ℕ∞ω) ≠ 0 := by decide
  have H : fderiv ℝ w =ᶠ[𝓝 x] h • fderiv ℝ f + f • fderiv ℝ h := by
    refine (hw.fderiv (𝕜 := ℝ)).trans ?_
    filter_upwards [hh.eventually (by decide), hf.eventually (by decide)] with _ a b
    exact fderiv_mul (a.differentiableAt ne) (b.differentiableAt ne)
  have dh := hh.differentiableAt ne
  have df := hf.differentiableAt ne
  have dh' := (hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have df' := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ⟨by simpa [h0, hd] using H.eq_of_nhds, ?_⟩
  rw [H.fderiv_eq, fderiv_add (dh.smul df') (df.smul dh'),
    fderiv_smul dh df', fderiv_smul df dh', h0, hd]
  ext
  simp

/-- Vertex identities in cylinder gauge, by chart change from `PastShape`. -/
public theorem Enclosure.vertex_hessian
    {X : Type} [TopologicalSpace X] {R : ℝ} {reg : Set X}
    {g cap psi D F I} (e : Enclosure R reg g cap psi D F I)
    {b x} (sound : (cap b x).Sound R) :
    let q := orient b Gauge.tip
    fderiv ℝ weight q = 0 ∧
    ∃ s : ℝ, s < 0 ∧ Coord.hessian (D x).g weight q = s • (D x).g q := by
  intro q
  let w := cap b x
  let Y := I b x ∘ orient b
  have hb : orient b q = Gauge.tip := Cabinet.orient_twice ..
  have hv : Y q = w.v := by rw [show Y q = I b x (orient b q) from rfl, hb, e.tip]
  have mem : Gauge.tip ∈ half := by simp [Gauge.tip, half, Real.pi_pos, Real.pi_pos.le]
  have ne : Gauge.tip ≠ 0 := fun h => Real.pi_pos.ne' (by simpa [Gauge.tip] using congrFun h 0)
  obtain ⟨h, pull⟩ := e.conformal b x
  obtain ⟨pos, ch, eq⟩ := pull _ mem (Or.inl ne)
  have eqg : (D x).g q = h q ^ 2 • Coord.pullback Y w.c.g q := eq.self_of_nhds.1
  have eqw : weight =ᶠ[𝓝 q] h * (w.c.Ω ∘ Y) := by
    rw [← e.scale x]
    exact eq.mono fun _ t => t.2.1
  have two : (2 : ℕ∞ω) ≤ ∞ := by decide
  have cY : ContDiffAt ℝ 2 Y q :=
    ((hb.symm ▸ (e.smooth b x _ mem).cd).comp q (Cabinet.orient_cd b).contDiffAt).of_le two
  have cy : ContDiffAt ℝ 2 w.c.Ω (Y q) := by
    have vn : w.v ≠ 0 := fun e => sound.shape.time_pos.ne' (congrFun e 0)
    rw [hv]
    exact (sound.vacuum (Or.inl sound.shape.vertex) vn).self_of_nhds.cd_Ω.of_le two
  have crit : fderiv ℝ w.c.Ω (Y q) = 0 := by rw [hv]; exact sound.shape.crit
  have cw := ((ch.of_le two).mul (cy.comp q cY)).congr_of_eventuallyEq eqw
  obtain ⟨d, dd⟩ := scale_critical eqw (ch.of_le two) (cy.comp q cY)
    (by rw [Function.comp_apply, hv]; exact sound.shape.Ω_zero)
    (by rw [fderiv_comp q (cy.differentiableAt (by decide))
      (cY.differentiableAt (by decide)), crit]; rfl)
  obtain ⟨a, ha, hess⟩ : ∃ a : ℝ, a < 0 ∧ Coord.hessian w.c.g w.c.Ω (Y q) = a • w.c.g (Y q) := by
    rw [hv]
    exact sound.shape.hess
  refine ⟨d, a / h q, div_neg_of_neg_of_pos ha pos, bil_ext fun u v => ?_⟩
  rw [Coord.bil_hessian cw, d, dd, smul_bil, eqg, smul_bil, Coord.pullback, bil_pull,
    jacmat_mulVec, jacmat_mulVec]
  have hbil := Coord.bil_hessian (g := w.c.g) cy (fderiv ℝ Y q u) (fderiv ℝ Y q v)
  rw [hess, smul_bil, crit, zero_apply, sub_zero] at hbil
  simp only [smul_apply, zero_apply, sub_zero, smul_eq_mul]
  rw [fderiv_fderiv_comp cy cY, crit, zero_apply, zero_add, ← hbil]
  have : 0 < h q := pos
  field_simp

end Gauge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
