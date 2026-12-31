module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quadratic.LaplacianAndCurlIdentities
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.TwoCutoffKernelEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Flight
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.Analysis.VectorCalculus.Complex
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates

/-! # The straight-column parametrix in cell coordinates

For a localized impulse we form a vector potential on each slice
using the Green window. In the model frame, the negative
scaled Laplacian almost gives the impulse (mixed by that frame).
This remains true in the exact frame when deep. More generally we
weight by κ: then at every depth we can use the **same**
parametrix, with small residual even in jet control. Later we will
apply the Leray projector to this residual.

All fields are compact, with parametrix support still in a narrow
vertical span; this allows using the calculation in parallel.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Quad
open Lens Quadratic
open Quadratic.Column (Nearby covector dirs rot pulled)
open scoped FastVector StrokePay PocketPay

/-- Vector potential profile on a cell. -/
def plate (p : Cell) (c : R3) (q : Depth) (F : Motion) (t : ℝ) (I : R3 → R3) :=
  Column.phi (panel p c q F t) (fine p) (wide p) I

def defect (M : R3 → Mat 3 3) (I u : R3 → R3) :=
  covector M I + Column.lap (dirs M) u

lemma plate_echo (p c q F t I x) :
    plate p c q F t I x =
      let r := face p c q F t x
      let K := r.green (fine p) (wide p)
      r.mix (echo K I 0 x) (echo K I 1 x) := rfl

lemma dirs_model (p c q F t) :
    dirs (modelFrame p c q F t) = Column.flat (panel p c q F t) :=
  funext fun _ => funext fun x => (project_face p c q F t x _).symm

namespace Photo

variable {p : Cell} {R : ℝ} {c x : R3} {q : Depth} {F : Motion} {t : ℝ}
  {I : R3 → R3} (h : Photo p R q F t)
include h

lemma smooth_plate (hI : Drum p I) (c) :
    ContDiff ℝ ∞ (plate p c q F t I) := by
  have hs := smooth_face p c q F t
  have hk := hI.smooth_echo hs (fun _ => h.panel_pos ..)
  have hs' := ((hk 0).smul hs.fst).add ((hk 1).smul hs.snd)
  exact hs'

variable [Cash p]

lemma plate_support (hc : Site R c) (hI : Drum p I) :
    tsupport (plate p c q F t I) ⊆ band p :=
  closure_minimal (fun x hx => by
    by_contra ho
    have hr : |x 2| ≤ rim p → (face p c q F t x).Fit (cap p) :=
      fun _ => h.panel_fit hc (by pay)
    exact hx (by simp only [plate_echo, hI.echo_far hr ho, Pair.mix, zero_smul, add_zero])) (closed_band p)

lemma defect_support (hc : Site R c) (hI : Drum p I) (M) :
    tsupport (defect M I (plate p c q F t I)) ⊆ band p :=
  closure_minimal (fun x hx => by
    by_contra ho
    have hi : I x = 0 := by
      by_contra hn
      exact ho (band_inner (hI.support (subset_tsupport I hn)))
    have hz := notMem_tsupport_iff_eventuallyEq.mp
      (show x ∉ tsupport (plate p c q F t I) from fun hx => ho (h.plate_support hc hI hx))
    exact hx (by simp [defect, covector, Column.lap_zero hz, hi])) (closed_band p)

private lemma jet_plate (hc : Site R c) (hI : Drum p I) (hx : ‖x‖ ≤ p.E ^ 99) :
    JetBoundAt 6 1 (scale p) (plate p c q F t I) x (cap p ^ 11) := by
  have hl := h.face_jet hc (by pay : ‖x‖ ≤ p.E ^ 100)
  have hl' := hl.shrink (by pay [] : scale p ≤ res p)
  have hk (i) := hI.jet_echo (smooth_face p c q F t)
    (fun _ => h.panel_pos ..) i hl (h.face_fit hc (by pay))
  have hm := ((hk 0).smul hl'.fst).add ((hk 1).smul hl'.snd)
  exact hm.weaken (by pay [])

/-- In the model directions the negative Laplacian is a horizontal
mollification of the impulse, minus a wide mollification. -/
private lemma lap_plate (hI : Drum p I) (c x) :
    -(Column.lap (dirs (modelFrame p c q F t)) (plate p c q F t I) x) =
      let r := face p c q F t x
      let K := r.bump (fine p) - r.bump (wide p)
      r.mix (echo K I 0 x) (echo K I 1 x) := by
  rw [dirs_model]
  have hl := Column.lap_phi (smooth_panel p c q F t) (h.panel_pos c)
    (by pay [] : 0 < fine p) (by pay [] : fine p ≤ wide p)
    hI.smooth (h.smooth_plate hI c) (x 2) (hor x)
  rw [pt_hor] at hl
  exact hl

private lemma model_error (hc : Site R c) (hI : Drum p I) (hx : ‖x‖ ≤ p.E ^ 99) :
    ‖defect (modelFrame p c q F t) I (plate p c q F t I) x‖ ≤ p.E ^ (-14.5 : ℝ) := by
  rw [defect, Pi.add_apply, ← sub_neg_eq_add, norm_sub_rev, h.lap_plate hI,
    covector, ← mix_face]
  dsimp only [Pair.mix]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul]
  have hf := h.face_fit hc (by pay : ‖x‖ ≤ p.E ^ 100)
  pay [hI.echo_mollifier hf 0 x, hI.echo_mollifier hf 1 x, hf.size,
    norm_fst_le (face p c q F t x), norm_snd_le (face p c q F t x)]

/-- Relative error allowance; can be large when κ is tiny. -/
private abbrev slack (p : Cell) (q : Depth) := p.E ^ (-50 : ℝ) / κ p q

private lemma true_jet (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 99) :
    JetBoundAt 6 1 (scale p) (exactFrame p c q F t) x (cap p) :=
  (h.exact_jet hc (by pay)).shrink (by pay)

private lemma paired (hc : Site R c) (hx : ‖x‖ ≤ p.E ^ 99) :
    Nearby (slack p q) 3 (scale p) x (exactFrame p c q F t)
      (modelFrame p c q F t) (cap p) := by
  have l := (h.true_jet hc hx).order (by decide : 3 ≤ 6)
  have r := ((h.model_jet hc (by pay : ‖x‖ ≤ p.E ^ 100)).shrink
    (by pay : scale p ≤ res p)).order (by decide : 3 ≤ 6)
  refine ⟨l, r, ?_, by pay [h.coupling]⟩
  by_cases hd : deep p q
  · exact ((h.error hd hc hx).shrink (by pay)).weaken (by pay [h.coupling])
  · exact (l.sub r).weaken (by pay [h.coupling, h.shallow hd])

private lemma defect_local (hc : Site R c) (hI : Drum p I) (hx : ‖x‖ ≤ p.E ^ 99) :
    let d := κ p q • defect (exactFrame p c q F t) I (plate p c q F t I)
    JetBoundAt 4 1 (scale p) d x (p.E ^ (-2 : ℝ)) ∧ ‖d x‖ ≤ p.E ^ (-17 : ℝ) := by
  have M := h.true_jet hc hx
  have u := h.jet_plate hc hI hx
  have i := (hI.jet x (mem_univ _)).shrink (by pay : scale p ≤ 1)
  constructor
  · -- Crude jet
    have hn := Nearby.refl M le_rfl
    have j := hn.covec (Nearby.refl i le_rfl)
    have k := hn.laplacian (k := 4) (Nearby.refl u le_rfl) (by pay)
    have hj := (j.left.order (by decide : 4 ≤ 6)).add k.left
    exact (hj.const_smul (κ p q)).weaken (by push_cast; pay [h.coupling])
  · -- Value bound via model
    have hn := h.paired hc hx
    have j := hn.covec (Nearby.refl (i.order (by decide)) hn.nonneg)
    have k := hn.laplacian (k := 1)
      (Nearby.refl (u.order (by decide)) hn.nonneg) (by pay)
    let d := fun M => defect M I (plate p c q F t I) x
    have he : ‖d (exactFrame p c q F t) - d (modelFrame p c q F t)‖ ≤
        slack p q * p.E := by
      dsimp only [d, defect, Pi.add_apply]
      rw [add_sub_add_comm]
      exact (norm_add_le ..).trans ((add_le_add j.err.norm_le k.err.norm_le).trans
        (by push_cast; pay [h.coupling]))
    have hm : ‖d (modelFrame p c q F t)‖ ≤ p.E ^ (-14.5 : ℝ) := h.model_error hc hI hx
    change ‖κ p q • d _‖ ≤ _
    pay [he, hm, h.coupling, norm_le_norm_sub_add (d (exactFrame p c q F t))
      (d (modelFrame p c q F t))]

/-- Weighted residual estimate for the compact parametrix,
uniform in depth. The true frame's covector is closely approximated by
minus the true Laplacian, even in two derivatives. -/
lemma weighted_defect (hc : Site R c) (hI : Drum p I) :
    JetBoundOn 2 1 (scale p)
      (κ p q • defect (exactFrame p c q F t) I (plate p c q F t I))
      univ (p.E ^ (-9 : ℝ)) := by
  let d := defect (exactFrame p c q F t) I (plate p c q F t I)
  have hs : tsupport d ⊆ band p := h.defect_support hc hI _
  have hall (x) :
      JetBoundAt (2 * 2) 1 (scale p) (κ p q • d) x (p.E ^ (-2 : ℝ)) ∧
      ‖(κ p q • d) x‖ ≤ p.E ^ (-17 : ℝ) := by
    by_cases hx : x ∈ tsupport d
    · exact h.defect_local hc hI (by pay [(hs hx).1])
    · have hz : κ p q • d =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      refine ⟨(JetBoundAt.zero.weaken (by pay [])).congr hz, ?_⟩
      rw [hz.self_of_nhds, Pi.zero_apply]
      pay []
  exact fun x _ => (JetBoundOn.interp_half (fun y _ => (hall y).1)
    (by pay []) (fun y _ => (hall y).2)).weaken (by pay [Cash.interp (p := p)])

/-- Weighted transfer for the double curl output. -/
lemma pull_error (hc : Site R c) (hI : Drum p I) (hx : ‖x‖ ≤ p.E ^ 99) :
    let u := plate p c q F t I
    JetBoundAt 1 1 1 (κ p q • (pulled (exactFrame p c q F t) u -
      pulled (modelFrame p c q F t) u)) x (p.E ^ (-48 : ℝ)) := by
  have hn := h.paired hc hx
  have he := (hn.pull (k := 1)
    (Nearby.refl ((h.jet_plate hc hI hx).order (by decide)) hn.nonneg) (by pay [])).err
  have hj := (he.const_smul (κ p q)).scale (by pay [] : 1 ≤ (scale p)⁻¹)
  exact (hj.shrink (by pay [])).weaken (by push_cast; pay [h.coupling])

end Photo

/-! ## Kernel interaction formula

A receptor is placed to the right of a designated source. The
velocity contribution from that source's parametrix is given in
the straight-column model **exactly** by the beam formula: for
this separation we are strictly between the kernel cutoffs.
This also gives the velocity to high precision for the true
frame by the weighted transfer estimate.
-/

section

/-- Receptor point in source cell coordinates. -/
def across (P : ℝ) (x : R3) := P • unitVec 0 + x

@[simp] lemma across_height (P x) : across P x 2 = x 2 := by simp [across]

lemma across_cell (p : Cell) (P : ℝ) (c x) :
    cell p c (across P x) = cell p (c + (p.h * P) • unitVec 0) x := by
  rw [cell, across, smul_add, smul_smul, cell, add_assoc]

lemma across_ray {P} (hp : 0 < P) (x y) :
    hor (across P x) - y = P • ray P y x := by
  have hu : hor (unitVec 0) = unitVec 0 := by
    ext i
    fin_cases i <;> simp [hor]
  rw [across, ray, smul_add, smul_smul, mul_inv_cancel₀ hp.ne', one_smul,
    map_add, map_smul, hu, add_sub_assoc]

variable {p : Cell} [Cash p] {P : ℝ} {r : Pair}
  {W : R3 → R3} {x : R3}

private lemma pd_mid (hp : Pitch p.N P) (hf : r.Fit (cap p))
    {w : R2} (hl : 3 / 4 ≤ ‖w‖) (hu : ‖w‖ ≤ 2) (i) :
    partialDeriv i (r.green (fine p) (wide p)) (P • w) =
      -r.coeff * P⁻¹ * (r.C w i / r.S w) := by
  have hc : r.C (P • w) = P • r.C w := map_smul r.Clin P w
  have hs : r.S (P • w) = P ^ 2 * r.S w := by
    rw [Pair.S, hc, dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, Pair.S]
  have hb : 2 * fine p ^ 2 ≤ r.S (P • w) ∧ r.S (P • w) ≤ wide p ^ 2 := by
    constructor <;> pay [hs, hl, hu, hp.range, hf.S_both w]
  rw [Pair.pd_green_mid _ _ _ (by pay) (by pay) hb.1 hb.2, hc, hs,
    PiLp.smul_apply, smul_eq_mul]
  have := hp.pos
  field_simp

omit [Cash p] in
private lemma vortex_inside (hW : Shape p.N W) {y}
    (hy : vorticity W y x ≠ 0) : y ∈ disk p.N := by
  have hs : pt (x 2) y ∈ Function.support W := fun h => hy (by rw [vorticity, h]; rfl)
  have hl := mem_closedBall_zero_iff.mp (hW.support (subset_tsupport _ hs))
  refine mem_closedBall_zero_iff.mpr ?_
  simpa only [hor_pt] using (norm_hor _).trans hl

private lemma pointwise (hp : Pitch p.N P) (hf : r.Fit (cap p))
    (hW : Shape p.N W) (hx : ‖x‖ ≤ 2 * spanN p.N) (y : R2) :
    r.strength • vorticity W y x • P⁻¹ • r.kernel (ray P y x) =
      let u := hor (across P x) - y
      let v := vorticity W y x
      let g := r.green (fine p) (wide p)
      !₂[r.D * (v * partialDeriv 1 g u), -r.D * (v * partialDeriv 0 g u), 0] := by
  dsimp only
  by_cases hv : vorticity W y x = 0
  · ext i; fin_cases i <;> simp [hv]
  have hy := vortex_inside hW hv
  have hl := hp.far_from_origin hy hx
  have hu := (hp.ray_jet (k := 0) (σ := 1) hy hx).norm_le
  rw [across_ray hp.pos, pd_mid hp hf hl hu, pd_mid hp hf hl hu,
    r.kernel_eq (by pay), ← r.strength_eq]
  ext i
  fin_cases i <;> simp [up] <;> ring

private lemma integrate_three {F : R2 → R3} {a b : R2 → ℝ} (h : Integrable F)
    (he : ∀ y, F y = !₂[a y, b y, 0]) :
    ∫ y, F y = !₂[∫ y, a y, ∫ y, b y, 0] := by
  ext i
  have hc : (∫ y, F y) i = ∫ y, F y i :=
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).integral_comp_comm h |>.symm
  rw [hc]
  fin_cases i <;> simp [he]

private lemma shot_integral (hp : Pitch p.N P) (hf : r.Fit (cap p))
    (hW : Shape p.N W) (hx : ‖x‖ ≤ 2 * spanN p.N) :
    shot p.N P W r x =
      let u := hor (across P x)
      let w := compo (x 2) 2 W
      let g := r.green (fine p) (wide p)
      !₂[r.D * conv (partialDeriv 1 g) w u, -r.D * conv (partialDeriv 0 g) w u, 0] := by
  let f (y : R2) := r.strength • vorticity W y x • P⁻¹ • r.kernel (ray P y x)
  have hs : Function.support f ⊆ disk p.N :=
    fun y hy => vortex_inside (x := x) hW fun hv => hy (by simp [f, hv])
  have hc : Continuous f := (continuous_const (y := r.strength)).smul
    (continuous_aim_kernel P hW.smooth hf.D_pos x)
  have hi : Integrable f := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (compact_disk _) hs)
  dsimp only
  rw [shot, aim, ← integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ y, y ∉ disk p.N → f y = 0 from fun y hy => by
        by_contra hn; exact hy (hs hn)),
    conv_comm (partialDeriv 1 _), conv_comm (partialDeriv 0 _), conv, conv,
    ← integral_const_mul, ← integral_const_mul]
  exact integrate_three hi (pointwise hp hf hW hx)

namespace Photo
variable {R : ℝ} {c s : R3} {q : Depth} {F : Motion} {t : ℝ} {I : R3 → R3}

private lemma across_le (hp : Pitch p.N P) (hx : ‖x‖ ≤ 2 * spanN p.N) :
    ‖across P x‖ ≤ p.E ^ 99 := by
  unfold across
  pay [hp.range, hx, norm_unitVec (𝕜 := ℝ) (0 : Fin 3)]

variable (h : Photo p R q F t)
include h

private lemma rot_plate (hp : Pitch p.N P) (hc : Site R c)
    (hI : Drum p I) (hW : Shape p.N W) (hw : curl I = W)
    (hx : ‖x‖ ≤ 2 * spanN p.N) :
    pulled (modelFrame p c q F t) (plate p c q F t I) (across P x) =
      shot p.N P W (panel p c q F t (x 2)) x := by
  have hh := Column.rot_phi (smooth_panel p c q F t) (h.panel_pos c)
    (by pay [] : 0 < fine p) (by pay [] : fine p ≤ wide p)
    hI.smooth (h.smooth_plate hI c) hI.compact
    ((across P x) 2) (hor (across P x))
  rw [pt_hor, across_height, hw] at hh
  have hf : (panel p c q F t (x 2)).Fit (cap p) := h.face_fit hc (by pay)
  rw [shot_integral hp hf hW hx, pulled, Column.curl2, dirs_model,
    ← project_face, face, across_height]
  exact hh

lemma focus (hp : Pitch p.N P) (hc : Site R c)
    (hI : Drum p I) (hW : Shape p.N W) (hw : curl I = W)
    (hs : s = c + (p.h * P) • unitVec 0) (hx : ‖x‖ ≤ spanN p.N) :
    JetBoundAt 1 1 1 (fun y =>
      κ p q • pulled (exactFrame p c q F t) (plate p c q F t I) (across P y) -
      beam p P W s F t y) x (p.E ^ (-48 : ℝ)) := by
  have hx' : ‖x‖ < 2 * spanN p.N := by pay
  refine (h.pull_error hc hI (across_le hp hx'.le)).shift.congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with y hy
  rw [h.beam_eq, Pi.smul_apply, Pi.sub_apply, ← across,
    h.rot_plate hp hc hI hW hw hy.le, smul_sub,
    face, panel, panel, show s 2 = c 2 by simp [hs]]

end Photo
end

/-! ## Physical parametrix

For a single source at c we represent the pushed vorticity by a
compact physical impulse B. We turn the column parametrix into
a compact physical potential U such that E = B+ΔU is small.
Physical here is the chamber (flat space).
-/

def uncell (p : Cell) (c x : R3) := p.h⁻¹ • (x - c)

lemma smooth_uncell (p c) : ContDiff ℝ ∞ (uncell p c) :=
  (contDiff_const (c := p.h⁻¹)).smul (contDiff_id.sub (contDiff_const (c := c)))

/-- Compact support region for a source's fields in label space. -/
def patch (p : Cell) (c : R3) := uncell p c ⁻¹' band p

lemma closed_patch (p c) : IsClosed (patch p c) :=
  (closed_band p).preimage (smooth_uncell p c).continuous

section Cell
variable {p : Cell} [Cash p]

@[simp] lemma cell_uncell (c x) : cell p c (uncell p c x) = x :=
  Cell.point_coord (by pay) ..

@[simp] lemma uncell_cell (c x) : uncell p c (cell p c x) = x :=
  Cell.coord_point (by pay) ..

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : R3 → E} {k : ℕ} {σ r A : ℝ} {x c : R3}

lemma cell_jet (h : JetBoundAt k σ (p.h * r) f (cell p c x) A) :
    JetBoundAt k σ r (fun y => f (cell p c y)) x A :=
  (JetBoundAt.shift h).precomp_smul (by pay) le_rfl

lemma uncell_jet (h : JetBoundAt k σ r f (uncell p c x) A) :
    JetBoundAt k σ (p.h * r) (fun y => f (uncell p c y)) x A := by
  simp only [uncell, sub_eq_neg_add] at h ⊢
  exact JetBoundAt.shift (h.precomp_smul (by pay) (inv_mul_cancel_left₀ (by pay) r).le)

end Cell

lemma cell_deriv (p c x) :
    HasFDerivAt (cell p c) (p.h • ContinuousLinearMap.id ℝ R3) x :=
  ((hasFDerivAt_id x).const_smul p.h).const_add c

/-- Short physical scale. -/
abbrev short (p : Cell) (q : Depth) := p.h * q.d

variable {p : Cell} {R : ℝ} {c : R3} {q : Depth} {F : Motion} {t : ℝ}

section Direction
variable {u v : R3 → R3} {s : ℝ}

private lemma pd_frame (ne : short p q ≠ 0) (hu : ContDiff ℝ ∞ u)
    (h : ∀ x, u (F t (cell p c x)) = (short p q * s) • v x)
    (i x) :
    partialDeriv i u (F t (cell p c x)) = s • Column.D (dirs (exactFrame p c q F t)) i v x := by
  have hF : HasFDerivAt (F t) (F.D t (cell p c x)) (cell p c x) :=
    ((F.smooth_at t).differentiable (by simp) _).hasFDerivAt
  have hd := (((hu.differentiable (by simp) _).hasFDerivAt).comp x
    (hF.comp _ (cell_deriv p c x))).fderiv
  rw [show u ∘ F t ∘ cell p c = (short p q * s) • v from funext h, fderiv_const_smul_field] at hd
  rw [partialDeriv, Column.D]
  apply smul_right_injective _ ne
  dsimp only
  symm
  rw [smul_smul, ← smul_apply, ← Pi.smul_apply, hd]
  simp [dirs, exactFrame, smul_smul, mul_comm, short]

private lemma curl_frame (ne : short p q ≠ 0) (hu : ContDiff ℝ ∞ u)
    (h : ∀ x, u (F t (cell p c x)) = (short p q * s) • v x)
    (x) :
    curl u (F t (cell p c x)) = s • rot (dirs (exactFrame p c q F t)) v x := by
  rw [curl_op.apply, rot, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pd_frame ne hu h, map_smul, curlCoeff_apply]

private lemma lap_frame (ne : short p q ≠ 0) (hu : ContDiff ℝ ∞ u)
    (h : ∀ x, u (F t (cell p c x)) = (short p q * (short p q * s)) • v x)
    (x) :
    coordLaplacian u (F t (cell p c x)) = s • Column.lap (dirs (exactFrame p c q F t)) v x := by
  rw [coordLaplacian, Column.lap, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    pd_frame ne (contDiff_partialDeriv hu i (by simp)) (pd_frame ne hu h i) i x

end Direction

/-- Physical impulse representing one unit wire. -/
def parcel (p : Cell) (c : R3) (F : Motion) (t : ℝ) (I : R3 → R3) :=
  pullOne (F.symm t) ((p.h * p.unit) • (I ∘ uncell p c))

lemma smooth_parcel (p c F t) {I} (h : ContDiff ℝ ∞ I) :
    ContDiff ℝ ∞ (parcel p c F t I) :=
  F.symm.contDiff_pullOne t ((h.comp (smooth_uncell p c)).const_smul (p.h * p.unit))

lemma curl_parcel [Cash p] (c F t) {I} (h : ContDiff ℝ ∞ I) :
    curl (parcel p c F t I) = pullVec (F.symm t) (p.unit • (curl I ∘ uncell p c)) := by
  rw [parcel]
  refine (Motion.curl_pullOne _ _ (((h.comp (smooth_uncell p c)).const_smul
    (p.h * p.unit)).of_le (by simp))).trans ?_
  congr 1
  funext x
  simp only [Function.comp_def, uncell, sub_eq_neg_add]
  rw [curl_op.const_smul, curl_op.comp_add_left (fun y => I (p.h⁻¹ • y)),
    curl_op.comp_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ (by pay), one_mul]
  rfl

private lemma parcel_cell [Cash p] (hd : q.d ≠ 0) (c F t I x) :
    parcel p c F t I (F t (cell p c x)) =
      (short p q * κ p q) • Column.covector (exactFrame p c q F t) I x := by
  rw [parcel, Motion.pullOne_apply, ofRealMat_real, Motion.D_symm_apply,
    Motion.symm_apply_apply, Pi.smul_apply, map_smul, Function.comp_apply, uncell_cell,
    Column.covector, exactFrame, transp_smul, smul_apply, smul_smul]
  congr 1
  unfold short κ
  field_simp

/-- Vector potential in the chamber, the scaled and transported `plate`. -/
def potential (p : Cell) (c : R3) (q : Depth) (F : Motion) (t : ℝ) (I : R3 → R3) :=
  (short p q * (short p q * (short p q * κ p q))) •
    (plate p c q F t I ∘ uncell p c ∘ F.symm t)

/-- Physical impulse error. -/
def residual (p : Cell) (c : R3) (q : Depth) (F : Motion) (t : ℝ) (I : R3 → R3) :=
  parcel p c F t I + coordLaplacian (potential p c q F t I)

/-- Approximate velocity, pulled back. -/
def approximate (p : Cell) (c : R3) (q : Depth) (F : Motion) (t : ℝ) (I : R3 → R3) :=
  pullVec (F t) (curl (curl (potential p c q F t I)))

private lemma potential_cell [Cash p] (c q F t I x) :
    potential p c q F t I (F t (cell p c x)) =
      (short p q * (short p q * (short p q * κ p q))) • plate p c q F t I x := by
  simp [potential]

namespace Photo
variable (h : Photo p R q F t) {I : R3 → R3} (hI : Drum p I)
include h hI

lemma smooth_potential (c) : ContDiff ℝ ∞ (potential p c q F t I) :=
  ((h.smooth_plate hI c).comp ((smooth_uncell p c).comp (F.symm.smooth_at t))).const_smul
    (_ : ℝ)

lemma smooth_residual (c) : ContDiff ℝ ∞ (residual p c q F t I) :=
  (smooth_parcel p c F t hI.smooth).add
    (contDiff_coordLaplacian (h.smooth_potential hI c) (by decide))

variable [Cash p]

omit hI in
private lemma short_ne : short p q ≠ 0 := by pay [h.pos]

private lemma residual_cell (c y) :
    residual p c q F t I (F t y) =
      (short p q * κ p q) •
        defect (exactFrame p c q F t) I (plate p c q F t I) (uncell p c y) := by
  rw [← cell_uncell (p := p) c y, uncell_cell, residual, Pi.add_apply,
    parcel_cell h.pos.ne', lap_frame h.short_ne (h.smooth_potential hI c)
      (potential_cell c q F t I), ← smul_add]
  rfl

lemma residual_supp (hc : Site R c) (y) (hy : y ∉ patch p c) :
    residual p c q F t I (F t y) = 0 := by
  rw [h.residual_cell hI, image_eq_zero_of_notMem_tsupport
    (fun hmem => hy (h.defect_support hc hI _ hmem)), smul_zero]

lemma residual_size (hc : Site R c) :
    JetBoundOn 2 1 (p.h * p.E ^ (-0.3 : ℝ)) (residual p c q F t I ∘ F t)
      univ (short p q * p.E ^ (-9 : ℝ)) := by
  intro x _
  have hj := h.weighted_defect hc hI (uncell p c x) trivial
  refine ((((uncell_jet hj).const_smul (short p q)).weaken
    (by pay [h.pos])).shrink (by pay)).congr ?_
  exact Eventually.of_forall fun y => by
    simp only [Function.comp_apply, h.residual_cell hI, Pi.smul_apply, smul_smul]

lemma potential_supp (hc : Site R c) :
    tsupport (potential p c q F t I) ⊆ (F.symm t) ⁻¹' patch p c := by
  refine closure_minimal (fun y hy => ?_)
    ((closed_patch ..).preimage (F.symm.smooth_at t).continuous)
  apply h.plate_support hc hI
  exact subset_tsupport _ (fun he => hy (by simp [potential, he]))

lemma approximate_supp (hc : Site R c) (y) (hy : y ∉ patch p c) :
    approximate p c q F t I y = 0 := by
  rw [approximate, Motion.pullVec_apply]
  refine (congrArg _ (image_eq_zero_of_notMem_tsupport ?_)).trans (map_zero _)
  intro hm
  have := h.potential_supp hI hc (curl_op.tsupport_subset (curl_op.tsupport_subset hm))
  rw [mem_preimage, Motion.symm_apply_apply] at this
  exact hy this

private lemma approximate_cell (c x) :
    p.h⁻¹ • approximate p c q F t I (cell p c x) =
      κ p q • pulled (exactFrame p c q F t) (plate p c q F t I) x := by
  have hs := h.smooth_potential hI c
  rw [approximate, Motion.pullVec_apply, ofRealMat_real,
    curl_frame h.short_ne (contDiff_curl hs (by simp))
      (curl_frame h.short_ne hs (potential_cell c q F t I)), map_smul, smul_smul, pulled]
  rw [exactFrame, smul_apply, smul_smul, short, mul_assoc, inv_mul_cancel_left₀ (by pay),
    mul_comm]
  rfl

lemma approximate_focus {P s x W} (hp : Pitch p.N P) (hc : Site R c)
    (hW : Shape p.N W) (hw : curl I = W)
    (hs : s = c + (p.h * P) • unitVec 0) (hx : ‖x‖ ≤ spanN p.N) :
    JetBoundAt 1 1 1 (fun y => p.h⁻¹ • approximate p c q F t I (cell p s y) -
      beam p P W s F t y) x (p.E ^ (-48 : ℝ)) := by
  subst s
  simp only [← across_cell, h.approximate_cell hI]
  exact h.focus hp hc hI hW hw rfl hx

end Photo
end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
