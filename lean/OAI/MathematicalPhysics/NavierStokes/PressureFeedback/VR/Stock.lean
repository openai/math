module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Draft
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The stock

Make one negative field from a global Col track. Record facts in
three layers:

* basic stock has a smooth rep and geometric border claims that
  persist for any finite number of derivatives;
* film adds aperture bounds;
* a master has wider-aperture bounds (through a time slot too) and
  optional exact conditions on support or horizontal constancy.

## Softening the emulsion

With the fixed jet window now available and a suitable bounded
measurable representative, regularize at a smaller width, but
larger than the radii needed for the final packet estimates.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VR

open Analysis.AsymptoticField Set Filter Stencil
open scoped FastCol Cache Tariff ContDiff

section
variable [Scale] [k : Params]

abbrev table (j : Fin 3) := if j = 2 then 0.02 * k.B 1000 else 0.986 * k.B 800

abbrev weave (j : Index) :=
  if j = probe then k.B 700.05 else if j = last then k.B 780 else 0.986 * k.B 800

/-- Smoothing widths: inverse table scale in space,
inverse weave scale in angles; time exponent `a` chosen
separately since its input aperture is not quantified. -/
def palette (a : ℝ) : Sizing Pt Cellulose :=
  .prod (.line (-a)) (.prod (planeSize table) (.pi fun j => .line (-weave j)))

abbrev swatch (a : ℝ) (i) := (palette a).raw i

theorem swatch_place {a : ℝ} {i} (x j) :
    (swatch a i x).2.1 j = scalePower (-table j) i * x.2.1 j := rfl

variable [Separated k]

theorem palette_fits {r a} (ha : r + k.B 500 ≤ a) (v) (hv : ‖v‖ ≤ bill 500) :
    (palette a).col v ∈ fieldStop r := by
  have t : ‖v.1‖ ≤ bill 500 := le_trans (le_max_left ..) hv
  have p : ‖v.2‖ ≤ bill 500 := le_trans (le_max_right ..) hv
  have x j := (norm_le_pi_norm v.2.1 j).trans (le_trans (le_max_left ..) p)
  refine ⟨⟨?_, (norm_hor_le _).trans
    ((pi_norm_le_iff_of_nonneg (by trop [])).mpr fun j => ?_), ?_⟩, fun j => ?_⟩
  · change ‖cpowN (-a) * v.1‖ ≤ _
    rw [norm_mul, norm_cpowN]
    refine (mul_le_mul_of_nonneg_left t (Real.exp_pos _).le).trans ?_
    rw [bill, ← Real.exp_add, Real.exp_le_exp]
    linarith only [ha]
  · change ‖cpowN (-table j) * v.2.1 j‖ ≤ _
    rw [norm_mul, norm_cpowN]
    unfold table; split <;> trop [x j]
  · change ‖cpowN (-(0.02 * k.B 1000)) * v.2.1 2‖ ≤ _
    rw [norm_mul, norm_cpowN]; trop [x 2]
  · change ‖cpowN (-weave j) * v.2.2 j‖ ≤ _
    rw [norm_mul, norm_cpowN]
    have u := (norm_le_pi_norm v.2.2 j).trans (le_trans (le_max_right ..) p)
    unfold weave angular
    split
    · trop [u]
    split <;> trop [u]

/-- The finished envelope: smooth, with full Gevrey aperture. -/
structure Soft (d : Stencil) (s : Screen) (f : Pt → 𝓡)
    (i) (a T : ℝ) (g : Emulsion) : Prop
    extends Finish d (-0.8) T (fee 630 i) (hop i) g s f,
      Dye (swatch a i) (fee 500 i)⁻¹ g (fee 879 i)

namespace Draft

variable {a T : ℝ} {i} [Funded i] {d : Stencil}

-- `bank` uses funding during search.
omit [Funded i] in
theorem fine {z} (hz : ‖z‖ ≤ 1) : Fine i (-(swatch a i z).2.1) := by
  have w : ‖z.2.1‖ ≤ 1 := le_trans (le_max_left ..) (le_trans (le_max_right ..) hz)
  have u j := (norm_le_pi_norm z.2.1 j).trans w
  constructor
  · rw [norm_neg]
    refine (pi_norm_le_iff_of_nonneg (by bank [])).mpr fun j => ?_
    rw [swatch_place]
    unfold table; split <;> bank [u j]
  · rw [Pi.neg_apply, norm_neg, swatch_place, table, ite_eq_left rfl]
    bank [u 2]

private theorem holds_quiet {m} (h : Ink i (Shade.edge.size.raw i) m)
    {z} (hz : ‖z‖ ≤ 1) {p} (hp : -0.8 < m p) :
    -0.84 < m (p + (swatch a i z).2.1) := by
  have f : Fine i (p - (p + (swatch a i z).2.1)) := by
    rw [sub_add_cancel_left]
    exact fine hz
  linarith only [hp, h.tap f]

omit [Separated k] [Funded i] in
private theorem tail_shift (ha : 0 ≤ a) {z} (hz : ‖z‖ ≤ 1)
    {t u} (h : Tail (T + 1) t u) :
    Tail T (t + (swatch a i z).1) (u + (swatch a i z).1) := by
  have b : |(swatch a i z).1| ≤ 1 := by
    change |scalePower (-a) i * z.1| ≤ _
    rw [abs_mul, abs_scalePower, scalePower_neg, Pi.inv_apply]
    exact ProductBound.le_one (inv_le_one_of_one_le₀ (one_le_scalePower ha i)) (abs_nonneg _)
      (le_trans (le_max_left ..) hz)
  have v := abs_le.mp b
  rcases h with ⟨l, r⟩ | ⟨l, r⟩
  · left; constructor <;> linarith only [l, r, v.1]
  · right; constructor <;> linarith only [l, r, v.2]

/-- Transfer exact conditions. Smoothing in a swatch is
a fine hop, so, e.g., horizontal constancy persists on the
slightly smaller zone. -/
theorem soft {s : Screen} {f : Pt → 𝓡} {j g : Emulsion}
    (e : Draft d s f i T j) (h : Crisp i d)
    (ha : 0 ≤ a) (sf : Softens (swatch a i) j g)
    (dy : Dye (swatch a i) (fee 500 i)⁻¹ g (fee 879 i)) :
    Soft d s f i a (T + 1) g where
  toDye := dy
  cut {x} hx := by
    by_contra! b
    refine hx (sf.fix (fun z hz => ?_))
    by_contra ne
    have p : ‖x.2.1 + (swatch a i z).2.1‖ ≤ fee 620 i := (e.cut ne : _)
    rw [← add_sub_cancel_right x.2.1 (swatch a i z).2.1] at b
    bank [p, b, (fine (a := a) (i := i) hz).all]
  tail ht _ := sf.local_eq fun _ hz => e.tail (tail_shift ha hz ht) _
  loop _ _ _ _ eq := sf.local_eq fun _ _ => e.loop _ _ (eq.add _)
  quiet _ _ b _ _ := sf.local_eq fun _ hz => e.quiet _ _ (holds_quiet h.A hz b) _ _
  sparse m _ b := sf.fix fun _ hz => e.sparse m _ (holds_quiet h.A hz b)
  blank z := funext fun _ => sf.fix fun _ _ => congrFun (e.blank z) _
  flush lvl _ _ _ ap bp aq bq z le _ _ := sf.local_eq fun _ hz =>
    e.flush lvl _ _ _ (holds_quiet h.A hz ap) (holds_quiet h.B hz bp)
      (holds_quiet h.A hz aq) (holds_quiet h.B hz bq)
      (congrArg (· + _) z) (by rwa [add_sub_add_right_eq_sub]) _ _

end Draft

theorem Expose.soften {s : Screen} {f} {d : RepresentativeSequence Stencil}
    (cal : Calibration s d) (e : Expose s f) :
    ∃ g a T, PolyGrowth T ∧ SMRep g f ∧ (Ev i, Soft (d i) s f i a (T i) (g i)) := by
  obtain ⟨j, T, r, poly, draft⟩ := Draft.make cal e
  obtain ⟨w, A, c⟩ := e.window
  let a := max (w + k.B 500) 0
  have b : 0 ≤ a := le_max_right ..
  obtain ⟨g, sm, sf⟩ := (palette a).soften (a := k.B 878) (k.B_pos 500)
    (palette_fits (le_max_left ..)) e.reg c r
    (draft.mono fun _ h => ⟨h.meas, h.bound⟩) (k.B_pos 500)
  refine ⟨g, a, fun i => T i + 1, poly.add (.const _), sm, ?_⟩
  filter_upwards [eventually_funded, draft, cal.crisp, sf] with i hi h c s using
    h.soft c b s.1 ⟨fun _ _ => (s.2.jets _ _).weaken (by bank [])⟩

end

/-!
## Through the aperture

The packet aperture is in overcomplete directions at each fixed
time. To control also derivatives, we work on a slightly wider
radius and add a slot for time. This augmented aperture fits inside
the envelope smoothing widths **after** the phase correction.
-/

open ChamberPackets Reel
open scoped FastVector FastPacket Topology

section

abbrev Scene := ℝ × World

/-- Coordinate change for the stored Reel. -/
def wheel : Cellulose ≃L[ℝ] Scene :=
  .prodCongr (.refl ..) (.prodCongr vectorGrid.symm (.refl ..))

def Reel.scan (f : Reel) : Emulsion := f ∘ wheel

section
variable {p : CostBounds} (c : Camera p)

/-- Reserve a superpolynomially short time scale (1/crawl) to work
regardless of the input time jets. Interpolation is tolerant
to our very loose tariff. -/
abbrev crawl (p : CostBounds) := p.x 0.5
abbrev reach (p : CostBounds) := p.a 700.04

open ContinuousLinearMap in
def travel (z : ℝ) : ℝ × Shutter →L[ℝ] Scene :=
  ((crawl p)⁻¹ • fst ..).prod ((displacement c z).comp (snd ..))

def Travel (f : Reel) (r B : ℝ) :=
  ∀ z x, x.2.1 ∈ strip p z → ∀ v : Shutter, ‖v‖ ≤ reach p →
    ∀ k, JetBoundAt k 2 r (fun y => f (x + travel c z y)) (0, v) B

variable {c} [p.Ready] {f : Reel} {r B : ℝ}

omit [p.Ready] in
lemma Travel.aperture (h : Travel c f r B)
    (hr : reach p ≤ r) (hb : B ≤ p.x 1) (t) :
    Aperture c (reach p) (atTime f t) (p.x 1) := by
  intro z x hx k v hv
  have j := (h z (t, x) hx v (mem_closedBall_zero_iff.mp hv) k).weaken hb
  have jp := j.precomp (z := v) (r := reach p) (ContinuousLinearMap.inr ℝ ℝ _)
    (by rw [ContinuousLinearMap.norm_inr, one_mul]; exact hr)
  change JetBoundAt _ _ _ (fun y => f (t + _ * 0, x + displacement c z y)) .. at jp
  simpa only [mul_zero, add_zero, atTime] using jp

/-- Differentiate along a unit time/space direction. Shrink
radius by four and pay for the motion in aperture coordinates. -/
lemma Travel.dir (h : Travel c f (4 * reach p) (p.a 879))
    (sf : ContDiff ℝ ∞ f) {s : ℝ} {u : R3} (hs : ‖s‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    Travel c (gdir (s, u, 0) f) (reach p) (p.x 1) := by
  intro z x hx v hv k
  let w := (crawl p * s, enter p u)
  have hw : ‖w‖ ≤ crawl p := by
    unfold w
    spend [hs, hu, enter_le (p := p)]
  have e : travel c z w = (s, u, 0) :=
    Prod.ext (inv_mul_cancel_left₀ (by spend [] : crawl p ≠ 0) s)
      (displacement_enter c z u)
  have eq : gdir w (fun y => f (x + travel c z y)) =
      fun y => gdir (s, u, 0) f (x + travel c z y) :=
    gdirs_affine (fun _ => w) (fun _ => (s, u, 0)) [()] _ _ (fun _ => e) sf
  rw [← eq]
  have j := (h z x hx v hv (k + 1)).fderiv_quarter (by spend [])
  rw [mul_div_cancel_left₀ _ (by norm_num)] at j
  exact (j.clm_apply (.const w)).weaken (by spend [hw])

end

open ContinuousLinearMap in
/-- Send offsets to envelope coordinates with the same phase
correction as in the aperture. -/
def overlay {p} (c : Camera p) (z : ℝ) : Scene →L[ℝ] Cellulose :=
  let lab := (fst ℝ R3 ChamberPackets.Ang).comp (snd ℝ ℝ _)
  (fst ..).prod ((vectorGrid.toContinuousLinearMap.comp lab).prod
    ((snd ..).comp (snd ..) + (c.phaseL (c.lane z)).comp lab))

variable [Scale] [k : Params] [Separated k] {i : ℕ}

/-- Flat camera placeholder. The aperture doesn't depend on
any of the extension fields. -/
def Stencil.viewer (d : Stencil) (i : ℕ) := d.cam i 0 0 0 0 0

abbrev slack (i) := (fee 500 i)⁻¹ / (4 * stop i)

def ShortTime (i : ℕ) (a : ℝ) :=
  scalePower a i * (crawl (bills i))⁻¹ ≤ slack i

variable [Funded i] [(bills i).Ready]
variable {c : Camera (bills i)} {a : ℝ}

/-- Aperture angle cost: the horizontal generators do not
contribute to the corrected angle. -/
lemma angle_fits (hc : c.FlatOk) (z : ℝ) {v : Shutter} (hv : ‖v‖ ≤ 1) (j) :
    let x := displacement c z v
    ‖(scalePower (-weave j) i)⁻¹ * (x.2 j + c.phase (c.lane z) x.1 j)‖ ≤ slack i := by
  dsimp only
  rw [disp_compensate]
  let L := c.phaseL (c.lane z)
  have cost := norm_le_pi_norm (L ((bills i).V⁻¹ • v.1)) j |>.trans (L.le_opNorm _)
  have p : ‖c.phase (c.lane z) ((bills i).V⁻¹ • v.1) j‖ ≤ (fee 900 i)⁻¹ :=
    cost.trans (by bank [norm_fst_le v, hv, hc.phaseL_norm (c.lane z)])
  have u := (norm_le_pi_norm v.2 (.inr j)).trans ((norm_snd_le v).trans hv)
  unfold CostBounds.ra weave
  rw [show ChamberPackets.probe = VR.probe from rfl, show finalPlane = last from rfl]
  split
  · bank [u, p]
  split <;> bank [u, p]

lemma travel_fits (hc : c.FlatOk) (ha : ShortTime i a) (z : ℝ)
    (w : ℝ × Shutter) (hw : ‖w‖ = 1) :
    ‖(swatch a i).symm (overlay c z (travel c z w))‖ ≤ slack i := by
  have hs : 0 ≤ slack i := by bank []
  have hv := (norm_snd_le w).trans hw.le
  refine max_le ?_ (max_le ((pi_norm_le_iff_of_nonneg hs).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg hs).mpr fun j => ?_))
  · change ‖(scalePower (-a) i)⁻¹ * ((crawl (bills i))⁻¹ * w.1)‖ ≤ _
    rw [scalePower_neg, Pi.inv_apply, inv_inv]
    unfold ShortTime at ha
    have pos : 0 < crawl (bills i) := by spend []
    bank [ha, norm_fst_le w, hw, pos, scalePower_pos a i]
  · change ‖(scalePower (-table j) i)⁻¹ * (displacement c z w.2).1 j‖ ≤ _
    have h := (PiLp.norm_apply_le (displacement c z w.2).1 j).trans (disp_space ..)
    unfold table
    split
    · subst j
      rw [disp_z]
      bank [PiLp.norm_apply_le w.2.1 2, norm_fst_le w.2, hv]
    · bank [h, hv]
  · exact angle_fits hc z hv j

variable {s : Screen} {d : Stencil} {f : Pt → 𝓡} {T : ℝ} {g : Emulsion}

omit [(bills i).Ready] in
lemma travel_near {z} {x : Scene} (hx : x.2.1 ∈ strip (bills i) z)
    {w : ℝ × Shutter} (hw : ‖w.2‖ < 2 * stop i) :
    ‖z - (x + travel c z w).2.1 2‖ ≤ (fee 812 i)⁻¹ := by
  rw [norm_sub_rev]
  change ‖x.2.1 2 + (displacement c z w.2).1 2 - z‖ ≤ _
  rw [add_sub_right_comm, disp_z]
  change |x.2.1 2 - z| ≤ _ at hx
  bank [PiLp.norm_apply_le w.2.1 2, norm_fst_le w.2, hw, hx]

namespace Soft

variable (h : Soft d s f i a T g) (cr : Crisp i d)
include h cr

omit [(bills i).Ready] in
lemma over {z} (x : Scene) (t : ‖z - x.2.1 2‖ ≤ (fee 812 i)⁻¹) :
    d.rephase g (wheel.symm x) = g (overlay (d.viewer i) z x) := by
  let p := x.2.1.ofLp
  change g (x.1, p, x.2.2 + d.gloss p) = g (x.1, p, x.2.2 + d.ray (d.lane z) p)
  by_cases q : -0.8 < d.A p
  · exact h.quiet _ _ q _ _
  have s : (-0.8 : ℝ) ≤ 0.8 := by norm_num
  have hw := (cr.a ((le_of_not_gt q).trans s)).2.trans s
  rw [cr.gloss_ray hw, cr.lane hw t]

/-- Augmented aperture of the rephased field. On a neighborhood
we can use the very lane appearing in the aperture; in that frame,
the bounds come straight from the softening estimate. -/
lemma travel_rephase (ha : ShortTime i a) :
    Travel (d.viewer i) (d.rephase g ∘ wheel.symm)
      (4 * stop i) (fee 879 i) := by
  intro z x hx v hv k
  let c := d.viewer i
  let L := overlay c z
  have fc : c.FlatOk := cr.window_ok.flat ..
  refine (h.pull (L x) (L.comp (travel c z)) (by bank []) (by bank [])
    (travel_fits fc ha z)).congr ?_
  have ev : ∀ᶠ y in nhds ((0 : ℝ), v), ‖y.2‖ < 2 * stop i :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (hv.trans_lt (by bank [])))
  filter_upwards [ev] with y hy
  rw [ContinuousLinearMap.comp_apply, ← map_add]
  exact h.over cr _ (travel_near hx hy)

end Soft

end

/-! ## The three layers -/

section
variable [Scale] [k : Params]

/-- Basic stock, stable under differentiation. -/
structure Stock (d : RepresentativeSequence Stencil)
    (f : Pt → 𝓡) (u : RepresentativeSequence Reel) : Prop where
  rep : SMRep (fun i => (u i).scan) f
  smooth : Ev i, ContDiff ℝ ∞ (u i)
  marker : Ev i, Continuous (d i).A
  border : ∃ T, PolyGrowth T ∧ (Ev i,
    Border (d i) (-0.8) (T i) (fee 630 i) (u i).scan)

structure Film (d : RepresentativeSequence Stencil) (f : Pt → 𝓡)
    (u : RepresentativeSequence Reel) : Prop extends Stock d f u where
  aperture : Ev i, ∀ t, Aperture ((d i).viewer i) (stop i)
    (atTime (u i) t) ((bills i).x 1)

structure Master (s : Screen) (d : RepresentativeSequence Stencil)
    (f : Pt → 𝓡) (u : RepresentativeSequence Reel) : Prop
    extends Stock d f u where
  wide : Ev i, Travel ((d i).viewer i) (u i)
    (4 * stop i) (fee 879 i)
  ready : Ev i, (bills i).Ready
  dead : Dead s f → (Ev i, Sparse (d i) (-0.8) (u i).scan)
  blank : f = 0 → (Ev i, u i = 0)
  flush : Level s f → (Ev i, Flush (d i) (-0.8) (hop i) (u i).scan)

end

section

lemma scan_dir (v) (u : Reel) :
    Reel.scan (gdir v u) = gdir (wheel.symm v) u.scan := by
  funext x
  rw [gdir, scan, scan, wheel.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, wheel.apply_symm_apply]
  rfl

private lemma dir_eq {g : Emulsion} {x y : Cellulose} {v}
    (e : ∀ᶠ z in 𝓝 (0 : Cellulose), g (x + z) = g (y + z)) :
    gdir v g x = gdir v g y := by
  have eq := EventuallyEq.fderiv_eq (𝕜 := ℝ) e
  simp only [fderiv_comp_add_left, add_zero] at eq
  rw [gdir, gdir, eq]

lemma Border.dir {d : Stencil} {g : Emulsion} {b T R} (h : Border d b T R g)
    (c : Continuous d.A) (v) : Border d b T R (gdir v g) where
  cut {x} hx := by
    by_contra! s
    refine hx ?_
    have e : g =ᶠ[𝓝 x] fun _ => 0 :=
      (continuous_snd.fst.norm.continuousAt.eventually (lt_mem_nhds s)).mono
        fun _ b => of_not_not fun ne => b.not_ge (h.cut ne)
    rw [gdir, e.fderiv_eq, fderiv_fun_const]
    rfl
  tail {t u} ht p := by
    apply dir_eq
    have plus (w : ℝ) : Tendsto (fun z : Cellulose => w + z.1) (𝓝 0) (𝓝 w) := by
      simpa using! ((continuous_const (y := w)).add continuous_fst).tendsto (0 : Cellulose)
    rcases ht with ⟨l, r⟩ | ⟨l, r⟩
    · filter_upwards [(plus t).eventually (lt_mem_nhds l), (plus u).eventually (lt_mem_nhds r)]
      exact fun _ L R => h.tail (.inl ⟨L, R⟩) _
    · filter_upwards [(plus t).eventually (gt_mem_nhds l), (plus u).eventually (gt_mem_nhds r)]
      exact fun _ L R => h.tail (.inr ⟨L, R⟩) _
  loop _ _ _ _ eq := dir_eq (.of_forall fun _ => h.loop _ _ (eq.add _))
  quiet _ p bp _ _ := by
    apply dir_eq
    have good : ∀ᶠ z : Cellulose in 𝓝 0, b < d.A (p + z.2.1) :=
      (c.comp (continuous_const.add continuous_snd.fst)).continuousAt.eventually
        (lt_mem_nhds (by simpa using bp))
    exact good.mono fun _ b => h.quiet _ _ b _ _

variable [Scale] [k : Params] {s : Screen} {d : RepresentativeSequence Stencil}
variable {f : Pt → 𝓡} {u : RepresentativeSequence Reel}

lemma Stock.dir (h : Stock d f u) {w : Pt} (v) (r : Represents (fun _ => wheel.symm v) w) :
    Stock d (dirDerivWithin univ w f) (fun i => gdir v (u i)) where
  rep := by
    simp only [scan_dir]
    exact h.rep.cd uniqueDiffOn_univ r
  smooth := h.smooth.mono fun _ => smooth_gdir _
  marker := h.marker
  border := by
    obtain ⟨T, t, b⟩ := h.border
    simp only [scan_dir]
    exact ⟨T, t, (b.and h.marker).mono fun _ h => h.1.dir h.2 _⟩

lemma Stock.dx (h : Stock d f u) (j) :
    Stock d (side j f) (fun i => spatial j (u i)) :=
  h.dir (0, unitVec j, 0) ⟨.zero, (SMRepOn.represents_unitVec j : _), .zero⟩

lemma Master.film (h : Master s d f u) : Film d f u where
  toStock := h.toStock
  aperture := by
    filter_upwards [h.ready, h.wide] with i ready wide
    exact wide.aperture (by spend []) (by spend [])

lemma Master.directional (h : Master s d f u) {w : Pt} {t : ℝ} {v : R3}
    (r : Represents (fun _ => wheel.symm (t, v, 0)) w) (ht : ‖t‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Film d (dirDerivWithin univ w f) (fun i => gdir (t, v, 0) (u i)) where
  toStock := h.toStock.dir _ r
  aperture := by
    filter_upwards [h.ready, h.wide, h.smooth] with i ready wide sm
    exact (wide.dir sm ht hv).aperture le_rfl le_rfl

lemma Master.velocity (h : Master s d f u) : Film d (roll f) (Reel.velocity ∘ u) :=
  h.directional (v := 0) (t := 1) ⟨.one, .zero, .zero⟩ norm_one.le (by simp)

variable [Separated k]

lemma Stencil.Calibration.short (cal : Calibration s d) (a) :
    Ev i, ShortTime i a := by
  filter_upwards [polynomial_le_x (q := 0.5) (by norm_num) (a + k.B 800),
    eventually_funded, cal.ready] with i b hi ready
  rw [scalePower_add, Pi.mul_apply] at b
  have pos : 0 < crawl (bills i) := by spend []
  unfold ShortTime
  bank [b, pos]

omit [Separated k] in
lemma Finish.rephase {d : Stencil} {j : Emulsion} {b T R r}
    (h : Finish d b T R r j s (envelope s f)) :
    Finish d b T R r (d.rephase j) s f where
  cut hx := (h.cut hx : _)
  tail ht _ := h.tail ht _
  loop _ _ _ _ e := h.loop _ _ (e.add _)
  quiet _ _ a _ _ := h.quiet _ _ a _ _
  sparse e _ a := h.sparse e.envelope _ a
  blank z := funext fun _ => congrFun (h.blank (by rw [z]; rfl)) _
  flush e _ _ _ a b c d z t _ _ := h.flush e.envelope _ _ _ a b c d z t _ _

lemma Track.master {B} (h : Track s univ univ f B)
    (cal : Calibration s d) (box : Boxed f) (cheap : B ≤ bill 877) :
    ∃ u, Master s d f u := by
  obtain ⟨j, a, T, poly, r, sf⟩ := (h.expose cal.screen box cheap).soften cal
  let u i : Reel := (d i).rephase (j i) ∘ wheel.symm
  have fin : Ev i, Finish (d i) (-0.8) (T i) (fee 630 i) (hop i) (u i).scan s f :=
    sf.mono fun _ h => h.toFinish.rephase
  refine ⟨u, {
    rep := cal.rephase_rep r
    smooth := (sf.and cal.crisp).mono fun _ e =>
      (e.2.rephase_smooth e.1.smooth).comp wheel.symm.contDiff
    marker := cal.crisp.mono fun _ h => h.A.smooth.continuous
    border := ⟨T, poly, fin.mono fun _ e => e.toBorder⟩
    ready := cal.ready
    dead := fun t => fin.mono fun _ e => e.sparse t
    blank := fun z => fin.mono fun _ e => funext fun x => congrFun (e.blank z) (wheel.symm x)
    flush := fun t => fin.mono fun _ e => e.flush t
    wide := ?_
    }⟩
  filter_upwards [sf, cal.crisp, cal.ready, eventually_funded, cal.short a]
    with i soft cr ready hi ha using soft.travel_rephase cr ha

end

/-! ## Curling the stream -/

def tine (i : Fin 3) : R3 :=
  (sign i : ℝ) • unitVec (ear i)

def curlReel (g : Reel) (i : Fin 3) : Reel := gdir (0, tine i, 0) g

lemma curl_horizontal (g : Reel) : curlReel g 2 = 0 := by
  have z : tine 2 = 0 := by simp [tine, sign]
  funext x
  rw [curlReel, z, gdir]
  exact map_zero _

lemma curl_closed {g : Reel} (sm : ContDiff ℝ ∞ g) (x) :
    (∑ i, spatial i (curlReel g i) x) = 0 := by
  have swap i : spatial i (curlReel g i) x =
      (sign i : ℝ) • spatial (ear i) (spatial i g) x := by
    calc
      _ = curlReel (spatial i g) i x :=
        congrFun (gdirs_gdir (fun _ => (0, unitVec i, 0)) [()] (0, tine i, 0) sm) x
      _ = _ := by
        unfold curlReel gdir spatial
        rw [← map_smul]
        simp only [Prod.smul_mk, smul_zero, tine]
  have c : spatial 1 (spatial 0 g) = spatial 0 (spatial 1 g) :=
    gdirs_gdir (fun _ => (0, unitVec 1, 0)) [()] (0, unitVec 0, 0) sm
  simp [Fin.sum_univ_three, swap, ear, sign, c]

lemma Flush.quiet {d : Stencil} {g : Emulsion} {b r : ℝ}
    (h : Flush d b r g) (sm : ContDiff ℝ ∞ g)
    (a : Continuous d.A) (c : Continuous d.B) (pos : 0 < r)
    {x : Cellulose} (ma : b < d.A x.2.1) (mb : b < d.B x.2.1)
    {v : Grid} (z : v 2 = 0) :
    gdir (0, v, 0) g x = 0 := by
  rw [gdir, ← (sm.differentiable (by simp) x).lineDeriv_eq_fderiv, lineDeriv]
  refine (EventuallyEq.deriv_eq ?_).trans (deriv_const (x := 0) (g x))
  have t : Tendsto (fun u : ℝ => x.2.1 + u • v) (𝓝 0) (𝓝 x.2.1) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u : ℝ => x.2.1 + u • v)).tendsto 0
  filter_upwards [t.eventually (a.continuousAt.eventually (lt_mem_nhds ma)),
    t.eventually (c.continuousAt.eventually (lt_mem_nhds mb)),
    t.eventually (Metric.closedBall_mem_nhds _ pos)] with u aa bb d
  rw [dist_eq_norm] at d
  rcases x with ⟨_, _, _⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  exact h _ _ _ aa bb ma mb (by simp [z]) d _ _

/-- Innermost marker layer. -/
def core (m : Grid → ℝ) : Set R3 :=
  {x | m x.ofLp ≤ threshold 0}

lemma off_core {m : Grid → ℝ} {x : R3} (hx : x ∉ core m) : -0.8 < m x.ofLp :=
  lt_trans (by norm_num [threshold]) (lt_of_not_ge hx)

variable [Scale] [k : Params]

section
variable {s : Screen} {d : RepresentativeSequence Stencil} {u : RepresentativeSequence Reel}

lemma Master.lives {f} (h : Master s d f u) (t : Dead s f) :
    Ev i, ∀ t, Lives (atTime (u i) t) (core (d i).A) :=
  (h.dead t).mono fun _ e _ _ hx _ => e (_, _, _) (off_core hx)

lemma Master.curl {l : Stage} (h : Master s d (still l.stream) u)
    (hl : l.Launch s) (j) :
    Film d (fun x => still l.η x j) (fun i => curlReel (u i) j) := by
  have e : (fun x => still l.η x j) =
      dirDerivWithin univ ((sign j : 𝓡) • step (ear j)) (still l.stream) := by
    funext x
    rw [hl.η_apply, side, dirDerivWithin, dirDerivWithin, map_smul]
    rfl
  rw [e]
  refine h.directional (t := 0) (v := tine j) ?_ (by simp) ?_
  · simp only [step, Prod.smul_mk, smul_zero]
    have b : Represents (fun _ => (unitVec (ear j) : R3).ofLp) (asymptoticUnitVec (ear j)) :=
      SMRepOn.represents_unitVec _
    exact ⟨.zero, (Represents.intCast _).smul b, .zero⟩
  · rw [tine, norm_smul]
    fin_cases j <;> simp [unitVec, sign]

lemma Master.curl_lives [Separated k] {f} (h : Master s d f u)
    (cal : Calibration s d) (lvl : Level s f) :
    Ev i, ∀ j t, Lives (atTime (curlReel (u i) j) t)
      (core (d i).A ∪ core (d i).B) := by
  filter_upwards [h.flush lvl, h.smooth, cal.crisp] with i flush sm cr
  intro j t x hx β
  change Reel.scan (gdir _ (u i)) (t, x.ofLp, β) = _
  rw [scan_dir]
  refine flush.quiet (sm.comp wheel.contDiff) cr.A.smooth.continuous cr.B.smooth.continuous
    (inv_pos.mpr (scalePower_pos ..))
    (off_core (fun e => hx (.inl e))) (off_core (fun e => hx (.inr e)))
    (v := (tine j).ofLp) ?_
  have ne : 2 ≠ ear j := by fin_cases j <;> decide
  simp [tine, unitVec, ne]

end

/-- Get the raw Exposed record once we have the sharp value prices. -/
lemma Film.exposed {d : RepresentativeSequence Stencil}
    {f} {u : RepresentativeSequence Reel} (h : Film d f u)
    (n) (l : Ev i, Light (bills i) n (u i)) :
    Ev i, ∀ e j b r w, Exposed ((d i).cam i e j b r w) n (u i) := by
  obtain ⟨_, _, bd⟩ := h.border
  filter_upwards [h.smooth, bd, h.aperture, l] with i sm bd a l
  intro e j b r w
  exact ⟨sm,
    fun _ x _ _ eq => bd.loop _ x.ofLp eq,
    fun _ x hx => bd.quiet _ x.ofLp (off_core hx),
    a, l⟩

end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
