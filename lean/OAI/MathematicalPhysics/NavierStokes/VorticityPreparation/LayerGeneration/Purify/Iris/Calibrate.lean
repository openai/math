module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Iris.Drum
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Readout


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.Quadrature
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Iris

open Set Metric
open scoped ContDiff Topology FastVector
open LocalizedVorticity LocalizedVorticity.Lens Heat Light Screen Readout

/-! ## Frame spectra

Intensity bounds, clock contribution and axial error of variance.
Both colors of intensity readouts are analytic tests for drum markers.
-/

section Spectrum

variable {p : TierBudgets}

/-- At a coast the first row norm is controlled relative
to Schur intensity by cleanliness of the first column. -/
private lemma ratio {M : Mat 3 3} {B K}
    (h : Readout.Bound M.inverse M B) (d : M.det ≠ 0) (c : Clean K M) (k : 1 ≤ K) :
    factor .heat M.inverse ≤ K ^ 2 * factor .comm M.inverse := by
  rw [factor_heat]
  let r := row 0 M.inverse
  have w : ‖col 0 M‖ * ‖r‖^2 ≤ K * ‖r‖ := by
    have a := c (M.inverse r)
    rw [← dot_row, dot_self, abs_of_nonneg (sq_nonneg _), ← mul_apply_eq_comp,
      mat_mul_inverse d] at a
    exact a
  pay [w, h.sharp_comm, k]

/-- Tests of either color even near the measured matrix. -/
private lemma swatch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k σ} {f : E → Mat 3 3} {x M J} (C)
    (a : JetBoundAt k σ (fee p)⁻¹ f x (fee p ^ 2))
    (b : Readout.Bound M J (fee p)) (d : ‖f x - M‖ ≤ (ticket p)⁻¹) :
    JetBoundAt k σ (ticket p)⁻¹ (fun y => factor C (f y)) x (ticket p) := by
  have base (i j) :
      JetBoundAt k σ (fee p)⁻¹ (fun y => entry (f y) i j) x (fee p ^ 2 * fee p ^ 2) :=
    (a.map_of_le_one _ (norm_row i)).dot (a.map_of_le_one _ (norm_row j))
  have g (i j) := (base i j).shrink (by payfund [] : (ticket p)⁻¹ ≤ (fee p)⁻¹)
  cases C
  · exact (g 0 0).weaken (by payfund [])
  have e : (fee p ^ 4)⁻¹ ≤ ‖entry (f x) 1 1‖ := by
    have cmp := norm_le_norm_add_norm_sub (row 1 (f x)) (row 1 M)
    rw [← map_sub] at cmp
    rw [diag]
    payfund [cmp, row_le 1 (f x - M), d, product b.dual 1, b.col_bound 1]
  have inv := ((base 1 1).inv_shrink (by payfund []) e).shrink
    (show (ticket p)⁻¹ ≤ _ by payfund [])
  simp only [factor, pick, div_eq_mul_inv]
  exact ((g 0 0).sub (((g 0 1).pow 2).mul inv)).weaken (by payfund [])

lemma test {w f} (C)
    (b : ∀ σ, ∃ J, Readout.Bound (Feeder.mark f w σ 0).1 J (fee p)) :
    Test p w f (fun m => factor C m.1) := by
  intro σ x hx k
  let L : Mark →L[ℝ] Mat 3 3 := ContinuousLinearMap.fst ..
  obtain ⟨J, b⟩ := b σ
  rw [mem_ball, dist_eq_norm] at hx
  have d : ‖L x - (f.mark w σ 0).1‖ ≤ (ticket p)⁻¹ :=
    (norm_fst_le (x - f.mark w σ 0)).trans hx.le
  refine swatch C ((JetBoundAt.clm L).weaken ?_) b d
  have small : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v =>
    (norm_fst_le v).trans (one_mul _).symm.le
  have cmp := norm_le_norm_add_norm_sub (f.mark w σ 0).1 (L x)
  rw [norm_sub_rev] at cmp
  payfund [d, cmp, b.inverse, small]

namespace Frame

variable {S : Screen} {F : Motion} {t h : ℝ} {q : Depth} (g : Frame p S h F t q) {x : R3}
include g

lemma unit (hx : x ∈ S.dom) : (S.R h q F t x).det ≠ 0 := (g.det_R hx).trans_ne one_ne_zero

lemma bound (hx : x ∈ S.dom) :
    Readout.Bound (S.R h q F t x).inverse (S.R h q F t x) (fee p) :=
  ⟨mat_inverse_mul (g.unit hx), (g.jac hx).norm_le, (g.inv hx).norm_le⟩

lemma spectrum (hx : x ∈ S.dom) (C) : intensity C p S q.axes x F t ∈
    Icc (bleach p h q ^ 2 / fee p ^ 2) (bleach p h q ^ 2 * fee p ^ 2) := by
  rw [intensity_eq g.reg.pos g.toOrdered, div_eq_mul_inv]
  exact ⟨mul_le_mul_of_nonneg_left ((g.bound hx).cost C).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left ((g.bound hx).cost C).2 (sq_nonneg _)⟩

lemma coast_ratio (hx : x ∈ S.dom) {K} (c : Clean K (S.R h q F t x)) (k : 1 ≤ K) :
    intensity .heat p S q.axes x F t ≤ K ^ 2 * intensity .comm p S q.axes x F t := by
  rw [intensity_eq g.reg.pos g.toOrdered, intensity_eq g.reg.pos g.toOrdered, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ratio (g.bound hx) (g.unit hx) c k) (sq_nonneg _)

lemma sensitivity (cv : Convex ℝ S.dom) (hx : x ∈ S.dom) {y} (hy : y ∈ S.dom) (C) :
    |intensity C p S q.axes x F t - intensity C p S q.axes y F t| ≤
      bleach p h q ^ 2 * (ticket p / (ticket p)⁻¹ * ‖lower h q (x - y)‖) := by
  rw [intensity_eq g.reg.pos g.toOrdered, intensity_eq g.reg.pos g.toOrdered, ← mul_sub,
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine shot_lip (f := fun z => factor C (S.R h q F t z).inverse) ?_
    g.reg.pos g.toOrdered (by payfund []) cv hx hy
  exact fun _ hz k => swatch C (((g.inv hz) k).weaken (by payfund [])) (g.bound hz)
    (by rw [map_zero, add_zero, sub_self, norm_zero]; payfund [])

lemma elliptic (hx : x ∈ S.dom) {y} (hy : y ∈ S.dom) (z : R3) :
    (2 / geo p * intensity .heat p S q.axes y F t) * (dot z (aim q.axes 0)) ^ 2 ≤
      dot z (S.var p F t x z) := by
  let v := col 0 (S.R h q F t x)
  have column : S.Y p F t x v = bleach p h q • aim q.axes 0 := by
    rw [← size_eq]
    exact (spread g.reg.pos g.toOrdered).column (g.bound hx).dual 0
  have w := norm_dot_le (transp (S.Y p F t x) z) v
  rw [dot_transp, column, dot_smul_right, norm_mul] at w
  rw [variance, ← sq_abs (dot z _)]
  have pos : 0 < bleach p h q := by unfold bleach; payfund [g.reg.pos, g.pos]
  payfund [pos, (g.spectrum hy .heat).1, (g.spectrum hy .heat).2, w, (g.bound hx).col_bound 0]

lemma axial (hx : x ∈ S.dom) {K} (k : 1 ≤ K)
    (caps : Caps p h (boost p / K) (uHeat p) q) :
    ‖S.var p F t x - intensity .heat p S q.axes x F t • pole q.axes‖ ≤
      (K ^ 2)⁻¹ * p.V ^ (-0.03 : ℝ) := by
  rw [intensity_eq g.reg.pos g.toOrdered, factor_heat, ← size_eq, ← weight_eq]
  refine ((spread g.reg.pos g.toOrdered).error (g.bound hx).inverse (g.bound hx).inverse
    (by rw [sub_self, norm_zero])).trans ?_
  rw [size_eq, mul_zero, zero_add]
  have a := caps.axial
  unfold bleach at a ⊢
  payfund [g.reg.pos, g.pos, g.pos_e, k, a]

end Frame

end Spectrum

/-! ## Grid calibration

At each time, each color of intensity has its mean taken over a
grid of rotor shifts. We compare these means everywhere and across
orientations by:
1. lateral variation estimate in lowered coordinates,
2. common rotor markers on the axis,
3. quadrature accuracy.
At low depth before the tube is engaged simply use the smallness of bleach.
-/

section Kernel

open Quads

variable {p : TierBudgets} {S : Screen} {h : ℝ}

private lemma Sheet.lateral {q : Depth} {δ}
    (s : Sheet p S h δ q.axes) (hq : q.Ordered) (d : 0 < δ)
    {x} (hx : x ∈ S.dom) :
    ‖lower h q (x - q.axes.symm x 2 • aim q.axes 2)‖ ≤ q.e * (8 * δ) := by
  set v := x - q.axes.symm x 2 • aim q.axes 2
  have eq : q.axes.symm v = q.axes.symm x - q.axes.symm x 2 • unitVec 2 := by simp [v, aim]
  rw [lower, smul_apply, norm_smul]
  have lat := hq.normalize_lateral v (by simp [eq])
  rw [← q.axes.symm.norm_map v, eq] at lat
  have a := norm_le_sum_coord (q.axes.symm x - q.axes.symm x 2 • unitVec 2)
  rw [Fin.sum_univ_three] at a
  simp at a
  have u := s.port hx 0
  simp only [Lens.port, zero_smul, add_zero, map_smul] at u
  have u0 := u.1
  have u1 := u.2
  simp only [PiLp.smul_apply, smul_eq_mul] at u0 u1
  pay [a, lat, u0, u1, s.pos, d, hq.pos_e]

namespace Lamp

variable {L : Lamp} {axes : Set Axes} {T U C : ℝ}

/-- Grid mean at unit excursion time. -/
def kernel (L : Lamp) (p : TierBudgets) (S : Screen) (c : Color) (O : Axes) (x : R3) (t : ℝ) :=
  Trapezoidal.avg L.n (fun σ => intensity c p S O x (L.run O σ) t)

abbrev loss (p : TierBudgets) := p.tierBudget 97501

namespace Good

variable (g : L.Good p S axes h T U C) {O O' : Axes} (o : O ∈ axes)
  {x : R3} (hx : x ∈ S.dom)
include g o hx

lemma price (c σ t) :
    intensity c p S O x (L.run O σ) t ∈ Icc 0 (T ^ 2 * loss p) :=
  let s := (g.frame O o σ t).spectrum hx c
  ⟨le_trans (by positivity) s.1, s.2.trans
    (by payfund [(g.caps O t).max, (g.caps O t).positive])⟩

lemma dim {t} (z : L.tick t = 0) (c σ) :
    |intensity c p S O x (L.run O σ) t| ≤ T ^ 2 * p.V ^ (-0.5 : ℝ) := by
  rw [abs_of_nonneg (g.price o hx c σ t).1]
  exact ((g.frame O o σ t).spectrum hx c).2.trans
    (by payfund [g.shallow (L.q_d O z), (g.caps O t).positive])

lemma light {t} (ht : t ∈ coast p) (c σ) :
    T ^ 2 / loss p ≤ intensity c p S O x (L.run O σ) t :=
  le_trans (by payfund [g.full O t ht, g.tpos]) ((g.frame O o σ t).spectrum hx c).1

lemma cont (c) : Continuous (L.kernel p S c O x) :=
  continuous_avg (fun _ => Readout.continuous (g.sheet O o).toRegular hx p _ _ _)

lemma low (c t) : 0 ≤ L.kernel p S c O x t :=
  (avg_const g.positive (0 : ℝ)).symm.trans_le (avg_mono fun _ => (g.price o hx c _ t).1)

lemma high (c t) : L.kernel p S c O x t ≤ T ^ 2 * loss p :=
  le_trans (avg_mono (fun _ => (g.price o hx c _ t).2)) (avg_const g.positive _).le

lemma coast_low {t} (ht : t ∈ coast p) (c) : T ^ 2 / loss p ≤ L.kernel p S c O x t :=
  (avg_const g.positive _).symm.trans_le (avg_mono (g.light o hx ht c))

lemma economy {t} (ht : t ∈ coast p) :
    L.kernel p S .heat O x t ≤ C ^ 2 * L.kernel p S .comm O x t :=
  le_trans (avg_mono (fun σ => (g.frame O o σ t).coast_ratio hx
    (g.clean O o σ t ht _ hx) g.sharp)) (avg_smul ..).le

private lemma side (c t) :
    |L.kernel p S c O x t - L.kernel p S c O (O.symm x 2 • aim O 2) t| ≤
      T ^ 2 * p.V ^ (-0.063 : ℝ) := by
  rw [kernel, kernel, ← avg_sub, ← Real.norm_eq_abs]
  apply norm_avg_le
  intro σ
  have s : Sheet _ _ _ _ (L.q O t).axes := g.sheet O o
  have f := g.frame O o σ t
  exact (f.sensitivity s.convex hx (s.axis _ hx) c).trans
    (by payfund [(g.caps O t).transverse, f.pos_e, (g.caps O t).positive,
      s.lateral f.toOrdered g.dil hx, g.dil, g.scale])

omit hx in
/-- Compare on axis, to origin in another orientation. The
grid-average marker test removes the longitude translation between
them. Here `L.tick t` is nonzero so the markers are synchronized
via a common feeder. -/
private lemma active {t} (active : L.tick t ≠ 0) (c) (o' : O' ∈ axes)
    {y : ℝ} (hy : y • aim O 2 ∈ S.dom) :
    |L.kernel p S c O (y • aim O 2) t - L.kernel p S c O' 0 t| ≤
      T ^ 2 * p.V ^ (-0.5 : ℝ) := by
  obtain ⟨f, fit, tick, feeds⟩ := g.feeds t active
  let read (m : Mark) := factor c m.1
  have col {A} (a : A ∈ axes) (σ) {z : ℝ} (hz : z • aim A 2 ∈ S.dom) :
      (S.R h (L.q A t) (L.run A σ) t (z • aim A 2)).inverse =
        (f.mark L.d.w σ (h * z)).1 := by
    have e : L.d.depth f.j A = L.q A t := by rw [q, tick]
    rw [← e]
    exact (feeds A a σ).axis (e.symm ▸ g.frame A a σ t) hz
  have center : (0 : ℝ) • aim O' 2 ∈ S.dom := by
    rw [zero_smul]; exact (g.sheet _ o').origin
  have tst : Test p L.d.w f read := by
    apply test
    intro σ
    have e := col o' σ center
    rw [mul_zero] at e
    rw [← e]
    exact ⟨_, (g.frame O' o' σ t).bound center⟩
  have formula {A} (a : A ∈ axes) {z : ℝ} (hz : z • aim A 2 ∈ S.dom) :
      L.kernel p S c A (z • aim A 2) t = bleach p h (L.q O t) ^ 2 •
        Trapezoidal.avg L.n (fun σ => read (f.mark L.d.w σ (h * z))) := by
    rw [kernel, ← avg_smul]
    refine congrArg (Trapezoidal.avg L.n) (funext fun σ => ?_)
    change intensity _ _ _ (L.q A t).axes _ _ _ = _
    rw [intensity_eq g.hpos (g.caps A t).toOrdered, col a _ hz]
    rfl
  rw [← zero_smul ℝ (aim O' 2), formula o hy, formula o' center, mul_zero,
    ← smul_sub, smul_eq_mul, abs_mul]
  payfund [g.tests f read (h * y) fit tst, (g.caps O t).max, (g.caps O t).positive]

private lemma inactive {t} (z : L.tick t = 0) (c) :
    |L.kernel p S c O x t| ≤ T ^ 2 * p.V ^ (-0.5 : ℝ) := by
  rw [← Real.norm_eq_abs]
  apply norm_avg_le
  exact g.dim o hx z c

lemma uniform (o' : O' ∈ axes) (c t) :
    |L.kernel p S c O x t - L.kernel p S c O' 0 t| ≤ T ^ 2 * p.V ^ (-0.06 : ℝ) := by
  by_cases z : L.tick t = 0
  · payfund [g.inactive o hx z c, g.inactive o' (g.sheet _ o').origin z c, g.tpos]
  · exact (abs_sub_le _ _ _).trans ((add_le_add (g.side o hx c t)
      (g.active o z c o' ((g.sheet O o).axis _ hx))).trans (by payfund [g.tpos]))

end Good

/-! ### Integrated calibration -/

/-- Integrate kernel over unit time, counting transit. -/
def dose (L : Lamp) (p : TierBudgets) (S : Screen) (c : Color) (O : Axes) (x : R3) :=
  ∫ t in (0 : ℝ)..1, L.kernel p S c O x t

abbrev cost (p : TierBudgets) := p.tierBudget 97502

open intervalIntegral

private lemma tails {f : ℝ → ℝ} {D} (a : Continuous f) (h : ∀ t, f t ≤ D)
    (c : ∀ t ∈ coast p, f t ≤ 0) : (∫ t in (0 : ℝ)..1, f t) ≤ 2 * transit p * D := by
  have pos := (flight p).pos.le
  have mid : transit p ≤ 1 - transit p := by
    have : transit p ≤ 1 / 2 := by payfund []
    linarith
  have bound {x y B : ℝ} (e : x ≤ y) (r : ∀ t ∈ Icc x y, f t ≤ B) :
      (∫ t in x..y, f t) ≤ (y - x) * B :=
    (integral_mono_on e (a.intervalIntegrable ..) intervalIntegrable_const r).trans
      (integral_const _).le
  have i := a.intervalIntegrable (μ := MeasureTheory.volume)
  rw [← integral_add_adjacent_intervals (i 0 (1 - transit p)) (i ..),
    ← integral_add_adjacent_intervals (i 0 (transit p)) (i ..)]
  refine (add_le_add (add_le_add (bound pos (fun t _ => h t)) (bound mid c))
    (bound (sub_le_self _ pos) (fun t _ => h t))).trans ?_
  exact (by ring : _ = _).le

namespace Good

variable (g : L.Good p S axes h T U C) {O O' : Axes} (o : O ∈ axes)
  {x : R3} (hx : x ∈ S.dom)
include g o hx

lemma doses (c) : L.dose p S c O x ∈ Icc (T ^ 2 / cost p) (T ^ 2 * cost p) := by
  have a := g.cont o hx c
  unfold dose
  constructor
  · have h := tails (continuous_const.sub a)
      (fun t => sub_le_self _ (g.low o hx c t))
      (fun t ht => sub_nonpos.mpr (g.coast_low o hx ht c))
    dsimp only [Pi.sub_apply] at h
    rw [integral_sub intervalIntegrable_const (a.intervalIntegrable ..), integral_const,
      sub_zero, one_smul, sub_le_comm] at h
    refine le_trans ?_ h
    rw [le_sub_iff_add_le]
    payfund [g.tpos]
  · refine (integral_mono_on zero_le_one (a.intervalIntegrable ..) intervalIntegrable_const
      (fun t _ => g.high o hx c t)).trans ?_
    rw [integral_const, sub_zero, one_smul]
    payfund [g.tpos]

lemma flat (o' : O' ∈ axes) (c) :
    |L.dose p S c O x - L.dose p S c O' 0| ≤ T ^ 2 * p.V ^ (-0.06 : ℝ) := by
  unfold dose
  rw [← integral_sub ((g.cont o hx c).intervalIntegrable ..)
    ((g.cont o' (g.sheet _ o').origin c).intervalIntegrable ..), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (fun t _ => g.uniform o hx o' c t)).trans ?_
  rw [sub_zero, abs_one, mul_one]

/-- Dose ratio bounded *absolutely*, across points and orientations. -/
lemma sharp_cost (o' : O' ∈ axes) :
    L.dose p S .heat O x ≤ (32 * C ^ 2) * L.dose p S .comm O' 0 := by
  have a := g.cont o hx .heat
  have b : Continuous (fun t => C ^ 2 * L.kernel p S .comm O x t) :=
    continuous_const.mul (g.cont o hx .comm)
  have h := tails (a.sub b)
    (fun t => (sub_le_self _ (mul_nonneg (sq_nonneg _) (g.low o hx .comm t))).trans
      (g.high o hx .heat t))
    (fun t ht => sub_nonpos.mpr (g.economy o hx ht))
  dsimp only [Pi.sub_apply] at h
  rw [integral_sub (a.intervalIntegrable ..) (b.intervalIntegrable ..), integral_const_mul,
    sub_le_iff_le_add] at h
  apply h.trans
  rw [← dose]
  payfund [sub_le_iff_le_add.mp (abs_le.mp (g.flat o hx o' .comm)).2,
    (g.doses o' (g.sheet _ o').origin .comm).1, g.sharp, g.tpos]

end Good
end Lamp

end Kernel

/-! ## Calibrated intervals

Tour the grid once in a window of width `w`. In the heat setting
choose width for target exposure at the origin; account for idle
variance separately. Run a full clock using heat intensity at the
origin; its frame-by-frame comparison even away from the origin ensures
a lower bound of directional covariance on every subinterval.

In the talk setting occupy the whole slot, either orientation;
the Schur mass target is the same.
-/

section Calibrate

open Lamp intervalIntegral

variable {p : TierBudgets} {S : Screen} {h a z w T U C : ℝ} {O : Axes} {axes : Set Axes}
  {L : Lamp} {b : Booth} {seat : ℝ}

lemma intensity_eq_of {F G : Motion} {t s x} (e : S.var p F t x = S.var p G s x) (d) :
    intensity d p S O x F t = intensity d p S O x G s := by
  unfold intensity gram
  rw [e]

private lemma meter (r : S.Regular h) {x} (hx : x ∈ S.dom) (d) :
    Sensor univ (intensity d p S O x) where
  continuous F := Readout.continuous r hx p F O d
  local_eq e := intensity_eq_of (by simp only [var, Y, D, place, funext fun y => e (mem_univ y)]) _

/-- Exposure in either color on an interval. -/
def exposure (p : TierBudgets) (S : Screen) (O : Axes) (G : Motion)
    (d : Color) (x : R3) (a z : ℝ) :=
  ∫ t in a..z, intensity d p S O x G t

/-- Unit tour in a window, with periodic projection. -/
structure Exposure (L : Lamp) (p : TierBudgets) (S : Screen) (axes : Set Axes) (O : Axes)
    (h T U C a z w : ℝ) (G : Motion) : Prop extends L.Good p S axes h T U C where
  facing : O ∈ axes
  duration : z - a ∈ slotLen p
  active : 0 < w
  fits : w ≤ z - a
  moment (t) (ht : t ∈ Icc a z) : ∃ σ s,
    S.View p h G t (L.q O s) ∧
    ∀ x ∈ S.dom, S.var p G t x = S.var p (L.run O σ) s x
  /-- Total exposure from the periodic motion's intensity equals
  grid dose × tour width, plus idle contribution. -/
  formula (d) {x} (hx : x ∈ S.dom) :
    exposure p S O G d x a z =
      w * L.dose p S d O x +
      (z - a - w) * intensity d p S O x (L.run O 0) 1
  park (t) : a + w ≤ t → t ≤ z → G t = id

/-- Draw a loop painting specified geometry. The guarantee on the
periodized motion stays valid in any larger stroke obtained by chaining
loops (we require exact motion agreement on this subinterval). -/
def Paints (b : Booth) (seat a z : ℝ) (P : Motion → Prop) : Prop :=
  ∃ F, (b.budget seat).Event a z F ∧ F z = id ∧
    ∀ {x y G}, (b.budget seat).Event x y G → EqOn G F (Icc a z) → P (G.per b.L)

lemma Paints.imp {P Q} (h : Paints b seat a z P) (f : ∀ {G}, P G → Q G) :
    Paints b seat a z Q := by
  obtain ⟨F, e, u, p⟩ := h
  exact ⟨F, e, u, fun g r => f (p g r)⟩

private lemma expose (H : House p b)
    (g : L.Good p S axes h T U C) (bill : L.Bills p b seat axes)
    (o : O ∈ axes) (dur : z - a ∈ slotLen p)
    (fund : (p.tierBudget 99000)⁻¹ ≤ w) (fits : w ≤ z - a) :
    Paints b seat a z (Exposure L p S axes O h T U C a z w) := by
  obtain ⟨P, tour, pend, ev⟩ := bill O o
  let c := a + w
  have cw : c - a = w := by simp [c]

  have wp : 0 < w := by payfund [fund]
  have ac : a < c := sub_pos.mp (cw.trans_gt wp)
  have cz : c ≤ z := by linarith
  let F := P.slot a c
  have e : (b.budget seat).Event a c F := ev _ _ (cw.symm ▸ fund)
  have idle (t) (ht : c ≤ t) : F t = id := by
    rw [e.stop t ht, Motion.slot_apply, cw, div_self wp.ne', pend]
  refine ⟨F, e.seq (.refl (EventAPI.valid _ H.toGood) cz), idle _ cz, ?_⟩
  intro _ _ G hG eq

  have stage := tiles H hG
  have visit (t) (ht : t ∈ Icc a z) : ∃ σ s, G t = L.run O σ s := by rw [eq ht]; exact tour.visit _
  have varEq t (ht : t ∈ Icc a z) x (hx : x ∈ S.dom) :
      S.var p (G.per b.L) t x = S.var p G t x := by
    obtain ⟨σ, s, e⟩ := visit t ht
    exact ((g.frame O o σ s).congr e).eq_var stage hx
  refine ⟨g, o, dur, wp, fits, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨σ, s, e⟩ := visit t ht
    refine ⟨σ, s, ((g.frame O o σ s).congr e).view stage, fun x hx => (varEq t ht _ hx).trans ?_⟩
    simp only [var, Y, D, place, e]
  · intro d x hx
    let m := intensity d p S O x
    have sens : Sensor univ m := meter (g.sheet _ o).toRegular hx d
    have cont := sens.continuous F
    change (∫ t in a..z, m _ t) = _ + _ * m _ 1
    have ht : ∀ t ∈ uIcc a z, m (G.per b.L) t = m F t := by
      rw [uIcc_of_le (ac.le.trans cz)]
      intro t ht
      apply intensity_eq_of
      rw [varEq t ht _ hx]
      simp only [var, Y, D, place, eq ht]
    rw [integral_congr ht, ← integral_add_adjacent_intervals (cont.intervalIntegrable a c)
      (cont.intervalIntegrable ..)]
    apply congrArg₂ (· + ·)
    · rw [sens.retime (G := P) ac (fun _ _ _ _ => rfl), tour.measure sens, cw]; rfl
    · rw [show z - a - w = z - c from sub_sub .., ← smul_eq_mul, ← integral_const]
      refine integral_congr ?_
      rw [uIcc_of_le cz]
      exact fun t ht => sens.local_eq ((idle t ht.1).trans (g.stop O o 0).symm ▸ eqOn_refl ..)
  · intro t ht hz
    exact (hG.supp.periodization (pos_L H) (room H)).id (pos_L H)
      ((eq ⟨ac.le.trans ht, hz⟩).trans (idle t ht))

variable {G : Motion} {K : ℝ}

namespace Exposure

section

variable (e : Exposure L p S axes O h T U C a z w G)
include e

lemma regular : S.Regular h := (e.sheet O e.facing).toRegular

lemma center : 0 ∈ S.dom := (e.sheet O e.facing).origin

lemma dose_increment (u v) :
    exposure p S O G .heat 0 a v - exposure p S O G .heat 0 a u =
      exposure p S O G .heat 0 u v :=
  integral_interval_sub_left
    ((Readout.continuous e.regular e.center p G O .heat).intervalIntegrable ..)
    ((Readout.continuous e.regular e.center p G O .heat).intervalIntegrable ..)

omit e in
lemma nonneg {u v} (i : u ≤ v) : 0 ≤ exposure p S O G .heat 0 u v := by
  apply integral_nonneg i
  intro t _
  rw [intensity, pick, gram, variance]
  exact sq_nonneg _

/-- Integrate ellipticity over any subinterval. -/
lemma cov_lower {x} (hx : x ∈ S.dom) {u v} (ha : a ≤ u) (i : u ≤ v) (hz : v ≤ z) (y) :
    2 / geo p * exposure p S O G .heat 0 u v * (dot y (aim O 0)) ^ 2 ≤
      dot y (S.cov p G u v x y) := by
  let P : Mat 3 3 →L[ℝ] ℝ := (dotCLM ℝ y).comp (ContinuousLinearMap.apply ℝ R3 y)
  have c := cont_var e.regular hx p G
  have d := Readout.continuous e.regular e.center p G O .heat
  change _ ≤ P (S.cov p G u v x)
  rw [cov, ← P.intervalIntegral_comp_comm (c.intervalIntegrable ..), exposure,
    ← integral_const_mul, ← integral_mul_const]
  apply integral_mono_on i ((d.intervalIntegrable ..).const_mul _ |>.mul_const _)
    ((P.continuous.comp c).intervalIntegrable ..)

  intro t ht
  obtain ⟨σ, s, _, eq⟩ := e.moment t (Icc_subset_Icc ha hz ht)
  rw [Function.comp_apply, eq _ hx, intensity_eq_of (eq _ e.center)]
  exact (e.frame O e.facing σ s).elliptic hx e.center y

end

/-! ### Heat -/

private lemma targeted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {g : ℝ → ℝ} {b : E} (c : Continuous f) (d : Continuous g)
    {s r : ℝ} (hs : 0 < s)
    (h : ∀ t ∈ uIoc a z, ‖f t - g t • b‖ ≤ r) :
    ‖s • (∫ t in a..z, f t) - b‖ ≤
      s * (r * |z - a| + |(∫ t in a..z, g t) - s⁻¹| * ‖b‖) := by
  rw [← smul_inv_smul₀ hs.ne' b, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le,
    smul_inv_smul₀ hs.ne']
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∫ t in a..z, g t) • b) _).trans ?_
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  apply add_le_add _ le_rfl
  have j : Continuous (fun t => g t • b) := d.smul continuous_const
  rw [← intervalIntegral.integral_smul_const, ← integral_sub (c.intervalIntegrable ..)
    (j.intervalIntegrable ..)]
  exact norm_integral_le_of_norm_le_const h

variable (e : Exposure L p S axes O h (boost p / K) (uHeat p) C a z w G)
  (k : 1 ≤ K) (eq : w * L.dose p S .heat O 0 = (K ^ 2)⁻¹) {x : R3}
include e k eq

omit k in
private lemma exposed : (K ^ 2)⁻¹ ≤ exposure p S O G .heat 0 a z := by
  rw [e.formula .heat e.center, eq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e.fits)
    (e.price e.facing e.center .heat 0 1).1)

private lemma cal (hx : x ∈ S.dom) :
    ‖K ^ 2 • S.cov p G a z x - pole O‖ ≤ p.V ^ (-0.02 : ℝ) := by
  refine (targeted (r := (K ^ 2)⁻¹ * p.V ^ (-0.03 : ℝ)) (cont_var e.regular hx p G)
    (Readout.continuous e.regular hx p G O .heat) (by payfund [k]) ?_).trans ?_
  · rw [uIoc_of_le (sub_nonneg.mp (e.active.le.trans e.fits))]
    intro t ht
    obtain ⟨σ, s, _, v⟩ := e.moment t (Ioc_subset_Icc_self ht)
    rw [v _ hx, intensity_eq_of (v _ hx)]
    exact (e.frame O e.facing σ s).axial hx k (e.caps O s)
  · rw [← exposure, e.formula _ hx]
    have err :
        |w * L.dose p S .heat O x - (K ^ 2)⁻¹| ≤
        w * ((boost p / K) ^ 2 * p.V ^ (-0.06 : ℝ)) := by
      rw [← eq, ← mul_sub, abs_mul]
      payfund [k, e.active, e.flat e.facing hx e.facing .heat]
    rw [add_sub_right_comm]
    payfund [err, e.duration.1, e.duration.2, e.active, e.fits, k,
      e.dim e.facing hx e.final .heat 0, norm_pole O]

lemma heat (fits_half : a + w ≤ (a + z) / 2) : S.Heat p h O K G a z where
  view t ht :=
    let ⟨_, s, v, _⟩ := e.moment t ht
    ⟨_, v, rfl, (e.caps O s).heat k⟩
  cal _ hx := e.cal k eq hx
  park t ht := e.park t (fits_half.trans ht.1) ht.2
  clock := by
    let total := exposure p S O G .heat 0 a z
    have lo : (K ^ 2)⁻¹ ≤ total := e.exposed eq
    have pos : 0 < total := by payfund [lo, k]
    refine ⟨fun t => exposure p S O G .heat 0 a t / total, by simp [exposure],
      div_self pos.ne', ?_, ?_, ?_⟩
    · exact ((continuous_primitive (Readout.continuous e.regular e.center p G O
        .heat).intervalIntegrable a).div_const _).continuousOn
    · intro u _ v _ i
      rw [← sub_nonneg, ← sub_div, e.dose_increment]
      exact div_nonneg (nonneg i) pos.le
    intro x hx u v ha i hz y
    refine le_trans ?_ (e.cov_lower hx ha i hz y)
    rw [← sub_div, e.dose_increment]
    have n : 0 ≤ exposure p S O G .heat 0 u v := nonneg i
    exact mul_le_mul_of_nonneg_right (by payfund [lo, k, pos, n]) (sq_nonneg _)

end Exposure

/-- Heat by a tour, tuning width. -/
theorem Lamps.heat (lamps : Lamps p C) (H : House p b)
    (cell : PitchOK p h) (k : K ∈ Icc 1 (p.tierBudget 225000))
    (dur : z - a ∈ slotLen p) {δ} (girth : Girth p seat δ)
    (key : Key p S seat h δ O) :
    Paints b seat a z (fun G => S.Heat p h O K G a z) := by
  obtain ⟨L, g, bill⟩ := lamps (S := S) (axes := {O}) H (targets_heat cell k) girth
    (fun _ i => (mem_singleton_iff.mp i).symm ▸ key)
  have d := g.doses (mem_singleton O) key.origin .heat
  let w := (K ^ 2)⁻¹ / L.dose p S .heat O 0
  have fund : (p.tierBudget 99000)⁻¹ ≤ w := by
    unfold w; payfund [k.1, d.1, d.2]
  have fits : w ≤ (z - a) / 2 := by
    unfold w; payfund [k.1, d.1, dur.1]
  exact (expose H g bill (mem_singleton O) dur fund (by payfund [fits, fund])).imp (fun e =>
    e.heat k.1 (div_mul_cancel₀ _ (by payfund [k.1, d.1])) (by linarith only [fits]))

/-! ### Communication -/

/-- Choose calibration for this width. Can run communications at
other orientations with no change in calibration. -/
theorem Lamps.broadcast (lamps : Lamps p C) (H : House p b)
    (cell : PitchOK p h) (dur : w ∈ slotLen p) {δ} (girth : Girth p seat δ)
    (key : ∀ O ∈ axes, Key p S seat h δ O) (o : O ∈ axes) (hard : 32 * C ^ 2 ≤ p.hard) :
    ∃ s : Setting p, s.h = h ∧ LegalPath s ∧
      ∀ a z, z - a = w → ∀ A ∈ axes,
        Paints b seat a z (fun G => S.Comm s A G a z) := by
  obtain ⟨L, g, bill⟩ := lamps H (targets_comm cell) girth key
  let s : Setting p := ⟨h, (⟨h, 0⟩ : Setting p).N0 * w * L.dose p S .comm O 0⟩
  have rate : s.μ = s.N0 * w * L.dose p S .comm O 0 := rfl
  have n : 0 < s.N0 := by unfold Setting.N0; payfund [show 0 < s.h from g.hpos]
  have d := g.doses o (g.sheet _ o).origin .comm
  refine ⟨s, rfl, ?_, ?_⟩
  · refine ⟨cell, ?_, ?_⟩ <;> rw [rate] <;> payfund [n, d.1, d.2, dur.1, dur.2]
  rintro a z rfl A aO
  apply (expose H g bill aO dur (by payfund [dur.1]) le_rfl).imp
  intro G e
  have formula (d) {x} (hx : x ∈ S.dom) :
      (∫ t in a..z, s.N0 * intensity d p S A x G t) =
        s.N0 * (z - a) * L.dose p S d A x := by
    rw [integral_const_mul, ← exposure, e.formula _ hx, sub_self, zero_mul, add_zero, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, s, v, _⟩ := e.moment t ht
    exact ⟨_, v, rfl, (e.caps A s).comm⟩
  · intro x hx
    change |(∫ t in a..z, s.N0 * intensity .comm _ _ A x _ t) - _| ≤ _
    rw [formula _ hx, rate, ← mul_sub, abs_mul]
    payfund [e.flat aO hx o .comm, d.1, n, dur.1]
  · intro x hx
    rw [rate, mul_left_comm]
    exact (formula .heat hx).trans_le
      (mul_le_mul_of_nonneg_left ((e.sharp_cost aO hx o).trans (by payfund [hard, d.1]))
        (by payfund [n, dur.1]))

end Calibrate

end VorticityPreparation.LayerGeneration.Purify.Iris

end

end OAI.MathematicalPhysics.NavierStokes
