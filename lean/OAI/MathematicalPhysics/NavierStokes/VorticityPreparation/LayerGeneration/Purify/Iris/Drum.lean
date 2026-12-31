module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.MarkerGrid
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Circuit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Sweep

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleWinding
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Flux.AdaptedFrameEstimates


open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.Quadrature OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Iris

open Set Metric Filter
open scoped ContDiff Topology FastVector
open LocalizedVorticity LocalizedVorticity.Lens VortexWinding Light Screen

/-! ## Winding film supply

We use a grid criterion uniform over analytic marker observables with
a given calculus bound. Translation along the axis is then invisible to
high accuracy in their grid averages.
-/

section Films

open Quads

abbrev ticket (p : TierBudgets) := rate p ^ (10 ^ 8 : ℕ)

def Test (p : TierBudgets) (w : Single) (f : Feeder) (read : Mark → ℝ) : Prop :=
  ∀ (σ : ℝ), ∀ x ∈ ball (f.mark w σ 0) (ticket p)⁻¹, ∀ k,
    JetBoundAt k 1 (ticket p)⁻¹ read x (ticket p)

def MaskTests (p : TierBudgets) (w : Single) (J n : ℕ) : Prop :=
  ∀ (f : Feeder) (read : Mark → ℝ) (z : ℝ), f.Fits J (rate p) →
    Test p w f read →
    |Trapezoidal.avg n (fun σ => read (f.mark w σ z)) -
      Trapezoidal.avg n (fun σ => read (f.mark w σ 0))| ≤ p.V⁻¹

/-- Shift grid for analytic tests on the marker. -/
structure Mask (p : TierBudgets) (w : Single) (J n : ℕ) : Prop where
  positive : 0 < n
  count : (n : ℝ) ≤ p.tierBudget 97501
  tests : MaskTests p w J n

/-- A choice of sharp data, to become a circuit after dilation. -/
structure Film where
  w : Single
  J : ℕ
  P : ℝ
  n : ℕ

def Film.spool (m : Film) (p : TierBudgets) (δ : ℝ) : Spindle :=
  ⟨m.w, m.J, m.P, rate p, δ⟩

structure Film.Good (m : Film) (p : TierBudgets) (D E C : ℝ) : Prop extends
    m.w.FitSharp m.J m.P D E C, Mask p m.w m.J m.n where
  cheap : m.P ≤ p.tierBudget 0

def Films (p : TierBudgets) (C : ℝ) : Prop :=
  ∀ D E, 1 ≤ E → E ≤ D → D ≤ E ^ 8 → D ≤ p.V → ∃ m : Film, m.Good p D E C

/-- Plug in the chosen film at a scale; the costs for step motions
come directly with it. -/
lemma Film.Good.circuit {m : Film} {p D E C} (h : m.Good p D E C) {b seat δ}
    (H : House p b) (g : Girth p seat δ) :
    ∃ r, Circuit p b seat (m.spool p δ) r := by
  have c : (m.spool p δ).Ready :=
    ⟨h.toLaw,
      by change 100 ≤ rate p; payfund [],
      by change m.P ≤ rate p; payfund [h.cheap],
      g.pos,
      by change δ⁻¹ ≤ rate p; payfund [g.pos, g.lower],
      by change δ ≤ rate p; payfund [g.pos, g.upper, g.ok.2]⟩
  obtain ⟨r, l⟩ := H.lease g.ok
  have a := c.arm l.does
    (show δ * (4 * m.P) ≤ _ by payfund [l.size, h.cheap, g.pos, g.upper])
    (show m.P * max δ δ⁻¹ ≤ _ by payfund [h.cheap, g.pos, g.lower, g.upper, g.ok.2])
  exact ⟨r, l, c, a.win, rfl, h.cheap⟩

open Symbol hiding Depth

section
variable [Scale] {p : RepresentativeSequence TierBudgets} (h : Sun p) {s : ℝ} (hs : 0 < s)
  (e : Ev i, rate (p i) = scalePower s i) {w : RepresentativeSequence Single}

private lemma price {i} (he : rate (p i) = scalePower s i) :
    scalePower (10 ^ 4 * (10 ^ 4 * s)) i = ticket (p i) := by
  unfold ticket
  rw [he, show 10 ^ 4 * (10 ^ 4 * s) = s * ((10 ^ 8 : ℕ) : ℝ) by push_cast; ring,
    scalePower_mul_natCast, Pi.pow_apply]

include e in
private lemma test_symbol {f : RepresentativeSequence Feeder} {H : RepresentativeSequence (Mark → ℝ)}
    (g : Ev i, Test (p i) (w i) (f i) (H i))
      (σ : RepresentativeSequence ℝ) (x : RepresentativeSequence Mark)
    (hx : (fun i => x i - (f i).mark (w i) (σ i) 0) ≺ scalePower (-(10 ^ 4 * (10 ^ 4 * s)))) :
    SymbolAt (scalePower (-(10 ^ 4 * (10 ^ 4 * s)))) H x (scalePower (10 ^ 4 * (10 ^ 4 * s))) := by
  refine GJetAt.of_jetNorm fun k _ => ⟨_, _, Growth.refl _, Growth.refl _, ?_⟩
  filter_upwards [e, g, hx.lt] with i he hi near
  rw [abs_scalePower, scalePower_neg, Pi.inv_apply, price he] at near ⊢
  exact hi (σ i) (x i) (by rwa [mem_ball, dist_eq_norm]) _

include h in
private lemma accurate {x : RepresentativeSequence ℝ} (hx : Rapid x) : Ev i, |x i| ≤ (p i).V⁻¹ := by
  filter_upwards [rapid_iff_le_scalePower.mp (hx.mul h.poly) 0] with i hi
  simp only [Pi.mul_apply, scalePower_zero, Pi.one_apply, norm_mul, Real.norm_eq_abs] at hi
  payfund [hi]

include h hs e in
private lemma mask {J n} (g : MarkerGrid w J (10 ^ 4 * s) n) :
    Ev i, Mask (p i) (w i) (J i) (n i) := by
  have growth : (fun i => rate (p i)) ≼ scalePower (10 ^ 4 * s) := by
    apply Growth.of_le
    filter_upwards [e] with i he
    rw [he, Real.norm_eq_abs, abs_scalePower, abs_scalePower]
    exact scalePower_mono (by linarith) i
  have tests : Ev i, MaskTests (p i) (w i) (J i) (n i) := by
    unfold MaskTests
    exact holds_all.mpr fun _ => holds_all.mpr fun _ => holds_all.mpr fun z =>
      holds_imp.mpr fun hf => holds_imp.mpr fun ht =>
        accurate h (g.test growth hf (test_symbol e ht) z)
  filter_upwards [e, g.pos, g.small, tests] with i he hn ct t
  rw [show 10 ^ 9 * (10 ^ 4 * s) = s * ((10 ^ 13 : ℕ) : ℝ) by push_cast; ring, scalePower_mul_natCast,
    Pi.pow_apply, ← he] at ct
  exact ⟨hn, ct.trans (by payfund []), t⟩

end

/-- A fixed sharp constant works for the whole supply.

Existence of films uses the ultrafilter: to get one and the same grid
size for *all* standard-order-controlled tests, use the nonresonance
criterion of `Marker.exists_grid` (so we ask for literal bounds
through all jet orders in `Test`). -/
theorem films :
    ∃ C ≥ 1, ∀ [Scale] {p}, Sun p → Ev i, Films (p i) C := by
  obtain ⟨C, hc, g⟩ := exists_coil_sharp
  refine ⟨C, hc, ?_⟩
  intro _ p h
  obtain ⟨s, hs, e⟩ := h.power
  unfold Films
  refine holds_all.mpr fun D => holds_all.mpr fun E =>
    holds_imp.mpr fun hE => holds_imp.mpr fun hD =>
    holds_imp.mpr fun asp => holds_imp.mpr fun top => ?_
  have poly : PolyGrowth D := by
    apply h.poly.mono
    filter_upwards [hE, hD, top] with i x y z
    payfund [x, y, z]
  obtain ⟨w, J, P, hP, hw⟩ := g D E hE hD poly
  have hpoly := hP.trans_polyGrowth (PolyGrowth.const (1 : ℝ))
  have maxDeg : PolyGrowth (fun i => (w i).m ^ J i) := by
    have bound := hpoly.mul poly
    apply (bound.mul bound).mono
    filter_upwards [hw] with i f
    rw [Single.m, mul_pow]
    simp only [Pi.mul_apply]
    pay [one_le_pow₀ (n := J i) f.e_one, f.d_pow.2, pow_le_pow_left₀ (by positivity) f.e_le_d (J i)]
  have ratio : Ev i, (w i).d ≤ (w i).e ^ 8 := by
    filter_upwards [hw, asp] with i f u using f.aspect_pow _ (by decide) u
  obtain ⟨n, grid⟩ := Marker.exists_grid (show 0 < 10 ^ 4 * s by positivity) hP maxDeg
    (hw.mono fun _ f => f.toLaw) ratio
  filter_upwards [hw, mask h hs e grid, (hP.trans_smaller h.reserve).lt] with i f a t
  exact ⟨⟨_, _, _, _⟩, f, a, by payfund [t]⟩

end Films

/-! ## Coast ratio

At full winding (or any completed step), the normalized frame
cleanly separates its first column from the other two in angle
by an absolute amount. Equivalently, we bound the norm of the
projection to that column parallel to the others.

This is for a ratio of two strengths; it is where we use the
sharp model slope.
-/

section Separation

/-- Alignment of a pose with a winding feeder. -/
def Feeds (S : Screen) (h : ℝ) (F : Motion) (t : ℝ) (d : Spindle)
    (O : Axes) (σ : ℝ) (f : Feeder) : Prop :=
  ∀ X ∈ S.dom, S.R h (d.depth f.j O) F t X =
    fderiv ℝ (f.showAt d.w σ) (O.symm (h • X)) * wDiag d.w f.j

variable {p : TierBudgets} {S : Screen} {h : ℝ} {F : Motion} {t : ℝ} {d : Spindle}
  {O : Axes} {σ : ℝ} {f : Feeder}

lemma Feeds.axis (a : Feeds S h F t d O σ f) (g : Frame p S h F t (d.depth f.j O))
    {x : ℝ} (hx : x • aim O 2 ∈ S.dom) :
    (S.R h (d.depth f.j O) F t (x • aim O 2)).inverse =
      (f.mark d.w σ (h * x)).1 := by
  rw [inverse_eq_adjug_of_det (g.det_R hx), a _ hx, smul_smul,
    map_smul, aim, O.symm_apply_apply]
  rfl

/-- Marker data from poses with the common post-motion. -/
lemma Circuit.feeds {b seat r E} (c : Circuit p b seat d r) (e : Entrance p S h d r O σ E)
    (tau : f.τ = d.δ⁻¹) (pose : F t = f.post f.t ∘ d.wound E f.j) :
    Feeds S h F t d O σ f := by
  intro X hx
  have n := e.domain.mem_nhds hx
  exact f.read e.pos (((e.smooth_place F t).contDiffAt n).differentiableAt (by simp)) (by
    filter_upwards [n] with x hx
    rw [Feeder.showAt, tau, inv_inv, place, pose, Function.comp_apply, Function.comp_apply,
      c.wound e _ _ hx]
    rfl)

/-- First column separated from span of others. -/
def Clean (K : ℝ) (M : Mat 3 3) : Prop :=
  ∀ v, ‖M (unitVec 0)‖ * |v 0| ≤ K * ‖M v‖

namespace Clean

variable {K : ℝ} {M : Mat 3 3}

lemma diag (g : Clean K M) (s) : Clean K (M * matDiag s) := by
  intro v
  rw [mul_apply_eq_comp, matDiag_unitVec, map_smul, norm_smul,
    mul_comm ‖s 0‖, mul_assoc, Real.norm_eq_abs, ← abs_mul, ← matDiag_apply]
  exact g _

lemma smul (g : Clean K M) (a : ℝ) : Clean K (a • M) := by
  intro v
  rw [smul_apply, smul_apply, norm_smul, norm_smul, mul_assoc, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (g v) (norm_nonneg _)

end Clean

/-- A fixed condition budget for the circular chart. -/
structure Round (B : ℝ) : Prop where
  one : 1 ≤ B
  well_conditioned : ∀ x ∈ ctube 1 1, ‖fderiv ℝ volumeCoordinates x‖ ≤
    B ∧ ‖(fderiv ℝ volumeCoordinates x).inverse‖ ≤ B

lemma rounded : ∃ B, Round B := by
  obtain ⟨B, pos, bound⟩ := Flux.circFrame_bound
  refine ⟨B, pos, fun _ hx => ?_⟩
  rw [← Flux.circFrame_eq (unit_radius hx)]
  exact (bound _ (volumeCoordinates_mem_room hx)).2

lemma Clean.circle {B K} {M : Mat 3 3} (g : Clean K M) (b : Round B) {x}
    (hx : x ∈ ctube 1 1) (hk : 0 < K) :
    Clean (B ^ 2 * K) (fderiv ℝ volumeCoordinates x * M) := by
  set L := fderiv ℝ volumeCoordinates x
  intro v
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  have ⟨fwd, bwd⟩ := b.well_conditioned _ hx
  have unit : L.det ≠ 0 := (det_volumeCoordinates (unit_radius hx)).trans_ne one_ne_zero
  have h := L.inverse.le_of_opNorm_le bwd (L (M v))
  rw [← mul_apply_eq_comp, mat_inverse_mul unit] at h
  change ‖M v‖ ≤ _ at h
  pay [hk, b.one, g v, L.le_of_opNorm_le fwd (M (unitVec 0)), h]

/-! ### Triangular recurrence -/

structure Crisp (w : Single) (C : ℝ) : Prop extends w.Base where
  smooth : LocallyGevrey w.c
  big : 1 ≤ C
  slope (z : ℝ) : ‖deriv w.c z‖ ≤ C * w.m

lemma Film.Good.crisp {m : Film} {D E C} (h : m.Good p D E C) (hc : 1 ≤ C) :
    Crisp m.w C := by
  refine ⟨h.toBase, ?_, hc, h.slope⟩
  exact fun _ => ⟨_, inv_pos.mpr (zero_lt_one.trans_le h.one_le), _,
    Eventually.of_forall fun _ k => h.c_jet k _⟩

namespace Crisp

variable {w : Single} {C : ℝ} (g : Crisp w C)
include g

lemma diff : Differentiable ℝ w.turn :=
  fun _ => (gev_coil g.smooth _).differentiableAt

lemma iter (j : ℕ) : Differentiable ℝ (w.turns j) := g.diff.iterate _

private lemma col (x) : fderiv ℝ w.turn x (unitVec 0) = w.X 1 • unitVec 0 := by
  rw [Single.turn, fderiv_coil g.smooth, Single.X, pow_one]
  exact Clasp.vec_ext (by simp) (by simp) (by simp)

/-- Weight the axial signal heavily enough that its gain covers
every possible first-component cancellation. -/
private lemma rise (x v : R3) :
    w.X 1 * (|v 0| + 2 * C * |v 2|) ≤
      |fderiv ℝ w.turn x v 0| + 2 * C * |fderiv ℝ w.turn x v 2| := by
  have small : w.X 1 ≤ w.m / 2 := by
    rw [Single.X, pow_one]
    pay [g.m_one, g.d_one, g.b_ge]
  let y := deriv w.c (x 2) 0
  rw [mul_add, Single.turn, fderiv_coil g.smooth]
  change _ ≤ |v 0 / _ + v 2 * y| + 2 * C * |w.m * v 2|
  rw [div_eq_inv_mul, ← pow_one (w.b * w.d)]
  have a : w.X 1 * |v 0| ≤ |w.X 1 * v 0 + v 2 * y| + |v 2 * y| := by
    simpa [abs_mul, abs_of_pos (g.X_pos 1)] using
      abs_sub (w.X 1 * v 0 + v 2 * y) (v 2 * y)
  refine (add_le_add_left a _).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  have hy : |y| ≤ C * w.m := (PiLp.norm_apply_le _ _).trans (g.slope _)
  rw [abs_mul, abs_mul, abs_of_pos g.m_pos]
  apply (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul_of_nonneg_right small (by pay [g.big]))).trans
  exact (by ring : _ = _).le

private lemma through (x v : R3) (j : ℕ) :
    let M := fderiv ℝ (w.turns j) x
    M (unitVec 0) = w.X j • unitVec 0 ∧
    w.X j * |v 0| ≤ |M v 0| + 2 * C * |M v 2| := by
  dsimp only
  induction j with
  | zero =>
    rw [show w.turns 0 = id from rfl, fderiv_id, Single.X_zero, one_smul, one_mul]
    exact ⟨rfl, le_add_of_nonneg_right (by pay [g.big])⟩
  | succ j ih =>
    rw [show w.turns (j + 1) = w.turn ∘ w.turns j from funext fun _ => w.turns_succ ..,
      fderiv_comp _ (g.diff _) (g.iter _ _), w.X_add]
    constructor
    · rw [ContinuousLinearMap.comp_apply, ih.1, map_smul, g.col, smul_smul]
    · rw [mul_comm _ (w.X 1), mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.2 (g.X_pos 1).le).trans (g.rise ..)

lemma triangular (x j) : Clean (8 * C) (fderiv ℝ (w.turns j) x) := by
  intro v
  obtain ⟨a, b⟩ := g.through x v j
  rw [a, norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (g.X_pos j).le]
  apply b.trans
  set y := fderiv ℝ (w.turns j) x v
  have small (i) : |y i| ≤ ‖y‖ := y.norm_apply_le _
  pay [small 0, small 2, g.big]

end Crisp

lemma Feeds.clean (a : Feeds S h F t d O σ f) (s : Sheet p S h d.δ O)
    (tau : f.τ = d.δ⁻¹) (post : f.post f.t = id)
    {B C} (b : Round B) (g : Crisp d.w C)
    {X} (hx : X ∈ S.dom) :
    Clean (B ^ 2 * (8 * C)) (S.R h (d.depth f.j O) F t X) := by
  rw [a _ hx]
  apply Clean.diag
  let x := O.symm (h • X)
  let input (v : R3) := f.τ • v + σ • unitVec 2
  have raw : input x ∈ ctube 1 1 := by unfold input; rw [tau]; exact s.port hx σ
  have y := g.turns_mem f.j raw
  have eq : f.showAt d.w σ = (f.τ⁻¹ * d.w.L ^ f.j) •
      (volumeCoordinates ∘ d.w.turns f.j ∘ input) := by
    funext v; rw [Feeder.showAt, post, id_eq, Single.chart, smul_smul]; rfl
  have jac : HasFDerivAt input (f.τ • (1 : Mat 3 3)) x :=
    (f.τ • (1 : Mat 3 3)).hasFDerivAt.add_const _
  have di := ((differentiableAt_volumeCoordinates (unit_radius y)).hasFDerivAt.comp x
    ((g.iter f.j (input x)).hasFDerivAt.comp x jac)).const_smul (f.τ⁻¹ * d.w.L ^ f.j)
  rw [eq, di.fderiv]
  apply Clean.smul
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]
  exact Clean.smul ((g.triangular (input x) f.j).circle b y (by pay [g.big])) _

end Separation

/-! ## Tuning the lamp

A drum, or set of coasting excursions synchronized at every winding
depth, for selected orientations of one screen. Target T is the nominal
bleach rate at coast, U is the nominal aspect ratio.
-/

section Drum

/-! ### Rate selection -/

abbrev uHeat (p : TierBudgets) := p.V ^ (0.04 : ℝ)

abbrev uTalk (p : TierBudgets) := p.V ^ (0.268 : ℝ)

abbrev boost (p : TierBudgets) := p.tierBudget 97520

/-- Heat/communication regime at this pitch. -/
structure Targets (p : TierBudgets) (h T U : ℝ) : Prop where
  cell : PitchOK p h
  aspect : U ∈ Icc (uHeat p) (uTalk p)
  target : T ∈ Icc p.E⁻¹ p.E

/-- Limits for intermediate frames. -/
structure Caps (p : TierBudgets) (h T U : ℝ) (q : Depth) : Prop extends q.Ordered where
  max : bleach p h q ≤ p.tierBudget 0 * T
  width : q.e / q.d ≤ p.tierBudget 0 * U
  noise : h * q.m ≤ p.V ^ (0.001 : ℝ) / U
  axial : bleach p h q ^ 2 * (q.d / q.e) ≤ T ^ 2 * p.V ^ (0.001 : ℝ) / U
  transverse : bleach p h q ^ 2 * q.e ≤ T ^ 2 * p.V ^ (-0.064 : ℝ)
  positive : 0 < bleach p h q

variable {p : TierBudgets} {h T U : ℝ}

namespace Targets

variable (t : Targets p h T U)
include t

lemma hpos : 0 < h := by payfund [t.cell.1]
lemma upos : 0 < U := by payfund [t.aspect.1]
lemma tpos : 0 < T := by payfund [t.target.1]

lemma shallow {q : Depth} (z : q.d = 1) :
    bleach p h q ≤ T * p.V ^ (-0.3 : ℝ) := by
  unfold bleach; payfund [t.cell.1, t.target.1, z]

lemma film {C} (f : Films p C) :
    ∃ m : Film, m.Good p (p.V * h * T) (p.V * h * T / U) C := by
  apply f
  · payfund [t.cell.1, t.target.1, t.aspect.2, t.upos]
  · payfund [t.hpos, t.tpos, t.aspect.1]
  · payfund [t.cell.1, t.target.1, t.aspect.2, t.upos]
  · payfund [t.cell.2, t.hpos, t.target.2, t.tpos]

lemma caps {m : Film} {C} (g : m.Good p (p.V * h * T) (p.V * h * T / U) C)
    {j} (hj : j ≤ m.J) (O : Axes) : Caps p h T U (wDepth m.w j O) := by
  set q := wDepth m.w j O
  have v : q.Ordered := ordered_wDepth g.toBase ..
  have hd : q.d⁻¹ ≤ p.tierBudget 0 * (p.V * h * T) :=
    (inv_inv _).trans_le ((pow_le_pow_right₀ g.d_one hj).trans
      (g.d_pow.2.trans (by payfund [t.hpos, t.tpos, g.cheap])))
  have he : q.e⁻¹ ≤ p.tierBudget 0 * (p.V * h * T / U) :=
    (inv_inv _).trans_le ((pow_le_pow_right₀ g.e_one hj).trans
      (g.e_pow.2.trans (by payfund [t.hpos, t.tpos, t.upos, g.cheap])))
  have w : q.e / q.d ≤ p.tierBudget 0 * U := by
    change _⁻¹ / _⁻¹ ≤ _
    rw [inv_div_inv, ← div_pow]
    refine (pow_le_pow_right₀ ((one_le_div (zero_lt_one.trans_le g.e_one)).mpr g.e_le_d)
      hj).trans ?_
    rw [div_pow]
    payfund [g.d_pow.1, g.d_pow.2, g.e_pow.1, t.hpos, t.tpos, t.upos, g.cheap]
  refine ⟨v, ?_, w, ?_, ?_, ?_, ?_⟩
  · unfold bleach
    payfund [hd, t.hpos, v.pos]
  · payfund [t.cell.2, t.target.2, t.hpos, t.tpos, t.upos, hd, he,
      v.det, v.pos, v.pos_e, v.pos_m]
  · unfold bleach
    payfund [hd, he, t.hpos, t.tpos, t.upos, v.pos, v.pos_e]
  · unfold bleach
    payfund [hd, w, t.cell.1, t.target.1, t.aspect.2, v.pos, v.pos_e]
  · unfold bleach; payfund [t.hpos, v.pos]

end Targets

/-! ### Drum specification -/

abbrev transit (p : TierBudgets) := (p.tierBudget 98000)⁻¹

abbrev coast (p : TierBudgets) := Icc (transit p) (1 - transit p)

lemma flight (p : TierBudgets) : Fare (transit p) (1 - transit p) := by
  have pos : 0 < transit p := by payfund []
  have small : transit p ≤ 1 / 4 := by payfund []
  exact ⟨pos, by linarith, by linarith⟩

/-- All the coasting excursions for the film, with a common
winding-depth clock. Guarantees on the chosen set of orientations. -/
structure Lamp where
  d : Spindle
  n : ℕ
  run : Axes → ℝ → Motion
  tick : ℝ → ℕ

namespace Lamp

variable (L : Lamp)

def q (O : Axes) (t : ℝ) := L.d.depth (L.tick t) O

/-- Geometry at every tick (unit time). -/
structure Good (p : TierBudgets) (S : Screen) (axes : Set Axes) (h T U C : ℝ) : Prop extends
    Targets p h T U, Mask p L.d.w L.d.J L.n where
  sheet : ∀ O ∈ axes, Sheet p S h L.d.δ O
  dil : 0 < L.d.δ
  scale : L.d.δ ≤ arena p
  frame : ∀ O ∈ axes, ∀ σ t, Frame p S h (L.run O σ) t (L.q O t)
  caps : ∀ O t, Caps p h T U (L.q O t)
  feeds : ∀ t, L.tick t ≠ 0 → ∃ f : Feeder,
    f.Fits L.d.J (rate p) ∧ f.j = L.tick t ∧
    ∀ O ∈ axes, ∀ σ, Feeds S h (L.run O σ) t L.d O σ f
  sharp : 1 ≤ C
  full : ∀ O, ∀ t ∈ coast p, T ≤ bleach p h (L.q O t)
  clean : ∀ O ∈ axes, ∀ σ, ∀ t ∈ coast p, ∀ X ∈ S.dom,
    Clean C (S.R h (L.q O t) (L.run O σ) t X)
  stop : ∀ O ∈ axes, ∀ σ, L.run O σ 1 = id
  final : L.tick 1 = 0

/-- Clock-shifted pulse guarantee for each orientation (grid tour). -/
def Bills (p : TierBudgets) (b : Booth) (seat : ℝ) (axes : Set Axes) : Prop :=
  ∀ O ∈ axes, ∃ G, GridTour (L.run O) L.n G ∧ G 1 = id ∧
    ∀ a z, (p.tierBudget 99000)⁻¹ ≤ z - a → (b.budget seat).Event a z (G.slot a z)

lemma q_d (O) {t} (z : L.tick t = 0) : (L.q O t).d = 1 := by
  change ((L.d.w.d : ℝ) ^ L.tick t)⁻¹ = 1
  rw [z, pow_zero, inv_one]

end Lamp

/-- Heat/communication tours are available. -/
def Lamps (p : TierBudgets) (C : ℝ) : Prop :=
  ∀ {b S axes h T U seat δ}, House p b → Targets p h T U → Girth p seat δ →
    (∀ O ∈ axes, Key p S seat h δ O) →
    ∃ L : Lamp, L.Good p S axes h T U C ∧ L.Bills p b seat axes

theorem lamps {B C} (b : Round B) (sharp : 1 ≤ C) (f : Films p C) :
    Lamps p (B ^ 2 * (8 * C)) := by
  classical
  intro booth S axes h T U seat δ H v g k
  obtain ⟨m, fit⟩ := v.film f
  let d := m.spool p δ
  obtain ⟨r, c⟩ := fit.circuit H g
  change Circuit p booth seat d r at c
  choose! E ent using fun O o σ => c.enter (k O o) σ
  obtain ⟨_, hr⟩ := c.ready
  let F O σ := d.haul r (E O σ)
  have ok {O} (o : O ∈ axes) (σ) : r.Seal (d.Q ^ 3) (F O σ) :=
    c.sealed hr (ent O o σ).toWin
  let path := returnTime (transit p) (1 - transit p)
  let L : Lamp :=
    { d := d
      n := m.n
      run := fun O σ => trip (transit p) (1 - transit p) (F O σ) Motion.refl
      tick := d.clock ∘ path }
  have ref := flight p
  have run {O} (o : O ∈ axes) (σ t) : L.run O σ t = F O σ (path t) :=
    ref.dwell (ok o σ).move t
  have top {t} (ht : t ∈ coast p) : L.tick t = d.J :=
    c.clock_end (ref.top ht).ge
  refine ⟨L, {
    toTargets := v
    toMask := fit.toMask
    sheet := fun _ o => (k _ o).toSheet
    dil := g.pos
    scale := by change δ ≤ _; payfund [g.upper, g.pos, g.ok.2]
    frame := ?_
    caps := fun O t => v.caps fit (d.clock_le (path t)) O
    feeds := ?_
    sharp := by pay [b.one, sharp]
    full := ?_
    clean := ?_
    stop := fun _ o σ => ref.closed (ok o σ).move
    final := ?_
  }, ?_⟩
  · intro O o σ t
    refine c.frame (ent O o σ) (d.clock_le (path t)) ?_
    rw [run o]
    exact c.snapshot (ent O o σ).toWin _
  -- At nonzero depth we have both the chart and a common post-motion.
  · intro t active
    have z : 5 / 8 ≤ path t := le_of_not_ge (fun u => active (c.clock_zero u))
    obtain ⟨post, x, hx, a⟩ := c.common z
    let fd : Feeder := ⟨L.tick t, d.δ⁻¹, post, x⟩
    have fits : fd.Fits d.J d.Q :=
      ⟨d.clock_le _, inv_pos.mpr c.dil, c.lo, (inv_inv d.δ).trans_le c.hi, hx⟩
    refine ⟨fd, c.rate_eq ▸ fits, rfl, fun O o σ => ?_⟩
    exact c.feeds (ent O o σ) rfl ((run o σ t).trans (a _ (ent O o σ).toWin))
  · intro O t ht
    rw [Lamp.q, top ht, bleach]
    have hi := (d.inv_d d.J O).symm ▸ fit.d_pow.1
    payfund [hi, v.hpos, v.tpos]
  -- Cleanliness only needed at coast; then there's no post-motion.
  · intro O o σ t ht X hx
    rw [Lamp.q, top ht]
    let fd : Feeder := ⟨d.J, d.δ⁻¹, Motion.refl, 0⟩
    have feed : Feeds S h (L.run O σ) t d O σ fd := by
      refine c.feeds (ent O o σ) rfl ?_
      rw [run o, show path t = 1 from ref.top ht]
      exact c.full (ent O o σ).toWin
    exact feed.clean (k O o).toSheet rfl rfl b (fit.crisp sharp) hx
  · apply c.clock_zero
    unfold path returnTime
    exact min_le_of_right_le (min_le_of_right_le (by rw [sub_self, zero_div]; norm_num))
  · intro O o
    obtain ⟨G, loop, tour⟩ := gridTour (M := L.run O) hr fit.positive fun σ =>
      ⟨ref.sealed hr (ok o σ) (Rig.Seal.mono hr (Rig.Good.refl hr) (by pay [c.large])),
       ref.closed (ok o σ).move⟩
    exact ⟨G, tour, loop.endpoint, fun _ _ => c.slot loop.sealed
      (by payfund [c.rate_eq, fit.count])⟩

/-! ### The two settings -/

lemma targets_heat {K} (k : PitchOK p h) (r : K ∈ Icc 1 (p.tierBudget 225000)) :
    Targets p h (boost p / K) (uHeat p) :=
  ⟨k, left_mem_Icc.mpr (by payfund []),
    by constructor <;> payfund [r.1, r.2]⟩

lemma targets_comm (k : PitchOK p h) : Targets p h p.b (uTalk p) :=
  ⟨k, right_mem_Icc.mpr (by payfund []), by constructor <;> payfund []⟩

namespace Caps
variable {q : Depth}

lemma heat {K} (g : Caps p h (boost p / K) (uHeat p) q) (k : 1 ≤ K) :
    K * bleach p h q ≤ geo p ∧ h * q.m ≤ p.V ^ (-0.03 : ℝ) ∧
    q.e / q.d ≤ p.V ^ (0.05 : ℝ) := by
  refine ⟨?_, g.noise.trans (by payfund []), g.width.trans (by payfund [])⟩
  payfund [g.max, k, g.positive]

lemma comm (g : Caps p h p.b (uTalk p) q) :
    bleach p h q ≤ geo p * p.b ∧ h * q.m ≤ p.V ^ (-0.25 : ℝ) ∧
    q.e / q.d ≤ p.V ^ (0.271 : ℝ) ∧
    ((p.V ^ (0.255 : ℝ) ≤ q.e / q.d ∧ q.e ≤ p.V ^ (-0.05 : ℝ)) ∨
      bleach p h q ≤ p.b * p.V ^ (-0.004 : ℝ)) := by
  refine ⟨g.max.trans (by payfund []), g.noise.trans (by payfund []),
    g.width.trans (by payfund []), ?_⟩
  exact or_iff_not_imp_right.mpr fun high =>
    ⟨by payfund [lt_of_not_ge high, g.axial, g.pos, g.pos_e],
     by payfund [lt_of_not_ge high, g.transverse, g.pos_e]⟩

end Caps

end Drum

end VorticityPreparation.LayerGeneration.Purify.Iris

end

end OAI.MathematicalPhysics.NavierStokes
