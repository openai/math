module

public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.Analysis.Calculus.JetBounds.Derivative
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.GraphPreparation
public import OAI.Analysis.VectorCalculus.Matrix
public import OAI.Analysis.Calculus.JetBounds.Series
public import OAI.Analysis.Fourier.RectangularTorus.Integral


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Reg

open VortexLayer Phys
open Set Filter Metric
open scoped FastVector Topology ContDiff

abbrev M3 := Mat 3 3

/-! ### Fixed-dimensional allowances -/

structure Allow (p : TierBudgets) : Prop where
  trace : ‖mtraceCLM (n := 3) ℝ‖ ≤ p.tierBudget 0
  inverse (z : M3) (hz : ‖z‖ ≤ (p.tierBudget 1)⁻¹) (k : ℕ) :
    JetBoundAt k 2 (p.tierBudget 0)⁻¹ (fun x : M3 => (1 + x).inverse) z (p.tierBudget 0)

lemma allow : ∀ᶠ p in funded, Allow p := by
  have ha : AnalyticAt ℝ (fun x : M3 => (1 + x).inverse) 0 := by
    have he (x : M3) : x.inverse = Ring.inverse x :=
      ContinuousLinearMap.inverse_eq_ringInverse (.refl ℝ R3) x
    simp_rw [he]
    exact analyticAt_inverse_one_add ..
  obtain ⟨r, hr, A, h⟩ := jetNorm_analytic ha
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [pennies A, pennies r⁻¹, pennies δ⁻¹, pennies ‖mtraceCLM (n := 3) ℝ‖]
    with p hA hr' hδ' ht
  refine ⟨ht, fun z hz k =>
    ((hb (by rw [dist_zero_right]; payfund [hz, hδ, hδ']) k).weaken hA).mono le_rfl
      (by norm_num) (by payfund [hr', hr])⟩

/-! ### Geometry -/

/-- Freeze chart setting: time, depth, reference map, label scales. -/
structure Grid where
  d : Rigging
  b : Flat
  chart : Chart
  I : Set ℝ
  t : ℝ

namespace Grid

variable (g : Grid)

abbrev p := g.d.p
abbrev cash := g.p.tierBudget
/-- Box period in physical space. -/
abbrev period := g.d.L
abbrev V := g.p.V
abbrev R := g.chart.R g.t
abbrev F := g.chart.F g.t
/-- Normalized frame (Jacobian in axes units). -/
abbrev L := g.chart.L g.t
/-- Vertical period in label space. -/
abbrev per := g.chart.per

def q := g.d.frame g.chart false

def c := g.R ^ (0.05 : ℝ)
/-- Vertical unit in state estimates. -/
def δ := (g.V * g.R ^ 2)⁻¹
/-- Vertical unit in balanced coordinates (`δ` is no larger). -/
def v := (g.R ^ 3)⁻¹

attribute [trop_rule] c.eq_1 δ.eq_1 v.eq_1

/-- Balanced label scale. Chart axes are `R • S`. -/
def S := vertScale g.v

/-- Temperature field in reference physical space. -/
def fire := g.chart.push g.period g.t g.b.hot
/-- Label region where we'll be able to use the graph formulas. -/
def warm := {x | 0.80 ≤ g.b.hot x}
/-- A larger label region still inside the chart domain. -/
def lit := {x | 0.1 ≤ g.b.hot x}

structure Good : Prop where
  fee : Allow g.p
  length : g.cash 81000 ≤ g.period
  time : g.t ∈ g.I
  deck : g.d.Deck g.b g.chart g.I
  deep : g.cash 179999 ≤ g.R
  high : g.R ≤ g.V
  moat : Moat g.p g.b (100 * g.v)

end Grid

/-! The grids used. -/

def early (d : Rigging) : Grid :=
  ⟨d, d.n.U, d.U, Icc release d.s, d.b⟩

def late (d : Rigging) (t : ℝ) : Grid :=
  ⟨d, d.n.T, d.T, Icc release d.f, t⟩

abbrev last (d : Rigging) : Grid := late d d.f

variable {d : Rigging}

lemma early_good (hd : d.OK) (fee : Allow d.p) : (early d).Good := by
  obtain ⟨lo, hi⟩ := hd.r_at_b
  refine ⟨fee, hd.length_lower, ⟨hd.rb, hd.b_s⟩, hd.chartU, ?_, ?_, ?_⟩
  · change d.p.tierBudget 179999 ≤ d.R d.b
    payfund [lo]
  · change d.R d.b ≤ d.p.V
    payfund [lo, hi]
  · intro x y hh hv
    apply Z.Part.U.moat hd x y hh (hv.trans _)
    change 100 * ((d.R d.b) ^ 3)⁻¹ ≤ d.p.Rb⁻¹
    payfund [lo]

lemma late_good (hd : d.OK) (fee : Allow d.p)
    {t} (ht : t ∈ d.plan.deep) : (late d t).Good := by
  obtain ⟨lo, hi⟩ := hd.r_deep ht
  refine ⟨fee, hd.length_lower, ⟨hd.rs.trans ht.1, ht.2⟩, hd.chartT, ?_, ?_, ?_⟩
  · change d.p.tierBudget 179999 ≤ d.R t
    payfund [lo]
  · change d.R t ≤ d.p.V
    payfund [lo, hi]
  · intro x y hh hv
    apply Z.Part.T.moat hd x y hh (hv.trans _)
    change 100 * ((d.R t) ^ 3)⁻¹ ≤ (d.p.Rf ^ 2)⁻¹
    payfund [lo]

namespace Grid

variable {g : Grid} {x y z : R3}

lemma lit_of_warm (hx : x ∈ g.warm) : x ∈ g.lit :=
  (show (0.1 : ℝ) ≤ 0.80 by norm_num).trans hx

namespace Good
variable (h : g.Good)
include h

lemma rpos : 0 < g.R := by payfund [h.deep]
lemma cpos : 0 < g.c := by payfund [h.deep]
lemma δpos : 0 < g.δ := by payfund [h.deep]
lemma vpos : 0 < g.v := by payfund [h.deep]
lemma vδ : g.δ ≤ g.v := by payfund [h.deep, h.high]

lemma sNorm : ‖g.S‖ ≤ 1 := (norm_vertScale_le _).trans (by payfund [h.deep])

lemma chart : IsChart g.chart g.I := h.deck.chart.toIsChart

lemma dom (hx : x ∈ g.lit) : x ∈ g.chart.dom :=
  h.deck.hot x ((show (0 : ℝ) < 0.1 by norm_num).trans_le hx)

lemma margin (hy : y ∈ box x g.v 50) :
    g.b.hot x - 0.0001 ≤ g.b.hot y :=
  (sub_le_sub_left (show (g.cash 0)⁻¹ ≤ 0.0001 by payfund []) _).trans
    (h.moat x y ((hor_le_of_mem_box hy).trans (by norm_num))
      ((vert_le_of_mem_box h.vpos hy).trans (by payfund [h.deep])))

lemma nearLit (hx : x ∈ g.warm) (hy : y ∈ box x g.v 50) : y ∈ g.lit := by
  change (0.80 : ℝ) ≤ _ at hx
  change (0.1 : ℝ) ≤ _
  linarith only [hx, h.margin hy]

lemma nearWarm (hx : 0.805 ≤ g.b.hot x) (hy : y ∈ box x g.v 50) : y ∈ g.warm := by
  change (0.80 : ℝ) ≤ _
  linarith only [hx, h.margin hy]

lemma nearCold (hx : g.b.hot x < 0.805) (hy : y ∈ box x g.v 50) : g.b.hot y < 0.81 := by
  linarith only [hx, h.margin (box_symm hy)]

omit h in
lemma box_nhds (g : Grid) (x : R3) : box x g.v 50 ∈ 𝓝 x :=
  VortexLayer.box_nhds (center_mem_box.mpr le_rfl) (by norm_num)

lemma isWarm {x : R3} (hx : 0.805 ≤ g.b.hot x) : g.warm ∈ 𝓝 x :=
  mem_of_superset (box_nhds ..) fun _ hy => h.nearWarm hx hy

lemma isCold {x : R3} (hx : g.b.hot x < 0.805) :
    ∀ᶠ y in 𝓝 x, g.b.hot y < 0.81 :=
  mem_of_superset (box_nhds ..) fun _ hy => h.nearCold hx hy

end Good

/-! ### Clip on chart domain, so period identities are global -/

variable {E : Type} [Zero E]

open Classical in
def clip (g : Grid) (f : R3 → E) (x : R3) : E :=
  if x ∈ g.chart.dom then f x else 0

lemma clip_eq (f : R3 → E) (hx : x ∈ g.chart.dom) : g.clip f x = f x := ite_eq_left hx

abbrev point (g : Grid) := g.clip g.F
abbrev frame (g : Grid) := g.clip g.L

lemma Good.clip (h : g.Good) {f : R3 → E} (hf : g.chart.Descends f) :
    ZPer g.per (g.clip f) := by
  intro x
  have rel : g.chart.Rel x (x + g.per • ez) := ⟨1, by simp [per]⟩
  unfold Grid.clip
  rw [← rel.mem_iff h.chart.dom_periodic]
  split
  · next hx => exact hf hx ((rel.mem_iff h.chart.dom_periodic).mp hx) rel
  · rfl

lemma Good.point_per (h : g.Good) : ZPer g.per g.point :=
  h.clip (h.chart.descends_F h.time)

lemma Good.frame_per (h : g.Good) : ZPer g.per g.frame :=
  h.clip (h.chart.descends_L h.time)

/-! ### Cutoff masks and gradient -/

/-- Physical cutoff switching on at temperature `u/100`. -/
def mask (g : Grid) (u : ℝ) (x : R3) :=
  Real.smoothTransition (100 * g.fire x - u)

/-- Rescaled gradient of the cutoff. -/
def edge (g : Grid) (u : ℝ) (x : R3) :=
  g.R⁻¹ • grad (g.mask u) x

/-- Label readout of cutoff data. -/
def brush (g : Grid) (u : ℝ) : R3 → ℝ × R3 :=
  g.clip (fun x => (g.mask u (g.F x), g.edge u (g.F x)))

def Valid (u : ℝ) := u ∈ Icc (81 : ℝ) 83

lemma χ : Valid 81 := ⟨le_rfl, by norm_num⟩
lemma β : Valid 83 := ⟨by norm_num, le_rfl⟩

lemma brush_in (u : ℝ) (hx : x ∈ g.chart.dom) :
    g.brush u x = (g.mask u (g.F x), g.edge u (g.F x)) :=
  clip_eq _ hx

namespace Good

variable (h : g.Good)
include h

lemma brush_per (u : ℝ) : ZPer g.per (g.brush u) :=
  h.clip (fun _ _ hx hy hr => congrArg
    (fun y => (g.mask u y, g.edge u y)) (h.chart.descends_F h.time hx hy hr))

lemma fire_per : IsPer g.period g.fire := h.deck.fire_per h.time

lemma mask_per (u : ℝ) : IsPer g.period (g.mask u) :=
  h.fire_per.comp (fun y => Real.smoothTransition (100 * y - u))

lemma edge_per (u : ℝ) : IsPer g.period (g.edge u) :=
  (h.mask_per u).grad.comp (g.R⁻¹ • ·)

lemma fire_cont : Continuous g.fire :=
  continuous_iff_continuousAt.mpr fun _ => (h.deck.fire_jet h.time 0 _ trivial).smooth.continuousAt

variable {u : ℝ}

lemma fire_in (hx : x ∈ g.lit) : g.fire (g.F x) = g.b.hot x :=
  h.deck.fire_F h.time (h.dom hx)

omit h in
private lemma edge_zero {a : ℝ} (he : g.mask u =ᶠ[𝓝 x] fun _ => a) :
    g.mask u x = a ∧ g.edge u x = 0 :=
  ⟨he.self_of_nhds, by rw [edge, grad_op.congr he, grad_op.const, smul_zero]⟩

lemma cold (hx : g.fire x < u / 100) :
    g.mask u x = 0 ∧ g.edge u x = 0 :=
  edge_zero (h.deck.fire_cut_zero h.time ((lt_div_iff₀' (by norm_num)).mp hx))

lemma hot (hx : (u + 1) / 100 < g.fire x) :
    g.mask u x = 1 ∧ g.edge u x = 0 :=
  edge_zero (h.deck.fire_cut_one h.time ((div_lt_iff₀' (by norm_num)).mp hx))

lemma brush_zero (hu : Valid u) (hx : g.b.hot x < 0.81) : g.brush u x = 0 := by
  by_cases hd : x ∈ g.chart.dom
  · have hf : g.fire (g.F x) < u / 100 :=
      lt_of_eq_of_lt (h.deck.fire_F h.time hd) (by linarith only [hx, hu.1])
    rw [brush_in _ hd, (h.cold hf).1, (h.cold hf).2]; rfl
  · exact ite_eq_right hd

lemma mask_jet (hu : Valid u) (x : R3) (k : ℕ) :
    JetBoundAt k 2 (g.cash 113100 * g.R)⁻¹ (g.mask u) x 36 := by
  refine (h.deck.fire_cut_jet h.time k (by payfund []) (by payfund [hu.1, hu.2])
    x trivial).shrink ?_
  payfund [h.deck.one, h.deep]

lemma edge_jet (hu : Valid u) (x : R3) (k : ℕ) :
    JetBoundAt k 2 (g.cash 113200 * g.R)⁻¹ (g.edge u) x (g.cash 113200) := by
  have jd := (h.mask_jet hu x (k + 1)).fderiv_quarter (by payfund [h.deep])
  have j := jd.map_of_le_one (sharpCLM 3) (norm_sharpCLM_le 3)
  refine (((j.const_smul g.R⁻¹).shrink ?_).weaken ?_) <;> payfund [h.deep]

end Good
end Grid

/-! ### Chart patches in balanced labels (vertical scale = R⁻³) -/

namespace Grid
variable {g : Grid} {x z : R3}

/-- Shift by z, in balanced units (vertical unit = R⁻³). -/
def atZ (g : Grid) (x z : R3) := x + g.S z

@[simp] lemma atZ_zero (g : Grid) (x : R3) : g.atZ x 0 = x := by simp [atZ]

lemma atZ_cont (g : Grid) (x : R3) : Continuous (g.atZ x) :=
  continuous_const.add g.S.continuous

def view (g : Grid) (y : R3) :=
  (g.point y, g.frame y, (g.frame y).inverse)

def focus (g : Grid) (x y : R3) :=
  g.R • (g.point y - g.point x)

/-- Cheap data on a balanced patch (z in unit ball). Focus the chart value
to physical scale R⁻¹ around basepoint, also keep the frame and inverse frame. -/
def patch (g : Grid) (x z : R3) :=
  (g.focus x (g.atZ x z), (g.view (g.atZ x z)).2)

namespace Good

variable (h : g.Good)
include h

lemma atZ_lit (hx : x ∈ g.warm) (hz : ‖z‖ ≤ 1) : g.atZ x z ∈ g.lit :=
  h.nearLit hx ((box_apply h.vpos.ne' z).mpr (hz.trans (by norm_num)))

lemma view_jet (hx : x ∈ g.warm) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    JetBoundAt k 2 (g.R / g.cash 114000)
      (fun y => g.view (g.atZ x y)) z (g.cash 114000) := by
  let w := g.atZ x z
  have hw : w ∈ g.chart.dom := h.dom (h.atZ_lit hx hz)
  let ax := g.chart.ax g.t
  let v (y : R3) := (g.F y, g.L y, (g.L y).inverse)
  have j := h.deck.chart
  have j0 : JetBoundAt k 2 ((4 * g.p.geo)⁻¹)
      (fun y => v (w + ax y)) 0 (g.cash 114000) :=
    (((j.gev _ h.time _ hw k).shrink (by payfund [])).prodMk
      ((j.jet_L h.time hw k).prodMk (j.jet_inverse_L h.time hw k))).weaken
      (by payfund [])
  let m : M3 := g.R⁻¹ • 1
  have hm : ‖m‖ ≤ g.R⁻¹ := by
    dsimp only [m]; rw [norm_smul, norm_one]; payfund [h.deep]
  rw [show (0 : R3) = -(m z) + m z by abel] at j0
  refine (j0.pull m (by payfund [hm, h.deep])).congr ?_
  filter_upwards [(g.atZ_cont x).continuousAt.eventually (h.chart.dom_open.mem_nhds hw)] with y hy
  unfold view point frame
  rw [clip_eq _ hy, clip_eq _ hy]
  change v (g.atZ x y) = v (w + ax (-m z + m y))
  congr 1
  have hh a : ax (m a) = g.S a := by
    change g.R • g.S (g.R⁻¹ • a) = _
    rw [map_smul, smul_inv_smul₀ h.rpos.ne']

  rw [map_add, map_neg, hh, hh]
  simp [atZ, w, add_assoc]

/-- Jet bound for the patch. For the focused entry we exploit both
* the larger radius in the original `view_jet` (gain on positive orders),
* vanishing at center so order zero also gains. -/
lemma patch_jet (hx : x ∈ g.warm) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    JetBoundAt k 2 1 (g.patch x) z (g.cash 115000) := by
  let f y := g.focus x (g.atZ x y)
  have fz : f 0 = 0 := by simp [f, focus]
  have jf (k : ℕ) (y : R3) (hy : ‖y‖ ≤ 1) :
      JetBoundAt k 2 (g.R / g.cash 114000) f y (g.R * g.cash 114100) := by
    have nx : ‖g.point x‖ ≤ g.cash 114000 := by
      simpa [view] using (h.view_jet hx (z := 0) (by simp) k).fst.norm_le
    exact (((h.view_jet hx hy k).fst.sub (JetBoundAt.const (g.point x))).const_smul g.R).weaken
      (by payfund [h.deep, nx])
  have hv : ‖f z‖ ≤ g.cash 114200 := by
    have j1 y (hy : y ∈ closedBall (0 : R3) 1) := jf 1 y (mem_closedBall_zero_iff.mp hy)
    have lip := JetBoundOn.norm_sub_le j1 (by payfund [h.deep]) le_rfl (convex_closedBall ..)
      (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_self zero_le_one)
    rw [fz, sub_zero, sub_zero] at lip
    exact lip.trans (by payfund [hz, h.deep])

  have js : JetBoundAt k 2 1 f z (g.cash 114300) :=
    ((jf k z hz).tighten zero_lt_one (by payfund [h.deep])).weaken (by payfund [h.deep, hv])
  exact (js.prodMk ((h.view_jet hx hz k).snd.shrink (by payfund [h.deep]))).weaken
    (by payfund [])

lemma brush_jet {u} (hu : Valid u) (hx : x ∈ g.warm) (k : ℕ) :
    JetBoundAt k 2 (g.cash 115000)⁻¹
      (fun y => g.brush u (g.atZ x y)) 0 (g.cash 115000) := by
  let f (y : R3) := g.point (g.atZ x y)
  have j := ((h.mask_jet hu (f 0) k).shrink
    (show (g.cash 113200 * g.R)⁻¹ ≤ _ by payfund [h.deep])).prodMk (h.edge_jet hu (f 0) k)
  have jf := (h.view_jet hx (z := 0) (by simp) k).fst
  refine ((j.comp' (f := f) jf.smooth ((jf.taper ?_ ?_).trans ?_)).weaken
    (by payfund [])).congr ?_
  · payfund [h.deep]
  · payfund [h.deep]
  · payfund [h.deep]
  · have hz : g.atZ x 0 ∈ g.chart.dom := by
      simpa using h.dom (lit_of_warm hx)
    filter_upwards [(g.atZ_cont x).continuousAt.eventually (h.chart.dom_open.mem_nhds hz)]
      with y hy
    dsimp only [f, point]
    rw [brush_in _ hy, clip_eq _ hy]

end Good
end Grid

end VorticityPreparation.LayerGeneration.Reg

end

end OAI.MathematicalPhysics.NavierStokes
