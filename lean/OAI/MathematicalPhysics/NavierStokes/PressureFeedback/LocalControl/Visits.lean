module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Theater
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Solo
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl

open LayerGeneration VortexLayer Preparation _root_.MeasureTheory Set Filter
open scoped FastVector ContDiff Topology

namespace Sites

variable {p : TierBudgets} {P : Plan} {Λ : Carriers} {D : Design}

def mold : ContDiffBump (0 : R3) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

def disk (h : ℝ) (x v y : R3) : R3 := mold.normed volume (h⁻¹ • (-x + y)) • v

def rate : ℝ := bcNorm (high 500) (mold.normed volume) univ

section disk
variable {h : ℝ} (hh : 0 < h) (x v : R3)

lemma smooth (h : ℝ) : ContDiff ℝ ∞ (disk h x v) :=
  (mold.contDiff_normed.comp (by fun_prop)).smul contDiff_const

include hh

lemma jet_disk (y : R3) : JetBoundAt (high 500) 1 h (disk h x v) y (rate * ‖v‖) := by
  have bc : BoundedContDiff (high 500) (mold.normed volume) :=
    contDiff_bc mold.contDiff_normed mold.hasCompactSupport_normed
  have e : h⁻¹ * h ≤ 1 := (inv_mul_cancel₀ hh.ne').le
  exact ((bc.bound _ trivial).precomp_smul (by positivity) e).shift.smul (JetBoundAt.const v)

lemma mass :
    (∫ y, disk h x v y) = (h ^ 3) • v := by
  unfold disk
  rw [integral_add_left_eq_self (fun y : R3 => mold.normed volume (h⁻¹ • y) • v) (-x),
    integral_smul_const, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := by positivity),
    mold.integral_normed]
  simp

lemma spot {y : R3} (hy : disk h x v y ≠ 0) : dist y x ≤ h / 4 := by
  have : h⁻¹ • (-x + y) ∈ Function.support (mold.normed volume) :=
    fun e => hy (by rw [disk, e, zero_smul])
  rw [mold.support_normed_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by positivity), neg_add_eq_sub, ← dist_eq_norm,
    inv_mul_lt_iff₀ hh] at this
  exact (div_eq_mul_one_div h 4).symm ▸ this.le

lemma off {y : R3} (hy : ¬ dist y x ≤ h / 4) : disk h x v =ᶠ[𝓝 y] 0 :=
  ((continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds (lt_of_not_ge hy))).mono
    (fun _ hz => not_ne_iff.mp (fun e => (spot hh x v e).not_gt hz))

end disk

/-! Geometry of the enabled sites. -/

structure Listed (D : Design) (p : TierBudgets) (B : Finset (Store × R3)) : Prop where
  enabled (b x) : (b, x) ∈ B ↔ x ∈ D.enabled b
  sites {b x} : (b, x) ∈ B → x ∈ p.sites b

lemma listed (hd : D.Programs p P Λ 500) : ∃ B, Listed D p B := by
  have part b := ((p.finite_sites b).subset (hd.sub b)).image (Prod.mk b)
  let u := (part .data).union (part .spectator)
  have h (b x) : (b, x) ∈ u.toFinset ↔ x ∈ D.enabled b := by
    rw [u.mem_toFinset]
    cases b <;> simp
  exact ⟨_, h, fun hx => hd.sub _ ((h ..).mp hx)⟩

variable {B : Finset (Store × R3)} (hB : Listed D p B)
    {b : Store} {x y : R3}

def Hit (p : TierBudgets) (y : R3) (w : Store × R3) :=
  dist y w.2 ≤ p.pitch w.1 / 4

lemma Hit.margin (h : Hit p y (b, x)) (i) : |y i - x i| < 0.49 * p.pitch b :=
  (PiLp.dist_apply_le y x i).trans_lt <|
    lt_of_le_of_lt (show _ ≤ p.pitch b / 4 from h) (by linarith [(p.pitch_bounds b).1])

lemma Hit.cube (h : Hit p y (b, x)) : y ∈ LayerGeneration.cube x (p.pitch b) :=
  mem_cube_iff.mpr fun i => (h.margin i).le.trans (by linarith [(p.pitch_bounds b).1])

lemma zone (hx : x ∈ p.sites b) (hy : y ∈ cube x (p.pitch b)) :
    dist y (p.depot b) ≤ 100 * p.grid := by
  rw [dist_eq_norm]
  exact (norm_sub_of_mem_cube (p.cube_sites_subset b x hx hy)).trans (by payfund [p.pitch_bounds b])

lemma seat (hx : x ∈ p.sites b) (hy : y ∈ cube x (p.pitch b)) :
    ‖y‖ < p.seat := by
  rw [← dist_zero_right]
  refine (dist_triangle ..).trans_lt ((add_le_add (zone hx hy) le_rfl).trans_lt ?_)
  rw [dist_zero_right]
  cases b
  · rw [TierBudgets.depot, norm_zero]; payfund
  · rw [p.norm_depot_spec]; payfund

lemma store_unique {b' : Store}
    (h : dist (p.depot b) (p.depot b') ≤ 100 * p.grid + 100 * p.grid) : b = b' := by
  have gap : 100 * p.grid + 100 * p.grid < dist (p.depot .data) (p.depot .spectator) := by
    rw [TierBudgets.depot, dist_zero_left, p.norm_depot_spec]
    payfund
  cases b <;> cases b' <;> try rfl
  · exact (h.not_gt gap).elim
  · rw [dist_comm] at h; exact (h.not_gt gap).elim

include hB in
lemma distinct (hx : (b, x) ∈ B) (hy : y ∈ cube x (p.pitch b))
    {w} (hw : w ∈ B) (hne : w ≠ (b, x)) : ¬ Hit p y w := by
  rcases w with ⟨b', x'⟩
  replace hx := hB.sites hx
  replace hw := hB.sites hw
  intro hw'
  obtain rfl : b = b' :=
    store_unique <| (dist_triangle_left ..).trans (add_le_add (zone hx hy) (zone hw hw'.cube))
  obtain ⟨i, hi⟩ := p.cubeSep_sites b hw hx (fun e => hne (by rw [e]))
  have hw'' := hw'.margin i
  rw [abs_sub_comm] at hw''
  have := hi.trans_lt <| (abs_sub_le _ (y i) _).trans_lt
    (add_lt_add_of_lt_of_le hw'' (mem_cube_iff.mp hy i))
  linarith only [this, (p.pitch_bounds b).1]

abbrev Samples := Store → R3 → R3

def printDot (p : TierBudgets) (s : Samples) (w : Store × R3) :=
  disk (p.pitch w.1) w.2 (p.strength w.1 • s w.1 w.2)

def page (p : TierBudgets) (B : Finset (Store × R3)) : Samples →ₗ[ℝ] (R3 → R3) where
  toFun s y := ∑ w ∈ B, printDot p s w y
  map_add' s t := by
    funext y
    simp only [printDot, disk, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c s := by
    funext y
    simp only [printDot, disk, Pi.smul_apply, RingHom.id_apply,
      smul_comm _ c, Finset.smul_sum]

variable {s : Samples}

lemma page_smooth : ContDiff ℝ ∞ (page p B s) :=
  ContDiff.sum fun _ _ => smooth ..

lemma page_spot (y : R3) :
    ∀ᶠ z in 𝓝 y, ∀ w ∈ B, ¬ Hit p y w → printDot p s w z = 0 := by
  refine (eventually_all_finset B).mpr fun w _ => ?_
  rw [eventually_all]
  intro hw
  exact off (p.pitch_bounds _).1 _ _ hw

lemma page_quiet (h : ¬ ∃ w ∈ B, Hit p y w) : page p B s =ᶠ[𝓝 y] 0 := by
  filter_upwards [page_spot (p := p) (B := B) (s := s) y] with z hz
  exact Finset.sum_eq_zero fun w hw => hz w hw (fun hw' => h ⟨_, hw, hw'⟩)

include hB

lemma page_cell (hx : (b, x) ∈ B) (hy : y ∈ cube x (p.pitch b)) :
    page p B s =ᶠ[𝓝 y] printDot p s (b, x) := by
  filter_upwards [page_spot (p := p) (B := B) (s := s) y] with z hz
  exact Finset.sum_eq_single_of_mem _ hx
    (fun w hw hne => hz w hw (distinct hB hx hy hw hne))

lemma page_support (s : Samples) :
    Function.support (page p B s) ⊆ Metric.closedBall 0 p.seat := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases h : ∃ w ∈ B, Hit p y w
  · obtain ⟨⟨b, x⟩, hx, hx'⟩ := h
    exact (seat (hB.sites hx) hx'.cube).le
  · exact (hy (page_quiet h).self_of_nhds).elim

lemma page_compact (s : Samples) : HasCompactSupport (page p B s) :=
  .of_support_subset_isCompact (isCompact_closedBall ..) (page_support hB s)

omit hB
lemma tb (p : TierBudgets) (b : Store) :
    (4 : ℝ) ≤ p.Tb b ∧ p.tierBudget 0 * p.Rf ≤ p.Tb b := by
  cases b <;> constructor <;> unfold TierBudgets.Tb <;> payfund

lemma width (p : TierBudgets) (b : Store) :
    0 < p.hb b ∧ p.hb b ≤ p.pitch b ∧ p.V⁻¹ ≤ p.pitch b := by
  unfold TierBudgets.pitch TierBudgets.hb
  have : p.Tb b ≤ p.V := by cases b <;> unfold TierBudgets.Tb <;> payfund
  refine ⟨?_, ?_, ?_⟩ <;> payfund [(tb p b).1, this]

lemma strength (p : TierBudgets) (b : Store) :
    0 < p.strength b ∧ p.Tb b * p.strength b ≤ p.V := by
  cases b <;> constructor <;> unfold TierBudgets.strength <;> try unfold TierBudgets.Tb
  all_goals payfund

lemma price (hr : rate ≤ p.tierBudget 0) (hs : ‖s b x‖ ≤ p.Rf) :
    JetBoundAt (high 500) 1 (p.pitch b) (printDot p s (b, x)) y (p.Tb b * p.strength b) := by
  apply (jet_disk (p.pitch_bounds _).1 x _ y).weaken
  rw [norm_smul, Real.norm_of_nonneg (strength p b).1.le]
  payfund [hr, hs, (strength p b).1, (tb p b).2]

include hB

lemma page_price (hr : rate ≤ p.tierBudget 0)
    (hs : ∀ b x, (b, x) ∈ B → ‖s b x‖ ≤ p.Rf) :
    JetBoundOn (high 500) 1 1 (page p B s) univ p.crude := by
  intro y _
  by_cases h : ∃ w ∈ B, Hit p y w
  · obtain ⟨⟨b, x⟩, hx, hx'⟩ := h
    have hy := ((price hr (hs b x hx)).congr (page_cell hB hx hx'.cube)).weaken
        (strength p b).2
    apply ((hy.scale (show 1 ≤ p.V by payfund)).shrink _).weaken
    · change p.V ^ (180000 : ℕ) * p.V ≤ _
      payfund
    · payfund [(width p b).2.2]
  · exact ((JetBoundAt.zero.weaken (p.pos _).le).congr (page_quiet h))

structure Room (p : TierBudgets) (P : Plan) : Prop where
  pos : 0 < P.L
  half : p.seat < P.L / 2
  price : rate ≤ p.tierBudget 0

variable (room : Room p P)
include room

def torus (hB : Listed D p B) (room : Room p P) : Samples →ₗ[ℝ] (R3 → R3) where
  toFun s := periodize P.L (page p B s)
  map_add' s t := by
    rw [map_add]; exact periodize_add room.pos (page_compact hB s) (page_compact hB t)
  map_smul' c s := by rw [map_smul, periodize_smul]; rfl

lemma box (hy : y ∈ cube 0 P.L) : torus hB room s =ᶠ[𝓝 y] page p B s :=
  periodize_eventuallyEq_of_le room.pos room.half (page_support hB s)
    (by simpa using mem_cube_iff.mp hy)

lemma cell (hx : (b, x) ∈ B) (hy : y ∈ cube x (p.pitch b)) :
    torus hB room s =ᶠ[𝓝 y] printDot p s (b, x) := by
  refine (box hB room (mem_cube_of_norm ?_)).trans (page_cell hB hx hy)
  rw [sub_zero]
  exact ((seat (hB.sites hx) hy).trans room.half).le

lemma mean (hx : (b, x) ∈ B) :
    (p.strength b * p.pitch b ^ 3)⁻¹ •
      (∫ y in cube x (p.pitch b), torus hB room s y) = s b x := by
  rw [setIntegral_congr_fun (measurableSet_cube ..)
    (fun _ hy => (cell hB room hx hy).eq_of_nhds)]
  change (_ : ℝ) • (∫ y in _, disk _ x _ y) = _
  have hp := (p.pitch_bounds b).1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, mass hp, smul_comm _ (p.strength b),
      ← mul_smul (p.strength b), inv_smul_smul₀ (mul_pos (strength ..).1 (pow_pos hp 3)).ne']
  exact fun y hy => not_ne_iff.mp (fun e => hy (Hit.cube (spot hp _ _ e)))

lemma size (hx : (b, x) ∈ B) (hy : y ∈ cube x (p.pitch b)) (hs : ‖s b x‖ ≤ p.Rf) :
    max ‖torus hB room s y‖ (p.hb b * ‖curl (torus hB room s) y‖) ≤
      p.Tb b ^ 130 * p.strength b := by
  have hj := ((price room.price hs).congr (cell hB room hx hy)).order (show 1 ≤ high 500 by decide)
  obtain ⟨hpos, hw, -⟩ := width p b
  have hc := (hj.curl (p.pitch_bounds _).1).norm_le
  simp [pdCost] at hc
  pay [hc, hj.norm_le, hpos, hw, (tb p b).1, (strength p b).1]

lemma silent (hy : y ∈ cube 0 P.L)
    (he : p.seat ≤ ‖y‖ ∨ y ∉ D.inside p) :
    torus hB room s y = 0 ∧ curl (torus hB room s) y = 0 := by
  have h : ¬ ∃ w ∈ B, Hit p y w := by
    rintro ⟨⟨b, x⟩, hx, hx'⟩
    rcases he with he | he
    · exact he.not_gt (seat (hB.sites hx) hx'.cube)
    · exact he ⟨b, x, (hB.enabled ..).mp hx, hx'.margin⟩
  have hz := (box (s := s) hB room hy).trans (page_quiet h)
  refine ⟨hz.eq_of_nhds, ?_⟩
  rw [curl_op.congr hz, curl_op.zero]; rfl

lemma sound (f : VortexLayer.Target) (eq : ∀ b, s b = D.sample b f)
    (hs : ∀ b x, x ∈ D.enabled b → ‖s b x‖ ≤ p.Rf) :
    Sound p P D f (torus hB room s) where
  mem := {
    size := fun b x hx _ hy =>
      size hB room ((hB.enabled ..).mpr hx) hy (hs b x hx)
    mean := by
      intro b x hx
      rw [mean hB room ((hB.enabled ..).mpr hx), eq, sub_self, norm_zero]
      pay [(tb p b).1]
    quiet := by
      intro y hy he
      obtain ⟨hu, hw⟩ := silent (s := s) hB room hy (.inr he)
      rw [hu, hw]
      payfund
  }
  per := ⟨contDiff_periodize room.pos room.half (page_support hB s) page_smooth,
    isPer_periodize _ _⟩
  price := JetBoundOn.periodize room.pos room.half (page_support hB s)
    (page_price hB room.price (fun b x h => hs b x ((hB.enabled ..).mp h)))
  quiet := fun _ hy he => (silent hB room hy (.inl he)).2

omit hB

lemma album (hd : D.Programs p P Λ 500) :
    ∃ A : VortexLayer.Target →ᵃ[ℝ] (R3 → R3), ∀ f, TargetOK p P Λ 500 f → Sound p P D f (A f) := by
  obtain ⟨_, hB⟩ := listed hd
  choose l hl using hd.affine
  refine ⟨(torus hB room).toAffineMap.comp (AffineMap.pi l), fun f hf =>
    sound hB room (s := fun b => l b f) f (fun b => (hl b f hf).symm) ?_⟩
  intro b x hx
  rw [← hl b f hf]
  exact hd.bound b f hf x hx

end Sites

open Analysis.AsymptoticField

namespace Rig
open ChamberPackets

variable [Params] {u : Index} (R : Rig u)

structure Stage : Prop where
  late : R.s.a = R.panel.P.f
  length : R.s.L = R.panel.P.L
  unwinding : R.Unwinds
  radius : R.c.radius = R.panel.b.tierBudget 72000
  pins : Pinned u.T R.panel.b
  plan : R.panel.P.Ready R.panel.b 500
  palette : Palette R.panel.b R.panel.Λ
  base : ‖R.panel.base‖ ≤ 1
  one : 1 ≤ u.P 856
  add : 1 + u.P 856 ≤ u.P 857
  works : ∀ z, ‖z‖ ≤ u.P 857 →
    TargetOK R.panel.b R.panel.P R.panel.Λ 500 (R.panel.target z)
  room : Sites.Room R.panel.b R.panel.P
  solo : Hall R.panel.b R.panel.P R.c R.s.H

lemma fixed_scan (h : R.Stage) (g : VortexLayer.Target) (m n : R3 → R3) :
    R.Fixed (scan R.panel.P R.s.H (R.panel.target R.panel.base) g m n) := by
  intro i
  constructor
  · simp only [Input.ν, Scan.pt, scan, smul_zero, add_zero, mul_one]
    change _ = u.bank.V⁻¹ ^ 2
    rw [Real.rpow_neg (R.panel.b.pos _).le, Real.rpow_two, ← inv_pow]
    have e : R.panel.b.tierBudget 250000 = u.bank.V := h.pins.at_250000
    rw [e]
  · simp only [Input.ambient, Scan.pt, scan, smul_zero, add_zero, add_sub_cancel]

def runEntry (A : Memory) : R3 → R3 :=
  let f₀ := R.panel.target R.panel.base
  (action R.panel.b R.panel.P (scan R.panel.P R.s.H f₀ 0 (A f₀) 0).base).run
    R.panel.P.L LayerGeneration.start (curl (A f₀)) R.panel.P.f

lemma seed_exact (h : R.Stage) {w : R3 → R3} (hw : Entry.Tiniest R.c R.panel.P w)
    (hm : perAvg R.panel.P.L w = 0) : R.B.Seed w :=
  have e : R.B.L = R.panel.P.L := h.length
  ⟨e.symm ▸ hw.smooth, hw.div, e.symm ▸ hm⟩

variable (h : R.Stage) {d : Design} {A : Memory} (hA : R.Album d A)
include h

include hA in
lemma receives (z : R.panel.Knob) (hz : ‖z‖ ≤ u.P 856) :
    R.B.Seed (R.runEntry A) ∧ ∃ k, Receipt { R with omega := R.runEntry A } d A z k := by
  let f₀ := R.panel.target R.panel.base
  let m := A f₀
  let g := R.panel.target z
  let n := A.linear g
  have chord (r : ℝ) (hr : |r| ≤ 1) :
      TargetOK R.panel.b R.panel.P R.panel.Λ 500 (f₀ + r • g) ∧
      Sound R.panel.b R.panel.P d (f₀ + r • g) (m + r • n) := by
    have hz' : ‖R.panel.base + r • z‖ ≤ u.P 857 := by
      refine (norm_add_le ..).trans ((add_le_add h.base (le_trans ?_ hz)).trans h.add)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hr
    have ok := h.works _ hz'
    rw [map_add, map_smul] at ok
    refine ⟨ok, ?_⟩
    have e : m + r • n = A (f₀ + r • g) := by
      unfold n; rw [add_comm, add_comm f₀, ← map_smul]
      exact (A.map_vadd f₀ _).symm
    rw [e]
    exact hA.sound _ ok
  obtain ⟨ε, lim, hε⟩ := h.solo.launch
  obtain ⟨ok, hon, echo⟩ := hε _ _ _ _ _ _ chord
  obtain ⟨x, good⟩ := hA.supplies.2 _ _ _ ok echo
  have land := h.solo.land ok hon good.visc
  have hf : R.panel.P.f ∈ R.panel.P.I := by
    obtain ⟨a, b, c, -⟩ := h.plan.timeline
    exact right_mem_Icc.mpr ((a.trans b).trans c)
  have eg : x.C.base R.panel.P.f = R.runEntry A := land.base

  refine ⟨eg ▸ R.seed_exact h land.tail.base land.mean, ⟨_, _, ε, x⟩,
    ⟨⟨⟨lim, echo, .of_good hf (by decide) good, land.tail⟩, rfl, fun _ _ => rfl⟩, ?_,
      one_ne_zero, ?_, fun _ _ => rfl⟩,
    ⟨ok, hon, good⟩, ⟨rfl, rfl⟩, R.fixed_scan h g m n, ?_, ?_, ?_⟩
  · rw [abs_one]
    exact h.one
  · rw [one_smul]; rfl
  · exact (congrArg _ h.late).trans eg
  · change R.B.Seed (x.C.δ R.s.a)
    rw [h.late]
    exact R.seed_exact h land.tail.first land.mean₁
  · intro hz
    change x.C.δ R.s.a = 0
    rw [h.late]
    refine land.dark ?_ rfl (add_zero _)
    change curl n = 0
    simp only [n, g, hz, map_zero, curl_op.zero]

lemma slots : ∃ w, Slots ({ R with omega := w } : Rig u) := by
  obtain ⟨d, hd⟩ := h.plan.prepare _ h.palette
  obtain ⟨A, hA⟩ := Sites.album h.room hd.1
  have receives := R.receives h (A := A) ⟨hd, hA⟩
  exact ⟨R.runEntry A, h.unwinding, h.radius, h.pins, h.plan, h.palette, h.base,
    (receives 0 (by rw [norm_zero]; exact zero_le_one.trans h.one)).1, h.solo,
    d, A, ⟨hd, hA⟩, fun z hz => (receives z hz).2⟩

end Rig

open ChamberPackets IV Main.Downbeat
open LaunchDepth (Screening)
open Chamber Activation.R

public theorem visits [KernelTheory] [SpeedTheory] [SpeedJetTheory] [PreserveCore] :
    WStep (Cache.Pins Premiere.OK
      FourierSynthesis.Machine.OK ReturnCalibration.SmallCoins
      HarmonicTransfer.FarApart AmbientField.Matinee
        AmbientField.TrajectoryColumnBounds.Prices PhysicalCascade.Classic PageGuard
      Anchor Vent Screening.Admitted Venue.Ap
      Cage.Portico Prepares AmbientField.Sunroof) (Opening : Visits) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let tmp : Opening := ⟨0⟩
  have hb := (represents_reprSeq ReturnCalibration.Coins.ideal).eventually_lt (r := 0)
    (by rw [Real.exp_zero]; exact ReturnCalibration.SmallCoins.ideal)
  simp only [scalePower_zero, Pi.one_apply] at hb
  have unwinding : Ev i, (rig i).Unwinds := by
    have tiny := rapid_iff_le_scalePower.mp Venue.Ap.rapid (-(p.B 1000 * p.B 5000))
    rw [scalePower_neg] at tiny
    filter_upwards [Screening.Admitted.ok,
      Premiere.OK.relates, Venue.Ap.aperture,
      Venue.Ap.length, tiny, Prepares.prepares, AmbientField.Sunroof.handoff] with
      i ok rel ap len fee prep air
    refine ⟨_, _, Screening.Admitted.p i, ok, rel, ?_⟩
    unfold Needle.budget Needle.L
    rw [Screening.Admitted.p, Screening.Admitted.booth]
    rw [Prepares.stop_eq] at prep air
    obtain ⟨v, w, paid, cw, cv⟩ := prep
    refine ⟨ap, (le_abs_self _).trans fee, v, w, paid, cv, fun t ht => ?_⟩
    refine (air t ht.2).trans ?_
    rw [len, cw ht]
  have hs : Ev i, ∃ w, Rig.Slots { rig i with omega := w } := by
    filter_upwards [Premiere.OK.ready,
      FourierSynthesis.Machine.OK.palette, FourierSynthesis.Machine.OK.works, hb,
      PhysicalCascade.Classic.good, eventually_funded,
        Activation.capital, Activation.day, PageGuard.good,
      holds_le_scalePower (p.S_pos 302) Sites.rate,
      Cage.Portico.good, unwinding] with
      i ready palette works base _ _ c d guard rate seat unwinds
    have pin := c.pin
    apply Rig.slots
    refine ⟨rfl, rfl, unwinds, seat.radius.trans pin.at_72000.symm, pin, ready, palette, base.le,
      ?_, ?_, works, ?_, Activation.Solo.hall c d guard _ seat.radius⟩
    · change 1 ≤ scalePower (p.B 856) i
      bank []
    · change 1 + scalePower (p.B 856) i ≤ scalePower (p.B 857) i
      bank []
    · change Sites.Room (Activation.budget i) (Activation.score i)
      refine ⟨c.length_pos, ?_, ?_⟩
      · rw [c.seat, c.length]; bank []
      · rw [pin.at_0]; exact rate
  obtain ⟨w, hw⟩ := holds_exists.mp hs
  let result : Opening := ⟨w⟩
  exact ⟨result, ⟨hw⟩⟩

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
