module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing.Bench
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Spatial and temporal tails

A final tail requirement for the quantization is that a piece placed at
a focal event has negligible operator norm away from that event — not
just away in time. We already know tails on the middle physical-side
factor of each tile. Use kernel estimates to put back the spectral
factors.

We also need tails on the spacetime commutators, to localize inputs and
test waves in time. This works by exactly the same technique; here the
spectral windows have been conically cut off and have spacetime kernel
estimates.

Finally we use the temporal tail together with the slice estimate to
pay for temporal concentration in a path form estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix FilterAll Ultra.Auction
open Ultra hiding CIdx
open RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Years.TimePrice

/-! ## Multiplier kernel formulas -/

section
variable [Period]

def film (d : Page) (f : d.M → ℂ) : PressOp d := d.waves.sop f

theorem film_flip [BaseAPI] (d : Page) (f) : film d (1-f) = 1 - film d f := by
  unfold film
  rw [map_sub]
  congr 1
  cases d
  case space => exact sscalarOp_one
  case cyl => exact scalarOp_one

structure Shows (d : Page) (f : d.M → ℂ) : Prop where
  cont : Continuous f
  per : d.Per f

namespace Shows
variable {d : Page} {f : d.M → ℂ} {X : PressOp d}

theorem contMat (h : Shows d f) : Continuous (fun x => (scalarMat (f x) : Mix)) := by
  simp only [scalarMat_eq]
  exact h.cont.smul continuous_const

variable [KernelAPI]

theorem perMat (h : Shows d f) : d.Per (fun x => (scalarMat (f x) : Mix)) :=
  (d.per_iff _).mpr fun x y e => congrArg scalarMat ((d.per_iff _).mp h.per x y e)

theorem before (h : Shows d f) (g : RegularKernel d X) :
    RegularKernel d (film d f ⊚ X) := by
  rw [film, Modes.sop_eq]
  exact g.mop_mul h.perMat h.contMat

theorem after (h : Shows d f) (g : RegularKernel d X) :
    RegularKernel d (X ⊚ film d f) := by
  rw [film, Modes.sop_eq]
  exact g.mul_mop h.perMat h.contMat

theorem kernel_before (h : Shows d f) (g : RegularKernel d X) (x y) :
    kernel d (film d f ⊚ X) x y = f x • kernel d X x y := by
  rw [film, Modes.sop_eq, g.kernel_mop_mul h.perMat h.contMat, scalarMat_eq,
    smul_mul_assoc, one_mul]

theorem kernel_after (h : Shows d f) (g : RegularKernel d X) (x y) :
    kernel d (X ⊚ film d f) x y = f y • kernel d X x y := by
  rw [film, Modes.sop_eq, g.kernel_mul_mop h.perMat h.contMat, scalarMat_eq,
    mul_smul_comm, mul_one]

end Shows

structure Mask (d : Page) (f : d.M → ℂ) : Prop extends Shows d f where
  small (x) : ‖f x‖ ≤ 1

end

section
variable [Request] [Design] [Scene]

/-! ## Tail algebra -/

section
variable {I : Hy Type} {F G X Y Z : [UIdx] → MatOp I I}

abbrev Bulk (T : [UIdx] → MatOp I I) := OMB coarse 1 1 T 1

theorem Powder.append (h : Powder X) (k : Bulk Y) : Powder (X ⊚ Y) :=
  (h.mul k).trans (by simp only [one_mul]; exact .rfl)

theorem Powder.prepend (h : Powder Y) (k : Bulk X) : Powder (X ⊚ Y) :=
  (k.mul_right h).trans (by simp only [one_mul]; exact .rfl)

theorem Bulk.append (h : Bulk X) (k : Bulk Y) : Bulk (X ⊚ Y) :=
  (h.mul k).trans (by simp only [one_mul]; exact .rfl)

structure Shaded (F T : [UIdx] → MatOp I I) : Prop where
  bulk : Bulk T
  before : Powder (F ⊚ T)
  after : Powder (T ⊚ F)

theorem Shaded.wrap (h : Shaded (1-G) X) (hy : Bulk Y) (hz : Bulk Z)
    (hf : Bulk F) (hg : Bulk G) (ha : Powder (F ⊚ Y ⊚ G)) (hb : Powder (G ⊚ Z ⊚ F)) :
    Shaded F (Y ⊚ X ⊚ Z) := by
  have hx := h.bulk
  refine ⟨hy.append (hx.append hz), ?_, ?_⟩
  · refine ((ha.append (hx.append hz)).add
      (((h.before.append hz).prepend hy).prepend hf)).congr ?_
    filter_upwards [hf.maps, hy.maps, hx.maps, hz.maps, hg.maps] with _ f y x z g
    rw [MatOp.sub_mul, MatOp.one_mul, MatOp.sub_mul, g.mul_assoc x z,
      MatOp.mul_sub, MatOp.mul_sub,
      f.mul_assoc (y.mul g) (x.mul z), y.mul_assoc g (x.mul z), add_sub_cancel]
  · refine (Powder.prepend ((hb.prepend hx).add (h.after.append (hz.append hf))) hy).congr ?_
    filter_upwards [hf.maps, hy.maps, hx.maps, hz.maps, hg.maps] with _ f y x z g
    rw [MatOp.mul_sub, MatOp.mul_one, MatOp.sub_mul, x.mul_assoc g (z.mul f), add_sub_cancel,
      y.mul_assoc (x.mul z) f, x.mul_assoc z f]

theorem Shaded.congr (h : Shaded F X) (hf : Ev (F = G)) (hx : Ev (X = Y)) :
    Shaded G Y where
  bulk := h.bulk.congr hx
  before := h.before.congr (filter_all _ => congrArg₂ MatOp.mul ¡hf ¡hx)
  after := h.after.congr (filter_all _ => congrArg₂ MatOp.mul ¡hx ¡hf)

theorem Shaded.tighten (h : Shaded F X) (hf : Bulk F) (hg : Bulk G)
    (he : Ev (G ⊚ F = G ∧ F ⊚ G = G)) : Shaded G X := by
  refine ⟨h.bulk, (h.before.prepend hg).congr ?_, (h.after.append hg).congr ?_⟩
  · filter_upwards [he, hg.maps, hf.maps, h.bulk.maps] with _ e g f x
    rw [← g.mul_assoc f x, e.1]
  · filter_upwards [he, hg.maps, hf.maps, h.bulk.maps] with _ e g f x
    rw [x.mul_assoc f g, e.2]

theorem Shaded.sub (h : Shaded F X) (k : Shaded F Y) : Shaded F (X-Y) where
  bulk := h.bulk.sub k.bulk
  before := by simp only [MatOp.mul_sub]; exact h.before.sub k.before
  after := by simp only [MatOp.sub_mul]; exact h.after.sub k.after

theorem Shaded.clip (h : Shaded (1-F) X) (hf : Bulk F) :
    Powder (X - sandwich F X) :=
  (h.before.add (h.after.prepend hf)).congr (.of_forall (by
    intro _
    rw [MatOp.sub_mul, MatOp.mul_sub, MatOp.one_mul, MatOp.mul_one,
      MatOp.mul_sub, sub_add_sub_cancel, sandwich]))

theorem tiny_factor {x A : Hy ℝ} (hA : A ≲[coarse] 1)
    (h : ∀ k : ℕ, x ≲[faint] A / N^k) : x ≺[coarse] 1 := by
  have g : x / (|A|+1) ≺[coarse] 1 :=
    tiny fun k => by aprice [h k, big]
  aprice [hA, g]

theorem powder_of_all {A : Hy ℝ} (hA : A ≲[coarse] 1)
    (h : ∀ k : ℕ, OMB faint 1 1 X (A / N^k)) : Powder X :=
  RMB.iff.mpr ⟨(h 0).maps, (tiny_factor hA fun k => (RMB.iff.mp (h k)).2).little⟩

theorem inflate {A : Hy ℝ} (h : OMB faint 1 1 X A) (hA : A ≲[coarse] 1) :
    Bulk X := (h.mono fine).trans hA

end

/-! ## No interaction across a gap -/

section
variable {d : Page} {p : Hy ℝ} {X : Hy (PressOp d)} {f g : Hy (d.M → ℂ)}

structure Crisp (d : Page) (p : Hy ℝ) (X : Hy (PressOp d)) : Prop where
  pos : Ev (0 < p)
  swift : ∃ A : Hy ℝ, A ≲[coarse] 1 ∧ ∀ k : ℕ, Swift d faint A p (k+5) X

theorem bulk_film [BaseAPI] (h : Ev (Mask d f)) : Bulk (film d f) := by
  have : OpensMeasurableSpace d.M := by
    cases d
    case space => exact inferInstanceAs (OpensMeasurableSpace S3)
    case cyl => exact inferInstanceAs (OpensMeasurableSpace ESU)
  have hc := h.mono (fun g => g.cont.measurable)
  have hb (x : Hy d.M) : ‖f x‖ ≲[coarse] 1 :=
    Budget.Bound.of_le (.of_forall (norm_nonneg _)) (h.mono fun g => g.small _)
  cases d
  case space => exact price_sscalar hc hb
  case cyl => exact price_scalar hc hb

variable [KernelAPI]

theorem Crisp.bulk (h : Crisp d p X) : Bulk X :=
  let ⟨_,a,b⟩ := h.swift
  inflate ((b 0).omb h.pos (by decide)) a

/-- A gap of at least a power of N wavelength units. -/
def Gap (d : Page) (p : Hy ℝ) (f g : Hy (d.M → ℂ)) :=
  Ev (∀ x y, f x ≠ 0 → g y ≠ 0 → N^(0.5:ℝ) ≤ p * d.cdist x y)

theorem Crisp.gap (h : Crisp d p X) (hf : Ev (Mask d f)) (hg : Ev (Mask d g))
    (he : Gap d p f g) :
    Powder (film d f ⊚ X ⊚ film d g) := by
  obtain ⟨A,ha,hb⟩ := h.swift
  apply powder_of_all ha; intro k
  let Y : Hy (PressOp d) := film d f ⊚ X ⊚ film d g
  suffices c : Swift d faint (A / N^k) p 5 Y from c.omb h.pos (by decide)
  have b := hb (2*k)
  constructor
  · filter_upwards [b.reg, hf, hg] with _ h hf hg using hf.before (hg.after h)
  intro x y
  have hu : Ev (‖kernel d Y x y‖ ≤ ‖kernel d X x y‖ ∧
      (kernel d Y x y = 0 ∨ N^(0.5:ℝ) ≤ p*d.cdist x y)) := by
    filter_upwards [b.reg, hf, hg, he] with _ h hf hg he
    unfold Y
    rw [hf.kernel_before (hg.after h), hg.kernel_after h, smul_smul, norm_smul, norm_mul]
    refine ⟨mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hf.small x)).trans (hg.small y)), ?_⟩
    by_cases e : f x * g y = 0
    · exact .inl (by rw [e, zero_smul])
    · exact .inr (he x y (left_ne_zero_of_mul e) (right_ne_zero_of_mul e))
  rcases ev_or.mp (hu.mono And.right) with e | e
  · exact Dew.nsame e (by simp only [norm_zero]; exact .zero)
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hu.mono And.left)).trans
    ((b.bound x y).trans ?_)
  simp only [pow_add, pow_mul]
  have j : N ≲[faint] (1+p*d.cdist x y)^2 := by aprice [big, e]
  aprice [j.pow k, show Ev (0 < N^k) from .of_forall (pow_pos N_pos k)]
end

omit [Request] [Design] [Scene] in
theorem d_swap [Period] [GeoMetric] (d : Page) (x y) :
    d.cdist x y = d.cdist y x := by
  cases d
  case space => exact dist_comm x y
  case cyl => exact cdist_comm x y

theorem Gap.flip [GeoMetric] {d p f g} (h : Gap d p f g) : Gap d p g f := by
  filter_upwards [h] with _ h x y hx hy
  rw [d_swap]
  exact h y x hy hx

theorem Shaded.shift [BaseAPI] [KernelAPI] [GeoMetric]
    {d : Page} {p : Hy ℝ} {X Y Z : Hy (PressOp d)} {f g : Hy (d.M → ℂ)}
    (h : Shaded (1 - film d g) X)
    (hy : Crisp d p Y) (hz : Crisp d p Z)
    (hf : Ev (Mask d f)) (hg : Ev (Mask d g)) (he : Gap d p f g) :
    Shaded (film d f) (Y ⊚ X ⊚ Z) :=
  h.wrap hy.bulk hz.bulk (bulk_film hf) (bulk_film hg) (hy.gap hf hg he) (hz.gap hg hf he.flip)

end

/-! ## The masks -/

/-- Continuous cutoff with radius parameter δ. -/
def cover (δ x : ℝ) : ℂ := Real.smoothTransition (3 - x/δ)

theorem cover_one {δ x} (h : 0 < δ) (hx : x ≤ 2*δ) : cover δ x = 1 := by
  rw [cover, Real.smoothTransition.one_of_one_le
    (by linarith [(div_le_iff₀ h).mpr hx]), Complex.ofReal_one]

theorem cover_zero {δ x} (h : 0 < δ) (hx : 3*δ ≤ x) : cover δ x = 0 := by
  rw [cover, Real.smoothTransition.zero_of_nonpos
    (by linarith [(le_div_iff₀ h).mpr hx]), Complex.ofReal_zero]

theorem cover_small (δ x) : ‖cover δ x‖ ≤ 1 := by
  rw [cover, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem cover_flip (δ x) : ‖1 - cover δ x‖ ≤ 1 := by
  rw [cover, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem cover_cont (δ) : Continuous (cover δ) :=
  Complex.continuous_ofReal.comp
    (Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_id.div_const δ)))

theorem cover_conj (δ x) : conj (cover δ x) = cover δ x := Complex.conj_ofReal _

theorem cover_gap {δ x y} (h : 0 < δ)
    (hx : 1 - cover (2*δ) x ≠ 0) (hy : cover δ y ≠ 0) :
    δ ≤ x-y := by
  have u : 2*(2*δ) < x :=
    lt_of_not_ge fun g => hx (by rw [cover_one (by positivity) g, sub_self])
  have l : y < 3*δ := lt_of_not_ge fun g => hy (cover_zero h g)
  linarith

def polar (δ : ℝ) : S3 → ℂ := fun x => cover δ (polarDist x)

section
variable [Period]

theorem polar_mask (δ) : Mask .space (polar δ) where
  small _ := cover_small ..
  per := trivial
  cont := (cover_cont _).comp ((LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact polarDist_lip x y)).continuous)

theorem polar_flip (δ) : Mask .space (1 - polar δ) where
  small _ := cover_flip ..
  per := trivial
  cont := continuous_const.sub (polar_mask δ).cont

def gate (δ tc t : ℝ) : ℂ := cover δ (arc t tc)

theorem gate_per (δ tc) : Function.Periodic (gate δ tc) Period.len :=
  fun t => congrArg (cover δ) (arc_periodic_left tc t)

theorem gate_cont (δ tc) : Continuous (gate δ tc) := by
  suffices h : LipschitzWith 1 (arc · tc) from (cover_cont _).comp h.continuous
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact (arc_sub_arc_le x y tc).trans (arc_le x y)

def timeGate (δ tc : ℝ) : ESU → ℂ := fun x => gate δ tc x.1

theorem gate_mask (δ tc) : Mask .cyl (timeGate δ tc) where
  small _ := cover_small ..
  cont := (gate_cont ..).comp continuous_fst
  per := fun x => gate_per _ _ x.1

theorem gate_flip (δ tc) : Mask .cyl (1 - timeGate δ tc) where
  small _ := cover_flip ..
  cont := continuous_const.sub (gate_mask ..).cont
  per := fun x => congrArg (1 - ·) ((gate_mask δ tc).per x)

end

section
variable [BaseAPI] [Period]

theorem polar_shrink {δ} (h : 0 < δ) {f : S3 → ℂ} (hc : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hs : ∀ x, polarDist x ≤ 3*δ → f x = 0) :
    sscalarOp f ⊚ film .space (1 - polar δ) = sscalarOp f ∧
    film .space (1 - polar δ) ⊚ sscalarOp f = sscalarOp f := by
  let g : S3 → ℂ := 1 - polar δ
  have hf : MemLp f 2 area3 := MemLp.of_bound hc.aestronglyMeasurable 1 (.of_forall hb)
  have hg : MemLp g 2 area3 := memLp_area3 (polar_flip δ).cont
  have e (x) : f x * g x = f x := by
    rcases le_total (polarDist x) (3*δ) with l|l
    · rw [hs _ l, zero_mul]
    · dsimp [g, polar]
      rw [cover_zero h l, sub_zero, mul_one]
  rw [show film .space (1 - polar δ) = sscalarOp g from rfl, sscalarOp_mul_sscalarOp hf hg,
      sscalarOp_mul_sscalarOp hg hf]
  exact ⟨congrArg _ (funext e), congrArg _ (funext fun x => (mul_comm _ _).trans (e x))⟩

end

/-! ## Spatial tail and core API -/

attribute [local instance] pressData

variable [Request] [Design] [Scene] {v : Hy PartVeil}

theorem polar_gap (h : PartVeil.Scale v) {δ : Hy ℝ} (hδ : Ev (v.R ≤ δ)) :
    Gap .space v.p (1 - polar (2*δ)) (polar δ) := by
  filter_upwards [h.high, h.R_pos, hδ, h.p_pos, big] with _ hi hr hd hp hn x y hx hy
  exact ((Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)).trans hi).trans
    (mul_le_mul_of_nonneg_left
      ((hd.trans (cover_gap (hr.trans_le hd) hx hy)).trans
        ((le_abs_self _).trans (polarDist_lip x y))) hp.le)

section
variable [BaseAPI] [JointAPI] [TranslateAPI] [TimeAPI] [LocalGeoAPI] [RoughAPI]
variable [KernelAPI] [GlideAPI]

section
variable [SnapAPI] [Pace] [Span]

theorem tile_polar (h : PartVeil.Basic v) (hp : PartVeil.Placed v) (t : Hy ℝ)
    {f : Hy (S3 → ℂ)} (hc : Ev (Measurable f)) (hb : Ev (∀ x, ‖f x‖ ≤ 1))
    (hs : Ev (∀ x, polarDist x ≤ v.R * N^(0.001:ℝ) → f x = 0))
    (i : Pieces) :
    Shaded (sscalarOp f) (sTile v.p v.R i v.sym t) := by
  let δ : Hy ℝ := v.R * N^(0.0005:ℝ)
  have hr := h.R_pos
  have hd : Ev (v.R ≤ δ) := by unfold δ; aprice [hr, big, vast]
  have hx : Shaded (1 - film .space (polar δ)) (punchAt v i t) := by
    refine Shaded.congr ?_ (.of_forall (film_flip .space (polar δ))) (.of_forall rfl)
    obtain ⟨a,b⟩ := punchAt_tail h hp i t
      (.of_forall (polar_flip δ).cont) (.of_forall (polar_flip δ).small)
      (fun x hx => by
        have hy : Ev (polarDist x ≤ 2*δ) := by unfold δ; aprice [hx, hr, big, vast]
        filter_upwards [hy, hr, hd] with _ hy hr hd
        exact sub_eq_zero.mpr (cover_one (hr.trans_le hd) hy).symm)
    exact ⟨inflate (price_punchAt h i t) (by aprice [big, moderate]), b, a⟩
  have hy : Crisp .space v.p (sSlot shelf v.p i) :=
    ⟨h.p_pos, 1, .rfl, fun _ =>
      (corePad.snap_space i (base_p h.toScale) (by omega)).swift⟩
  have hf : Ev (Mask .space (1 - polar (2*δ))) := .of_forall (polar_flip _)
  simp only [sTile_eq]
  refine (hx.shift hy hy hf (.of_forall (polar_mask _)) (polar_gap h.toScale hd)).tighten
    (bulk_film hf) (price_sscalar hc fun _ =>
      Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hb.mono fun g => g _)) ?_
  have hh : Ev (3*(2*δ) ≤ v.R * N^(0.001:ℝ)) := by unfold δ; aprice [hr, big, vast]
  filter_upwards [hr, hd, hh, hc, hb, hs] with _ hr hd hh hc hb hs
  exact polar_shrink (by linarith) hc hb (fun x hx => hs x (hx.trans hh))

end

theorem providePress [SnapAPI] : PressAPI where
  rules := wide.mono fun h => h.rules
  crude := crude
  bound := bound
  bound_space := bound_space
  tail h := tail h
  far h := far h
  placed_tail h hp := placed_tail h hp
  placed_space h hp t f hc hb hs := by
    simp only [sheet_eq, sheet_apply, MatOp.mul_smul, MatOp.smul_mul,
      MatOp.mul_sum, MatOp.sum_mul]
    have g := tile_polar h hp t hc hb hs
    exact ⟨tile_sum_powder h.toScale (fun i => (g i).before),
      tile_sum_powder h.toScale (fun i => (g i).after)⟩
  shift_piece := shift_piece
  shift := shift
  selfAdjoint h := (scalar h).mono fun g => g.1
  selfAdjoint_space h := (scalar h).mono fun g => g.2.2
  real h := (scalar h).mono fun g => g.2.1

end

/-! ## Temporal tails for the cylinder commutator -/

def scrape {I : Type} (A T : MatOp I I) := A ⊚ T - T ⊚ A

omit [Request] [Design] [Scene] in
theorem scrape_flat {I : Type} (L D T : MatOp I I) (hl : L.RowFin) (hc : L.ColFin)
    (hd : D.RowFin) (hd' : D.ColFin) :
    scrape (sandwich L D) T = L ⊚ D ⊚ (L ⊚ T) - (T ⊚ L) ⊚ D ⊚ L := by
  rw [scrape, sandwich, hl.mul_assoc, hd.mul_assoc, (hd'.mul hc).mul_assoc]

theorem gate_gap (h : PartVeil.Scale v) :
    Gap .cyl v.p (1 - timeGate (2*v.R) v.tc) (timeGate v.R v.tc) := by
  filter_upwards [h.high, h.R_pos, h.p_pos, big] with _ hi hr hp hn x y hx hy
  have hd := (cover_gap hr hx hy).trans
    ((le_abs_self _).trans (arc_sub_arc_le x.1 y.1 v.tc))
  exact ((Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)).trans hi).trans
    (mul_le_mul_of_nonneg_left (hd.trans (le_max_left _ _)) hp.le)

def day [Period] (v : PartVeil) := film .cyl (timeGate (2*v.R) v.tc)

theorem bulk_day [BaseAPI] : Bulk (day v) :=
  bulk_film (.of_forall (gate_mask _ _))

section
variable [BaseAPI] [LocalGeoAPI]

theorem scrape_piece [JointAPI] [TranslateAPI] [TimeAPI] [UIdx] (v : PartVeil) (T) :
    scrape (compress v.op) T = ratio v.p v.R • ∑ i, scrape (castTile v i) T := by
  unfold scrape
  rw [compress_piece, MatOp.smul_mul, MatOp.mul_smul, MatOp.sum_mul, MatOp.mul_sum,
    Finset.sum_sub_distrib, smul_sub]

theorem scrape_sum [UIdx] (w : Veil) (T) :
    scrape (compress w.op) T =
      ∑ n ∈ spanVeil w, scrape (compress (entry w n).op) T := by
  unfold scrape
  rw [compress_sum, MatOp.sum_mul, MatOp.mul_sum, Finset.sum_sub_distrib]

variable [JointAPI] [TranslateAPI] [TimeAPI] [RoughAPI] [KernelAPI] [GlideAPI]

theorem punch_dark (hv : PartVeil.Basic v) (i : Pieces) :
    Shaded (1 - film .cyl (timeGate v.R v.tc)) (punch v i) := by
  let f : Hy (ℝ → ℂ) := 1 - gate v.R v.tc
  obtain ⟨a,b⟩ := punch_tail hv i (f := f)
    (.of_forall (continuous_const.sub (gate_cont ..)))
    (.of_forall (fun t => congrArg (1 - ·) (gate_per _ _ t)))
    (.of_forall (fun _ => cover_flip ..))
    (hv.R_pos.mono fun h _ g => sub_eq_zero.mpr (cover_one h g).symm)
  refine Shaded.congr ?_ (.of_forall (film_flip .cyl (timeGate v.R v.tc))) (.of_forall rfl)
  exact ⟨inflate (price_punch hv i) (by aprice [big, moderate]), b, a⟩

variable [SnapAPI] [SymbolAPI] {C : Hy ℝ} {m : ℝ} {T : Hy InkC} {a : Hy (PressSym .cyl)}

theorem tile_dark (hv : PartVeil.Basic v) (hT : Principal faint C m T a)
    (hC : C * v.p ^ m ≲[coarse] 1) (i : Pieces) :
    Shaded (1 - day v) (scrape (castTile v i) T) := by
  let L : Hy InkC := corePad.bed v.p i
  have h := cyl_pad hv.toScale hT .rfl i corePad
  have hl : Crisp .cyl v.p L :=
    ⟨hv.p_pos, _, .rfl, fun _ => (h _).pad.swift⟩
  have hy : Crisp .cyl v.p (T ⊚ L) :=
    ⟨hv.p_pos, _, hC, fun _ => (h _).feed.swift⟩
  have hz : Crisp .cyl v.p (L ⊚ T) :=
    ⟨hv.p_pos, _, hC, fun _ => (h _).read.swift⟩
  have g (Y Z : Hy InkC) (hy : Crisp .cyl v.p Y) (hz : Crisp .cyl v.p Z) :
      Shaded (1 - day v) (Y ⊚ punch v i ⊚ Z) :=
    ((punch_dark hv i).shift hy hz (.of_forall (gate_flip ..)) (.of_forall (gate_mask ..))
      (gate_gap hv.toScale)).congr (.of_forall (film_flip ..)) (.of_forall rfl)
  refine ((g _ _ hl hz).sub (g _ _ hy hl)).congr (.of_forall rfl) (.of_forall ?_)
  intro _
  exact (scrape_flat L _ _ (corePad.row_bed v.p i) (corePad.col_bed v.p i)
    (instant_punch ..).rowFin (instant_punch ..).colFin).symm

theorem day_clip (hv : PartVeil.Basic v) (hT : Principal faint C m T a)
    (hC : C * v.p ^ m ≲[coarse] 1) :
    Powder (scrape (compress v.op) T - sandwich (day v) (scrape (compress v.op) T)) := by
  simp only [scrape_piece, sandwich, MatOp.smul_mul, MatOp.mul_smul, MatOp.sum_mul,
    MatOp.mul_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  exact tile_sum_powder hv.toScale (fun i => (tile_dark hv hT hC i).clip bulk_day)

end

/-! ## From a localized operator estimate to a path form estimate -/

open Action

section
omit [Request] [Design] [Scene]

private theorem gate_mass [Period] [TimeAPI] {δ : ℝ} (h : 0 < δ) (tc : ℝ) :
    ∫ t, ‖gate δ tc t‖^2 ∂timeVol ≤ 6*δ := by
  let f (t) := ‖gate δ tc t‖^2
  have hc : Continuous f := (gate_cont ..).norm.pow 2
  have hp : Function.Periodic f Period.len :=
    fun t => congrArg (fun z => ‖z‖^2) (gate_per δ tc t)
  let I := Set.Ioo (tc - Period.len/2) (tc - Period.len/2 + Period.len)
  let J := Set.Icc (tc-3*δ) (tc+3*δ)
  have hf : IntegrableOn f J := hc.integrableOn_Icc
  calc
    _ = ∫ t in I, f t := by
      rw [← time_integral hp (memLp_one_iff_integrable.mp (memLp_timeVol hc))
        (tc - Period.len/2),
        intervalIntegral.integral_of_le (by linarith [Period.len_pos]),
        integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in I ∩ J, f t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo Set.inter_subset_left
      rintro t ⟨ht,g⟩
      have e : 3*δ ≤ arc t tc := by
        rw [arc, fold_self (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])]
        by_contra! a
        rw [abs_lt] at a
        exact g ⟨ht, by constructor <;> linarith⟩
      simp [f,gate,cover_zero h e]
    _ ≤ ∫ t in J, f t :=
      setIntegral_mono_set hf (.of_forall (fun _ => sq_nonneg _))
        (.of_forall (fun _ h => h.2))
    _ ≤ ∫ _t in J, (1 : ℝ) :=
      setIntegral_mono_on hf continuous_const.integrableOn_Icc measurableSet_Icc
        (fun _ _ => pow_le_one₀ (norm_nonneg _) (cover_small ..))
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
      ring

theorem day_dag [Period] [BaseAPI] (v : PartVeil) : (day v)† = day v := by
  change (scalarOp _)† = scalarOp _
  rw [dag_scalarOp]
  congr 1; funext x; exact cover_conj ..

private theorem gate_ball [Period] [TimeAPI] {δ : ℝ} (h : 0 < δ) (tc : ℝ)
    {x : Wave} {A} (hx : Fits (full 1) x) (ha : ∀ t, Ball 1 (atTime x t) A) :
    Ball 1 (scalarOp (timeGate δ tc) x) (√(6*δ)*A) := by
  have hc := continuous_atTime_one ((fits_full_iff zero_le_one).mp hx).2
  have hg := gate_cont δ tc
  unfold timeGate
  rw [← byTime_atTime (sliceable_of_one (path_l2 hx)),
    scalarOp_time_byTime (gate_per δ tc) hg (.cont hc), ← spread_one]
  refine ball_byTime (.cont (hg.smul hc)) (.of_forall (fun t => (ha t).smul _))
    (memLp_one_iff_integrable.mp (memLp_timeVol ((hg.norm.mul continuous_const).pow 2)))
    (mul_nonneg (Real.sqrt_nonneg _) (ha 0).nonneg) ?_
  simp only [mul_pow]
  rw [integral_mul_const, Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_right (gate_mass h tc) (sq_nonneg _)

end

theorem Powder.flush {T : Hy InkC} (h : Powder T) {a : Hy ℝ} (ha : 1 ≲[coarse] a) :
    OMB faint 1 1 T a :=
  let ⟨c,e,g⟩ := h.trans ha
  ⟨c, e, by aprice [g]⟩

theorem pair_fee {T : Hy InkC} {x y : Hy Wave} {A B C : Hy ℝ}
    (h : OMB faint 1 1 T A) (hx : Ev (Ball 1 x B)) (hy : Ev (Ball 1 y C)) :
    ‖pair y (T x)‖ ≲[faint] C * (A * B) :=
  let ⟨_,e,g⟩ := h
  (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => (¡hy).pair_le_one ((¡e).ap ¡hx))).trans (g.mul .rfl |> Budget.Bound.mul .rfl)

section
variable [Kit]

theorem night_fee {x : Hy Wave} (h : Ev (Fits (full 1) x)) :
    Ev (Ball 1 x (X opPath x)) :=
  h.mono fun hx => (path_l2 hx).self.mono (wnorm_le_Xr _ _ hx)

variable [TimeAPI] [EnergyAPI]

theorem day_fee (hv : PartVeil.Scale v)
    {x : Hy Wave} (h : Ev (Fits (full 1) x)) :
    Ev (Ball 1 (day v x) (√(6*(2*v.R)) * (2 * X opPath x))) := by
  filter_upwards [h, hv.R_pos, EnergyAPI.energy] with _ hx hr e
  exact gate_ball (by positivity) v.tc hx (e _ hx)

variable [BaseAPI]

/-- Temporal localization buys a patch radius in a path form bound.
We only need this for operators whose L² cost a/radius isn't negligible. -/
theorem day_form (hv : PartVeil.Scale v) {T : Hy InkC} {a : Hy ℝ} (ha : 1 ≲[coarse] a)
    (h : OMB faint 1 1 T (a / v.R))
    (hc : Powder (T - sandwich (day v) T))
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    ‖pair y (T x)‖ ≲[faint] a * X opPath x * X opPath y := by
  have b := pair_fee (hc.flush ha) (night_fee hx) (night_fee hy)
  have c := pair_fee h (day_fee hv hx) (day_fee hv hy)

  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
    ((b.trans (by aprice [])).add (c.trans (by aprice [hv.R_pos])))
  filter_upwards [hx, hy, (bulk_day (v := v)).maps, h.maps] with _ hx hy d g
  have x' := path_l2 hx
  have y' : Fits ((1 : Wt Mode)⁻¹) y := by rw [inv_one]; exact path_l2 hy
  rw [MatOp.sub_ap, pair_sub_right, sandwich, d.mul_ap (g.mul d) x', g.mul_ap d x',
    d.law' (g.ap (d.ap x')) y', day_dag]
  exact norm_le_norm_sub_add _ _

end

variable [Kit] [BaseAPI] [EnergyAPI] [JointAPI] [TranslateAPI] [TimeAPI] [LocalGeoAPI]
variable [RoughAPI] [KernelAPI] [GlideAPI] [SnapAPI] [SymbolAPI]

/-- Reduction to the L² estimate on one compressed tile. -/
theorem veil_form {w : Hy Veil} (hw : Veil.Basic w) {a : Hy ℝ} (ha : 1 ≲[coarse] a)
    {C : Hy ℝ} {m : ℝ} {T : Hy InkC} {g : Hy (PressSym .cyl)}
    (hc : C ≲[coarse] 1) (hT : Principal faint C m T g)
    (h : ∀ v : Hy PartVeil, Ev (v ∈ w) → PartVeil.Basic v → ∀ i : Pieces,
      OMB faint 1 1 (scrape (castTile v i) T) (a / N^(0.006:ℝ)))
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    ‖pair y (scrape (compress w.op) T x)‖ ≲[faint] a * X opPath x * X opPath y := by
  simp only [scrape_sum, MatOp.sum_ap, pair_sum_right]
  apply (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sum_le _ _))).trans
  apply GRel.hsum_card (span_card hw)
  intro n hn
  have he := hn.mono entry_mem
  have hv := hw.pieces _ he
  refine day_form hv.toScale ha ?_
    (day_clip hv hT (by aprice [hc, hv.p_poly, base_p hv.toScale])) hx hy
  simp only [scrape_piece]
  apply RMB.trans (tile_sum hv.toScale (fun i => h _ he hv i))
  aprice [big]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Printing.providePress

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
