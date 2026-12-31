module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.WaveScreenChannelStain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Wavefront geometry along the radial front

* Joint wavefront and phase charge addition.
* Widths, steps, radial regions.
* Frequency geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/- Implementation lemmas have uniform section contexts. -/

set_option linter.unusedSectionVars false

section
namespace Echo.Box

/-! ## Stain principle with wavefront testing -/

open ZoomCalc Wave

variable [GenericTheory] [IntegrationTheory] [FourierTheory]
variable [LocalTheory] [TorusTheory]

section
variable [Request] [Design] [Block] [Loom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

private theorem putBoxNE {s : Set A} (hs : CompactZ s) (hsub : s ⊆ tile A) (hne : s.Nonempty) :
    ∃ a b, Cart.LE a b ∧ s ⊆ (boxZ a b).set ∧ (boxZ a b).set ⊆ tile A := by
  choose x hx hx' using fun i => hs.exists_isMaxOn hne ((LiftsOn.id.coord.apply i).abs)
  let b := Cart.coord.symm fun i => |Cart.coord (x i) i|
  have cb i : Cart.coord b i = |Cart.coord (x i) i| := by unfold b; rw [LinearEquiv.apply_symm_apply]
  have ca i : Cart.coord (-b) i = -|Cart.coord (x i) i| := by rw [map_neg, Pi.neg_apply, cb]
  have ab : Cart.LE (-b) b := fun i => by rw [ca, cb]; exact neg_le_self (abs_nonneg _)
  have mem (z : A) : z ∈ (boxZ (-b) b).set ↔ ∀ i, |Cart.coord z i| ≤ |Cart.coord (x i) i| := by
    refine forall_congr' fun i => ?_
    rw [Set.uIcc_of_le (ab i), Set.mem_Icc, ca, cb, ← abs_le]
  refine ⟨_, _, ab, fun z hz => (mem _).mpr fun i => hx' i hz, fun z hz => Cart.price_iff.mpr fun i => ?_⟩
  exact (Cart.price_iff.mp (hsub (hx i)) i).of_abs_le ((mem z).mp hz i)

private theorem putBox {s : Set A} (hs : CompactZ s) (hsub : s ⊆ tile A) :
    ∃ a b, Cart.LE a b ∧ s ⊆ (boxZ a b).set ∧ (boxZ a b).set ⊆ tile A := by
  obtain ⟨a, b, h, h₁, h₂⟩ := putBoxNE (hs.insert 0) (Set.insert_subset Price.zero hsub)
    ⟨_, Set.mem_insert ..⟩
  exact ⟨a, b, h, (Set.subset_insert _ _).trans h₁, h₂⟩

/-- Testing in space becomes finite measure testing of a weighted field. -/
theorem finite_testing {χ : A → KC} (hχ : Test χ) (ξ : A) :
    ∃ (μ : MeasureZ A) (w : A → KC), μ.Finite ∧ μ.set ⊆ tile A ∧ Lifts w ∧
      ∀ f : A → KC, LiftsOn f (tile A) →
        fourierZ (fun x => χ x * f x) ξ = fourierScale A • ∫ᶻ x, w x * f x ∂μ := by
  obtain ⟨s, hs, hsub, h⟩ := hχ.support
  obtain ⟨a, b, hab, hbox, hbox'⟩ := putBox hs hsub
  have hl := ((LiftsOn.const (U := Set.univ) ξ).pairZ LiftsOn.id).neg.phase
  refine ⟨boxZ a b, _, inferInstance, hbox', hl.mul hχ.lifts, fun f hf => ?_⟩
  simp only [fourierZ_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (volumeZ_eq_boxZ (hl.mul (hχ.lifts_mul hf)) hab
    (fun x hx => hbox (h x (left_ne_zero_of_mul (right_ne_zero_of_mul hx)))))

private theorem coeff_mul_const (c : KC) (f : Phase → KC) (k) :
    Phase.coeff (fun θ => c * f θ) k = c * Phase.coeff f k := Phase.coeff_smul c f k
end

theorem makeStainTheory : StainTheory where
 wf_stain_mul := by
  intro _ _ _ _ A _ _ _ _ _ _ _ _ _ _ f g n hf hg hp ho k hk ξ hw
  obtain ⟨χ, hχ, hw⟩ := hw
  obtain ⟨μ, w, fim, sub, lw, test⟩ := finite_testing hχ ξ
  rw [test _ (Phase.liftsOn_coeff (f := fun x θ => f x θ * g x θ) (hf.mul hg) (.const k))] at hw
  obtain ⟨scale, ne⟩ := smul_ne_zero_iff.mp hw
  have sub₂ := Set.prod_mono sub (Set.Subset.refl (Set.univ : Set Phase))
  have sep := Phase.stain_integralZ (g := fun x θ => w x * g x θ) (hf.mono sub₂)
    ((lw.comp LiftsOn.id.fst (fun _ _ => trivial)).mul (hg.mono sub₂))
    (fun x hx => hp _ (sub hx)) (fun x hx => ho _ (sub hx)) k (LinearMap.mul KC KC)
  simp only [LinearMap.mul_apply', mul_left_comm _ (w _), coeff_mul_const] at sep
  obtain ⟨a, ha, sep⟩ := sep ne
  have sep' := smul_ne_zero scale sep
  have lf := Phase.liftsOn_coeff hf (.const a)
  have lg := Phase.liftsOn_coeff hg (.const (k-a))
  rw [← test _ (lf.mul lg)] at sep'
  obtain ⟨η, ζ, hf', hg', h⟩ := WF.of_mul ⟨χ, hχ, sep'⟩ lf lg
  exact ⟨_, _, η, ζ, ha, hk.sub ha, add_sub_cancel .., h, hf', hg'⟩

end Echo.Box
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.makeStainTheory

namespace Screen.Channel.Work
open scoped ZoomCalc.KGrow KArith Ultra.Auction

open ZoomCalc Wave Echo
open Echo.Rays (Dir Vec)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [KmanTheory]
  [Box.LocalTheory] [Box.ChartTheory] [Rays.Theory] [TorusTheory] [Box.StainTheory]

variable {P : Plan} {σ : Dir} {R : Reach} {x y a : K} {r : ℝ}

/-! ## Head and tail regions -/

-- Unfold for pricing.

attribute [local price_def] Center Edge

section
variable (g : Good P)
include g

lemma width : Rays.Width P.s.L :=
  let ⟨_, h⟩ := g.valid; h.width

lemma pos : 0 < P.p :=
  let ⟨_, h⟩ := g.valid; lt_of_lt_of_le (by norm_num) h.tier.1

lemma centerHigh (hx : Center P x) : High 0 x := by
  zprice [hx, (width g).ne 0, (width g).price 0]

lemma edgeHigh (hx : Edge P x) : High 0 (K.pi/2-x) := by
  zprice [hx, (width g).ne 0, (width g).price 0, pos g]

lemma oneMiddle : 1 ∈ middle P :=
  ⟨⟨zero_le_one, by kgrow []⟩, fun h => ExactPrice.one.low (centerHigh g h),
    fun h => by
      have gt := Real.sin_lt Real.pi_div_two_pos
      rw [Real.sin_pi_div_two] at gt
      have hp := ExactPrice.real (sub_pos.mpr gt).ne'
      rw [map_sub, map_div₀, map_ofNat, map_one] at hp
      exact hp.low (edgeHigh g h)⟩
end

lemma centerIn (hx : Center P x) (hy : |y| ≤ |x|) : Center P y := by
  kgrow [hx, hy]

lemma edgeIn (hx : Edge P x) (hy : |K.pi/2-y| ≤ |K.pi/2-x|) : Edge P y := by
  kgrow [hx, hy]

lemma absMono (h : 0 ≤ x) (l : x ≤ y) : |x| ≤ |y| := (abs_of_nonneg h).le.trans (l.trans (le_abs_self _))

lemma left (hx : Center P x) (hy : y ∈ middle P) : x < y :=
  lt_of_not_ge fun h => hy.2.1 (centerIn hx (absMono hy.1.1 h))

lemma right (hx : x ∈ middle P) (hy : Edge P y) : x < y :=
  lt_of_not_ge fun h => hx.2.2 (edgeIn hy (absMono
    (sub_nonneg.mpr hx.1.2) (sub_le_sub_left h _)))

lemma order : (middle P).OrdConnected :=
  ⟨fun _ hx _ hy _ h =>
    ⟨⟨hx.1.1.trans h.1, h.2.trans hy.1.2⟩,
      fun hz => (left hz hx).not_ge h.1,
      fun hz => (right hy hz).not_ge h.2⟩⟩

lemma disjoint (g : Good P) (hx : Edge P x) : ¬ Center P x :=
  fun hc => (left hc (oneMiddle g)).not_gt (right (oneMiddle g) hx)

lemma notMiddle {b} (ha : Center P a) (hb : Edge P b)
    (hx : x ∈ Set.Icc a b) (hn : x ∉ middle P) : Center P x ∨ Edge P x := by
  by_contra! h
  refine hn ⟨⟨?_, ?_⟩, h⟩
  · exact le_of_not_gt fun h' => h.1 (centerIn ha (by
      rw [abs_of_neg h', abs_of_neg (hx.1.trans_lt h')]
      exact neg_le_neg hx.1))
  · exact le_of_not_gt fun h' => h.2 (edgeIn hb (by
      rw [abs_sub_comm, abs_sub_comm _ b]
      exact absMono (sub_nonneg.mpr h'.le) (sub_le_sub_right hx.2 _)))

lemma segmentBridge (g : Good P) {b} (ha : Center P a) (hb : Edge P b) : Bridge P (segment a b) := by
  have le := ((left ha (oneMiddle g)).trans (right (oneMiddle g) hb)).le
  exact {
    toGood := g
    sub := fun _ hx => ⟨(left ha hx).le, (right hx hb).le⟩
    ends := fun _ => notMiddle ha hb
    stay := fun x hx hm t _ => by
      rw [show (segment a b).rad x = 0 from rfl, zero_mul, add_zero]; exact ⟨hx, hm⟩
    connected := Set.ordConnected_Icc
    left := ⟨a, ⟨le_rfl, le⟩, ha⟩
    right := ⟨b, ⟨le, le_rfl⟩, hb⟩ }

lemma domainPrice (h : Ready P R) (hx : x ∈ R.dom) : Price 0 x := by
  by_cases hm : x ∈ middle P
  · exact (show Price 0 (K.pi/2) by zprice []).of_le hm.1.1 hm.1.2
  rcases h.ends x hx hm with hc|he
  · exact (centerHigh h.toGood hc).price
  · zprice [edgeHigh h.toGood he]

lemma radPrice (h : Ready P R) (hx : x ∈ R.dom) (hm : x ∉ middle P) : Price 0 (R.rad x) := by
  by_contra hh
  obtain ⟨q, hq⟩ := exists_exact (show R.rad x ≠ 0 by zprice [hh])
  have l : q < 0 := by zprice [hq, hh]
  have step := (h.stay x hx hm (mon (-q/2)) (by zprice [l])).1
  zprice [domainPrice h hx, domainPrice h step, hq, l]

lemma tierMargin {k} (v : P.Valid k) : 0 < P.p ∧ 3 * P.p < k := by
  zprice [v.lower, v.tier.1, v.tier.2]

lemma domains : API.Domains where
  pos := pos
  ord_middle _ := order
  one_middle := oneMiddle
  center_lt _ := left
  lt_edge _ := right
  not_center h := disjoint h
  center_high h := centerHigh h
  edge_high h := edgeHigh h
  segment_bridge h := segmentBridge h
  price h := domainPrice h
  rad_price h := radPrice h
  p_lt w := by
    obtain ⟨_, v, r⟩ := w.width
    karith [r, (tierMargin v).1, (tierMargin v).2]
  center_of_price w := by
    obtain ⟨_, v, r⟩ := w.width
    intro _ h
    zprice [tierMargin v, r, h, v.strip.floor 0]
  edge_of_price w := by
    obtain ⟨_, v, r⟩ := w.width
    intro _ h
    zprice [tierMargin v, r, h, v.strip.floor 0]

attribute [local instance] domains

lemma xpos (hx : x ∈ middle P) : 0 < x := left (center_zero _) hx

lemma xpos' (hx : x ∈ middle P) : 0 < K.pi/2-x := sub_pos.mpr (right hx (edge_wall _))

section
variable (g : Good P) (σ : Dir)
include g

lemma stridePrice (x) : Price P.p (stride P σ x) := by
  unfold stride Box.spanAt
  zprice [σ.price_val, (width g).price (2*σ.val*x)]

lemma strideNE (x) : stride P σ x ≠ 0 := by
  unfold stride Box.spanAt
  zprice [σ.val_ne_zero, (width g).ne (2*σ.val*x)]

lemma strideLeft (hx : x ∈ middle P) : Price P.p (stride P σ x / x) := by
  obtain ⟨r, hr⟩ := exists_exact (xpos hx).ne'
  have h := (width g).price_sub (show Price r (2*σ.val*x-0) by zprice [σ.price_val, hr])
  unfold stride Box.spanAt
  zprice [hx.2.1, h, hr, σ.price_val]

lemma strideRight (hx : x ∈ middle P) : High 0 (stride P σ x / (K.pi/2-x)) := by
  have e : 2*σ.val*x - σ.val*K.pi = -2*σ.val*(K.pi/2-x) := by karith
  obtain ⟨r, hr⟩ := exists_exact (xpos' hx).ne'
  have h := (width g).price_sub (show Price r (2*σ.val*x-σ.val*K.pi) by rw [e]; zprice [σ.price_val, hr])
  rw [(width g).eq (show K.sin (σ.val*K.pi-0) = 0 by simp)] at h
  unfold stride Box.spanAt
  zprice [hx.2.2, h, hr, σ.price_val, g.pos]

lemma mile {d} (hx : x ∈ middle P) (hd : Price 0 (d / stride P σ x)) :
    x + d ∈ middle P := by
  have l : High 0 (d/x) := by zprice [strideLeft g σ hx, hd, strideNE g σ x, g.pos]
  have r : High 0 (-d/(K.pi/2-x)) := by zprice [strideRight g σ hx, hd, strideNE g σ x]
  have e : K.pi/2-(x+d) = K.pi/2-x + -d := by karith
  refine ⟨⟨?_, sub_nonneg.mp ?_⟩, ?_, ?_⟩
  · zprice +sign [l, xpos hx]
  · rw [e]; zprice +sign [r, xpos' hx]
  · zprice [l, (xpos hx).ne', hx.2.1]
  · unfold Edge; rw [e]; zprice [r, (xpos' hx).ne', hx.2.2]

lemma stay (hx : x ∈ middle P) {t : K} (ht : Price 0 t) :
    x + stride P σ x * t ∈ middle P :=
  mile g σ hx (by rwa [mul_div_cancel_left₀ _ (strideNE g σ x)])

/-- Step ratios for points within one patch. -/
lemma pace (hd : Price 0 ((y-x) / stride P σ x)) :
    ExactPrice 0 (stride P σ y / stride P σ x) := by
  unfold stride Box.spanAt at *
  have h := (width g).exact_rel g.pos
    (show Price P.p ((2*σ.val*y-2*σ.val*x)/P.s.L (2*σ.val*x)) by
      rw [←mul_sub]; zprice [hd, σ.exactPrice_val])
  zprice [h, σ.exactPrice_val]

lemma mileIff (hd : Price 0 ((y-x) / stride P σ x)) :
    x ∈ middle P ↔ y ∈ middle P := by
  constructor
  · intro hx
    simpa only [add_sub_cancel] using mile g σ hx hd
  · intro hy
    have h : Price 0 ((x-y) / stride P σ y) := by zprice [hd, pace g σ hd]
    simpa only [add_sub_cancel] using mile g σ hy h

end

lemma strideWide (h : Wide P r) (σ : Dir) (x) : Low r (mon P.p * stride P σ x) := by
  obtain ⟨_, v, hk⟩ := h.width
  unfold stride Box.spanAt
  zprice [σ.exactPrice_val, hk, v.strip.floor (2*σ.val*x), v.width.ne (2*σ.val*x), tierMargin v]

lemma low (h : Broad P R r) (σ : Dir) (hx : x ∈ R.dom) : Low r (band P σ R x) := by
  by_cases hm : x ∈ middle P
  · rw [band_middle _ _ hm]
    zprice [strideWide h.wide σ x, h.toGood.pos]
  · rw [band_end _ _ hm]
    exact h.low_radius hx hm

lemma room (h : Ready P R) (σ : Dir) (hx : x ∈ R.dom) : window x (band P σ R x) ⊆ R.dom := by
  by_cases hm : x ∈ middle P
  · rw [band_middle _ _ hm]
    rintro _ ⟨t, ht, rfl⟩
    exact h.sub (stay h.toGood σ hm (mem_delta.mp ht).price)
  · rw [band_end _ _ hm]
    exact fun _ hy => (h.window_radius hx hm hy).1

lemma thickDisc (h : Broad P R r) (hx : x ∈ R.dom) : disc r x ⊆ R.dom :=
  (disc_sub_window (low h .plus hx)).trans (room h.toReady .plus hx)

lemma strides : API.Strides where
  stride_price := stridePrice
  stride_ne := strideNE
  stride_stay g σ _ _ hx := stay g σ hx
  stride_left g σ := strideLeft g σ
  stride_right g σ := strideRight g σ
  stride_low := strideWide
  band_low h σ := low h σ
  window_band h σ := room h σ
  band_price := by
    intro P _ h σ x hx
    by_cases hm : x ∈ middle P
    · rw [band_middle _ _ hm]; exact (stridePrice h.toGood σ x).mono h.toGood.pos.le
    · rw [band_end _ _ hm]; exact h.rad_price hx hm
  thick_eq h := Set.Subset.antisymm (by
    rintro _ ⟨x, hx, hy⟩; exact thickDisc h hx hy) subset_kThick
  thick_belt h := Set.Subset.antisymm (by
    rintro _ ⟨x, hx, hy⟩
    rw [kBall_prod, kBall_prod] at hy
    exact thickDisc h hx hy.2.1) subset_kThick

attribute [local instance] strides

/-! ## Halo -/

local notation "road" => Set.Icc 0 (K.pi/2)
local notation "wall" => K.pi / 2

lemma wallPrice : ExactPrice 0 wall := by zprice []
lemma wallPos : 0 < wall := by kgrow []

lemma haloNeg (hx : x ∈ (halo P r).dom) (h : x ≤ 0) : High r x := by
  obtain ⟨y, hy, hd⟩ := hx
  change High r (x-y) at hd
  zprice +sign [hd, h, hy.1]

lemma haloFar (hx : x ∈ (halo P r).dom) (h : wall ≤ x) : High r (wall-x) := by
  obtain ⟨y, hy, hd⟩ := hx
  change High r (x-y) at hd
  zprice +sign [hd, sub_nonpos.mpr h, sub_nonneg.mpr hy.2, sub_add_sub_cancel x wall y]

lemma toHalo (hl : x < 0 → High r x) (hr : wall < x → High r (wall-x)) : x ∈ (halo P r).dom := by
  rcases lt_or_ge x 0 with h|h
  · exact ⟨0, ⟨le_rfl, wallPos.le⟩, show High r (x-0) from by simpa only [sub_zero] using hl h⟩
  rcases lt_or_ge wall x with h'|h'
  · exact ⟨_, ⟨wallPos.le, le_rfl⟩, (hr h').sub_symm⟩
  exact sub_halo ⟨h, h'⟩

lemma haloOrd : (halo P r).dom.OrdConnected := by
  constructor
  intro x hx y hy z hz
  apply toHalo
  · intro h
    kgrow [h, hz.1, haloNeg hx (hz.1.trans h.le)]
  · intro h
    have hl : |wall-z| ≤ |wall-y| := by
      rw [abs_of_nonpos (sub_nonpos.mpr h.le), abs_of_nonpos (sub_nonpos.mpr (h.le.trans hz.2))]
      exact neg_le_neg (sub_le_sub_left hz.2 _)
    kgrow [hl, haloFar hy (h.le.trans hz.2)]

lemma hedge (g : Good P) (r) (he : Edge P x) : (halo P r).rad x = mon r + |wall-x| := by
  simp only [halo, ite_eq_right (g.not_center he)]

lemma lowHalo : Low r ((halo P r).rad x) := by
  simp only [halo]
  split <;> zprice +sign []

section
variable (w : Wide P r)
include w

lemma radCenter (hp : Price r x) : ExactPrice r ((halo P r).rad x) := by
  refine ⟨?_, lowHalo⟩
  rw [(w.center_of_price hp).halo_rad]
  zprice [hp, w.toGood.pos]

lemma radEdge (hp : Price r (wall-x)) : ExactPrice r ((halo P r).rad x) := by
  refine ⟨?_, lowHalo⟩
  rw [hedge w.toGood _ (w.edge_of_price hp)]
  zprice [hp]

lemma floorOutside (hx : x ∈ (halo P r).dom) (hn : x ∉ road) :
    ExactPrice r ((halo P r).rad x) := by
  rcases lt_or_ge x 0 with h|h
  · exact radCenter w (haloNeg hx h.le).price
  · exact radEdge w (haloFar hx (le_of_not_gt fun e => hn ⟨h, e.le⟩)).price

lemma endsHalo (hx : x ∈ (halo P r).dom) (hm : x ∉ middle P) : Center P x ∨ Edge P x := by
  rcases lt_or_ge x 0 with h|h
  · exact .inl (w.center_of_price (haloNeg hx h.le).price)
  rcases lt_or_ge wall x with h'|h'
  · exact .inr (w.edge_of_price (haloFar hx h'.le).price)
  exact notMiddle (center_zero _) (edge_wall _) ⟨h, h'⟩ hm

/-- An end disk larger than the floor stays on the closed segment. -/
lemma endInterior (hx : x ∈ (halo P r).dom) (hm : x ∉ middle P)
    (hp : ¬ Price r ((halo P r).rad x)) :
    window x ((halo P r).rad x) ⊆ road \ middle P := by
  have hc : x ∈ road := by_contra fun h => hp (floorOutside w hx h).price
  rcases endsHalo w hx hm with c|e
  · have np : ¬ Price r x := fun h => hp (radCenter w h).price
    rw [c.halo_rad]
    rintro _ ⟨t, ht, rfl⟩
    have d : High 0 ((mon r + mon P.p * |x|) * t / x) := by zprice [ht, np, w.toGood.pos]
    have cy : Center P (x + (mon r + mon P.p * |x|) * t) := by zprice [d, c, np]
    exact ⟨⟨by zprice +sign [d, np, hc.1], ((left cy w.toGood.one_middle).trans
        (right w.toGood.one_middle (edge_wall _))).le⟩, cy.not_middle⟩
  · have np : ¬ Price r (wall-x) := fun h => hp (radEdge w h).price
    rw [hedge w.toGood _ e]
    rintro _ ⟨t, ht, rfl⟩
    beta_reduce
    generalize hd : (mon r + |wall-x|) * t = d
    have small : High 0 (d / (wall-x)) := by rw [←hd]; zprice [ht, np]
    have ey : Edge P (x+d) := by
      unfold Edge; rw [sub_add_eq_sub_sub]; zprice [small, e, np]
    refine ⟨⟨zero_le_one.trans (right w.toGood.one_middle ey).le, sub_nonneg.mp ?_⟩, ey.not_middle⟩
    rw [sub_add_eq_sub_sub]; zprice +sign [small, np, sub_nonneg.mpr hc.2]

lemma readyHalo : Ready P (halo P r) where
  toGood := w.toGood
  sub _ hx := sub_halo hx.1
  ends _ := endsHalo w
  stay x hx hm t ht := by
    by_cases hp : Price r ((halo P r).rad x)
    · have hd := window_sub_disc (x := x) hp ⟨t, ht, rfl⟩
      refine ⟨?_, fun h => hm (thickDisc w.broad_bare h (High.sub_symm hd))⟩
      obtain ⟨z, hz, hx⟩ := hx
      exact ⟨z, hz, High.sub_trans hd hx⟩
    · have hv := endInterior w hx hm hp ⟨t, ht, rfl⟩
      exact ⟨sub_halo hv.1, hv.2⟩
end

lemma haloSub {r' : ℝ} (h : r ≤ r') : Subreach P (halo P r') (halo P r) where
  sub := kThick_anti h
  rad x _ _ := by
    refine ⟨_, ?_, (mul_div_cancel₀ _ lowHalo.ne_zero).symm⟩
    simp only [halo]
    split <;> zprice +sign [h]

lemma halos : API.Halos where
  edge_halo_rad g r := hedge g r
  broad w := .of_low (readyHalo w) w (fun _ _ _ => lowHalo)
  bridge w := ⟨readyHalo w, haloOrd, ⟨_, zero_halo, center_zero _⟩, _, wall_halo, edge_wall _⟩
  subreach_halo := haloSub
  rad_center_floor w := radCenter w
  rad_edge_floor w := radEdge w

attribute [local instance] halos

/-! ## Frequencies -/

variable {n : KS2} {l : Phase} {u η : Box.Patch}
variable {f g : Channel.Field K}

lemma chiAxis (σ : Dir) (n : KS2) (hx : x ∈ road) : Rays.χ (axis σ x n) = x :=
  KS3.chi_polar n hx.1 (hx.2.trans (by karith [K.pi_pos]))

lemma coAxis (σ : Dir) (n : KS2) (hx : x ∈ road) : Rays.co (axis σ x n) σ = 0 := by
  rw [Rays.co, chiAxis _ _ hx]
  exact sub_self _

lemma radialAxis (G : Good P) (σ : Dir) (n : KS2) (hx : x ∈ road) :
    K.sin (Rays.co (axis σ x n) σ - P.g.q 0) = 0 := by
  rw [coAxis _ _ hx, G.center, sub_self, K.sin_zero]

lemma rate (G : Good P) (h : Tangential P σ x n l η) : Price (-P.p) η := by
  obtain ⟨k, hk⟩ := G.valid
  obtain ⟨v, a, e⟩ := h
  unfold arrows at e
  zprice [a.rate hk, e, G.pos]

lemma arrowZero (p : ℝ) (σ : Dir) : arrows p σ 0 = 0 := by
  change mon p • (-(0 : K), (0 : Vec)) = _
  rw [neg_zero]
  exact smul_zero _

lemma tanLow (h : Price 0 η) : Tangential P σ x n 0 η :=
  ⟨0, .of_price .zero, by rwa [arrowZero, sub_zero]⟩

lemma tanAdd {m : Phase} {ζ : Box.Patch} (h : Tangential P σ x n l η)
    (h' : Tangential P σ x n m ζ) : Tangential P σ x n (l+m) (η+ζ) := by
  obtain ⟨v, a, e⟩ := h; obtain ⟨w, b, d⟩ := h'
  have eq : arrows P.p σ (v+w) = arrows P.p σ v + arrows P.p σ w := by
    simp only [arrows, Prod.snd_add, Prod.fst_add, Pi.add_apply, neg_add, ← smul_add]
    rfl
  exact ⟨_, a.add b, by rw [eq, add_sub_add_comm]; exact e.add d⟩

lemma loud (G : Good P) (h : Tangential P σ x n l η) (hx : x ∈ road)
    (hne : l ≠ 0) : ¬ Price 0 η.1 := by
  obtain ⟨_, hk⟩ := G.valid
  obtain ⟨v, a, e⟩ := h
  intro he
  apply a.radial_ne hk G.present (radialAxis G σ n hx) hne
  have hd : Price 0 (η.1 - mon P.p * -v.2.1 (-σ)) := e.1
  zprice [he, hd]

lemma quiet (G : Good P) (h : Tangential P σ x n 0 η) (hx : x ∈ road) : Price 0 η := by
  obtain ⟨_, hk⟩ := G.valid
  obtain ⟨v, a, e⟩ := h
  have hv := a.radial_zero hk G.present (radialAxis G σ n hx)
  unfold arrows at e
  zprice [hv, e]

/-- Middle patch. -/
structure SiteBox (P : Plan) (σ : Dir) where
  x : K
  n : KS2
  hx : x ∈ middle P

/-- Complex coefficient field. -/
def cf (f : Channel.Field K) (l : Phase) (y : K) (m : KS2) :=
  Phase.coeff (fun θ => (f θ y m : KC)) l

namespace SiteBox
variable (b : SiteBox P σ)

def pt (u : Box.Patch) := tangent P σ b.x b.n u

def field (f : Channel.Field K) (u : Box.Patch) (θ : Phase) : KC := f θ (b.pt u).1 (b.pt u).2

def coeff (f : Channel.Field K) (l : Phase) (u : Box.Patch) := Phase.coeff (b.field f u) l

lemma pt_mono (G : Good P) (hu : u ∈ Box.tile _) : (b.pt u).1 ∈ middle P :=
  stay G σ b.hx hu.1

lemma pt_in (h : Ready P R) (hu : u ∈ Box.tile _) : (b.pt u).1 ∈ R.dom :=
  h.sub (b.pt_mono h.toGood hu)

lemma pt_zero : b.pt 0 = (b.x, b.n) := by
  change (b.x + _ * 0, Box.moveN _ (_ • 0)) = _
  rw [mul_zero, add_zero, smul_zero, Box.moveN_zero]

lemma pt_lifts : Lifts b.pt :=
  (LiftsOn.add (.const _) (LiftsOn.mul (.const _) LiftsOn.id.fst)).pair
    (Box.lifts_moveN.comp ((LiftsOn.const _).pair (LiftsOn.smul (.const _) LiftsOn.id.snd))
      (fun _ _ => trivial))

lemma field_lifts (hf : Tint P σ R f) (hr : Ready P R) :
    LiftsOn (Function.uncurry (b.field f)) (Box.tile _ ×ˢ Set.univ) :=
  (hf.lifts.comp (LiftsOn.id.snd.pair (b.pt_lifts.comp LiftsOn.id.fst (fun _ _ => trivial)))
    (fun _ h => b.pt_in hr h.1)).ofK

lemma coeff_lifts (hf : Tint P σ R f) (hr : Ready P R) (l : Phase) :
    LiftsOn (b.coeff f l) (Box.tile _) :=
  Phase.liftsOn_coeff (b.field_lifts hf hr) (.const l)

lemma wave (hf : Tint P σ R f) (hl : l.Label) (hw : Box.WF (b.coeff f l) η) :
    Tangential P σ b.x b.n l η :=
  hf.wf l hl b.x b.hx b.n η hw

end SiteBox

lemma detect (hf : Tint P σ R f) (hr : Ready P R) (hx : x ∈ middle P)
    (hl : l.Label) (hne : cf f l x n ≠ 0) : ∃ η, Tangential P σ x n l η := by
  let b : SiteBox P σ := ⟨x, n, hx⟩
  have hh : b.coeff f l 0 ≠ 0 := by
    change cf f l (b.pt 0).1 (b.pt 0).2 ≠ 0
    rw [b.pt_zero]; exact hne
  obtain ⟨η, hw⟩ := Box.exists_wf (b.coeff_lifts hf hr l) (Box.mem_tile.mpr .zero) hh
  exact ⟨η, b.wave hf hl hw⟩

lemma phaseLifts (hf : Tint P σ R f) (hx : x ∈ R.dom) (n : KS2) :
    Lifts (fun θ => f θ x n) :=
  hf.lifts.comp (LiftsOn.id.pair (.const (x, n))) (fun _ _ => hx)

lemma depends (hf : Tint P σ R f) (hr : Ready P R) (hx : x ∈ R.dom) (n : KS2) :
    ∀ θ φ : Phase, (∀ i, Rays.Hit P (axis σ x n) i → θ i = φ i) → f θ x n = f φ x n := by
  by_cases hm : x ∈ middle P
  · apply (Phase.depends_iff (s := {i | Rays.Hit P (axis σ x n) i}) (phaseLifts hf hx n)
      (hf.per _ hx n) (hf.order _ hx n).spectral).mpr
    intro l hl h i hi
    obtain ⟨_, _, a, _⟩ := detect hf hr hm hl (Phase.signal_k.mp h)
    exact a.hit hi
  · exact fun θ φ _ => hf.neutral _ hx hm θ φ n

lemma footprint : API.Footprint where
  allowed hf hr _ hx _ _ hl := detect hf.tint hr hx hl
  price h G _ := rate G h
  short h _ _ := let ⟨_, a, _⟩ := h; a.short
  quiet h G hx := quiet G h hx.1
  loud h G hx := loud G h hx.1
  depends := by
    intro _ _ _ _ _ _ _ _ _ _ hf hr _ hx n θ φ h
    exact Cart.coord.injective (funext fun i => depends (hf i) hr hx n θ φ h)

/-! ## Automatic regularity -/

def castK : K →ₗ[K] KC := Algebra.linearMap _ _

lemma phasePer (hf : Tint P σ R f) (hx : x ∈ R.dom) (n : KS2) :
    Phase.Per (fun θ => (f θ x n : KC)) :=
  fun _ _ h => congrArg KC.ofK (hf.per _ hx n _ _ h)

lemma phaseOrder (hf : Tint P σ R f) (hx : x ∈ R.dom) (n : KS2) :
    Phase.Order 2 (fun θ => (f θ x n : KC)) :=
  (hf.order _ hx n).map castK

lemma nearDot {m : KS2} (h : m ∈ kBall 0 n) : ExactPrice 0 (n.1 ⬝ᵥ m.1) ∧ 0 < (n.1 ⬝ᵥ m.1) := by
  change High 0 (m.1 - n.1) at h
  have e := dotProduct_sub n.1 m.1 n.1
  have en : n.1 ⬝ᵥ n.1 = 1 := n.2
  rw [en] at e
  have h' : High 0 (n.1 ⬝ᵥ m.1 - 1) := by rw [←e]; zprice [h, exactPrice_ksph_val n]
  zprice +sign [h']

lemma backN {m : KS2} (h : m ∈ kBall 0 n) :
    Box.moveN n.1 (Box.diffN n.1 m.1) = m := by
  simpa only [zero_smul, zero_add] using Box.moveN_diffN (nearDot h).2 0

lemma diffSmall {m : KS2} (h : m ∈ kBall r n) (hr : 0 ≤ r) :
    High r (Box.diffN n.1 m.1) := by
  obtain ⟨t, ht, hp⟩ := (show High r (m.1 - n.1) from h)
  exact ⟨t, ht, Box.price_diffN (hr.trans_lt ht) hp⟩

lemma diffArc {m : K → KS2} (hm : Arc m) (h : ∀ t ∈ delta, m t ∈ kBall 0 n) :
    Arc (fun t => Box.diffN n.1 (m t).1) := by
  have hv : Arc (fun t => (m t).1) := hm
  have ha := Box.hol_diffN 0 ((Arc.const n.1).pair hv) (fun _ ht => (nearDot (h _ ht)).1)
  exact ha

namespace SiteBox
variable (b : SiteBox P σ)

/-- Interior disk of relative price `r`. -/
def shelf (r : ℝ) : Set (K × KS2) :=
  window b.x (mon r * stride P σ b.x) ×ˢ kBall (P.p+r) b.n

def back (z : K × KS2) : Box.Patch :=
  ((z.1-b.x)/stride P σ b.x, (mon P.p)⁻¹ • Box.diffN b.n.1 z.2.1)

variable {z : K × KS2}

lemma slim (G : Good P) (hr : 0 ≤ r) (hz : z ∈ b.shelf r) : z.2 ∈ kBall 0 b.n :=
  kBall_anti (add_nonneg G.pos.le hr) hz.2

lemma back_pt (G : Good P) (hr : 0 ≤ r) (hz : z ∈ b.shelf r) :
    b.pt (b.back z) = z := by
  simp only [pt, back, tangent, smul_smul, mul_inv_cancel₀ (mon_pos _).ne', one_smul,
    backN (b.slim G hr hz), mul_div_cancel₀ _ (strideNE G σ b.x), add_sub_cancel]

lemma back_mem (G : Good P) (hr : 0 ≤ r) (hz : z ∈ b.shelf r) :
    b.back z ∈ disc r 0 := by
  have hu := (mem_window (mul_ne_zero (mon_pos _).ne' (strideNE G σ b.x))).mp hz.1
  have hv := diffSmall hz.2 (add_nonneg G.pos.le hr)
  unfold back; zprice [hu, hv]

lemma back_hol (G : Good P) (hr : 0 ≤ r) : Hol b.back (b.shelf r) := by
  intro z az dz
  have hd := diffArc az.snd (fun t ht => b.slim G hr (dz ht))
  simp only [back, div_eq_mul_inv]
  exact ((az.fst.sub (.const b.x)).mul (.const _)).pair ((Arc.const _).smul hd)

lemma shelf_mem (G : Good P) (hr : 0 ≤ r) (hz : z ∈ b.shelf r) : z.1 ∈ middle P := by
  rw [← b.back_pt G hr hz]
  apply b.pt_mono G (Box.mem_tile.mpr _)
  zprice [hr, b.back_mem G hr hz]

lemma cf_hol (hf : Tint P σ R f) (h : Ready P R) (hl : l.Label) (hr : 0 ≤ r)
    (cost : ∀ η, Tangential P σ b.x b.n l η → Price (-r) η) :
    Hol (Function.uncurry (cf f l)) (b.shelf r) := by
  have wave : Hol (b.coeff f l) (disc r 0) :=
    (Box.hol_iff_wf (b.coeff_lifts hf h l) hr).mpr
      (fun η hw => cost η (b.wave hf hl hw)) 0 (Box.mem_tile.mpr .zero)
  refine (wave.comp (b.back_hol h.toGood hr) (fun _ hz => b.back_mem h.toGood hr hz)).congr ?_
  exact fun z hz => congrArg (Function.uncurry (cf f l)) (b.back_pt h.toGood hr hz)

lemma hol (hf : Tint P σ R f) (h : Ready P R) (θ : Phase) :
    Hol f.flat (disc 0 θ ×ˢ b.shelf P.p) := by
  intro z az dz
  let g (t : K) (φ : Phase) : KC := f φ (z t).2.1 (z t).2.2
  have p := h.toGood.pos.le
  have mid t (ht : t ∈ delta) := b.shelf_mem h.toGood p (dz ht).2
  have md t ht := h.sub (mid t ht)
  have lift t ht : Lifts (g t) := (phaseLifts hf (md t ht) _).ofK
  have per t ht : Phase.Per (g t) := phasePer hf (md t ht) _
  have ord t ht : Phase.Order 2 (g t) := phaseOrder hf (md t ht) _
  have rate' t (ht : t ∈ delta) k (hk : Phase.Label k) (hne : Phase.coeff (g t) k ≠ 0) : Price 0 k := by
    obtain ⟨_, _, a, _⟩ := detect hf h (mid t ht) hk hne
    exact Phase.price_iff.mpr fun i => (a.short i).price
  have arcs := Phase.arc_of_coeff lift per ord rate'
    (fun _ hk => b.cf_hol hf h hk p (fun _ => rate h.toGood) az.snd (fun _ ht => (dz ht).2))
  have out := Phase.arc_shift_complex lift per ord rate' arcs az.fst (fun _ ht =>
    High.price (High.sub_trans (dz ht).1 (High.sub_symm (dz zero_mem_delta).1)))
  exact out.re.congr fun _ _ => KC.ofK_re _
end SiteBox

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma arcWindow {g : K → A} {w : K} :
    Arc (fun t => g (x+w*t)) ↔ Hol g (window x w) := by
  have rep (y : K) (hy : y ∈ window x w) : (y-x)*w⁻¹ ∈ delta ∧ x+w*((y-x)*w⁻¹) = y := by
    by_cases hw : w = 0
    · obtain ⟨t, ht, rfl⟩ := hy
      subst w; simp [zero_mem_delta]
    · rw [← div_eq_mul_inv, mul_div_cancel₀ _ hw, add_sub_cancel]
      exact ⟨mem_delta.mpr ((mem_window hw).mp hy), rfl⟩
  constructor
  · intro h z az dz
    exact (h.comp ((az.sub (.const x)).mul (.const w⁻¹)) (fun _ ht => (rep _ (dz ht)).1)).congr
      (fun _ ht => congrArg g (rep _ (dz ht)).2)
  · exact fun h => h ((Arc.const _).add ((Arc.const _).mul Arc.id)) (fun t ht => ⟨t, ht, rfl⟩)

variable {F : Channel.Field A}

lemma holEnd (hf : Color P σ R F) (h : Ready P R) (hx : x ∈ R.dom) (hm : x ∉ middle P)
    (n : KS2) : Hol F.flat (Set.univ ×ˢ window x (R.rad x) ×ˢ kBall P.p n) := by
  intro z az dz
  have e t (ht : t ∈ delta) := h.window_radius hx hm (dz ht).2.1
  refine (arc_diag (fun t u => F 0 (z t).2.1 (z u).2.2) ?_ ?_).congr
    (fun t ht => hf.neutral _ (e t ht).1 (e t ht).2 _ (z t).1 _)
  · exact fun t ht => hf.angle _ (e t ht).1 (e t ht).2 0 n az.snd.snd (fun _ hu => (dz hu).2.2)
  · exact fun u _ => (arcWindow (g := fun y => F 0 y (z u).2.2)).mp
      (hf.radial x hx hm 0 _) az.snd.fst (fun _ ht => (dz ht).2.1)

lemma holMiddle (hf : Color P σ R F) (h : Ready P R) (hx : x ∈ middle P) (θ : Phase) (n : KS2) :
    Hol F.flat (disc 0 θ ×ˢ window x (mon P.p * stride P σ x) ×ˢ kBall (2*P.p) n) := by
  rw [two_mul]
  intro z az dz
  exact Cart.arc_iff.mpr fun i => (SiteBox.mk (σ := σ) x n hx).hol (hf i) h θ az dz

lemma holDisk (hf : Color P σ R F) (h : Broad P R r) (hx : x ∈ R.dom) (θ : Phase) (n : KS2) :
    Hol F.flat (disc 0 θ ×ˢ disc r x ×ˢ kBall (2*P.p) n) := by
  by_cases hm : x ∈ middle P
  · exact (holMiddle hf h.toReady hm θ n).mono
      (Set.prod_mono .rfl (Set.prod_mono (disc_sub_window (strideWide h.wide σ x)) .rfl))
  · have le : P.p ≤ 2*P.p := by karith [h.toGood.pos]
    exact (holEnd hf h.toReady hx hm n).mono (Set.prod_mono (Set.subset_univ _)
      (Set.prod_mono (disc_sub_window (h.low_radius hx hm)) (kBall_anti le)))

lemma rpos (h : Wide P r) : 0 < r := by karith [h.p_lt, h.toGood.pos]

lemma regularity : API.Regularity where
  hol_middle := fun hf h _ => holMiddle hf h
  hol_end := fun hf h _ => holEnd hf h
  hol := fun hf h _ => holDisk hf h
  regularZ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf h
    refine ⟨by rw [h.thick_belt]; exact hf.lifts, fun z hz => (holDisk hf h hz z.1 z.2.2).mono ?_⟩
    rw [kBall_prod, kBall_prod]
    exact Set.prod_mono (kBall_anti (rpos h.wide).le) (Set.prod_mono .rfl (kBall_anti h.wide.p_lt.le))

attribute [local instance] regularity

/-! ## Through continuation -/

lemma see (w : Wide P r) : Seeley.ThroughSet (Seeley.inwardIcc 0 wall) r road :=
  throughSet_Icc wallPos.le (by rw [sub_zero]; exact wallPrice.low.mono (rpos w).le)

lemma endLike (w : Wide P r) (hm : x ∉ middle P) (hx : x ∈ kBall r a)
    (hy : y ∈ kBall r a) : y ∉ middle P :=
  fun h => hm (thickDisc w.broad_bare h (High.sub_trans hx (High.sub_symm hy)))

lemma coolMake {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    (w : Wide P r) (col : Column P σ 0 wall F)
    (reg : RegularZ r F.flat (belt road))
    (rad : ∀ x ∈ road, x ∉ middle P → ∀ θ n,
      Hol (fun y => F θ y n) (window x ((halo P r).rad x) ∩ road)) :
    Cool P σ r F := by
  have ch (a : K) (ha : a ∈ road) θ n : Hol (fun y => F θ y n) (kBall r a) := by
    have h := reg.hol (θ, a, n) ha
    rw [kBall_prod, kBall_prod] at h
    exact h.comp ((Hol.const θ).pair (Hol.id.pair (.const n))) (fun _ hy => ⟨mem_kBall, hy, mem_kBall⟩)
  have seg := segmentBridge w.toGood (center_zero _) (edge_wall _)
  apply Color.of_mid (col.mid seg.toReady)
  · apply reg.lifts.mono
    rintro ⟨θ, x, n⟩ ⟨a, ha, hd⟩
    refine ⟨(θ, a, n), ha, ?_⟩
    rw [kBall_prod, kBall_prod]; exact ⟨mem_kBall, hd, mem_kBall⟩
  · rintro x ⟨a, ha, hd⟩ hm θ φ n
    exact ((see w).through a ha).unique (ch a ha θ n) (ch a ha φ n)
      (fun y hy => col.neutral y hy.2 (endLike w hm hd hy.1) θ φ n) hd
  · rintro x ⟨a, ha, hd⟩ hm θ n m am dm
    exact ((see w).through a ha).arc_of (fun t _ => ch a ha θ (m t))
      (fun y hy => col.angle y hy.2 (endLike w hm hd hy.1) θ n am dm) x hd
  · intro x hx hm θ n
    apply (arcWindow (g := fun y => F θ y n)).mpr
    by_cases hp : Price r ((halo P r).rad x)
    · obtain ⟨a, ha, hd⟩ := hx
      exact (ch a ha θ n).mono (fun _ hy => High.sub_trans (window_sub_disc hp hy) hd)
    · have sub := endInterior w hx hm hp
      exact (rad x (sub (self_mem_window ..)).1 hm θ n).mono (fun _ hy => ⟨hy, (sub hy).1⟩)

lemma holRay (hf : Color P σ R F) (h : Broad P R r) (hx : x ∈ R.dom) θ n :
    Hol (fun y => F θ y n) (disc r x) :=
  (holDisk hf h hx θ n).comp ((Hol.const θ).pair (Hol.id.pair (.const n)))
    (fun _ hy => ⟨by rw [mem_disc, sub_self]; exact .zero, hy, mem_kBall⟩)

lemma costHalo (hf : Cool P σ r F) (w : Wide P r) {p} (hp : Cost p road F) :
    Cost p (halo P r).dom F := by
  rintro θ x ⟨a, ha, hd⟩ n
  exact ((see w).through a ha).price_of (holRay hf w.broad (sub_halo ha) θ n)
    (fun y hy => hp θ y hy.2 n) x hd

lemma through : API.Through where
  cool_mk := fun w => coolMake w
  cost := fun hf w => costHalo hf w
  bounded := by
    intro A _ _ _ _ _ P σ r F hf w
    have c : CompactZ road := by
      have t := (boxZ (0:K) (wall)).compact_set
      rw [boxZ_set_k, Set.uIcc_of_le wallPos.le] at t
      exact t
    have l : LiftsOn (fun z => Cart.coord (F.flat z)) (belt (halo P r).dom) :=
      LiftsOn.pi (fun i => (hf i).lifts)
    obtain ⟨p, hp⟩ := (Phase.cube_compact.prod (c.prod (compactZ_ksph 2))).exists_price_image
      (l.mono (fun _ h => sub_halo (P:=P) h.2.1))
    refine ⟨p, costHalo hf w (fun θ x hx n => Cart.price_iff.mpr ?_)⟩
    obtain ⟨φ, hφ, e⟩ := (hf.per _ (sub_halo (P:=P) hx) n).exists_cube θ
    rw [e]
    exact hp (φ, x, n) ⟨hφ, hx, trivial⟩

end Screen.Channel.Work

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
