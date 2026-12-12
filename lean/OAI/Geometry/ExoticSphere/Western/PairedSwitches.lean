import OAI.Geometry.ExoticSphere.Western.CrossingDiagram
import OAI.Geometry.ExoticSphere.Western.PairedCaps

/-!
Two switches at different heights realize the lower and upper resolutions of the through strands.
-/

/-! There are two descriptions of the braid. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks.CrossingChart
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

open Diagram

def permuteCoordinates (x : Solid) : Solid := ((x.2, x.1.1), x.1.2)

lemma turn_positive :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation
      permuteCoordinates := by
  have sw :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
            Manifold.Orientation.realOrientation) Manifold.Orientation.realOrientation)
      (Manifold.Orientation.rightFirst (m := 1) (n := 2) Manifold.Orientation.realOrientation (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)) Prod.swap := by
    have :=
      Manifold.Orientation.positive_swap (Manifold.Orientation.rightFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
        Manifold.Orientation.realOrientation
    dsimp only at this
    rw [ite_eq_left ⟨1, rfl⟩] at this
    exact this
  have rot :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
            Manifold.Orientation.realOrientation) Manifold.Orientation.realOrientation)
      (Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation) Manifold.Orientation.realOrientation) permuteCoordinates :=
    (Manifold.Orientation.positive_assoc Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation).of_comp_left
      (Equiv.prodAssoc ..).injective sw
  rw [spaceOrientation, planeOrientation, Manifold.Orientation.rightFirst_neg_left]
  exact rot.neg

lemma angles_tail :
    Manifold.Orientation.torusOrientation = (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation).neg := by
  rw [Manifold.Orientation.torusOrientation, Manifold.Orientation.leftFirst,
      Manifold.Orientation.withSign_no]
  simp

def chartVertical (α β : ℝ) (p : NodeCoordinates) : ModelSpace node :=
  ((α • angularVelocity p.1.1, β • angularVelocity p.1.2), 0)

structure TorusChart (χ : ℝ → ℝ → Torus) (α β : ℝ) : Prop where
  pos : Manifold.Orientation.PreservesOrientation planeOrientation Manifold.Orientation.torusOrientation (fun p : Base => χ p.2 p.1)
  inj : InjOn (fun p : Base => χ p.2 p.1) (verticalRange.cl ×ˢ margin.cl)
  affineFiber (u : ℝ) : ∃ a b, ∀ h, χ u h = (spin (a+α*h), spin (b+β*h))

section
variable {χ : ℝ → ℝ → Torus} {α β : ℝ}

lemma TorusChart.smoothAt {n : ℕ} {A : OpenManifold n} {x : A.X} {u h : A.X → ℝ}
    (H : TorusChart χ α β) (hu : SmoothAt A R u x) (hh : SmoothAt A R h x) :
    SmoothAt A (smoothCircle.prod smoothCircle) (fun t => χ (u t) (h t)) x :=
  (LocalDiffeoAt.smoothAt (A := floorPlane) (B := smoothCircle.prod smoothCircle)
      (H.pos.regular _)).comp (hh.pair hu)

lemma d_spin_affine (a α h : ℝ) :
    derivAt R smoothCircle (fun t : ℝ => spin (a+α*t)) h (1 : ℝ) = α • angularVelocity
      (spin (a+α*h)) := by
  have k : SmoothAt R R (fun t : ℝ => a+α*t) h := smoothAt_of_smooth (by fun_prop) _
  have D : derivAt R R (fun t : ℝ => a+α*t) h (1 : ℝ) = α := by
    erw [d_self]
    change deriv (fun t => a+α*t) h = α
    simp
  erw [(smoothAt_spin _).d_comp k, ContinuousLinearMap.comp_apply, D, d_spin]

lemma TorusChart.d_slice (H : TorusChart χ α β) (u s h : ℝ) :
    derivAt R node (fun t => (χ u t, s)) h (1 : ℝ) = chartVertical α β (χ u h, s) := by
  obtain ⟨a, b, K⟩ := H.affineFiber u
  simp only [K]
  have l : SmoothAt R R (fun t : ℝ => a+α*t) h := smoothAt_of_smooth (by fun_prop) _
  have m : SmoothAt R R (fun t : ℝ => b+β*t) h := smoothAt_of_smooth (by fun_prop) _
  have n : SmoothAt R R (fun _ => s) h := smoothAt_const _
  erw [(l.wrap.pair m.wrap).d_pair n, l.wrap.d_pair m.wrap, d_const]
  exact Prod.ext (Prod.ext (d_spin_affine a α h) (d_spin_affine b β h)) rfl

lemma TorusChart.fits {r : Crossing} {v : NodeCoordinates → ModelSpace node}
    (H : TorusChart r.torusMap α β)
    (levels : r.band.cl ⊆ Icc (-1) 1)
    (sky : ∀ p : NodeCoordinates, p.2 ∈ r.band.cl → chartVertical α β p = v p) :
    r.CompatibleFrame v := by
  have pos : Manifold.Orientation.PreservesOrientation spaceOrientation nodeOrientation r.chart :=
    turn_positive.comp (H.pos.prod (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation))
  refine ⟨levels, fun _ _ => pos.pointwise _, ?_, ?_⟩
  · rintro ⟨⟨u, s⟩, h⟩ k ⟨⟨u', s'⟩, h'⟩ k' e
    change (r.torusMap u h, s) = (r.torusMap u' h', s') at e
    obtain ⟨he, rfl⟩ := Prod.mk.inj e
    have eq : (h, u) = (h', u') := by
      refine H.inj ?_ ?_ ?_
      · exact ⟨k.2, k.1.1⟩
      · exact ⟨k'.2, k'.1.1⟩
      · exact he
    cases eq
    rfl
  · rintro ⟨⟨u, s⟩, h⟩ k
    have hsmooth : SmoothAt ambientSpace node r.chart ((u, s), h) :=
      LocalDiffeoAt.smoothAt (pos.regular _)
    exact (hsmooth.d_slice (1 : ℝ)).symm.trans ((H.d_slice ..).trans (sky _ k.1.2))

end

lemma margin_gap {x y} (hx : x ∈ margin.cl) (hy : y ∈ margin.cl) :
    |x-y| ≤ 1.1 := by
  obtain ⟨l, r⟩ := hx
  obtain ⟨l', r'⟩ := hy
  dsimp [margin] at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma verticalRange_gap {x y} (hx : x ∈ verticalRange.cl) (hy : y ∈ verticalRange.cl) :
    |x-y| < 1 := by
  obtain ⟨l, r⟩ := hx
  obtain ⟨l', r'⟩ := hy
  dsimp [verticalRange] at *
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

variable (c : Bool)

def progress (j : Fin 2) (u : ℝ) := if j = 0 then u else 1-u

lemma progress_smooth (j) : ContDiff ℝ ∞ (progress j) := by
  unfold progress; split <;> fun_prop

lemma progress_flip (j u) : progress j (1-u) = 1 - progress j u := by
  unfold progress; split <;> ring

lemma progress_mid (j) : progress j (1/2) = 1/2 := by unfold progress; split <;> norm_num

lemma progress_seg (j) {u} (hu : u ∈ seg) : progress j u ∈ seg := by
  unfold progress
  split
  · exact hu
  · exact ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩

def startY (j : Fin 2) := if j = 0 then 0 else endpoint c

def stepY (j : Fin 2) := if j = 0 then endpoint c else 1-endpoint c

def lineY (j : Fin 2) (u : ℝ) := startY c j + stepY c j * u

def lineX (pos : Bool) (j : Fin 2) (u : ℝ) := if pos then 0 else progress j u

def chord (pos : Bool) (j : Fin 2) (u h : ℝ) : Torus :=
  (spin (lineX pos j u + h), spin (lineY c j u))

lemma step_pos (j) : 0 < stepY c j := by
  unfold stepY
  split
  · exact (endpoint_mem c).1
  · exact sub_pos.mpr (endpoint_mem c).2

lemma step_bound (j) : stepY c j ≤ 3/4 := by
  unfold stepY
  split <;> cases c <;> norm_num [endpoint]

lemma lineY_inj (j) {x y} (hx : x ∈ margin.cl) (hy : y ∈ margin.cl)
    (e : spin (lineY c j x) = spin (lineY c j y)) : x = y := by
  refine arg_of_spin (step_pos c j).ne' e ?_
  rw [abs_of_pos (step_pos c j)]
  exact (mul_le_mul (step_bound c j) (margin_gap hx hy)
    (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)

lemma lineY_positive (j) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (lineY c j) :=
  Manifold.Orientation.positive_real (by unfold lineY; fun_prop)
    (fun _ => by unfold lineY; simpa using step_pos c j)

lemma lineX_smooth (pos j) : ContDiff ℝ ∞ (lineX pos j) := by
  unfold lineX
  split
  · exact contDiff_const
  · exact progress_smooth _

lemma chord_torusChart (pos j) : TorusChart (chord c pos j) 1 0 where
  pos := by
    rw [angles_tail, planeOrientation]
    apply Manifold.Orientation.PreservesOrientation.neg
    apply Manifold.Orientation.positive_of
    rintro ⟨h, u⟩
    have sx :
        SmoothAt floorPlane smoothCircle (fun p : Base => spin (lineX pos j p.2 + p.1)) (h, u) :=
      (((smoothAt_of_smooth (lineX_smooth pos j) _).comp smoothAt_snd).add smoothAt_fst).wrap
    exact Manifold.Orientation.positiveAt_skew_left sx
      (((Manifold.Orientation.positive_real_add (lineX pos j u)).comp spin_positive).pointwise h)
      (((lineY_positive c j).comp spin_positive).pointwise u)
  inj := by
    rintro ⟨h, u⟩ ⟨hh, hu⟩ ⟨k, w⟩ ⟨hk, hw⟩ e
    change chord c pos j u h = chord c pos j w k at e
    obtain ⟨x, y⟩ := Prod.mk.inj e
    obtain rfl := lineY_inj c j hu hw y
    exact Prod.ext (add_left_cancel (eq_of_spin x
      (by rw [add_sub_add_left_eq_sub]; exact verticalRange_gap hh hk))) rfl
  affineFiber u := ⟨lineX pos j u, lineY c j u, fun _ => by simp [chord]⟩

open Manifold.PlanarIsotopy (spin_add spin_sub spin_zero)

lemma spin_one : spin 1 = 1 := by simpa [spin_zero] using spin_period 0

lemma chord00 (pos) : chord c pos 0 0 0 = p₀ := by
  simp [chord, p₀, lineX, lineY, startY, progress, spin_zero]

lemma chord01 (pos) : chord c pos 0 1 0 = p₁ c := by
  cases pos <;> simp [chord, p₁, lineX, lineY, startY, stepY, progress, spin_zero, spin_one]

lemma chord10 (pos) : chord c pos 1 0 0 = p₁ c := by
  cases pos <;> simp [chord, p₁, lineX, lineY, startY, progress, spin_zero, spin_one]

lemma chord11 (pos) : chord c pos 1 1 0 = p₀ := by
  simp [chord, p₀, lineX, lineY, startY, stepY, progress, spin_zero, spin_one]

def feet : Set Torus := {p₀, p₁ c}

lemma chord_feet (pos j) : {chord c pos j 0 0, chord c pos j 1 0} = feet c := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [chord00, chord01, feet]
  · rw [chord10, chord11, pair_comm, feet]

/-! ## Crossing heights -/

def cutoff (x : ℝ) := Real.smoothTransition (10*x-6)

lemma cutoff_lo {x} (h : x ≤ 0.6) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutoff_hi {x} (h : 0.7 ≤ x) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cutoff_zero : cutoff 0 = 0 := cutoff_lo (by norm_num)

lemma cutoff_one : cutoff 1 = 1 := cutoff_hi (by norm_num)

lemma cutoff_seg (x) : cutoff x ∈ seg :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cutoff_smooth : ContDiff ℝ ∞ cutoff := by unfold cutoff; fun_prop

def heightOffset (x : ℝ) := (x-cutoff x)/2

lemma heightOffset_zero : heightOffset 0 = 0 := by simp [heightOffset, cutoff_zero]

lemma heightOffset_one : heightOffset 1 = 0 := by simp [heightOffset, cutoff_one]

lemma heightOffset_mid : heightOffset (1/2) = 1/4 := by rw [heightOffset, cutoff_lo] <;> norm_num

lemma heightOffset_bound {x} (hx : x ∈ seg) : |heightOffset x| ≤ 0.35 := by
  obtain ⟨l, u⟩ := hx
  obtain ⟨a, b⟩ := cutoff_seg x
  rw [heightOffset, abs_le]
  constructor
  · rcases le_total x 0.6 with h|h
    · rw [cutoff_lo h]; linarith
    · linarith
  · rcases le_total x 0.7 with h|h
    · linarith
    · rw [cutoff_hi h]; linarith

lemma heightOffset_smooth : ContDiff ℝ ∞ heightOffset := (contDiff_id.sub cutoff_smooth).div_const _

def strandHeight (pos : Bool) (j : Fin 2) (u : ℝ) :=
  if pos then heightOffset (progress j u) else -heightOffset (progress j u)

lemma strandHeight_zero (pos j) : strandHeight pos j 0 = 0 := by
  by_cases h : j = 0 <;> simp [strandHeight, progress, h, heightOffset_zero, heightOffset_one]

lemma strandHeight_one (pos j) : strandHeight pos j 1 = 0 := by
  by_cases h : j = 0 <;> simp [strandHeight, progress, h, heightOffset_zero, heightOffset_one]

lemma strandHeight_mid (pos j) : strandHeight pos j (1/2) = if pos then 1/4 else -(1/4) := by
  rw [strandHeight, progress_mid, heightOffset_mid]

lemma strandHeight_height (pos j) : Height (strandHeight pos j) where
  smoothAt := by
    apply smoothAt_of_smooth
    unfold strandHeight
    split
    · exact heightOffset_smooth.comp (progress_smooth j)
    · exact (heightOffset_smooth.comp (progress_smooth j)).neg
  value := by
    intro u hu
    obtain ⟨l, r⟩ := abs_le.mp (heightOffset_bound (progress_seg j hu))
    change strandHeight pos j u ∈ Ioo (-0.575) 0.4
    rw [strandHeight]
    split <;> constructor <;> linarith

def layerHeight (j : Fin 2) : ℝ := if j = 0 then -1/2 else 1/2

def arcParameter (pos : Bool) (j : Fin 2) : ℝ → ℝ :=
  if pos = false ∧ j = 1 then wideStep else smoothStep

def reach := 1/8+stepRadius

lemma reach_deep : stepRadius ≤ reach := by rw [reach]; linarith

lemma arcParameter_tails (pos j) : Tails (arcParameter pos j) reach 0 1 := by
  unfold arcParameter
  split
  · exact wideStep_tails
  · exact smoothStep_tails.mono reach_deep

def singleSwitch (pos : Bool) (j : Fin 2) : Crossing where
  center := layerHeight j
  halfWidth := 1/4
  transitionWidth := reach
  deep := reach_deep
  wide := by norm_num [reach,stepRadius]
  pos := pos
  heightA := 0
  heightB := 0
  heightC := 0
  heightD := 0
  heightAC := strandHeight pos j
  heightBD := strandHeight (!pos) j
  valid_heightAC := strandHeight_height ..
  valid_heightBD := strandHeight_height ..
  heightAC_zero := strandHeight_zero ..
  heightAC_one := strandHeight_one ..
  heightBD_zero := strandHeight_zero ..
  heightBD_one := strandHeight_one ..
  «over» := by rw [strandHeight_mid,strandHeight_mid]; cases pos <;> norm_num
  transition := arcParameter pos j
  monotoneTransition := by unfold arcParameter; split; exact wideStep_monotoneTransition; exact smoothStep_monotoneTransition
  tails := arcParameter_tails ..
  torusMap := chord c pos j

lemma singleSwitch_fits (pos j) : (singleSwitch c pos j).CompatibleFrame (collarFraming c) := by
  have k : (singleSwitch c pos j).band.cl ⊆ Icc (-1) 0.85 := by
    change Icc (layerHeight j - 1/4) (layerHeight j + 1/4) ⊆ _
    unfold layerHeight
    split <;> exact Icc_subset_Icc (by norm_num) (by norm_num)
  apply TorusChart.fits (chord_torusChart c pos j)
  · exact k.trans (Icc_subset_Icc le_rfl (by norm_num))
  · intro p hp
    rw [collarFraming_low (k hp).2]
    simp [axis, chartVertical]

/-! ## The two squares -/

variable (pos : Bool)

def pairedSwitches (a : Fin 2 → Fin 3) : HeightSlices :=
  spliceAt 0 ((singleSwitch c pos 0).heightSlices (a 0)) ((singleSwitch c pos 1).heightSlices (a 1))

lemma pairedSwitches_below (a) {s} (hs : s ≤ 0) :
    pairedSwitches c pos a s = (singleSwitch c pos 0).heightSlices (a 0) s := ite_eq_left hs

lemma pairedSwitches_above (a) {s} (hs : 0 < s) :
    pairedSwitches c pos a s = (singleSwitch c pos 1).heightSlices (a 1) s := ite_eq_right hs.not_ge

lemma pairedSwitches_stroke (a : Fin 2 → Fin 3) (j) :
    SkeinTriple (collarFraming c) (fun i => trace (pairedSwitches c pos (update a j i))) := by
  apply Crossing.LocalModel.stroke (T := fun i => pairedSwitches c pos (update a j i)) _
    (singleSwitch_fits c pos j)
  intro s
  dsimp only
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rcases le_or_gt s 0 with l|r
    · left; intro i; rw [pairedSwitches_below _ _ _ l, update_self]
    · right
      constructor
      · change 1/4 < |s - -1/2|
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      intro i
      rw [pairedSwitches_above _ _ _ r, pairedSwitches_above _ _ _ r,
        update_of_ne one_ne_zero, update_of_ne one_ne_zero]
  · rcases le_or_gt s 0 with l|r
    · right
      constructor
      · change 1/4 < |s - 1/2|
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      intro i
      rw [pairedSwitches_below _ _ _ l, pairedSwitches_below _ _ _ l,
        update_of_ne zero_ne_one, update_of_ne zero_ne_one]
    · left; intro i; rw [pairedSwitches_above _ _ _ r, update_self]

lemma lower_tail (i) {s} (hs : 0 < s) :
    (singleSwitch c pos 0).heightSlices i s = feet c := by
  rw [Crossing.heightSlices_right]
  · exact chord_feet ..
  · change reach ≤ s - -1/2
    unfold reach stepRadius; linarith

lemma upper_tail (i) {s} (hs : s ≤ 0) :
    (singleSwitch c pos 1).heightSlices i s = feet c := by
  rw [Crossing.heightSlices_left]
  · exact chord_feet ..
  · change s - 1/2 ≤ -reach
    unfold reach stepRadius; linarith

lemma interpolate_zero (t) : interpolate 0 0 t = 0 := by simp [interpolate, Diagram.mix]

lemma singleSwitch_through (j s) :
    (singleSwitch c pos j).heightSlices (smoothingIndex pos) s = feet c := by
  have h := (singleSwitch c pos j).heightSlices_through s
  dsimp only [singleSwitch] at h
  rwa [interpolate_zero, chord_feet] at h

lemma only_lower {a : Fin 2 → Fin 3} (h : a 1 = smoothingIndex pos) :
    pairedSwitches c pos a = (singleSwitch c pos 0).heightSlices (a 0) := by
  funext s
  rcases le_or_gt s 0 with l|r
  · exact pairedSwitches_below _ _ _ l
  · rw [pairedSwitches_above _ _ _ r, h, singleSwitch_through, lower_tail _ _ _ r]

lemma only_upper {a : Fin 2 → Fin 3} (h : a 0 = smoothingIndex pos) :
    pairedSwitches c pos a = (singleSwitch c pos 1).heightSlices (a 1) := by
  funext s
  rcases le_or_gt s 0 with l|r
  · rw [pairedSwitches_below _ _ _ l, h, singleSwitch_through, upper_tail _ _ _ l]
  · exact pairedSwitches_above _ _ _ r

lemma pairedSwitches_through {a : Fin 2 → Fin 3} (h : ∀ j, a j = smoothingIndex pos) :
    trace (pairedSwitches c pos a) = verticalStrands c := by
  rw [only_lower c pos (h 1), h 0]
  ext p
  unfold trace
  simp only [mem_ofPred, singleSwitch_through]
  rfl

/-! ## Easy-page invariant -/

lemma singleSwitch_page (j) {i : Fin 3} (hi : i ≠ 1) (s p)
    (hp : p ∈ (singleSwitch c true j).heightSlices i s) : p.1 = 1 := by
  rcases (Crossing.stages true i).resolve_left hi with rfl|rfl
  · rw [singleSwitch_through] at hp
    change p = _ ∨ p = _ at hp
    rcases hp with rfl|rfl <;> rfl
  · change p ∈ (singleSwitch c true j).heightSlices (smoothingIndex (!(singleSwitch c true j).pos))
      s at hp
    rw [Crossing.heightSlices_switch] at hp
    rcases hp with ⟨t,_,rfl⟩|⟨t,_,rfl⟩ <;>
      simp [singleSwitch, chord, lineX, interpolate_zero, spin_zero]

lemma pairedSwitches_page {a : Fin 2 → Fin 3} (h : ∀ j, a j ≠ 1)
    (p) (hp : p ∈ trace (pairedSwitches c true a)) : xProj p = 1 := by
  change p.1 ∈ pairedSwitches c true a p.2 at hp
  unfold pairedSwitches spliceAt at hp
  split at hp <;> exact singleSwitch_page c _ (h _) _ _ hp

/-! ## Switches as arches -/

def standardArc (j : Fin 2) (t : ℝ) := chord c pos j (smoothStep t) 0

def upperArc (t : ℝ) := chord c pos 1 (arcParameter pos 1 t) 0

lemma upperArc_lowResolution : upperArc c true = standardArc c true 1 := rfl

lemma lower_switch :
    (singleSwitch c pos 0).heightSlices (smoothingIndex (!pos)) =
      unionSlices (capSlices (-1/2) (-1) (standardArc c pos 0)) (capSlices (-1/2) 1
          (standardArc c pos 0)) := by
  have h : arcParameter pos 0 = smoothStep := by simp [arcParameter]
  funext s
  have k := (singleSwitch c pos 0).heightSlices_switch s

  refine k.trans ?_
  simp only [singleSwitch, h, interpolate_zero]
  rfl

lemma upper_switch :
    (singleSwitch c pos 1).heightSlices (smoothingIndex (!pos)) =
      unionSlices (capSlices (1/2) (-1) (standardArc c pos 1)) (capSlices (1/2) 1
          (upperArc c pos)) := by
  funext s
  refine ((singleSwitch c pos 1).heightSlices_switch s).trans ?_
  simp only [singleSwitch, interpolate_zero]
  rfl

def middle := pairedCaps (-1/2) 0 (1/2) (standardArc c pos 0) (standardArc c pos 1)

variable {a : Fin 2 → Fin 3}

lemma both_switch (l : a 0 = smoothingIndex (!pos)) (u : a 1 = smoothingIndex (!pos)) :
    pairedSwitches c pos a =
      unionSlices (unionSlices (capSlices (-1/2) (-1) (standardArc c pos 0)) (middle c pos))
        (capSlices (1/2) 1 (upperArc c pos)) := by
  funext s
  rw [pairedSwitches, l, u, lower_switch, upper_switch]
  unfold unionSlices middle pairedCaps spliceAt
  split
  next hs => rw [capSlices_plus_empty (show s ≤ 1/2 by linarith), union_empty]
  next hs => rw [capSlices_minus_empty (show -1/2 ≤ s by linarith), empty_union]

lemma standardArc_smoothAt (j t) :
    SmoothAt R (smoothCircle.prod smoothCircle) (standardArc c pos j) t :=
  (chord_torusChart c pos j).smoothAt (smoothStep_smoothAt _) (smoothAt_const _)

lemma lower_tails : Tails (standardArc c pos 0) stepRadius p₀ (p₁ c) := by
  have q := smoothStep_tails.map (fun x => chord c pos 0 x 0)
  rwa [chord00, chord01] at q

lemma upper_tails : Tails (standardArc c pos 1) stepRadius (p₁ c) p₀ := by
  have q := smoothStep_tails.map (fun x => chord c pos 1 x 0)
  rwa [chord10, chord11] at q

lemma standardArc_sweep {j x y} (tails : Tails (standardArc c pos j) stepRadius x y) :
    AngularArc yProj (standardArc c pos j) x y (stepY c j) stepRadius where
  smoothAt := standardArc_smoothAt _ _ _
  deep := le_rfl
  tails := tails
  ne := (step_pos c j).ne'
  short := by rw [abs_of_pos (step_pos c j)]; linarith [step_bound c j]
  phase := ⟨startY c j, fun _ _ => rfl⟩

lemma lower_sweep : AngularArc yProj (standardArc c pos 0) p₀ (p₁ c) (endpoint c) stepRadius :=
  standardArc_sweep c pos (lower_tails ..)

lemma upper_sweep : AngularArc yProj (standardArc c pos 1) (p₁ c) p₀ (1-endpoint c) stepRadius :=
  standardArc_sweep c pos (upper_tails ..)

lemma spin_pow (n : ℕ) (x : ℝ) : spin x ^ n = spin (n*x) := by
  induction n with
  | zero => simp [spin_zero]
  | succ n ih => rw [pow_succ,ih,← spin_add,Nat.cast_succ,add_mul,one_mul]

lemma orbitAngle_at (x y s) :
    orbitAngle c ((spin x, spin y), s) = spin (x - multiplicity c * y) := by
  simp [orbitAngle, spin_sub, spin_pow]

lemma initialSwitch_sweep :
    AngularArc (orbitAngle c) (standardArc c false 0) p₀ (p₁ c) (if c then 1/2 else -1/2)
      stepRadius where
  smoothAt := standardArc_smoothAt _ _ _
  deep := le_rfl
  tails := lower_tails ..
  ne := by cases c <;> norm_num
  short := by cases c <;> norm_num
  phase := by
    refine ⟨0, fun t s => ?_⟩
    change orbitAngle c ((spin (smoothStep t + 0), spin (0 + endpoint c * smoothStep t)), s) = _
    rw [orbitAngle_at]
    congr 1
    cases c <;> simp [multiplicity, endpoint] <;> ring

lemma middle_isIntermediateCircle : IntermediateCircle yProj (middle c pos) (-1/2) (1/2) := by
  apply (lower_sweep c pos).intermediateCircle (w := 1/2) (upper_sweep c pos)
  all_goals norm_num [stepRadius]

lemma lower_projection : ∃ b : CappedSide c (-1) yProj,
    CapLayer b (capSlices (-1/2) (-1) (standardArc c pos 0)) (-1/2) ∧ b.extra = ∅ := by
  obtain ⟨b, d, e, _⟩ := (lower_sweep c pos).capLayer (z := -1/2) (w := 1/2)
    sign_neg_one (by norm_num) (by norm_num [stepRadius]) (by norm_num)
  exact ⟨b, d, e⟩

lemma upper_projection (l : a 0 ≠ 1) (u : a 1 = smoothingIndex (!pos)) :
    ∃ (T : HeightSlices) (b : CappedSide c (-1) yProj), CapLayer b T (1/2) ∧
      pairedSwitches c pos a = unionSlices T (capSlices (1/2) 1 (upperArc c pos)) := by
  rcases (Crossing.stages pos _).resolve_left l with h|h
  · obtain ⟨b, d, _⟩ := (upper_sweep c pos).capLayer_rev (z := 1/2) (w := 3/2)
      sign_neg_one (by norm_num) (by norm_num [stepRadius]) (by norm_num)
    refine ⟨_, b, d, ?_⟩
    rw [only_upper c pos h, u, upper_switch]
  · obtain ⟨b, d, e⟩ := lower_projection c pos
    obtain ⟨b', d', _⟩ := d.extend e (middle_isIntermediateCircle c pos) (.inr ⟨rfl, rfl, rfl⟩)
    exact ⟨_, b', d', both_switch c pos h u⟩

lemma lower_lowResolution (l : a 0 = 2) (u : a 1 = 0) :
    LowResolutionView c (trace (pairedSwitches c true a)) := by
  change a 0 = smoothingIndex (!true) at l
  obtain ⟨p, d, _⟩ := lower_projection c true
  obtain ⟨q, k, e, _⟩ := (lower_sweep c true).capLayer (z := -1/2) (w := 3/2)
    sign_one (by norm_num) (by norm_num [stepRadius]) (by norm_num)
  have page := pairedSwitches_page c (a := a) (by
    intro j; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [l]; decide
    · rw [u]; decide)
  rw [only_lower c true u, l, lower_switch] at page ⊢
  exact ⟨d.split k (by norm_num), page, e⟩

lemma upper_lowResolution (l : a 0 ≠ 1) (u : a 1 = 2) :
    LowResolutionView c (trace (pairedSwitches c true a)) := by
  obtain ⟨T, p, d, H⟩ := upper_projection c true l u
  obtain ⟨q, k, e, _⟩ := (upper_sweep c true).capLayer_rev (z := 1/2) (w := 1/2)
    sign_one (by norm_num) (by norm_num [stepRadius]) (by norm_num)
  have page := pairedSwitches_page c (a := a) (by
    intro j; obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact l
    · rw [u]; decide)
  rw [H, upperArc_lowResolution] at page ⊢
  exact ⟨d.split k (by norm_num), page, e⟩

lemma lower_initialSwitch (l : a 0 = 0) (u : a 1 = 2) :
    InitialSwitchView c (trace (pairedSwitches c false a)) := by
  change a 0 = smoothingIndex (!false) at l
  obtain ⟨p, d, _⟩ := lower_projection c false
  obtain ⟨q, k, e, t, _⟩ := (initialSwitch_sweep c).capLayer (z := -1/2) (w := 3/2)
    sign_one (by norm_num) (by norm_num [stepRadius]) (by norm_num)
  rw [only_lower c false u, l, lower_switch]
  exact ⟨d.split k (by norm_num), t, e⟩

end Western.ThroughLinks.CrossingChart

end

end OAI.Geometry.ExoticSphere
