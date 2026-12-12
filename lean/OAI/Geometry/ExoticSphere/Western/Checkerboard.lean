import OAI.Geometry.ExoticSphere.PageResolution.StackResolution
import OAI.Geometry.ExoticSphere.Western.IntersectionBound
import OAI.Geometry.ExoticSphere.Western.ResolvedBraids
import OAI.Geometry.Manifold.PlanarMulticurve.ReturnArcs

/-!
Peripheral corrections and cyclic sliding give the checkerboard resolution used to lower
intersection number.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts PageFibration Diagram
  Pages.StackResolution
open PageResolution
open scoped ContDiff _root_.Topology

variable {M : PageCharts} {lab : ClassMultiplicity} {b : ColoredReturns M lab}

abbrev halfIntersections (M : PageCharts) (t : MulticurveLabel 3) :=
  minIntersections 3 M.centralClass t.multiplicities / 2

open Classical in

def ColoredReturns.connectionLabel (b : ColoredReturns M lab) (Δ : ℝ) : ClassMultiplicity :=
  if h : ∃ C, b.Connects Δ C then label 3 (b.close h.choose) else 0

lemma ColoredReturns.connectionLabel_eq {C} {Δ} (c : b.Connects Δ C) :
    b.connectionLabel Δ = label 3 (b.close C) := by
  have h : ∃ D, b.Connects Δ D := ⟨_, c⟩
  rw [connectionLabel, dite_eq_left h]
  exact (b.clean_close h.choose_spec).toMulticurve.label_isotopicWithin
    (h.choose_spec.slide c b.bicoloring.toReturnSystem M)

lemma ColoredReturns.connectionLabel_zero : b.connectionLabel 0 = nonperipheralPart 3 lab :=
  (connectionLabel_eq b.fixed).trans b.initialLabel

structure CleanPeripherals (b : ColoredReturns M lab) (g h : Set ℂ) :
    Prop extends DisjointPeripherals b g h where
  redCurves : EssentialMulticurve 3 g
  blueCurves : EssentialMulticurve 3 h

structure Represents (γ : Set ℂ) (i : MulticurveLabel 3) : Prop where
  clean : EssentialMulticurve 3 γ
  label_eq : label 3 γ = i.multiplicities

private lemma tag_exists {γ : Set ℂ} (c : EssentialMulticurve 3 γ)
    (q : EvenAtPunctures 3 (label 3 γ)) :
    ∃ i, Represents γ i :=
  ⟨⟨_, c.toMulticurve.compatibleClasses oneToThree_three, q⟩, c, rfl⟩

variable {p : Braid b} {g h : Set ℂ}

def BothRepresented (p : Braid b) (g h : Set ℂ) : Prop :=
  (∃ i, Represents (p.redCurves ∪ g) i) ∧
  (∃ j, Represents (p.blueCurves ∪ h) j)

lemma CleanPeripherals.bothRepresented (d : CleanPeripherals b g h)
    (r : EvenAtPunctures 3 (label 3 p.redCurves + label 3 g))
    (s : EvenAtPunctures 3 (label 3 p.blueCurves + label 3 h)) :
    BothRepresented p g h := by
  constructor
  · have sep := d.apart.symm.mono p.redCurves_sub subset_union_left
    exact tag_exists (p.redCurves_clean.union d.redCurves sep)
      (by rwa [p.redCurves_clean.toMulticurve.label_union d.redCurves.toMulticurve sep])
  · have sep := d.apart.symm.mono p.blueCurves_sub subset_union_right
    exact tag_exists (p.blueCurves_clean.union d.blueCurves sep)
      (by rwa [p.blueCurves_clean.toMulticurve.label_union d.blueCurves.toMulticurve sep])

def ColoredReturns.totalLabel (b : ColoredReturns M lab) (Δ : ℝ) (g h : Set ℂ) :=
  b.connectionLabel Δ + (label 3 g + label 3 h)

namespace Braid.CrossingCharts

lemma halfIntersections_lt (d : CleanPeripherals b g h) {deck : p.CrossingCharts} {r diem j q θ}
    (f : deck.IsResolution g h q r diem j θ) (good : deck.SeparatedBoxes r)
    (sw : ∃ i, j i ≠ smoothingIndex q)
    (t : MulticurveLabel 3) (le : t.multiplicities ≤ label 3 θ) :
    halfIntersections M t < minIntersections 3 M.centralClass lab / 2 := by
  obtain ⟨s, m, F, iff, _fin, lt, lift⟩ := exists_smaller_slice d.toDisjointPeripherals f good sw
  have n := (M.minIntersections_le_section (Ioo_subset_Ioo (by norm_num) (by norm_num) m) f.planar
    (fun y hy =>
      let ⟨a, sm, e, stay⟩ := lift y ((iff y).mp hy)
      ⟨spin ∘ a, e, (smoothAt_of_global (A := R) (B := R) (f := a) sm.contMDiff s).wrap, stay⟩)).2
  rw [show {y | M.centralAnnulus (y,s) ∈ θ} = F from Set.ext iff] at n
  have less :=
    (minIntersections_mono oneToThree_three M.centralClass_essentialClass
        (f.planar.compatibleClasses oneToThree_three) le).trans_lt
    (n.trans_lt lt)
  have card := cutAngles_card (b.bicoloring.toReturnSystem.returns true)
  change (Checkerboard.endpoints b.arcs true).ncard = _ at card
  rw [b.tips, b.count] at card
  rw [b.count] at less
  unfold halfIntersections; omega

lemma label_of_preservation (d : CleanPeripherals b g h) {deck : p.CrossingCharts} {r diem j q θ}
    (f : deck.IsResolution g h q r diem j θ) (good : deck.SeparatedBoxes r)
    (all : ∀ i, j i = smoothingIndex q) :
    EssentialMulticurve 3 θ ∧ label 3 θ = b.totalLabel p.displacement g h := by
  have clean := d.redCurves.union d.blueCurves d.disj
  obtain ⟨C, c, rfl⟩ := connection_of_preservation d.toDisjointPeripherals clean.sub f good all
  have sep := d.apart.symm.mono_left (b.close_sub C)
  refine ⟨(b.clean_close c).union clean sep, ?_⟩
  rw [(b.clean_close c).toMulticurve.label_union clean.toMulticurve sep,
    d.redCurves.toMulticurve.label_union d.blueCurves.toMulticurve d.disj, ColoredReturns.totalLabel, ColoredReturns.connectionLabel_eq c]

end Braid.CrossingCharts

section
open Skein.EnhancedSewing AnnularWords
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {rail : CylinderOps} {L : PageSummands H R 3}

lemma Braid.resolve (P : ResolutionData 3 L.page rail MulticurveLabel.multiplicities)
    (d : CleanPeripherals b g h)
    {A : ℤ} (a : 0 < A) (f : p.SpeedGap A)
    {q : Bool} {u v : MulticurveLabel 3}
    (lo : Represents (pick q (p.blueCurves ∪ h) (p.redCurves ∪ g)) u)
    (hi : Represents (pick q (p.redCurves ∪ g) (p.blueCurves ∪ h)) v) :
    ∃ t : MulticurveLabel 3, t.multiplicities = b.totalLabel p.displacement g h ∧
      ∃ w : ℤ, A ≤ 2*w ∧
      ∃ x, L.page.category.GeneratedInDegrees L.top (fun k _ => halfIntersections M k <
          minIntersections 3 M.centralClass lab / 2) x ∧
        if q then
          L.page.category.FormsTriangle (L.page.hull.shift (writheShift w) (generator H R t))
            (stack H R rail u v) x
        else
          L.page.category.FormsTriangle x (stack H R rail u v) (L.page.hull.shift (writheShift (-w))
              (generator H R t)) := by
  obtain ⟨deck⟩ := p.crossingCharts_exists (by exact_mod_cast a.le) f
  have := deck.finite
  have lower := deck.crossingFamily.count_le_card 0 ⟨0, b.blueCount_pos⟩ A.toNat
    (by rw [←Int.cast_natCast, Int.toNat_of_nonneg a.le]; exact f _ _)
  have : Nonempty p.crossings := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨t, h, w, r, x, cost, tri⟩ := P.through_triangle
    (rich := (· = b.totalLabel p.displacement g h))
    (cheap := (halfIntersections M · < minIntersections 3 M.centralClass lab / 2))
    lo.clean hi.clean lo.label_eq hi.label_eq (deck.orientedCrossings d.toDisjointPeripherals q) (by
      filter_upwards [deck.eventually_separated] with r good _ _ _ face
      exact ⟨Braid.CrossingCharts.label_of_preservation d face good, Braid.CrossingCharts.halfIntersections_lt d face good⟩)
  exact ⟨t, h, w, by omega, x, cost, tri⟩

end

private abbrev CuffParity := Fin 3 → Fin 2

private def rays (M : PageCharts) (s : CuffParity) (i : Bool × Bool) : ℕ :=
  match M.endEquiv i with
  | none => 0
  | some j => s j

private def peripheralCorrection (M : PageCharts) (s : CuffParity) : ClassMultiplicity :=
  M.peripheralMultiplicity (rays M s)

private lemma shade_peripheralCorrection (s) (i : Fin 3) :
    classParity 3 (peripheralCorrection M s) i.val = (s i).val := by
  simp [peripheralCorrection, M.classParity_peripheralMultiplicity, rays]

private lemma exists_parityCorrection (M : PageCharts) (a : ClassMultiplicity) :
    ∃ s, EvenAtPunctures 3 (a + peripheralCorrection M s) := by
  refine ⟨fun i => if classParity 3 a i.val = 0 then 0 else 1, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [classParity_add, shade_peripheralCorrection]
  generalize classParity 3 a i.val = x
  fin_cases x <;> decide

private lemma rests_of_oppositeBounds (M : PageCharts) (i j : MulticurveLabel 3) (s t : CuffParity)
    (e : j.multiplicities = i.multiplicities + peripheralCorrection M s +
        peripheralCorrection M t) :
    i.Below j := by
  have : s = t := by
    funext k
    have r := j.vanishes_at_punctures _ (cast_hole k)
    rw [e, classParity_add, classParity_add, shade_peripheralCorrection, shade_peripheralCorrection,
        i.vanishes_at_punctures _ (cast_hole k)] at r
    generalize s k = x at r ⊢
    generalize t k = y at r ⊢
    revert r
    fin_cases x <;> fin_cases y <;> decide
  subst t
  constructor
  · intro k; rw [e]; simp only [Finsupp.add_apply]; omega
  · intro k; rw [e]; simp only [Finsupp.add_apply, Nat.ModEq]; omega

private lemma exists_unbounded_speedGap (b : ColoredReturns M lab) :
    ∃ s t : CuffParity, ∃ᶠ A : ℤ in atTop, ∃ p : Braid b, p.displacement = 0 ∧ p.SpeedGap A ∧
      EvenAtPunctures 3 (label 3 p.redCurves + peripheralCorrection M s) ∧
      EvenAtPunctures 3 (label 3 p.blueCurves + (peripheralPart 3 lab +
            peripheralCorrection M t)) := by
  simp only [←frequently_exists]
  apply Eventually.frequently
  apply Eventually.of_forall
  intro A
  obtain ⟨p, d, f⟩ := Braid.exists_oppositeMotion b A
  obtain ⟨s, r⟩ := exists_parityCorrection M (label 3 p.redCurves)
  obtain ⟨t, c⟩ := exists_parityCorrection M (label 3 p.blueCurves + peripheralPart 3 lab)
  exact ⟨s, t, p, d, f, r, by rwa [← add_assoc]⟩

private lemma exists_disjointTrimming (M : PageCharts) (m : Bool × Bool → ℕ)
    {K} (c : IsCompact K) (sub : K ⊆ puncturedPlane 3) :
    ∃ g, EssentialMulticurve 3 g ∧ label 3 g = M.peripheralMultiplicity m ∧ Disjoint g K := by
  obtain ⟨_, h, safe⟩ := M.peripheralCircles_avoid c sub
  obtain ⟨D, small, fin, count, -⟩ := separate_points m (Ioc_infinite h.1)
  obtain ⟨u, v⟩ := M.label_peripheralCircles
    (fun i _ x => ⟨(small i x).1, (small i x).2.trans_lt h.2⟩) fin count
  exact ⟨_, u, v, (safe _ small).symm⟩

private lemma exists_cleanPeripherals {φ} (F : PageMap 3 3 φ) {i : MulticurveLabel 3}
    (b : ColoredReturns M i.multiplicities) (s t : CuffParity) :
    ∃ g h, label 3 g = peripheralCorrection M s ∧ label 3 h = peripheralPart 3 i.multiplicities +
      peripheralCorrection M t ∧
      CleanPeripherals b g h ∧ CleanPeripherals b (φ '' g) h := by
  obtain ⟨h, ch, lh, sh⟩ :=
    exists_disjointTrimming M ((fun j => i.multiplicities (M.endClass j)) + rays M t)
    b.returnRegion_compact b.returnRegion_sub
  rw [M.peripheralMultiplicity_add, ←M.peripheralPart_eq i.genuine] at lh
  have c := b.returnRegion_compact.union ch.compact
  have sub := union_subset b.returnRegion_sub ch.sub
  obtain ⟨g, cg, lg, sep⟩ := exists_disjointTrimming M (rays M s)
    (c.union (c.image_of_continuousOn (fun _ x => (F.symm.localDiffeoAt _ (sub x)).continuous.continuousWithinAt)))
    (union_subset sub (F.symm.maps.mono_left sub).image_subset)
  have dress (r) (clean : EssentialMulticurve 3 r) (safe : Disjoint r (b.returnRegion ∪ h)) :
      CleanPeripherals b r h :=
    ⟨⟨disjoint_union_left.mpr ⟨safe.mono_right subset_union_left, sh⟩,
      safe.mono_right subset_union_right⟩, clean, ch⟩
  refine ⟨g, h, lg, lh, dress g cg (sep.mono_right subset_union_left),
    dress _ (F.essentialMulticurve cg) (disjoint_left.mpr ?_)⟩
  rintro _ ⟨x, xg, rfl⟩ y
  exact disjoint_left.mp sep xg (.inr ⟨_, y, F.left (cg.sub xg)⟩)

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3} {i : MulticurveLabel 3}

lemma exists_peripheralWitnesses (S : PageSuspension k W)
    (b : ColoredReturns S.M i.multiplicities) :
    ∃ g h, CleanPeripherals b g h ∧ CleanPeripherals b (S.turn '' g) h ∧
      (∀ j : MulticurveLabel 3, j.multiplicities = b.totalLabel 0 g h → i.Below j) ∧
      ∃ᶠ A : ℤ in atTop, ∃ p : Braid b, p.displacement = 0 ∧ p.SpeedGap A ∧
        BothRepresented p g h ∧ BothRepresented (p.shear k) (S.turn '' g) h := by
  have F : PageMap 3 3 S.turn := ⟨fun _ x => (S.turn_pos x).regular, S.bij⟩
  obtain ⟨s, t, freq⟩ := exists_unbounded_speedGap b
  obtain ⟨g, h, lg, lh, d, c⟩ := exists_cleanPeripherals F b s t
  refine ⟨g, h, d, c, ?_, freq.mono ?_⟩
  · intro j e
    apply rests_of_oppositeBounds S.M i j s t
    rw [e, ColoredReturns.totalLabel, b.connectionLabel_zero, lg, lh]
    rw [add_left_comm _ (peripheralPart ..), ←add_assoc, nonperipheralPart_peripheralPart,
        add_assoc]
  · rintro A ⟨p, r, f, q, u⟩
    have ready : BothRepresented p g h := d.bothRepresented (by rwa [lg]) (by rwa [lh])
    refine ⟨p, r, f, ready, ?_, ready.2⟩
    obtain ⟨j, m⟩ := ready.1
    rw [p.shear_redCurves, ←image_union]
    exact tag_exists (F.essentialMulticurve m.clean) (F.evenAtPunctures m.clean.toMulticurve
        (m.label_eq.symm ▸ j.vanishes_at_punctures))

private lemma exists_common_index {P : MulticurveLabel 3 → ℤ → Prop} (y : ClassMultiplicity)
    (h : ∀ m, ∃ j, j.multiplicities = y ∧ P j m) : ∃ j, ∀ m, P j m := by
  obtain ⟨j, r, -⟩ := h 0
  refine ⟨j, fun m => ?_⟩
  obtain ⟨j', e, p⟩ := h m
  exact MulticurveLabel.ext (e.trans r.symm) ▸ p

open Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {L : PageSummands H R 3} {W' : Manifold.Collars.CollaredPiece 2}

def CyclicSlide (S : PageSuspension k W'.inside)
    (C : PageBounds W' L.page) (rail : CylinderOps) : Prop :=
  ∀ {γ η : Set ℂ} {u v y : MulticurveLabel 3}, Represents γ u → Represents η v →
    Represents (S.turn '' η) y →
    SupportDominated (C.stackedPage rail u v) (C.stackedPage rail y u)

theorem twisted_commutation (S : PageSuspension k W'.inside) (pos : S.M.NormalPosition)
    (C : PageBounds W' L.page) (num : C.num = halfIntersections S.M)
    {rail : CylinderOps}
    (P : ResolutionData 3 L.page rail MulticurveLabel.multiplicities)
    (cycle : CyclicSlide S C rail) :
    C.CheckerReduction rail := by
  intro i wide
  rw [num] at wide
  obtain ⟨b⟩ := coloredReturns_exists pos (MulticurveLabel.genuine i) (by unfold halfIntersections at wide; omega)
  obtain ⟨g, h, d, f, r, freq⟩ := exists_peripheralWitnesses S b
  apply exists_common_index (b.totalLabel (2 * twist k) (S.turn '' g) h)
  intro m
  obtain ⟨A, am, p, zero, v, ⟨⟨_, hi⟩, ⟨_, lo⟩⟩, ⟨_, low⟩, -⟩ :=
    frequently_atTop.mp freq (max m 1)
  have a : 0 < A := by omega
  obtain ⟨i', ei, c, mc, x, s, tri⟩ := Braid.resolve P d a v (q := true) lo hi
  obtain ⟨j, ej, e, me, x', s', tri'⟩ :=
    Braid.resolve P f a (p.shear_speedGap v k) (q := false) low lo
  rw [zero] at ei
  rw [Braid.shear_displacement, zero, zero_add] at ej
  rw [p.shear_redCurves, ←image_union] at low
  refine ⟨j, ej, c, e, i', _, _, _, _, x,
      x', by omega, tri, tri', L.retract (r i' ei), cycle lo hi low, ?_, ?_⟩
  · rw [PageBounds.GeneratedBelow, num]; exact s
  · rw [PageBounds.GeneratedBelow, num]; exact s'

end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere

/-! ## Cycling the placed stack -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.Checkerboard
open Set Function
open Manifold.Gluing Manifold.Cutting
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve PageFibration PageResolution

section
variable {M N : OpenManifold 3}

structure Traces (a : Ribbon M) (C : Set (ℝ → M.X)) : Prop where
  support : a.s = (· 0) '' C
  smoothAt : ∀ c ∈ C, SmoothAt R M c 0
  speed : ∀ c ∈ C, a.v (c 0) = derivAt R M c 0 (1 : ℝ)

namespace Traces

variable {a b : Ribbon M} {C D : Set (ℝ → M.X)}

lemma center (h : Traces a C) {c} (m : c ∈ C) : c 0 ∈ a.s :=
  h.support.symm ▸ mem_image_of_mem _ m

lemma eq (h : Traces a C) (k : Traces b C) : a = b := by
  refine Ribbon.ext (h.support.trans k.support.symm) ?_
  rw [h.support]
  rintro _ ⟨c, m, rfl⟩
  exact (h.speed _ m).trans (k.speed _ m).symm

lemma union [T2Space M.X] (h : Traces a C) (k : Traces b D) (d) :
    Traces (a.union b d) (C ∪ D) := by
  refine ⟨?_, fun _ m => m.elim (h.smoothAt _) (k.smoothAt _), ?_⟩
  · rw [image_union, ←h.support, ←k.support]; rfl
  · rintro c (m|m)
    · rw [Ribbon.union_left _ (h.center m), h.speed _ m]
    · rw [Ribbon.union_right _ (k.center m), k.speed _ m]

lemma map (h : Traces a C) [T2Space N.X] (f : M.X → N.X) (i j) :
    Traces (a.map f i j) ((f ∘ ·) '' C) := by
  constructor
  · rw [Ribbon.map_s, h.support, image_image, image_image]; rfl
  · rintro _ ⟨c, m, rfl⟩
    exact (i _ (h.center m)).smoothAt.comp (h.smoothAt _ m)
  · rintro _ ⟨c, m, rfl⟩
    rw [(i _ (h.center m)).smoothAt.d_comp (h.smoothAt _ m)]
    have := Ribbon.map_v (i := i) (j := j) (h.center m)
    rw [h.speed _ m] at this
    exact this

end Traces
end

private def verticalPaths (γ : Set ℂ) (z : ℝ) :=
  (fun x (y : ℝ) => (x, y+z)) '' γ

variable {γ η : Set ℂ}
local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
local instance : T2Space (ComplexPlane.prod R).X := inferInstanceAs (T2Space (ℂ × ℝ))

private lemma layer (h : Multicurve 3 γ) (z) :
    Traces ((contours h).layer z) (verticalPaths γ z) := by
  have s : SmoothAt R R (fun y : ℝ => y + z) 0 := smoothAt_id.add (smoothAt_const _)
  constructor
  · change γ ×ˢ {z} = _
    ext ⟨x, y⟩
    simp [verticalPaths]
    exact fun _ => eq_comm
  · rintro _ ⟨x, m, rfl⟩
    exact (smoothAt_const _).pair s
  · rintro _ ⟨x, m, rfl⟩
    simp only [zero_add]
    erw [(contours h).layer_v z (x := (x, z)) ⟨m, rfl⟩,
        (smoothAt_const (B := ComplexPlane) x).d_pair s, d_const, d_self]
    simp
    rfl

open Manifold.Gluing.Rounding
open Manifold.TangentOrientation

private def collarHeight (z : ℝ) : ℝ := (bandEquiv.symm z).val / 4

private lemma pos_collarHeight :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation collarHeight :=
  (positive_WIDE_symm.comp Manifold.Orientation.positive_band_val).comp
    (Manifold.Orientation.positive_real (f := fun t => t/4) (by fun_prop) (by simp))

private lemma bound_collarHeight (z : ℝ) : collarHeight z ∈ Ioo (-(1/4)) (1/4) := by
  have ⟨a, b⟩ := (bandEquiv.symm z).property
  unfold collarHeight
  constructor <;> linarith

private lemma mono_collarHeight : StrictMono collarHeight := by
  intro a b h
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact div_lt_div_of_pos_right (Real.arctan_strictMono h) (by positivity)

variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3} (S : PageSuspension k W)

def framingPaths (γ : Set ℂ) (u z : ℝ) : Set (ℝ → W.X) :=
  (fun x y => S.f (x, collarHeight (y+z) + u)) '' γ

def stack (h : Multicurve 3 γ) (r : Multicurve 3 η) :=
  ((diagramChart 3).link _ (stackedLayers_in h r)).place S.emb

lemma traces_stack (h : Multicurve 3 γ) (r : Multicurve 3 η) :
    Traces (Checkerboard.stack S h r) (framingPaths S γ 0 (-1) ∪ framingPaths S η 0 1) := by
  have eq {γ : Set ℂ} (h : Multicurve 3 γ) (z) :
      framingPaths S γ 0 z = (S.emb.f ∘ ·) '' (((diagramChart 3).f ∘ ·) '' (verticalPaths γ z)) := by
    rw [verticalPaths, image_image, image_image, framingPaths]
    apply image_congr
    intro x m
    funext y
    simp only [comp_apply, diagramChart_apply (h.sub m), add_zero]
    rfl
  rw [eq h, eq r, ←image_union, ←image_union]
  unfold Checkerboard.stack Ribbon.place Diagram.RegionEmbedding.link stackedLayers
  apply Traces.map
  apply Traces.map
  exact Traces.union (layer h _) (layer r _) _

private lemma framed_isotopy (h : Multicurve 3 γ) (u z : ℝ → ℝ)
    (su : ∀ t, SmoothAt R R u t) (sz : ∀ t, SmoothAt R R z t) :
    ∃ a, Ribbon.SmoothFamily R seg a ∧ ∀ t ∈ seg, Traces (a t) (framingPaths S γ (u t) (z t)) := by
  let map := fun p : ℝ × (ℂ × ℝ) => S.f (p.2.1, collarHeight (p.2.2 + z p.1) + u p.1)
  have smooth (t) (_ : t ∈ seg) (x) (hx : x ∈ (line h).s) :
      SmoothAt (R.prod (ComplexPlane.prod R)) W.toOpenManifold map (t, x) := by
    have one := (smoothAt_snd (z := (t, x)) (A := R) (B := ComplexPlane.prod R))
    have pre := (one.comp_smoothMap smoothAt_fst).pair
      ((LocalDiffeoAt.smoothAt (pos_collarHeight.regular _)).comp
        ((one.comp_smoothMap smoothAt_snd).add ((sz t).comp smoothAt_fst))
        |>.add ((su t).comp smoothAt_fst))
    exact pre.comp_smoothMap (LocalDiffeoAt.smoothAt (S.pos (h.sub hx.1) _).regular)
  have slice (t) (_ : t ∈ seg) (x) (hx : x ∈ (line h).s) :
      ImmersionAt (ComplexPlane.prod R) W.toOpenManifold (fun y => map (t, y)) x := by
    have shift (d : ℝ) :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (· + d) :=
      Manifold.Orientation.positive_real (by fun_prop) (by simp)
    exact LocalDiffeoAt.immersionAt
      ((((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.complexOrientation).prod
      (((shift (z t)).comp pos_collarHeight).comp (shift (u t)))).pointwise x).comp
        (S.pos (h.sub hx.1) _)).regular
  have inj (t) (_ : t ∈ seg) : InjOn (fun y => map (t, y)) (line h).s := by
    intro x hx y hy e
    have r : x.2 = y.2 := (show x.2 = 0 from hx.2).trans (show y.2 = 0 from hy.2).symm
    exact Prod.ext (S.inj (h.sub hx.1) (h.sub hy.1) (by simp [r]) e).1 r
  obtain ⟨a, q, e⟩ := (Ribbon.smoothFamily_const (P := R) compact_seg (line h)).map
    (N := W.toOpenManifold) (f := map) smooth slice inj
  refine ⟨a, q, fun t m => ?_⟩
  rw [e t m]
  have traces : Traces (line h) (verticalPaths γ 0) := layer h 0
  convert traces.map (fun y => map (t, y)) (slice t m) (inj t m) using 1
  simp [framingPaths, verticalPaths, image_image, comp_def, map]

private def normalizedHeight (t : ℝ) := 2*t-1

private lemma height_gap (t) (ht : t ∈ seg) :
    collarHeight (-normalizedHeight t) + t - collarHeight (normalizedHeight t) ∈ Ioo (0 : ℝ) 1 := by
  have ⟨a, b⟩ := bound_collarHeight (normalizedHeight t)
  have ⟨c, d⟩ := bound_collarHeight (-normalizedHeight t)
  rcases lt_trichotomy t (1/2) with l|e|r
  · have := mono_collarHeight (show normalizedHeight t < -normalizedHeight t by unfold normalizedHeight; linarith)
    constructor <;> linarith [ht.1]
  · subst t
    unfold normalizedHeight; constructor <;> norm_num
  have := mono_collarHeight (show -normalizedHeight t < normalizedHeight t by unfold normalizedHeight; linarith)
  constructor <;> linarith [ht.2]

lemma cyclic_isotopy (h : Multicurve 3 γ) (r : Multicurve 3 η) (s : Multicurve 3 (S.turn '' η)) :
    Ribbon.Isotopic (Checkerboard.stack S h r) (Checkerboard.stack S s h) := by
  have sm (t) : SmoothAt R R normalizedHeight t :=
    ((smoothAt_const _).mul smoothAt_id).sub (smoothAt_const _)
  obtain ⟨a, u, f⟩ :=
    framed_isotopy S h (fun _ => 0) normalizedHeight (fun _ => smoothAt_const _) sm
  obtain ⟨b, v, g⟩ :=
    framed_isotopy S r id (-normalizedHeight) (fun _ => smoothAt_id) (fun t => (sm t).neg)
  have sep (t) (m : t ∈ seg) : Disjoint (a t).s (b t).s := by
    rw [(f t m).support, (g t m).support, disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
    dsimp at e
    simp only [add_zero, zero_add] at e
    obtain ⟨l, w⟩ := height_gap t m
    exact (sub_pos.mp l).ne' (S.inj (r.sub hy) (h.sub hx)
      (by rwa [abs_of_pos l]) e).2
  obtain ⟨c, w, k⟩ := Ribbon.smoothFamily_union u v sep
  have traces (t) (m : t ∈ seg) :
      Traces (c t) (framingPaths S γ 0 (normalizedHeight t) ∪ framingPaths S η t (-normalizedHeight t)) := by
    rw [k t m]
    exact (f t m).union (g t m) _
  have turn (z) : framingPaths S η 1 z = framingPaths S (S.turn '' η) 0 z := by
    rw [framingPaths, framingPaths, image_image]
    apply image_congr
    intro x hx; funext y; simp [S.shift (r.sub hx)]
  refine ⟨c, ?_, ?_, w⟩
  · apply Traces.eq _ (traces_stack S h r)
    simpa [normalizedHeight] using traces 0 seg_zero
  · apply Traces.eq _ (traces_stack S s h)
    rw [union_comm, ←turn]
    convert traces 1 seg_one using 1
    norm_num [normalizedHeight]

open Skein.PhasedTangle hiding Fiber LocalPhases
open Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap Annulus.MixedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {D : PhasedCategories}
  {M : Manifold.Collars.CollaredPiece 2} {F : Skein.TangleOperad.PerfectAction H D}
  {g : MixedEvaluation F.action} (P : F.action.OperadLaws)
include P

lemma cyclic_equivalence
    {x : PhasedTangle (nil .lifted M)} {y : perfectCategory H D M}
    {a : Ribbon (Inner M)} {j : ℤ}
    (free : AnnularWords.WritheCorrection.HasPhaseLift M)
    (m : obj H D x ∈ g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0 a j)
    (n : y ∈ g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0 a j) :
    SupportDominated (obj H D x) y := by
  obtain ⟨op, v, like⟩ := g.normalizedValues_unique_like (g.no_halves free) m n
  let i := Skein.TangleOperad.Color.empty .lifted M
  let z := basedTangle (nil .lifted M) (op.insert (fun _ => decoratedTangle x))
  have l : (perfectCategory H D M).Isomorphic (F.action.one i i op (obj H D x)) (obj H D z) :=
    P.compatible_objects (fun _ => i) i op (fun _ => decoratedTangle x)
  have e : z.tangle = x.tangle := by
    have eq := op.pull_insertRaw (fun _ => (decoratedTangle x).tangle) ()
    rw [show (op.placements ()).f = id from v, pullFrame_id, ← op.underlying_insert
        (fun _ => decoratedTangle x)] at eq
    exact tangle_ext eq
  intro p w
  exact subset_of_eq ((w.phase x z e.symm).trans (w.isomorphic (l.symm.trans like)))

variable {rail : CylinderOps} (T : PageEvaluations F g 3 rail)
include T

variable {L : PageSummands H D 3} {u v : MulticurveLabel 3}

lemma mem_stackEvaluation (S : PageSuspension k M.inside)
    (C : PageBounds M L.page) (emb : C.emb = S.emb)
    (lo : Represents γ u) (hi : Represents η v) :
    C.stackedPage rail u v ∈ g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0
      (Checkerboard.stack S lo.clean.toMulticurve hi.clean.toMulticurve) 0 := by
  have m := T.evaluation_stack lo.clean hi.clean u v lo.label_eq hi.label_eq
  rw [evaluateDiagram_eq F g (stackedLayers_in ..)] at m
  obtain ⟨e, d⟩ := D.emptyBoundaryOps.unary_supported .lifted (slab 3) M C.emb
  have p := g.normalizedValues_uno_put P _ d
    (x := (AnnularWords.stackingOperation rail (page 3) .lifted).obj (generatorWire u) (generatorWire v)) m
  rw [e] at p
  unfold Checkerboard.stack
  rw [←emb]
  exact p

theorem commutation_of_slide (S : PageSuspension k M.inside)
    (pos : S.M.NormalPosition)
    (C : PageBounds M L.page) (emb : C.emb = S.emb)
    (num : C.num = halfIntersections S.M) :
    C.CheckerReduction rail := by
  apply twisted_commutation S pos C num (T.resolveStack L)
  intro _ _ _ _ _ lo hi new
  have m := mem_stackEvaluation P T S C emb lo hi
  rw [g.move _ _ (cyclic_isotopy S _ _ new.clean.toMulticurve)] at m
  exact cyclic_equivalence P C.noHalves m (mem_stackEvaluation P T S C emb new lo)

end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Decomposition.Western PageCharts.Coordinates Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap PageResolution
  Manifold.PlanarMulticurve

theorem highland {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
    {F : Skein.TangleOperad.PerfectAction H R}
    (p : DiagramData F) (L : PageSummands H R 3) (b : CylinderOps)
    {r : CorridorWidth} (d : OrientedTransport r) (c : Bool)
    (C : PageBounds (filledPage c).toCollaredPiece L.page)
    (emb : C.emb = thickening d c)
    (num : C.num = fun t => nodeCrossingPairs d c (MulticurveLabel.multiplicities t)) :
    C.CheckerReduction b :=
  commutation_of_slide (M := (filledPage c).toCollaredPiece) (L := L) p.operations
    (p.pageEvaluations oneToThree_three b) (pageModel d c)
    ((pageModel d c).M.normalPosition) C emb num

end Western.Checkerboard

namespace Western
open Decomposition.Western

theorem checkerboard_resolution :
    ∀ k, (pageCharts k).CheckerReduction Excision.bandAdjunctions.cylinderOps := by
  intro k
  cases k
  · exact Checkerboard.highland Annulus.ParallelCores.diagrams Pages.Checkerboard.fourCuffPage
      Excision.bandAdjunctions.cylinderOps
      presentation.orientedTransport false (pageCharts .B) rfl rfl
  · exact Checkerboard.highland Annulus.ParallelCores.diagrams Pages.Checkerboard.fourCuffPage
      Excision.bandAdjunctions.cylinderOps
      presentation.orientedTransport true (pageCharts .C) rfl rfl

end Western

end

end OAI.Geometry.ExoticSphere
