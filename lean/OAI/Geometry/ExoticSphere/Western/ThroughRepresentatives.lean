import OAI.Geometry.ExoticSphere.Western.PageWrithe
import OAI.Geometry.ExoticSphere.Western.ReturnWinding
import OAI.Geometry.ExoticSphere.Western.SwitchCubes

/-!
The two-intersection representatives consist of returning arcs on both sides and disjoint peripheral
components.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.ThroughLinks.ReturnArc
open PageFibration PageFibration.PuncturedDisk
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

def ends (k : Bool) : Set Circle := {1, spin (endpoint k)}

def selectedHole (k : Bool) (n : ℕ) : Bool :=
  if k then decide (n % 2 = 1) else true

def selectedCuff (k : Bool) (E : Offsets) :=
  selectedHole k (E.D (true, false)).ncard

structure ArcSystem (M : Manifold.PlanarMulticurve.PageCharts) (k : Bool) where
  /-- The crossing part of the system. -/
  throughCurve : Set ℂ
  clean : EssentialMulticurve 3 throughCurve
  axial : M.Axial throughCurve (Icc (-1 : ℝ) 1) (ends k)
  param : Bool → ℝ → ℂ
  arc : ∀ b, ParametrizedReturn k b (param b)
  returns : ∀ b, SeparatesPoles (PageCharts.radius b) (param b '' seg)
  clip : ∀ b, M.cutCurve throughCurve b = param b '' seg
  peripherals : Offsets
  cleanExtras : EssentialMulticurve 3 (peripherals.page M)
  sep : Disjoint throughCurve (peripherals.page M)
  avoidsHoles : ∀ b j, ∀ t ∈ seg, peripherals.δ ≤ dist ((part k b).baseMap (param b t)) ((part k b).hole j)
  profile : PrescribedWinding k (selectedCuff k peripherals) (param true)

namespace ArcSystem
variable {M : Manifold.PlanarMulticurve.PageCharts} {k : Bool} (s : ArcSystem M k)

def page := s.throughCurve ∪ s.peripherals.page M

lemma page_clean : EssentialMulticurve 3 s.page := s.clean.union s.cleanExtras s.sep

lemma page_axial : M.Axial s.page (Icc (-1 : ℝ) 1) (ends k) := by
  intro t h y
  rw [ArcSystem.page, mem_union, s.axial _ h]
  refine or_iff_left ?_
  intro m
  exact s.peripherals.page_far M m (by rw [M.centralAnnulus_height _ (small_big h)]; exact small_big h)

private lemma space {f : Bool → ℝ → ℂ} (a : ∀ b, ParametrizedReturn k b (f b)) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ b j, ∀ t ∈ seg,
      d ≤ dist ((part k b).baseMap (f b t)) ((part k b).hole j) := by
  refine eventually_all.mpr fun b => eventually_all.mpr fun j => ?_
  let g t := dist ((part k b).baseMap (f b t)) ((part k b).hole j)
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMinOn (f := g)
    ⟨_, seg_zero⟩ ((continuous_id.dist (continuous_const (y := (part k b).hole j))).comp_continuousOn
      (show ContinuousOn (fun t => (part k b).baseMap (f b t)) seg from
      (a b).reed.embeddedArc.ct))
  have p : 0 < g t := dist_pos.mpr
    ((((part k b).disk_iff).mp (baseMap_disk ((a b).regular ht))).2 j)
  filter_upwards [Ioc_mem_nhdsGT p] with d hd x hx
  exact hd.2.trans (h hx)

lemma realize [BoundaryClassification] (pos : M.NormalPosition) {a : ClassMultiplicity}
    (g : CompatibleClasses 3 a)
    (k : Bool) (h : minIntersections 3 M.centralClass a / 2 = 1) :
    ∃ s : ArcSystem M k, label 3 s.page = a := by
  let m i := a (M.endClass i)
  obtain ⟨q, Q, r⟩ := return_Q k (selectedHole k (m (true, false)))
    (by intro e; rw [selectedHole, ite_eq_right (by simp [e])])
  obtain ⟨γ, F, c, l, fin, N, x, H, y⟩ := pos g (by omega) r
  have eq : minIntersections 3 M.centralClass a = 2 := by
    have := cutAngles_card (H true).1
    rw [M.cutAngles_cutCurve x, N] at this
    omega
  have one b := cutAngles_single (H b).1 (by rw [M.cutAngles_cutCurve x, N, eq])
  have cq : M.cutCurve γ true = q '' seg := (mem_singleton_iff.mp
    ((one true).2.subset y)).symm
  have ends : F = ReturnArc.ends k :=
    Set.ext fun z => ((H true).2 z).symm.trans (by rw [cq]; exact Q.footprint z)
  subst F
  obtain ⟨p, P, cp⟩ := parametrizedReturn_P k (one false).1
    (((H false).2 _).mpr (.inr rfl)) (((H false).2 _).mpr (.inl rfl))
  let f : Bool → ℝ → ℂ := fun
    | false => p
    | true => q
  have A : ∀ b, ParametrizedReturn k b (f b) := by rintro (_|_); exact P; exact Q.toParametrizedReturn

  have C : ∀ b, M.cutCurve γ b = f b '' seg := by rintro (_|_); exact cp.symm; exact cq
  obtain ⟨ε, he, disj⟩ := M.peripheralCircles_avoid c.compact c.sub
  obtain ⟨d, room, hd⟩ := ((space A).and
    (show ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioc 0 ε from Ioc_mem_nhdsGT he.1)).exists
  obtain ⟨E, rfl, card⟩ :=
    Offsets.exists_with_counts m (show d ∈ Ioc (0 : ℝ) 1 from ⟨hd.1, hd.2.trans he.2.le⟩)
  obtain ⟨clean, t⟩ := M.peripheralCircles_peripheralPart g E.trim E.finite card
  have sep : Disjoint γ (M.peripheralCircles E.D) := disj _ fun i y hy =>
    ⟨(E.small i hy).1, (E.small i hy).2.le.trans (by linarith [hd.1, hd.2])⟩
  let s : ArcSystem M k := ⟨γ,c,x,f,A,fun b => by rw [← C]; exact (one b).1,
    C,E,clean,sep,room,by rw [selectedCuff,card]; exact Q⟩
  exact ⟨s, (c.label_union clean.toMulticurve sep).trans
      (by rw [t, l, nonperipheralPart_peripheralPart])⟩

end ArcSystem

open PageCharts
variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W}

def verticalFraming (k : Bool) : Cutoff where
  c := (rightModel k).coverDegree
  bounds := coverDegree_bounds _
  q := taper
  smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
  mem := taper_seg
  left := fun _ h => taper_low (by linarith)
  right := fun _ h => taper_high (by linarith)

lemma multiplicity_Q (k) : (rightModel k).coverDegree = (multiplicity k : ℝ) := by
  cases k <;> norm_num [multiplicity, rightModel, PuncturedDisk.coverDegree]

lemma collarFraming_formula (k p) :
    collarFraming k p =
      (((verticalFraming k).rate p.2 • angularVelocity p.1.1,
            (verticalFraming k).rotationRate k p.2 • angularVelocity p.1.2), 0) := by
  unfold collarFraming mix axis ThroughLinks.vertical

  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change (1 - taper p.2) • angularVelocity _ + taper p.2 •
      ((multiplicity k : ℝ) • angularVelocity _) =
      (1 + ((rightModel k).coverDegree - 1) * taper p.2) • angularVelocity _
    rw [smul_smul, ← add_smul, multiplicity_Q]
    congr 1; ring
  · change (1 - taper p.2) • 0 + taper p.2 • angularVelocity p.1.2 =
      (twist k * (rightModel k).coverDegree * taper p.2) • angularVelocity _
    rw [smul_zero, zero_add, coverDegree_Q, one_mul]
  · change (1 - taper p.2) • (0 : ℝ) + taper p.2 • 0 = 0
    rw [smul_zero, smul_zero, zero_add]

variable (S : SectionCharts Z k)

lemma pageFrame_node (y) {t} (h : t ∈ Icc (-1 : ℝ) 1) :
    S.sectionNormal (verticalFraming k) (S.M.centralAnnulus (y, t)) =
      derivAt node W.toOpenManifold Z.seamChart ((1, y), t) (collarFraming k ((1, y), t)) := by
  rw [collarFraming_formula]
  exact S.sectionNormal_seamChart _ _ (small_big h)

lemma verticalStrands_iff (k x y t) :
    ((x, y), t) ∈ verticalStrands k ↔ x = 1 ∧ y ∈ ends k := by
  simp [verticalStrands, p₀, p₁, ends, and_or_left]

lemma narrow {t} (h : t ∈ Icc (-1 : ℝ) 1) : t ∈ seamInterval := seamInterval_of (small_big h)

def throughLink (s : ArcSystem S.M k) : ThroughLink k W where
  chart := Z.seamChart
  positive := fun p h => Z.seamChart_pos p.1 (ReturnArc.narrow h)
  inj := by
    rintro ⟨a, u⟩ m ⟨b, v⟩ n e
    obtain rfl : u = v := (Z.seamChart_h a (ReturnArc.narrow m)).symm.trans
      ((congrArg Z.height e).trans (Z.seamChart_h _ (ReturnArc.narrow n)))
    rw [Z.seamChart_inj (ReturnArc.narrow m) (a₁ := a) (a₂ := b) e]
  link := pageLink S (verticalFraming k) s.page_clean.toMulticurve
  through := by
    rintro ⟨⟨x, y⟩, t⟩ h
    rw [pageLink_node _ _ _ _ _ (small_big h), s.page_axial _ h, verticalStrands_iff]
  frame := by
    rintro ⟨⟨x, y⟩, t⟩ h m
    obtain ⟨rfl, p⟩ := (verticalStrands_iff ..).mp m
    exact (congrArg _ (pagePoint_node S y (small_big h)).symm).trans
      ((pageLink_framing _ _ _ ((s.page_axial _ h _).mpr p)).trans (pageFrame_node S y h))

namespace ArcSystem
variable {M : Manifold.PlanarMulticurve.PageCharts} (s : ArcSystem M k)

def leg (b) := M.map b '' (s.param b '' seg)

lemma leg_eq (b) : s.leg b = M.face b ∩ s.throughCurve := by
  rw [leg, ←s.clip, M.cutCurve_image]

def tail := (s.leg false ∪ s.leg true) ∪ s.peripherals.page M

lemma tail_eq : s.tail = s.page \ M.height ⁻¹' Ioo (-1 : ℝ) 1 := by
  rw [tail, leg_eq, leg_eq, ← union_inter_distrib_right, ArcSystem.page]
  have heart : (M.face false ∪ M.face true) ∩ s.throughCurve =
      s.throughCurve \ M.height ⁻¹' Ioo (-1 : ℝ) 1 := by
    ext x; rw [inter_comm, mem_inter_iff, Set.mem_sdiff]
    apply and_congr_right
    intro m; have h := s.clean.sub m
    rw [mem_union, M.face_p h, M.face_q h, mem_preimage, mem_Ioo, not_and_or, not_lt, not_lt]
  rw [heart, union_sdiff_distrib]

  congr 1
  exact Subset.antisymm
    (fun _ m => ⟨m, fun n => s.peripherals.page_far M m
      (small_big (Ioo_subset_Icc_self n))⟩) sdiff_subset

end ArcSystem

lemma root_core {p} (m : p ∈ Pages.PlanarCurves.puncturedPlane 3) :
    pagePoint S p ∈ Z.seamChart '' core ↔ S.M.height p ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨⟨a, t⟩, h, e⟩
    have s := S.gluedFlow_h (verticalFraming k) m 0
    rw [S.gluedFlow_zero (verticalFraming k) m] at s
    rw [← show Z.height (pagePoint S p) = _ from s, ← e,
      Z.seamChart_h _ (ReturnArc.narrow (Ioo_subset_Icc_self h))]
    exact h
  · intro h
    have t := small_big (Ioo_subset_Icc_self h)
    obtain ⟨y, e⟩ := S.M.centralAnnulus_reach m t
    exact ⟨((1, y), S.M.height p), h, (pagePoint_node S y t).symm.trans (congrArg _ e)⟩

variable {S} {s : ArcSystem S.M k} {L : Ribbon W.toOpenManifold} {angle : NodeCoordinates → Circle}

lemma closure_set (o : SeparatedResolution (throughLink S s) L angle) :
    L.s = pagePoint S '' s.tail ∪ (Z.seamChart '' o.lowerSide.trace ∪
        Z.seamChart '' o.upperSide.trace) := by
  rw [o.set_eq]
  change ((pageLink S (verticalFraming k) _).s \ Z.seamChart '' core) ∪ _ = _
  rw [pageLink_support, ← image_sdiff_preimage]
  congr 2
  ext p
  rw [s.tail_eq, Set.mem_sdiff, Set.mem_sdiff]
  exact and_congr_right fun m => not_congr (root_core S (s.page_clean.sub m))

lemma closure_tail (o : SeparatedResolution (throughLink S s) L angle) :
    ∀ p ∈ s.tail, L.v (pagePoint S p) = S.sectionNormal (verticalFraming k) p := by
  rw [s.tail_eq]
  exact fun _ m =>
    (o.outside _ (mt (root_core S (s.page_clean.sub m.1)).mp m.2)).2.trans (pageLink_framing S _ _ m.1)

end Western.ThroughLinks.ReturnArc

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.ThroughLinks.ReturnArc
open PageFibration PageFibration.PuncturedDisk
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

def castAngle (e : Bool) (x : Circle) := if e then x else x⁻¹

structure ProjectedClosure (k b : Bool) (r : PuncturedDisk) (angle : NodeCoordinates → Circle) where
  side : r.side = b
  sign : Bool
  /-- Projection of return. -/
  returnArc : ℝ → ℂ
  /-- Projecting the narrowing approach to the return. -/
  collarMap : NodeCoordinates → ℂ
  collarProjection : ∀ p, collarMap p = r.outer (castAngle sign (angle p)) p.2
  reed : ProperArc ComplexPlane (Manifold.PlanarIsotopy.openDisk (r.radiusAtHeight (cut b))) returnArc
  sub : MapsTo returnArc seg r.disk
  start : returnArc 0 = collarMap (p₁ k, cut b)
  finish : returnArc 1 = collarMap (p₀, cut b)

variable {k b : Bool} {r : PuncturedDisk} {angle : NodeCoordinates → Circle}

lemma winding_of_angularChange {a d} (h : AngularChange a d) : AngleChange a d :=
  let ⟨u, c, e, l⟩ := h
  ⟨u, c, e.symm, l⟩

namespace ProjectedClosure
variable (g : ProjectedClosure k b r angle)
variable {p : NodeCoordinates}

def radial (g : ProjectedClosure k b r angle) (x : Circle × ℝ) :=
  r.outer (castAngle g.sign x.1) x.2

lemma projection_eq : g.collarMap = g.radial ∘ projection angle := funext g.collarProjection

lemma radial_here {x} (h : x.2 ∈ wide) :
    Skein.FramedFamily.LocalDiffeoAt ThroughLinks.Cylinder ComplexPlane g.radial
      (x : Circle × ℝ) := by
  have l : Skein.FramedFamily.LocalDiffeoAt R R r.orientHeight x.2 := by
    by_cases a : r.side = true
    · rw [show r.orientHeight = Neg.neg from funext (by simp [orientHeight, a])]
      exact (Manifold.Orientation.negative_real (f := Neg.neg) (by fun_prop) (by simp)).regular _
    rw [show r.orientHeight = id from funext (by simp [orientHeight, a])]
    exact localDiffeoAt_id
  have c : Skein.FramedFamily.LocalDiffeoAt smoothCircle smoothCircle (castAngle g.sign) x.1 := by
    cases g.sign
    · exact Manifold.Orientation.negative_reflect_circ.regular _
    · exact localDiffeoAt_id
  have m :
      Skein.FramedFamily.LocalDiffeoAt ThroughLinks.Cylinder ComplexPlane (fun y : Circle ×
          ℝ => r.outer y.1 (r.orientHeight y.2))
      (Prod.map (castAngle g.sign) r.orientHeight x) :=
    (r.outer_pos _ (r.out_wide h)).regular
  rw [show g.radial = (fun y : Circle × ℝ => r.outer y.1 (r.orientHeight y.2)) ∘
    Prod.map (castAngle g.sign) r.orientHeight from funext (fun _ => by simp [radial,out_out])]
  exact m.comp (c.prod l)

lemma collarMap_mem (h : p ∈ ThroughLinks.slab) : g.collarMap p ∈ r.disk := by
  rw [g.collarProjection]; exact outer_mem _ _ (ReturnArc.narrow h)

lemma collarMap_h (h : p ∈ ThroughLinks.slab) : r.height (g.collarMap p) = p.2 := by
  rw [g.collarProjection]; exact h_outer _ _ (wide_of (ReturnArc.narrow h))

lemma collarMap_large (h : p ∈ ThroughLinks.slab) : 9 < ‖g.collarMap p‖ := by
  have w := wide_of (ReturnArc.narrow h)
  rw [g.collarProjection, norm_outer _ _ w]
  exact rad_hi _ w

lemma collarMap_ray (h : p ∈ ThroughLinks.slab) :
    unitDirection (g.collarMap p) = castAngle g.sign (angle p) := by
  rw [g.collarProjection]; exact unitDirection_outer _ _ (wide_of (ReturnArc.narrow h))

lemma collarMap_inj {q} (h : p ∈ ThroughLinks.slab) (l : q ∈ ThroughLinks.slab)
    (e : g.collarMap p = g.collarMap q) :
    projection angle p = projection angle q := by
  have c : Injective (castAngle g.sign) := by
    cases g.sign
    · exact inv_injective
    exact injective_id
  exact Prod.ext (c ((g.collarMap_ray h).symm.trans ((congrArg _ e).trans (g.collarMap_ray l))))
    ((g.collarMap_h h).symm.trans ((congrArg _ e).trans (g.collarMap_h l)))

lemma collarMap_immersedArc {f} (r : ImmersedArc ThroughLinks.Cylinder (projection angle ∘ f))
    (m : MapsTo f seg ThroughLinks.slab) :
    ImmersedArc ComplexPlane (g.collarMap ∘ f) := by
  rw [g.projection_eq, comp_assoc]
  exact fun t ht => (g.radial_here (x := projection angle (f t))
    (wide_of (ReturnArc.narrow (m ht)))).immersionAt.comp (r t ht)

include g in
lemma out_cut : r.orientHeight (cut b) = -1 := by
  rw [orientHeight, g.side]; cases b <;> norm_num [cut]

lemma collarMap_out (h : p ∈ ThroughLinks.slab) :
    -1 ≤ r.orientHeight (r.height (g.collarMap p)) := by
  rw [g.collarMap_h h, orientHeight]; split
  · exact neg_le_neg h.2
  exact h.1

lemma collarMap_core (h : p ∈ core) : -1 < r.orientHeight (r.height (g.collarMap p)) := by
  rw [g.collarMap_h (core_slab h), orientHeight]; split
  · exact neg_lt_neg h.2
  exact h.1

include g in
lemma foot_low {z} :
    z ∈ Manifold.PlanarIsotopy.openDisk (r.radiusAtHeight (cut b)) ↔ r.orientHeight (r.height z) <
      -1 := by
  rw [Manifold.PlanarIsotopy.mem_openDisk, lt_rad _ (wide_of (ReturnArc.narrow (cut_small b)))
      (norm_nonneg _), g.out_cut]
  rfl

lemma collarMap_far (h : p ∈ ThroughLinks.slab) : r.radiusAtHeight (cut b) ≤ ‖g.collarMap p‖ :=
  le_of_not_gt (fun l => (g.collarMap_out h).not_gt (g.foot_low.mp
        (Manifold.PlanarIsotopy.mem_openDisk.mpr l)))

lemma returnArc_low {t} (h : t ∈ Ioo (0 : ℝ) 1) : r.orientHeight (r.height (g.returnArc t)) < -1 :=
  g.foot_low.mp (g.reed.maps h)

lemma returnArc_out {t} (h : t ∈ seg) : r.orientHeight (r.height (g.returnArc t)) ≤ -1 := by
  rcases h.1.eq_or_lt with rfl|l
  · rw [g.start, g.collarMap_h (cut_small b), g.out_cut]
  rcases h.2.eq_or_lt with rfl|u
  · rw [g.finish, g.collarMap_h (cut_small b), g.out_cut]
  exact (g.returnArc_low ⟨l, u⟩).le

variable (a : CappedSide k (cut b) angle)

def run := concat g.returnArc (g.collarMap ∘ a.cap.arc)

def closedReturn := g.run a '' seg

def extraCircle := g.collarMap '' a.extra

def system := g.closedReturn a ∪ g.extraCircle a

lemma joins : g.returnArc 1 = (g.collarMap ∘ a.cap.arc) 0 := by
  rw [g.finish, comp_apply, a.cap.start]

lemma joins₂ : g.returnArc 0 = (g.collarMap ∘ a.cap.arc) 1 := by
  rw [g.start, comp_apply, a.cap.finish]

lemma cap : EmbeddedArc ComplexPlane .edge (g.collarMap ∘ a.cap.arc) :=
  let m := a.cap.maps (cut_small b)
  ⟨g.collarMap_immersedArc a.cap.simple.reg m,
    fun _ h _ l e => a.cap.simple.inj h l (g.collarMap_inj (m h) (m l) e)⟩

lemma embeddedLoop : SimpleLoop (g.run a) := by
  refine (SimpleArc.of_chunk g.reed.embeddedArc).simpleLoop (SimpleArc.of_chunk (g.cap a))
    (g.joins a) (g.joins₂ a) (disjoint_left.mpr ?_)
  rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
  have h := g.returnArc_low ht
  rw [← e] at h
  exact (g.collarMap_out (a.cap.maps (cut_small b) hu)).not_gt h

lemma closedReturn_eq :
    g.closedReturn a = g.returnArc '' seg ∪ g.collarMap '' (a.cap.arc '' seg) := by
  rw [closedReturn, run, concat_image (g.joins a), image_comp]

lemma system_eq : g.system a = g.returnArc '' seg ∪ g.collarMap '' a.trace := by
  rw [system, g.closedReturn_eq, extraCircle, union_assoc, ← image_union]; rfl

lemma sub_disk : g.system a ⊆ r.disk := by
  rw [g.system_eq]
  exact union_subset g.sub.image_subset (image_subset_iff.mpr (fun _ h =>
    g.collarMap_mem (a.sub_slab (cut_small b) h)))

lemma sep : Disjoint (g.closedReturn a) (g.extraCircle a) := by
  rw [g.closedReturn_eq]
  apply disjoint_right.mpr
  rintro _ ⟨p,h,rfl⟩ (⟨_,m,e⟩ | ⟨_,⟨t,m,rfl⟩,e⟩)
  · exact (g.collarMap_core (a.extra_core h)).not_ge (e ▸ g.returnArc_out m)
  · have q := congrArg r.height e
    rw [g.collarMap_h (a.cap.maps (cut_small b) m),
      g.collarMap_h (core_slab (a.extra_core h))] at q
    have v := a.separate p h t m
    rw [q] at v
    exact lt_irrefl _ v

lemma within {σ} (h : |σ| ≤ 1/2) (s : ∀ p ∈ a.trace, r.orientHeight p.2 < r.orientHeight σ) :
    g.system a ⊆ r.truncatedDisk σ := by
  intro z hz
  have c : σ ∈ Icc (-1 : ℝ) 1 := abs_le.mp (h.trans (by norm_num))
  rw [truncatedDisk_iff _ (wide_of (ReturnArc.narrow c))]
  refine ⟨g.sub_disk a hz, ?_⟩
  rw [g.system_eq] at hz
  rcases hz with ⟨t,m,rfl⟩ | ⟨p,m,rfl⟩
  · exact (g.returnArc_out m).trans_lt (by rw [orientHeight]; split <;> linarith [abs_le.mp h])
  rw [g.collarMap_h (a.sub_slab (cut_small b) m)]
  exact s p m

lemma closedReturn_single (e : DiskArc.Separates (r.radiusAtHeight (cut b)) (g.returnArc '' seg)
    (r.hole true) (r.hole false)) (h : SmoothJordanCurve (g.closedReturn a)) :
    ∃ i, EnclosesBoundary r (some i) (g.closedReturn a) := by
  have sub := (show g.closedReturn a ⊆ g.system a from subset_union_left).trans (g.sub_disk a)
  have eq := e.innerRegion_iff h (by
    rw [g.closedReturn_eq]
    refine Subset.antisymm ?_ (inter_subset_inter_left _ subset_union_left)
    rintro _ ⟨m|⟨_,⟨t,k,rfl⟩,rfl⟩,z⟩
    · exact ⟨m, z⟩
    exact False.elim ((g.collarMap_far (a.cap.maps (cut_small b) k)).not_gt (Manifold.PlanarIsotopy.mem_openDisk.mp z)))
  by_cases l : r.hole false ∈ innerRegion (g.closedReturn a)
  · exact ⟨false,h,sub,by rintro (_|_) <;> simp [eq,l]⟩
  · exact ⟨true,h,sub,by rintro (_|_) <;> simp [eq,l]⟩

/-! A ring, when present, winds all the holes. -/

variable (h : ProjectedCircle angle)

def path := g.collarMap ∘ h.arc

lemma path_immersedArc : ImmersedArc ComplexPlane (g.path h) :=
  g.collarMap_immersedArc h.projection_immersed (fun _ ht => core_slab (h.inside ht))

lemma path_ends : g.path h 0 = g.path h 1 := by
  simpa [path] using congrArg g.collarMap h.seam.eq_of_nhds

lemma path_inj : InjOn (g.path h) (Ioc 0 1) := by
  have m : MapsTo h.arc (Ioc 0 1) slab := fun _ t =>
    core_slab (h.inside (Ioc_subset_Icc_self t))
  exact fun _ x _ y e => h.inj x y (g.collarMap_inj (m x) (m y) e)

lemma path_embeddedLoop : SimpleLoop (g.path h) := by
  refine ⟨fun t ht => (g.path_immersedArc h t ht).continuous.continuousWithinAt, g.path_ends h, ?_⟩
  intro x hx y hy e
  have o : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rcases hx.1.eq_or_lt with rfl | l <;> rcases hy.1.eq_or_lt with rfl | m
  · exact Or.inl rfl
  · right; left; exact ⟨rfl, g.path_inj h ⟨m, hy.2⟩ o (e.symm.trans (g.path_ends h))⟩
  · right; right; exact ⟨g.path_inj h ⟨l, hx.2⟩ o (e.trans (g.path_ends h)), rfl⟩
  exact Or.inl (g.path_inj h ⟨l, hx.2⟩ ⟨m, hy.2⟩ e)

lemma path_smoothJordanCurve : SmoothJordanCurve (g.path h '' seg) := by
  obtain ⟨_, k, e⟩ := (g.path_immersedArc h).periodic (h.seam.fun_comp g.collarMap) (g.path_inj h)
  rw [← e, show CurveShape.loop.span = univ from rfl, image_univ]
  exact smoothJordanCurve_of_chunk k

lemma collarMap_wind {u : ℝ → NodeCoordinates} {d}
    (ct : ContinuousOn (g.collarMap ∘ u) seg)
    (m : MapsTo u seg ThroughLinks.slab) (sw : AngularChange (angle ∘ u) d) :
    Winding 0 (g.collarMap ∘ u) (if g.sign then d else -d) := by
  refine ⟨ct, ?_, ?_⟩
  · rintro ⟨t, h, e⟩
    have := g.collarMap_large (m h)
    rw [comp_apply] at e
    rw [e, norm_zero] at this
    linarith
  have w : AngleChange (castAngle g.sign ∘ angle ∘ u) (if g.sign then d else -d) := by
    cases g.sign
    · exact (winding_of_angularChange sw).inv
    exact winding_of_angularChange sw
  refine w.congr (fun t ht => ?_)
  simp only [comp_apply, directionFrom, sub_zero]
  exact (g.collarMap_ray (m ht)).symm

lemma path_enclosesBoth : EnclosesBoundary r none (g.path h '' seg) := by
  have m : MapsTo h.arc seg slab := fun _ t => core_slab (h.inside t)
  have w := g.collarMap_wind (g.path_embeddedLoop h).continuous m h.angularChange
  refine ⟨g.path_smoothJordanCurve h, image_subset_iff.mpr (fun _ t => g.collarMap_mem (m t)), ?_⟩
  intro i
  have p := w.across (g.path_ends h)
    ((convex_closedBall (0 : ℂ) 1).isPathConnected
      ⟨_, Metric.mem_closedBall_self zero_le_one⟩)
    (Metric.mem_closedBall_self zero_le_one)
    (mem_closedBall_zero_iff.mpr (r.hole_norm i))

    (by
      rintro _ v ⟨t, k, rfl⟩
      exact (mem_closedBall_zero_iff.mp v).not_gt
        (lt_trans (by norm_num) (g.collarMap_large (m k))))
  exact iff_of_true ((p.mem_innerRegion (g.path_embeddedLoop h) (g.path_smoothJordanCurve h)).mpr
    (by split <;> norm_num)) (.inl rfl)

lemma extraCircle_empty_or_enclosesBoth :
    g.extraCircle a = ∅ ∨ EnclosesBoundary r none (g.extraCircle a) := by
  rcases a.state with e|⟨h,e⟩
  · simp [extraCircle, e]
  right; rw [extraCircle, e, ← image_comp]; exact g.path_enclosesBoth h

end ProjectedClosure

variable {f : ℝ → ℂ}

/-- `ProjectedClosure` in a page chart. -/
def pageProjectedClosure (h : ParametrizedReturn k b f) :
    ProjectedClosure k b (productModel b) yProj where
  side := pc_side b
  sign := b
  returnArc := f
  collarMap p := annulusCoords b (yProj p, p.2)
  collarProjection := by cases b <;> exact fun _ => rfl
  reed := by cases b <;> exact h.page
  sub := by
    rw [pc_disk]
    exact fun _ t => (h.regular t).1
  start := h.left
  finish := h.right

def rawAngle (k : Bool) : Bool → NodeCoordinates → Circle
  | false => yProj
  | true => orbitAngle k

lemma pageProjectedClosure_single (h : ParametrizedReturn k b f)
    (r : SeparatesPoles (PageCharts.radius b) (f '' seg))
    (a : CappedSide k (cut b) yProj)
    (t : SmoothJordanCurve ((pageProjectedClosure h).closedReturn a)) :
    ∃ i, EnclosesBoundary (productModel b) (some i) ((pageProjectedClosure h).closedReturn a) :=
  (pageProjectedClosure h).closedReturn_single a (by cases b <;> exact r) t

lemma raw_tip (k b y s) :
    (part k b).baseMap (annulusCoords b (y, s)) = ((part k b).outerChart ((1, y), s)).2 := by
  cases b
  · rfl
  cases k
  · change (annulusCoords true (y, s))^2 = PuncturedDisk.rightCable.outer (y^2/1) s
    rw [square_outer, div_one]
  · change _ = PuncturedDisk.rightProduct.outer (y/1) _
    rw [div_one]; rfl

/-- `ProjectedClosure` in the regular orbit. -/
def rawProjectedClosure (h : ParametrizedReturn k b f) :
    ProjectedClosure k b (part k b) (rawAngle k b) where
  side := part_side k b
  sign := false
  returnArc := (part k b).baseMap ∘ f
  collarMap p := ((part k b).outerChart p).2
  collarProjection := by
    intro p
    cases b
    · rfl
    cases k <;>
      simp [outerChart, part, rightModel, angleMap, castAngle, rawAngle, orbitAngle, multiplicity]
  reed := h.reed
  sub := fun _ t => baseMap_disk (h.regular t)
  start := by rw [comp_apply,h.left]; exact raw_tip ..
  finish := by rw [comp_apply,h.right]; exact raw_tip ..

variable {i : Bool}

lemma rawProjectedClosure_wind (h : PrescribedWinding k i f)
    (a : CappedSide k (cut true) (orbitAngle k))
    {d} (v : AngularChange (orbitAngle k ∘ a.cap.arc) d) (j : Bool) :
    Winding ((rightModel k).hole j) ((rawProjectedClosure h.toParametrizedReturn).run a)
      ((if j = i then -1/2 else 1/2) + -d) := by
  let g : ProjectedClosure k true (rightModel k) (orbitAngle k) :=
    rawProjectedClosure h.toParametrizedReturn
  have m := a.cap.maps (cut_small true)
  apply h.wind (c := g.collarMap ∘ a.cap.arc) ?_ ?_ (fun _ ht => g.collarMap_far (m ht))
    (g.collarMap_wind (g.cap a).ct m v)
  · rw [← g.joins a, show g.returnArc 1 = _ from
      (congrArg (rightModel k).baseMap h.right).trans (begin_ray k)]
  · rw [← g.joins₂ a, show g.returnArc 0 = _ from
      (congrArg (rightModel k).baseMap h.left).trans (end_ray k)]

end Western.ThroughLinks.ReturnArc

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.ThroughLinks.ReturnArc
open PageFibration
open Decomposition Skein.EnhancedSewing AnnularWords _root_.OAI.Geometry.ExoticSphere.Western.ThroughLinks.Cap Skein.FramedCurve
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts PageResolution
open Annulus.MixedDiagrams PageCharts
open Skein.PhasedTangle hiding Fiber LocalPhases

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
variable {F : Skein.TangleOperad.PerfectAction H R} {g : MixedEvaluation F.action}
  {shows : ExchangeRealizable}
variable {top : MulticurveLabel 3 → pageCategory H R 3} {W : Manifold.Collars.CollaredPiece 2}
variable {C : Cap.PageBounds W (sheet top)}
variable {k : Bool} {Z : SeamCoordinates W.inside} (S : SectionCharts Z k)

variable {r : LinkEvaluation W (bareTheory F g shows)}

structure HasArcModels (r : LinkEvaluation W (bareTheory F g shows))
    (C : Cap.PageBounds W (sheet top)) where
  inputs : ThroughLinkModels r C k
  arcSystem : ∀ i h, ∃ s : ArcSystem S.M k, inputs.model i h = throughLink S s

def exists_arcModels [BoundaryClassification]
    (p : S.M.NormalPosition)
    (same : C.emb = S.pageSuspension.emb)
    (num : ∀ i : MulticurveLabel 3, C.num i = minIntersections 3 S.M.centralClass i.multiplicities /
        2)
    (rate : ∀ a, r.evaluate a = g.normalizedValues (Skein.TangleOperad.Color.empty .lifted W) 0 a) :
    HasArcModels S r C := by
  choose s e using fun (i : MulticurveLabel 3) (h : C.num i = 1) =>
    ArcSystem.realize p i.genuine k ((num i).symm.trans h)
  refine ⟨⟨fun i h => throughLink S (s i h), ?_⟩,
    fun i h => ⟨s i h, rfl⟩⟩
  intro i h
  refine ⟨loop_writhe F g shows C i, (rate _).trans ?_⟩
  exact pageLink_evaluation F g shows C S same (s i h).page_clean i (e i h) _

end Western.ThroughLinks.ReturnArc

end

end OAI.Geometry.ExoticSphere
