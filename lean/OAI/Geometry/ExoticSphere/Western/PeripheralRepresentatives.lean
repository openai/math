import OAI.Geometry.ExoticSphere.PageFibration.ProjectedLoops
import OAI.Geometry.ExoticSphere.Western.PageWrithe

/-!
Curves missing the node have peripheral representatives, reducing their evaluation to a bound on
peripheral links.
-/

/-! Hits cannot be 1 (one track would make a cut point in one of the rings). -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Skein.FramedCurve
open Manifold.PlanarIsotopy hiding spin_zero spin_add

open PageFibration PageFibration.PuncturedDisk

private lemma no_cut {c : Set ℂ} (h : SmoothJordanCurve c) {z} (m : z ∈ c) :
    IsPreconnected (c \ {z}) := by
  obtain ⟨f, k, rfl⟩ := h.exists_loop
  obtain ⟨x, rfl⟩ := m
  let g t := f (spin t * x)
  have e : g '' Ioo 0 1 = range f \ {f x} := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨mem_range_self _, fun h => ?_⟩
      have q : spin t * x = x := k.inj trivial trivial h
      exact ht.2.ne (spin_bij.injOn ⟨ht.1, ht.2.le⟩ ⟨zero_lt_one, le_rfl⟩
        (mul_right_cancel (show spin t * x = spin 1 * x by rw [q,spin_one,one_mul])))
    · rintro _ ⟨⟨y, rfl⟩, n⟩
      obtain ⟨t, ht, e⟩ := spin_bij.surjOn (mem_univ (y/x))
      have j : g t = f y := congrArg f (by rw [e, div_mul_cancel])
      refine ⟨t, ⟨ht.1, ht.2.lt_of_ne ?_⟩, j⟩
      rintro rfl; exact n (show f y = f x by rw [← j]; simp [g, spin_one])
  rw [← e]
  exact isPreconnected_Ioo.image g (k.ct.comp (spin_cont.mul continuous_const).continuousOn
    (fun _ _ => trivial))

lemma hits_zero [BoundaryClassification] (M : Manifold.PlanarMulticurve.PageCharts)
    {a : ClassMultiplicity} (g : CompatibleClasses 3 a)
    (h : minIntersections 3 M.centralClass a / 2 = 0) : minIntersections 3 M.centralClass a =
      0 := by
  by_contra n
  obtain ⟨γ, F, p, _, w, _, e⟩ := M.attain g
  obtain ⟨y, rfl⟩ := ncard_eq_one.mp (show F.ncard = 1 by omega)
  let u t := M.centralAnnulus (y, t)
  let I := Icc (-4 : ℝ) 4
  have m : u '' I ⊆ γ := image_subset_iff.mpr fun _ ht => (w _ ht y).mpr rfl
  have z : 0 ∈ I := by norm_num [I]
  have m0 := mem_image_of_mem u z
  let c := connectedComponentIn γ (u 0)
  have mc : c ∈ components γ := mem_image_of_mem _ (m m0)
  have s : u '' I ⊆ c :=
    (isPreconnected_Icc.image u (fun _ ht =>
      ((smoothAt_of_preservesOrientation (M.centralAnnulus_oriented _ ht)).continuous.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)).subset_connectedComponentIn m0 m
  have l : (-4:ℝ) ∈ I := by norm_num [I]
  have r : (4:ℝ) ∈ I := by norm_num [I]
  have height t (ht : t ∈ I) : M.height (u t) = t := M.centralAnnulus_height _ ht
  have cut t (ht : t ∈ I) (n : t ≠ 0) : u t ∈ c \ {u 0} :=
    ⟨s (mem_image_of_mem _ ht), fun e => n (by
      have : u t = u 0 := e
      rw [← height _ ht, this, height _ z])⟩

  obtain ⟨x, ⟨xc, xn⟩, xe⟩ := (no_cut (p.smoothJordanCurve mc) (s m0)).intermediate_value
    (cut _ l (by norm_num)) (cut _ r (by norm_num))
    (fun _ hx => (M.height_continuous (p.sub (component_sub mc hx.1))).continuousWithinAt)
    (b := u 4)
    (show 0 ∈ _ by rw [height _ l, height _ r]; exact z)
  obtain ⟨y', rfl⟩ := (M.centralCircle_iff z).mpr ⟨p.sub (component_sub mc xc), xe⟩
  obtain rfl : y' = y := (w _ z y').mp (component_sub mc xc)
  exact xn rfl

open PageCharts

variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W}
  (A : PairedCharts k Z) (D : PageSection Z)

private lemma exists_nodeFamily {T : Set ℝ} (s : T ⊆ Ioo (-2 : ℝ) (-1)) (f : T.Finite)
    {a : Cutoff} (ha : a.c = (rightModel k).coverDegree) {L : Ribbon W.toOpenManifold}
    (w : SectionFrameAgrees A D a L (⋃ t ∈ T, (A.sectionCharts D).M.centralCircle t)) :
    ∃ F : LoopFamily leftProduct,
      (A.torusChart false).raw '' F.supportUnion = D.zero '' (⋃ t ∈ T,
          (A.sectionCharts D).M.centralCircle t) ∧
      F.Within 0 ∧ FrameAgrees (A.torusChart false) L F.supportUnion ∧
      ∀ x ∈ F.supportUnion.projection, 3 < ‖x‖ := by
  let circ (t : T) := leftProduct.levelCircle none (leftProduct.radiusAtHeight t)
  let load (t : T) : LiftedCurve := A.liftPoint false '' circ t
  have h (t : T) : t.val ∈ Icc (-4 : ℝ) 4 :=
    Ioo_subset_Icc_self (Ioo_subset_Ioo (by norm_num) (by norm_num) (s t.property))
  have n t := seamChart_size leftProduct (seamInterval_of (h t))
  have height t x (m : x ∈ circ t) : leftProduct.height x = t.val :=
    (leftProduct.norm_rad (wide_of (seamInterval_of (h t)))).mp
      (mem_sphere_zero_iff_norm.mp m)
  have eq t : (load t).projection = circ t := by
    rw [show load t = _ from rfl, projection_lift]
    exact image_id _
  have reg t : circ t ⊆ (part k false).regular :=
    fun _ hx => ⟨(levelCircle_enclosesBoundary (n t)).sub hx, fun e => by cases e⟩

  let F : LoopFamily leftProduct :=
    { ι := T
      finite := f.to_subtype
      component := fun t => ⟨load t, none,
        projectedLoop_lift A (levelCircle_enclosesBoundary (n t)).smoothJordanCurve (reg t) (injOn_id _),
        by rw [eq]; exact levelCircle_enclosesBoundary (n t)⟩
      sep := by
        intro t u ne
        change Disjoint (load t).projection (load u).projection
        rw [eq, eq]
        exact disjoint_left.mpr fun x m k => ne (Subtype.ext
          ((height t x m).symm.trans (height u x k))) }
  have mem {x} (m : x ∈ F.supportUnion.projection) : ∃ t, x ∈ circ t := by
    obtain ⟨y, e, rfl⟩ := m
    obtain ⟨t, q⟩ := mem_iUnion.mp e
    exact ⟨t, (eq t).subset (LiftedCurve.projection_mem q)⟩
  have e (t : T) :
      (A.sectionCharts D).M.map false '' circ t = (A.sectionCharts D).M.centralCircle t :=
    levelCircle_row _ false (h t)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · change _ '' (⋃ t, load t) = _
    rw [image_iUnion, ← iUnion_subtype (fun x => x ∈ T) (fun t :
          T => (A.sectionCharts D).M.centralCircle t), image_iUnion]
    exact iUnion_congr fun t => by rw [← e]; exact lift_image A D (reg t)
  · intro x m
    obtain ⟨t, ht⟩ := mem m
    rw [leftProduct.truncatedDisk_iff (wide_of seamInterval_zero), height t x ht]
    exact ⟨(levelCircle_enclosesBoundary (n t)).sub ht, show t.val < 0 from
      (s t.property).2.trans (by norm_num)⟩
  · intro x m
    obtain ⟨t, ht⟩ := mem_iUnion.mp m
    change x ∈ load t at ht
    refine lift_frameAgrees A D ha (reg t) ?_ ?_ x ht
    · intro z hz
      exact a.left _ ((height t z hz).le.trans (s t.property).2.le)
    rw [e]
    exact fun p hp => w p (mem_iUnion_of_mem t.val (mem_iUnion_of_mem t.property hp))
  · intro x m
    obtain ⟨t, ht⟩ := mem m
    exact levelCircle_outer (n t) ht

theorem exists_peripheralRepresentative [BoundaryClassification] (a : Cutoff) {γ}
    (p : EssentialMulticurve 3 γ)
    (z : minIntersections 3 (A.sectionCharts D).M.centralClass (label 3 γ) / 2 = 0) :
    ∃ L, DecomposesIntoLoops A L ∧ Ribbon.Isotopic L (pageLink (A.sectionCharts D) a
        p.toMulticurve) := by
  let M := (A.sectionCharts D).M
  let b := label 3 γ
  have g := p.toMulticurve.compatibleClasses oneToThree_three
  obtain ⟨t, u, v, c, _⟩ := separate_points (fun _ : Unit => b M.centralClass)
    (Ioo_infinite (by norm_num : (-2 : ℝ) < -1))
  have s : t () ⊆ Icc (-4 : ℝ) 4 :=
    (u _).trans ((Ioo_subset_Ioo (by norm_num) (by norm_num)).trans Ioo_subset_Icc_self)
  obtain ⟨pr, lr⟩ := M.zero_rows g (hits_zero M g z) s (v _) (c _)
  obtain ⟨E, _, cnt⟩ := Offsets.exists_with_counts (fun i => b (M.endClass i))
    (by norm_num : 1 ∈ Ioc (0 : ℝ) 1)
  obtain ⟨pe, le⟩ := M.peripheralCircles_peripheralPart g E.trim E.finite cnt
  let rowsPage := ⋃ r ∈ t (), M.centralCircle r
  have sep : Disjoint rowsPage (E.page M) := by
    refine disjoint_left.mpr (fun x m h => E.page_far M h ?_)
    obtain ⟨r, hr, m⟩ := mem_iUnion₂.mp m
    rw [((M.centralCircle_iff (s hr)).mp m).2]; exact s hr
  have pc := pr.union pe sep
  have eq := pr.label_union pe.toMulticurve sep
  rw [lr, le, nonperipheralPart_peripheralPart] at eq
  let l : Cutoff := { a with c := (rightModel k).coverDegree, bounds := coverDegree_bounds _ }
  let L := pageLink (A.sectionCharts D) l pc.toMulticurve
  refine ⟨L, ?_, pageLink_isotopic _ pc p eq l a⟩
  have w : SectionFrameAgrees A D l L (rowsPage ∪ E.page M) :=
    fun _ hp => pageLink_framing _ _ _ hp
  obtain ⟨F, i, h, x, y⟩ := exists_nodeFamily A D (u ()) (v ()) (a := l) (L := L)
    rfl (fun _ hp => w _ (Or.inl hp))
  have nl := Offsets.frameAgrees A D E (a := l) rfl (fun _ hp => w _ (Or.inr hp))
  have e := Offsets.image A D E
  have dis : Disjoint F.supportUnion.projection (E.loopFamily A false).supportUnion.projection := by
    refine disjoint_left.mpr (fun z m n => ?_)
    obtain ⟨_, q⟩ := mem_iUnion.mp (E.supportUnion_near A false n)
    linarith [y z m, leftProduct.norm_lt_two_of_mem_hole (Metric.ball_subset_ball E.bound.2 q)]
  have wh b := E.within A b (wide_of seamInterval_zero)
  refine ⟨0,by norm_num,F.union _ dis,E.loopFamily A true,?_,wh true,?_,
    Or.inl ⟨Or.inl (E.free A), ?_, nl true⟩⟩
  · rw [LoopFamily.Within, LoopFamily.supportUnion_union, LiftedCurve.projection, image_union]
    exact union_subset h (wh false)
  · rw [LoopFamily.supportUnion_union, image_union, i, union_assoc]
    unfold L
    rw [pageLink_support, image_union]
    have bool (f : Bool → Set W.X) : (⋃ i, f i) = f true ∪ f false := by ext; simp [or_comm]
    rw [bool] at e
    exact congrArg (_ ∪ ·) (e.symm.trans (union_comm ..))
  · rw [LoopFamily.supportUnion_union]
    exact fun z m => m.elim (x z) (nl false z)

end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Set Function
open Decomposition Skein.FramedCurve Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap
open PageResolution Manifold.PlanarMulticurve PageFibration
open PageCharts Annulus.MixedDiagrams
open Skein.PhasedTangle hiding Fiber LocalPhases

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {s : Pages.Page H R}
variable (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)
  (shows : ExchangeRealizable)

def NonnegativeBound {M : Manifold.Collars.CollaredPiece 2} (C : PageBounds M s)
    (a : Ribbon (Inner M)) :=
  ∀ x ∈ g.val (Skein.TangleOperad.Color.empty .lifted M) 0 a, C.GeneratedAbove
    (bareTheory F g shows) 0 x

variable {F g shows} in
lemma NonnegativeBound.move {M : Manifold.Collars.CollaredPiece 2} {C : PageBounds M s}
    {a b : Ribbon (Inner M)}
    (hNonnegativeBound : NonnegativeBound F g shows C a) (h : Ribbon.Isotopic a b) :
    NonnegativeBound F g shows C b := by
  rwa [NonnegativeBound, ← g.val_move _ _ h]

variable {M : Manifold.Collars.CollaredPiece 2} {k : Bool} {Z : SeamCoordinates M.inside}

def PeripheralBound (C : PageBounds M s) (A : PairedCharts k Z) :=
  ∀ a, DecomposesIntoLoops A a → NonnegativeBound F g shows C a

variable {F g shows} {A : PairedCharts k Z}

lemma PeripheralBound.page [BoundaryClassification] {C : PageBounds M s}
    (h : PeripheralBound F g shows C A) (D : PageSection Z)
    (a : Cutoff) {γ} (p : EssentialMulticurve 3 γ)
    (z : minIntersections 3 (A.sectionCharts D).M.centralClass (label 3 γ) / 2 = 0) :
    NonnegativeBound F g shows C (pageLink (A.sectionCharts D) a p.toMulticurve) :=
  let ⟨_, u, v⟩ := exists_peripheralRepresentative A D a p z
  (h _ u).move v

theorem PeripheralBound.zeroIntersectionBound [BoundaryClassification]
    {top : MulticurveLabel 3 → pageCategory H R 3} {C : PageBounds M (sheet top)}
    (h : PeripheralBound F g shows C A) (D : PageSection Z)
    (place : C.emb = (A.sectionCharts D).pageSuspension.emb)
    (num : ∀ i : MulticurveLabel 3, C.num i = minIntersections 3 (A.sectionCharts D).M.centralClass
        i.multiplicities / 2) :
    C.VacuumBound (bareTheory F g shows) := by
  intro (i : MulticurveLabel 3) z
  let r := bareTheory F g shows M
  obtain ⟨γ, _, p, e, _⟩ := (A.sectionCharts D).M.attain i.genuine
  refine h.page D SectionCharts.standard p (by rw [e, ← num, z]) _ ?_
  refine ⟨0, ?_⟩
  rw [pageLink_evaluation F g shows C _ place p i e]
  exact ⟨_, r.quoted_mem (C.loop i),
    ⟨0,by change r.writhe (C.loop i).tangle = -0 + 2*0
          simpa using loop_writhe F g shows C i,
     ⟨CategoryTheory.BigradedDG.Morita.BundledCategory.ShiftedIso.refl _ _⟩⟩⟩

end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere
