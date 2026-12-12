import OAI.Geometry.Skein.Sector.Meridian

/-!
Complementary sectors glue to the original tube. The two oppositely oriented cores give a phased
filling whose closure realizes the parallel pair.
-/

/-!
## Arc sectors, marked piece transfer for the angular cut

Angular profile for each cut, including the two cuts needed to form the punctured torus slot
reading.
-/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (h : R < 1)

namespace Arc
variable (U : Arc)

abbrev endL := Circle.exp U.lo

abbrev endR := Circle.exp U.hi

abbrev extent := Icc U.lo U.hi

abbrev interiorInterval := Ioo U.lo U.hi

def closedArc := Circle.exp '' U.extent

def openArc := Circle.exp '' U.interiorInterval

lemma isCompact_closedArc : IsCompact U.closedArc := isCompact_Icc.image Circle.exp.continuous

lemma injOn_exp : InjOn Circle.exp U.extent := Circle.exp_injOn_Icc U.short

lemma openArc_subset_closedArc : U.openArc ⊆ U.closedArc := image_mono Ioo_subset_Icc_self

lemma isOpen_openArc : IsOpen U.openArc := isOpenMap_exp _ isOpen_Ioo

lemma endL_mem_closedArc : U.endL ∈ U.closedArc := mem_image_of_mem _ (left_mem_Icc.mpr U.pos.le)

lemma endR_mem_closedArc : U.endR ∈ U.closedArc := mem_image_of_mem _ (right_mem_Icc.mpr U.pos.le)

lemma endL_ne_endR : U.endL ≠ U.endR :=
  fun q => U.pos.ne (U.injOn_exp (left_mem_Icc.mpr U.pos.le) (right_mem_Icc.mpr U.pos.le) q)

lemma endL_notMem_openArc : U.endL ∉ U.openArc := by
  rintro ⟨v, h, c⟩; exact h.1.ne' (U.injOn_exp (Ioo_subset_Icc_self h) (left_mem_Icc.mpr U.pos.le) c)

lemma endR_notMem_openArc : U.endR ∉ U.openArc := by
  rintro ⟨v, h, c⟩; exact h.2.ne (U.injOn_exp (Ioo_subset_Icc_self h) (right_mem_Icc.mpr U.pos.le) c)

lemma eq_endpoint {r} (h : r ∈ U.closedArc) (v : r ∉ U.openArc) : r = U.endL ∨ r = U.endR := by
  obtain ⟨s, u, rfl⟩ := h
  rcases u.1.lt_or_eq with a|a <;> rcases u.2.lt_or_eq with b|b <;>
    first | (apply Or.inl; exact congrArg _ a.symm) | (apply Or.inr; exact congrArg _ b) |
    exact (v (mem_image_of_mem _ (show s ∈ U.interiorInterval from ⟨a, b⟩))).elim

def faceAngle : S.X → Circle := fun x => ((standard T).symm x).1

@[simp] lemma faceAngle_standard {v : torusProduct} (e : v ∈ (standard T).source) :
    faceAngle T (standard T v) = v.1 := by
  rw [faceAngle, (standard T).symm_apply_apply e]

def closedSector (R : ℝ) := (standard T) '' (U.closedArc ×ˢ closedTube R)

def openSector (R : ℝ) := (standard T) '' (U.openArc ×ˢ openTube R)

lemma closedSector_subset_closedRegion : closedSector T U R ⊆ closedRegion T R := by
  rw [closedRegion_eq_image]; exact image_mono (Set.prod_mono (subset_univ _) Subset.rfl)

lemma openSector_subset_openRegion : openSector T U R ⊆ openRegion T R := by
  rw [openRegion_eq_image]; exact image_mono (Set.prod_mono (subset_univ _) Subset.rfl)

lemma openSector_subset_closedSector : openSector T U R ⊆ closedSector T U R :=
  image_mono (Set.prod_mono U.openArc_subset_closedArc (openTube_subset_closedTube R))
include h
lemma mem_closedSector {x} :
    x ∈ closedSector T U R ↔ x ∈ closedRegion T R ∧ faceAngle T x ∈ U.closedArc := by
  rw [closedRegion_eq_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, i, rfl⟩
    rw [faceAngle_standard _ (product_subset_source T h ⟨trivial, i.2⟩)]; exact ⟨mem_image_of_mem _ ⟨trivial, i.2⟩, i.1⟩
  rintro ⟨⟨p, i, rfl⟩, v⟩; rw [faceAngle_standard _ (product_subset_source T h i)] at v; exact ⟨p, ⟨v, i.2⟩, rfl⟩

lemma mem_openSector {x} :
    x ∈ openSector T U R ↔ x ∈ openRegion T R ∧ faceAngle T x ∈ U.openArc := by
  rw [openRegion_eq_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, i, rfl⟩
    rw [faceAngle_standard _ (product_subset_source T h ⟨trivial, openTube_subset_closedTube _ i.2⟩)]; exact ⟨mem_image_of_mem _ ⟨trivial, i.2⟩, i.1⟩
  rintro ⟨⟨p, i, rfl⟩, v⟩; rw [faceAngle_standard _ (product_subset_source T h (Set.prod_mono Subset.rfl (openTube_subset_closedTube R) i))] at v; exact ⟨p, ⟨v, i.2⟩, rfl⟩

lemma isOpen_openSector : IsOpen (openSector T U R) :=
  (standard T).isOpen_image (U.isOpen_openArc.prod (isOpen_openTube R))
    ((Set.prod_mono (subset_univ _) (openTube_subset_closedTube _)).trans
      (product_subset_source T h))

lemma isCompact_closedSector : IsCompact (closedSector T U R) :=
  (U.isCompact_closedArc.prod (compact_closedTube _)).image_of_continuousOn
    ((standard T).continuousOn.mono
    ((Set.prod_mono (subset_univ _) Subset.rfl).trans (product_subset_source T h)))

lemma path_source : U.extent ×ˢ closedTube R ⊆ (path U T).source := fun _x p =>
  ⟨⟨U.extent_subset_angleDomain p.1, trivial⟩, product_subset_source T h ⟨trivial, p.2⟩⟩

omit h in
lemma closedSector_eq_image : closedSector T U R = (U.path T) '' (U.extent ×ˢ closedTube R) := by
  ext x; constructor
  · rintro ⟨⟨t, p⟩, ⟨i, q⟩, rfl⟩; change t ∈ U.closedArc at i; obtain ⟨t, j, rfl⟩ := i; exact ⟨(t, p), ⟨j, q⟩, rfl⟩
  rintro ⟨⟨t, p⟩, ⟨i, q⟩, rfl⟩; exact ⟨(Circle.exp t, p), ⟨mem_image_of_mem _ i, q⟩, rfl⟩

variable (a b : PhasedBoundaryLink R)

open Classical in
private def boundaryFrame (H : Type*) (k : H) (f g : H) (x : S.X) :=
  if faceAngle T x = U.endL then f else if faceAngle T x = U.endR then g else k

open Classical in
def phasedSector : Region S where
  carrier := U.closedSector T R
  freeRegion := U.openSector T R
  closed := (U.isCompact_closedSector T h).isClosed
  freeRegion_open := U.isOpen_openSector T h
  freeRegion_subset := U.openSector_subset_closedSector T
  boundaryFrame := boundaryFrame T U _ 0 (a.torusSheet T).frame (b.torusSheet T).frame
  boundaryPhase := boundaryFrame T U _ 1 (a.torusPhase T) (b.torusPhase T)

lemma phasedSector_at_left (x) (e : faceAngle T x = U.endL) :
    (phasedSector T h U a b).boundaryFrame x = (a.torusSheet T).frame ∧
      (phasedSector T h U a b).boundaryPhase x = a.torusPhase T := by
  classical simp [phasedSector, e, boundaryFrame]

lemma phasedSector_at_right (x) (e : faceAngle T x = U.endR) :
    (phasedSector T h U a b).boundaryFrame x = (b.torusSheet T).frame ∧
      (phasedSector T h U a b).boundaryPhase x = b.torusPhase T := by
  classical simp [phasedSector, e, boundaryFrame, U.endL_ne_endR.symm]

lemma phasedSector_off_support {x} (k : x ∈ closedRegion T R) (w : x ∉ openRegion T R) :
    (phasedSector T h U a b).boundaryFrame x=ᶠ[𝓝 x] 0 ∧ (phasedSector T h U a b).boundaryPhase
      x=ᶠ[𝓝 x] 1 := by
  by_cases d : faceAngle T x = U.endL
  · rw [(phasedSector_at_left T h U a b _ d).1, (phasedSector_at_left T h U a b _ d).2]; exact a.trivial_outside T h x k w
  by_cases g : faceAngle T x = U.endR
  · rw [(phasedSector_at_right T h U a b _ g).1, (phasedSector_at_right T h U a b _ g).2]; exact b.trivial_outside T h x k w
  classical simp [phasedSector, boundaryFrame, d, g]

lemma endpoint_of_mem_boundary (x) (k : x ∈ (phasedSector T h U a b).edge)
    (r : x ∈ openRegion T R) :
    faceAngle T x = U.endL ∨ faceAngle T x = U.endR := by
  apply U.eq_endpoint ((U.mem_closedSector T h).1 k.1).2; exact fun v => k.2 ((U.mem_openSector T h).2 ⟨r, v⟩)

lemma mem_boundary_of_endpoint (x) (k : x ∈ closedRegion T R) (e : faceAngle T x = U.endL ∨
      faceAngle T x = U.endR) :
    x ∈ (phasedSector T h U a b).edge :=
  let t :=
    (U.mem_closedSector T h).2 ⟨k, e.elim (fun y => y ▸ U.endL_mem_closedArc) fun y => y ▸
        U.endR_mem_closedArc⟩
  ⟨t, fun v => e.elim (fun y => U.endL_notMem_openArc (y ▸ ((U.mem_openSector T h).1 v).2))
      fun y => U.endR_notMem_openArc (y ▸ ((U.mem_openSector T h).1 v).2)⟩

end Arc

end

end OAI.Geometry.Skein.Sector.Meridian

/-! ## Closing around the two cuts -/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (h : R < 1) (a b c : PhasedBoundaryLink R)

namespace Arc
/-- All the way to the next cut but not a full turn for either segment. -/
structure Completes (u v : Arc) : Prop where
  mid : u.hi = v.lo
  full : u.lo+2*Real.pi = v.hi

variable (u : Arc)

def complement : Arc where
  lo := u.hi
  hi := u.lo+2*Real.pi
  pos := by linarith [u.short]
  short := by linarith [u.pos]

lemma completes_complement : Completes u u.complement := ⟨rfl, rfl⟩

namespace Completes
variable {u v : Arc}
variable (e : Completes u v)

include e
lemma mem_closed_union (x : Circle) : x ∈ u.closedArc ∪ v.closedArc := by
  unfold closedArc; rw [← image_union, extent, extent, ← e.mid, ← e.full,
    Icc_union_Icc_eq_Icc u.pos.le (e.mid ▸ e.full ▸ v.pos.le),
    Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]; exact mem_univ _
include e
private lemma exp_injective (k : ℝ) (i : k ∈ Ioo u.lo v.hi) (r) (t : r ∈ Icc u.lo v.hi) :
    Circle.exp k = Circle.exp r → k = r := by
  rcases t.2.lt_or_eq with h|h
  · exact Circle.exp_injOn_Ico (e.full ▸ (show u.lo+ _ - u.lo ≤ _ by linarith [Real.pi_pos]))
      ⟨i.1.le, i.2⟩ ⟨t.1, h⟩
  exact Circle.exp_injOn_Ioc (by rw [← e.full]; linarith) (Ioo_subset_Ioc_self i) ⟨lt_of_lt_of_le (lt_trans i.1 i.2) h.ge, h.le⟩

lemma not_mem_left {x} (p : x ∈ u.closedArc) (k : x ∈ v.closedArc) : x ∉ u.openArc := by
  rintro ⟨t, h, rfl⟩
  obtain ⟨r, j, z⟩ := k
  have q :=
    e.exp_injective t (show t ∈ Ioo u.lo v.hi from ⟨h.1, lt_trans h.2 (e.mid ▸ v.pos)⟩) _
      ⟨le_trans u.pos.le (e.mid ▸ j.1), j.2⟩ z.symm
  exact not_lt_of_ge (e.mid ▸ j.1) (q ▸ h.2)

lemma not_mem_right {x} (p : x ∈ u.closedArc) (k : x ∈ v.closedArc) : x ∉ v.openArc := by
  rintro ⟨t, h, rfl⟩
  obtain ⟨r, j, z⟩ := p
  have q :=
    e.exp_injective t (show t ∈ Ioo u.lo v.hi from ⟨lt_trans u.pos (e.mid ▸ h.1), h.2⟩) _
      ⟨j.1, le_trans j.2 (e.mid ▸ v.pos.le)⟩ z.symm
  exact (q ▸ h.1).not_ge (e.mid ▸ j.2)

lemma ends_meet : u.endR = v.endL := congrArg _ e.mid

lemma closes : u.endL = v.endR := by
  unfold endL endR; rw [← e.full, Circle.exp_add_two_pi]

variable {x : S.X}
include h
lemma angle_eq_endpoint (d : x ∈ (phasedSector T h u a b).carrier ∩
      (phasedSector T h v b a).carrier) :
    faceAngle T x = u.endL ∨ faceAngle T x = u.endR := by
  have q := ((mem_closedSector T h u).1 d.1).2
  exact u.eq_endpoint q (e.not_mem_left q ((mem_closedSector T h v).1 d.2).2)

lemma boundary_agrees (p : x ∈ (phasedSector T h u a b).carrier ∩
      (phasedSector T h v b a).carrier) :
    (phasedSector T h u a b).boundaryFrame x = (phasedSector T h v b a).boundaryFrame x ∧
     (phasedSector T h u a b).boundaryPhase x = (phasedSector T h v b a).boundaryPhase x := by
  rcases e.angle_eq_endpoint T h a b p with i|i
  · obtain ⟨j, k⟩ := u.phasedSector_at_left T h a b x i; obtain ⟨u, v⟩ := v.phasedSector_at_right T h b a x (i.trans e.closes); rw [j, u, k, v]; trivial
  obtain ⟨j, k⟩ := u.phasedSector_at_right T h a b x i; obtain ⟨u, v⟩ := v.phasedSector_at_left T h b a x (i.trans e.ends_meet); rw [j, u, k, v]; trivial

lemma phasedGluing :
    (phasedSector T h v b a).Gluing (phasedSector T h u a b) (tubeRegion T R h) := by
  let A := phasedSector T h u a b; let B := phasedSector T h v b a; let C := tubeRegion T R h
  apply Gluing.rev (A := A) (B := B); constructor
  · change closedRegion T R = closedSector T u R ∪ closedSector T v R; ext x
    exact ⟨fun h' => (e.mem_closed_union (faceAngle T x)).elim
        (fun i => .inl ((mem_closedSector T h u).mpr ⟨h', i⟩))
        (fun i => .inr ((mem_closedSector T h v).mpr ⟨h', i⟩)), fun k => k.elim
        (u.closedSector_subset_closedRegion T ·) (v.closedSector_subset_closedRegion T ·)⟩
  · exact u.openSector_subset_openRegion T
  · exact v.openSector_subset_openRegion T
  · intro x j; exact ⟨j.1, fun s => e.not_mem_left ((mem_closedSector T h u).mp j.1).2 ((mem_closedSector T h v).mp j.2).2 ((mem_openSector T h u).mp s).2⟩
  · intro x j; exact ⟨j.2, fun s => e.not_mem_right ((mem_closedSector T h u).mp j.1).2 ((mem_closedSector T h v).mp j.2).2 ((mem_openSector T h v).mp s).2⟩
  · exact fun x k => (e.boundary_agrees T h a b k).1 ▸ EventuallyEq.rfl
  · exact fun x k => (e.boundary_agrees T h a b k).2 ▸ EventuallyEq.rfl
  · exact fun x => ⟨fun p => (u.phasedSector_off_support T h a b p.1.1 p.1.2).1.symm,
        fun p => (v.phasedSector_off_support T h b a p.1.1 p.1.2).1.symm⟩
  exact fun x => ⟨fun p => (u.phasedSector_off_support T h a b p.1.1 p.1.2).2.symm,
      fun p => (v.phasedSector_off_support T h b a p.1.1 p.1.2).2.symm⟩

end Completes
end Arc

end

end OAI.Geometry.Skein.Sector.Meridian

/-! ## Constant letter in the horizontal trace -/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region
open Arc hiding angleDomain
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (h : R < 1) (a : PhasedBoundaryLink R)

namespace PhasedBoundaryLink
include h
lemma compact_inter {E : Set S.X} (p : IsClosed E) (_u : E ⊆ closedRegion T R) :
    IsCompact ((a.torusSheet T).support∩ E) := by
  have z : (a.torusSheet T).support = standard T '' (univ ×ˢ a.link.support) := by
    ext x; constructor
    · rintro ⟨v, ⟨v', t⟩, rfl⟩; exact mem_image_of_mem _ ⟨trivial, t⟩
    rintro ⟨y, v, rfl⟩; exact (a.read_member T (product_subset_source T h ⟨trivial, openTube_subset_closedTube _ (a.support_subset v.2)⟩)).2 v.2
  rw [z]; exact ((isCompact_univ.prod a.compact).image_of_continuousOn
    ((continuousOn _).mono ((Set.prod_mono Subset.rfl (a.support_subset.trans (openTube_subset_closedTube R))).trans (product_subset_source T h)))).inter_right p

variable (U : Arc)

def sectorId : Region.PhasedFilling (U.phasedSector T h a a) where
  phaseFn := torusPhase a T
  underlying := {
    slots := []
    sheet := a.torusSheet T
    apart := List.Pairwise.nil
    bodies := by simp
    matchSlots := by simp
    bound := by rw [holes_nil,sdiff_empty]; exact a.compact_inter T h (U.phasedSector T h a a).closed (U.closedSector_subset_closedRegion T)
    collar x u := by
      by_cases k : x ∈ openRegion T R
      · rcases U.endpoint_of_mem_boundary T h a a _ u k with d|d; rw [(U.phasedSector_at_left T h a a _ d).1]
        rw [(U.phasedSector_at_right T h a a _ d).1]
      have hc := closedSector_subset_closedRegion T U u.1; exact (a.trivial_outside T h x hc k).1.trans (U.phasedSector_off_support T h a a hc k).1.symm }
  boundary_eq x v := by
    by_cases k : x ∈ openRegion T R
    · rcases U.endpoint_of_mem_boundary T h a a _ v k with d|d; rw [(U.phasedSector_at_left T h a a _ d).2]
      rw [(U.phasedSector_at_right T h a a _ d).2]; try exact EventuallyEq.rfl
    have hc := U.closedSector_subset_closedRegion T v.1; exact (a.trivial_outside T h x hc k).2.trans (U.phasedSector_off_support T h a a hc k).2.symm
  phase := (a.read_phase T h).mono (sdiff_subset.trans (U.closedSector_subset_closedRegion T))

def closure : Region.PhasedFilling (tubeRegion T R h) where
  phaseFn := torusPhase a T
  underlying := {
    slots := []
    sheet := a.torusSheet T
    apart := List.Pairwise.nil
    bodies := by simp
    matchSlots := by simp
    bound := by rw [holes_nil,sdiff_empty]; exact a.compact_inter T h (tubeRegion T R h).closed Subset.rfl
    collar x u := (a.trivial_outside T h x u.1 u.2).1 }
  phase := (a.read_phase T h).mono sdiff_subset
  boundary_eq x v := (a.trivial_outside T h x v.1 v.2).2

lemma sew_identity {V U} (c : Completes U V) :
    (c.phasedGluing T h a a).sew (a.sectorId T h V).cls (a.sectorId T h U).cls =
      (a.closure T h).cls := by
  rw [Gluing.sew_cls]
  let w := c.phasedGluing T h a a
  let A := a.sectorId T h V; let B := a.sectorId T h U
  refine (Region.PhasedFilling.respects _).reparametrization (F := w.gluePhasedFilling A B)
    (.of_agree rfl (fun x t => ?_)) (fun x u => ?_)
  · rcases w.cover ▸ t with k|k; exact (w.glueFilling_left A.underlying B.underlying x k).self_of_nhds
    exact (w.glueFilling_right A.underlying B.underlying x k).self_of_nhds
  rcases (w.cover ▸ u.1 : x∈ _∪_) with k|k; exact (w.gluePhasedFilling_left A B x k).self_of_nhds; exact (w.gluePhasedFilling_right A B x k).self_of_nhds

end PhasedBoundaryLink

end

end OAI.Geometry.Skein.Sector.Meridian

/-! ## The parallel pair index for the **angular** cuts at slot 2|5 -/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region
namespace PhasedBoundaryLink
open Arc
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (h : R < 1)

private def spotChart (x : OpenSolidTorus) (a : Euclidean 2) :
    Manifold.SmoothChart SolidTorusModel OpenSolidTorus :=
  (Manifold.SupportedIsotopy.fullProduct (ofChartAt (Euclidean 1) Circle x.1)
      (refl (Euclidean 2) (Euclidean 2))).trans
    ((ProductCharts.translate SolidTorusModel (0, -a)).toPartialDiffeomorph)

private lemma mem_spotChart_source (x) (a : Euclidean 2) : x ∈ (spotChart x a).source :=
  ⟨⟨mem_ofChartAt_source .., trivial⟩, trivial⟩

lemma pr_smooth :
    ContMDiff 𝓘(ℝ, SolidTorusModel) (𝓡 2) ∞ (Prod.snd : OpenSolidTorus → Euclidean 2) := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

lemma mfderiv_snd (x : OpenSolidTorus) :
    mfderiv 𝓘(ℝ, SolidTorusModel) (𝓡 2) Prod.snd x = Skein.normalProjection 1 := by
  have h := _root_.mfderiv_snd (I := 𝓡 1) (I' := 𝓡 2) (x := x); rw [← modelWithCornersSelf_prod] at h; exact h

private lemma snd_tangent (x) (a y) (h : y ∈ (spotChart x a).source) :
    (Skein.normalProjection 1).comp ((spotChart x a).tangent y) = Skein.normalProjection 1 := by
  let F := (spotChart x a)
  have k :
      mfderiv 𝓘(ℝ, SolidTorusModel) (𝓡 2) ((Skein.normalProjection 1 : SliceModel 1 → Euclidean 2) ∘
          F) y =
      mfderiv 𝓘(ℝ, SolidTorusModel) (𝓡 2) ((fun x : Euclidean 2 => id x + (-a)) ∘ Prod.snd) y := rfl
  rw [mfderiv_comp _ ((Skein.normalProjection 1).contMDiff.mdifferentiable (n:=∞) (by simp) _)
      (F.mdifferentiableAt (by simp) h),
    mfderiv_comp _ ((contDiff_id.add contDiff_const).contMDiff.mdifferentiableAt (n:=∞) (by simp)) (pr_smooth.mdifferentiable (by simp) y)] at k
  rw [mfderiv_eq_fderiv, (Skein.normalProjection 1).hasFDerivAt.fderiv, mfderiv_eq_fderiv] at k
  rw [((hasFDerivAt_id y.2).add_const (-a)).fderiv, mfderiv_snd] at k
  exact k

open Classical in
def singleLink (x : Euclidean 2) : FramedSubmanifold SolidTorusModel OpenSolidTorus 1 where
  support := Prod.snd ⁻¹' {x}
  frame y := if y.2 = x then Skein.normalProjection 1 else 0
  frame_zero_off_support _ k := ite_eq_right k
  exists_flattening_chart y _ := ⟨spotChart y x, mem_spotChart_source _ _, fun u m => ⟨sub_eq_zero, fun k => (ite_eq_left k).trans (snd_tangent y x u m).symm⟩⟩

abbrev locus (s : Bool) := (parallelPoint s).val

def orientedCore (s : Bool) := (singleLink (locus s)).changeFrame (basisOn s)

lemma mem_orientedCore (x : OpenSolidTorus) (s) :
    x ∈ (orientedCore s).support ↔ x.2 = locus s := Iff.rfl

lemma orientedCore_frame (s) (z : OpenSolidTorus) (h : z.2 = locus s) (v : SolidTorusModel) :
    (orientedCore s).frame z v = basisOn s v.2 := by
  change basisOn s ((singleLink (locus s)).frame z v) = _
  rw [show (singleLink (locus s)).frame z = Skein.normalProjection 1 from ite_eq_left h]; rfl

lemma apart : Pairwise (fun s t => Disjoint (orientedCore s).support (orientedCore t).support) := by
  intro s t w; exact Set.disjoint_left.mpr fun _ h p => (parallelPoint_ne w) (Subtype.ext (((mem_orientedCore _ _).1 h).symm.trans ((mem_orientedCore _ _).1 p)))

lemma closed_core (s) : IsClosed (orientedCore s).support :=
  isClosed_singleton.preimage (f := Prod.snd) continuous_snd

def pairedLink : FramedSubmanifold SolidTorusModel OpenSolidTorus 1 :=
  FramedSubmanifold.union orientedCore closed_core apart

lemma pair_frame (u : SolidTorusModel) (z : Circle) (s : Bool) :
    pairedLink.frame (z, locus s) u = basisOn s u.2 := by
  rw [pairedLink, FramedSubmanifold.union_frame _ _ _ (i := s)
      (by exact (mem_orientedCore _ _).mpr rfl)]
  exact orientedCore_frame _ _ rfl _

lemma pair_mem (z : OpenSolidTorus) :
    z ∈ pairedLink.support ↔ ∃ s, z ∈ (orientedCore s).support := by
  rw [pairedLink, FramedSubmanifold.union_support, mem_iUnion]

def pairedPhase := ParallelTori.τ ∘ (Prod.snd : OpenSolidTorus → Euclidean 2)

lemma pairedPhase_off_support {R : ℝ} (h : OppositeFramings.outRadius < R) (x : OpenSolidTorus)
    (k : x ∉ openTube R) :
    pairedPhase =ᶠ[𝓝 x] 1 := by
  have f : OppositeFramings.outRadius < ‖x.2‖ :=
    lt_of_lt_of_le h (not_lt.mp (by simpa [openTube] using k))
  filter_upwards [(continuous_norm.comp (continuous_snd (X := Circle))).continuousAt.eventually
      (lt_mem_nhds f)]
     with y e using (OppositeFramings.pairPhase_eq _ e.le)

private def corePhase (s : Bool) := ParallelTori.ray s ∘ (Prod.snd : OpenSolidTorus → Euclidean 2)

lemma phaseOn_pairedLink : PhaseOn pairedLink univ pairedPhase := by
  intro x _
  by_cases f : x ∈ pairedLink.support
  · obtain ⟨p, q⟩ := x
    obtain ⟨s, h⟩ := (pair_mem _).mp f
    obtain rfl : q = locus s := h
    let M := (p, locus s)
    apply PhaseAt.carried f (n := corePhase s)
    swap
    · exact ((ParallelTori.τ_ray s).comp (f := (Prod.snd : OpenSolidTorus → Euclidean 2))
          (x := M) continuousAt_snd).continuousWithinAt
    refine {
      smooth := ((basisOn s).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp M pr_smooth.contMDiffAt
      tangent := ?_
      vanish := ?_ }
    · rw [corePhase, mfderiv_comp _ ((ParallelTori.ray_diff ..).differentiableAt.mdifferentiableAt)
        (pr_smooth.mdifferentiable (by simp) M),mfderiv_snd, mfderiv_eq_fderiv,(ParallelTori.ray_diff ..).fderiv]
      exact ContinuousLinearMap.ext (fun x => (pair_frame x p s).symm)
    apply mem_nhdsWithin_of_mem_nhds
    have e (t : Bool) : ∀ᶠ x in 𝓝 M, x ∈ (orientedCore t).support → s = t := by
      by_cases h : s = t; exact Eventually.of_forall fun _ _ => h
      filter_upwards [(closed_core t).isOpen_compl.mem_nhds (show M ∈ _ from Set.disjoint_left.mp
            (apart h) ((mem_orientedCore _ s).mpr rfl : M ∈ _))] with x k
      exact fun e => False.elim (k e)
    filter_upwards [eventually_all.mpr e] with x e hx
    obtain ⟨t, h⟩ := (pair_mem x).1 hx
    rw [corePhase, Function.comp_apply, ParallelTori.ray, show x.2 =
        locus s from ((e t h).symm ▸ ((mem_orientedCore _ t).1 h)), sub_self, map_zero]
  apply PhaseAt.bare f
  have h (s : Bool) : x.2 ≠ (parallelPoint s).val := fun w => f ((pair_mem _).2 ⟨s, w⟩)
  exact ((OppositeFramings.continuous_pairPhase basisOn_det (ParallelTori.small _)
        (ParallelTori.small _) (h true) (h false)).comp continuousAt_snd).continuousWithinAt

variable (R) in
def empty : PhasedBoundaryLink R where
  link := FramedSubmanifold.empty _ _ 1
  phaseFn := 1
  support_subset := empty_subset _
  closed := isClosed_empty
  phase _ _ := Phases.PhaseAt.bare id continuousWithinAt_const
  phase_off_support := fun _ _ => EventuallyEq.rfl

def cores (e : OppositeFramings.outRadius < R) : PhasedBoundaryLink R where
  link := pairedLink
  phaseFn := pairedPhase
  support_subset p h := by
    obtain ⟨s, h⟩ := (pair_mem _).1 h
    change p.2 ∈ Metric.ball 0 R
    apply mem_ball_zero_iff.mpr
    rw [(mem_orientedCore _ _).1 h, locus, parallelPoint_norm]; exact lt_trans (by norm_num [OppositeFramings.outRadius]) e
  closed := by rw [pairedLink,FramedSubmanifold.union_support]; exact isClosed_iUnion_of_finite closed_core
  phase := phaseOn_pairedLink
  phase_off_support x := pairedPhase_off_support e x

variable (K : PhasedBoundaryLink R)
include h
-- As subset of ambient cylinder.
lemma empty_closure :
    (empty R).closure T h = Region.TrivialBoundary.empty (P := tubeRegion T R h) .idle := by
  apply Region.PhasedFilling.ext; apply Region.Filling.ext
  · rfl
  · change (Shape.productLink _).pushforward _ = emptySheet S; rw [show Shape.productLink (empty R).link = FramedSubmanifold.empty torusProductModel torusProduct 2 from FramedSubmanifold.ext_frame _ _ rfl]; exact FramedSubmanifold.pushforward_empty _
  rfl

end PhasedBoundaryLink

end

end OAI.Geometry.Skein.Sector.Meridian

/-!
## The insertion in X comes by annular closure

The geometry goes one step further here.
-/

namespace OAI.Geometry.Skein.Sector.Meridian

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.Phases Region
open Arc hiding angleDomain
open Retiming
namespace PhasedBoundaryLink
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (h : R < 1)
    (e : OppositeFramings.outRadius < R) {A : IndexedFilling S}
    (b : SeparatingCut.ParallelTori A T)

include b in

lemma torusSheet_cores : (cores e).torusSheet T = (record A).sheet := by
  let L := cores e; let F := (record A).sheet
  have i (t : torusProduct) (s : Bool) (u : t.2.2 = locus s) : t ∈ (standard T).source := by
    apply (Arc.standard_source T).mpr; exact T.source_contains (show (( (t.1, t.2.1), t.2.2) : TorusTube) ∈ _ from ⟨trivial, u ▸ (parallelPoint s).prop⟩)
  have base : F.support = (L.torusSheet T).support := by
    ext x; constructor
    · intro p; obtain ⟨s, z, rfl⟩ := b.exists_atPoint p
      let m : torusProduct := (z.1, z.2, locus s)
      apply (L.read_member T (i m s rfl)).mpr
      exact (pair_mem m.2).2 ⟨s, (mem_orientedCore m.2 s).2 rfl⟩
    rintro ⟨v, ⟨t, (p : v.2 ∈ L.link.support)⟩, rfl⟩
    obtain ⟨s, g⟩ := (pair_mem _).1 p
    change v.2.2 = locus s at g
    change T.chart ((v.1, v.2.1), v.2.2) ∈ F.support; rw [g]; exact b.atPoint_mem s (v.1, v.2.1)
  apply FramedSubmanifold.ext base.symm; rw [← base]
  rintro x p
  obtain ⟨s, z, rfl⟩ := b.exists_atPoint p; ext v : 1
  let m : torusProduct := (z.1, z.2, locus s)
  obtain ⟨w, rfl⟩ := ((standard T).tangentIso (i m s rfl)).surjective v
  change (L.torusSheet T).frame (standard T m) ((standard T).tangent m w) = _
  rw [L.read_frame T (i m s rfl)]
  change L.link.frame m.2 w.2 = F.frame (T.sliceMap (parallelPoint s) z) ((standard T).tangent m w)
  rw [Arc.standard, tangent_trans tubeAssoc T.chart (i m s rfl), ContinuousLinearMap.comp_apply,
      tubeAssoc_tangent]
  exact (pair_frame w.2 z.2 s).trans (b.frame s z ((w.1, w.2.1), w.2.2)).symm

include h
lemma corePhase_eq (x) (k : x ∈ closedRegion T R) :
    (cores e).torusPhase T x = ParallelTori.tubePhase T x := by
  classical
  rw [ParallelTori.tubePhase, ite_eq_left (mem_chart_target T R h x k)]; rfl

include e b in
omit h in
lemma core_vanishes_outside (_h : R < 1) (x : S.X) (t : x ∉ openRegion T R) :
    ParallelTori.tubePhase T x = 1 ∧ (record A).sheet.frame x = 0 := by
  have s : x ∉ ParallelTori.closedTube T :=
    mt (fun z => image_mono (s := closedProduct OppositeFramings.outRadius) (t := openProduct R)
        (fun _ u => mem_openProduct e u) (show x ∈ T.chart '' closedProduct
          OppositeFramings.outRadius from z)) t
  exact ⟨ParallelTori.tubePhase_off T s, (record A).sheet.frame_zero_off_support x
      (mt (fun p => b.inside p) s)⟩

variable (J : Band) (w : closedRegion T R ⊆ S.gap J.lo J.hi)

theorem insert_corePair (d : ParallelTori.BetweenCuts T J) :
    insertIntoSlab J w (h := h) ((cores e).closure T h).cls = (b.action d).cls := by
  let P := tubeRegion T R h; let G := ambientSlab S J
  let N := trivialBoundary_ambientSlab S J
  let F := b.action d
  let H := G.phasedFilling F
  have t :
      includeFilling (P := P) TrivialBoundary.idle N w ((cores e).closure T h).cls = H.cls := by
    refine includeFilling_cls (P := P) TrivialBoundary.idle N w ((cores e).closure T h) H rfl ?_
      (fun x t => corePhase_eq T h e x t) ?_ ?_
    · exact fun x _ => congrArg (fun y : FramedSubmanifold AmbientSpace S.X 2 => y.frame x)
        (torusSheet_cores T e b)
    · exact fun x t => (core_vanishes_outside (T := T) e b h _ t.2).2.symm
    exact fun x t => (core_vanishes_outside _ e b h _ t.2).1.symm
  change G.enter _ = _; rw [t, Slab.enter_cls]; rfl

end PhasedBoundaryLink

end

end OAI.Geometry.Skein.Sector.Meridian
