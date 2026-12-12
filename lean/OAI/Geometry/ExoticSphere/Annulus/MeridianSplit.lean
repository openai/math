import OAI.Geometry.ExoticSphere.MeridianTrace.ProductSheets
import OAI.Geometry.Skein.Collar.UnitAndStack
import OAI.Geometry.Skein.SeamClosure
import OAI.Geometry.Skein.SeamNormalization.CupCapFactorization

/-!
Adding an empty boundary component identifies the annular action with the chamber action along a
split meridian.
-/

/-! ## The literal meridian split -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily Skein.PhasedTangle Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

namespace EmptyExtension
open _root_.Topology
variable {n : ℕ} (A : OpenManifold n)

abbrev withEmpty := A.sum (OpenManifold.empty n)

def project : (withEmpty A).X → A.X := Sum.elim id isEmptyElim

lemma surjective_inl : Surjective (Sum.inl : A.X → (withEmpty A).X) := by
  rintro (x|x)
  · exact ⟨x, rfl⟩
  · exact isEmptyElim x

lemma bijective_projection : Bijective (project A) := by
  refine ⟨?_, fun x => ⟨Sum.inl x, rfl⟩⟩
  intro x y h
  obtain ⟨x, rfl⟩ := surjective_inl A x
  obtain ⟨y, rfl⟩ := surjective_inl A y
  exact congrArg Sum.inl (show x = y from h)

lemma drop_here (x) : LocalDiffeoAt (withEmpty A) A (project A) x := by
  obtain ⟨x, rfl⟩ := surjective_inl A x
  exact (hereInl ..).of_left .rfl

lemma drop_emb : IsOpenEmbedding (project A) :=
  .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (drop_here A x).smoothAt.continuous)
    (bijective_projection A).1 (LocalDiffeoAt.global (drop_here A)).isOpenMap

variable {A} (c : Manifold.Collars.OrientedBody A)

def extendByEmpty : Collar (withEmpty A).X c.X where
  map := c.manifold.collar.map ∘ Prod.map (project A) id
  emb := c.manifold.collar.emb.comp ((drop_emb A).prodMap .id)
  closed := by
    change IsClosed (range (c.manifold.collar.boundary ∘ project A))
    rw [(bijective_projection A).2.range_comp]
    exact c.manifold.collar.closed

def cell : Manifold.Collars.OrientedBody (withEmpty A) where
  X := c.X
  manifold := {
    collar := extendByEmpty c
    inner := c.manifold.inner
    mem_inner_iff := by
      intro x
      change _ ↔ x ∉ range (c.manifold.collar.boundary ∘ project A)
      rw [(bijective_projection A).2.range_comp]
      exact c.manifold.mem_inner_iff x
    collar_local := by
      intro x
      have h :
          LocalDiffeoAt ((withEmpty A).prod openUnitInterval) (A.prod openUnitInterval)
            (Prod.map (project A) id) x :=
        (drop_here ..).prod localDiffeoAt_id
      have g (z) :
          LocalDiffeoAt (A.prod openUnitInterval) c.manifold.inner.domain c.manifold.innerCollar
            z :=
        c.manifold.collar_local z
      exact (g _).comp h }
  proper := by
    intro d
    change IsClosed ((c.manifold.collar.map ∘ _) '' _)
    have e : Prod.map (project A) id '' {x : (withEmpty A).X × Half | x.2.val ≤ d.val} =
        {x | x.2.val ≤ d.val} := by
      ext
      constructor
      · rintro ⟨x, h, rfl⟩; exact h
      · exact fun h => ⟨(Sum.inl _, _), h, rfl⟩
    rw [image_comp, e]
    exact c.proper d
  orientation := c.orientation

end EmptyExtension

abbrev atlas (Y : Manifold.Collars.OrientedManifold 2) :=
  Skein.SeamNormalization.CircleProduct.refl Y

abbrev seam (Y : Manifold.Collars.OrientedManifold 2) : Seam (MeridianTrace.meridianObject Y) Y :=
  (atlas Y).zeroSeam .bare

def meridianSplit (Y : Manifold.Collars.OrientedManifold 2) : (seam Y).Split where
  body := EmptyExtension.cell Y.cylinder.cell
  join := (atlas Y).join
  complement := (atlas Y).complement
  enter x t := (congrArg _ (cylinder_rise_inl x t)).trans ((atlas Y).enter x t)
  leave x t := (congrArg _ (cylinder_rise_inr x t)).trans ((atlas Y).leave x t)
  outside x := isEmptyElim (show (OpenManifold.empty 2).X from x)

variable (p q : SurfacePoints .bare Y)

abbrev chamber := (meridianSplit Y).cutColor p q

private lemma ends_agree (s : PhasedSite .bare) (u : s.piece.inside.X → Circle) (e : u = 1) :
    CollarPhase u s.ends.phase := by
  rw [e, s.ends.compatiblePhase.bare_eq_one rfl]
  exact ⟨halfDepth, fun _ _ => rfl⟩

private lemma pullback_boundary :
    pullFrame Y.cylinder.bd Sum.inl (chamber p q).site.ends.points.w =
      (intervalColor p q).site.ends.points.w :=
  funext fun x => congrArg Fiber.frame ((send_eq ..).mp
    (sumLabels_inl (sumLabels p q) (MeridianTrace.meridianObject Y).ends x).symm)

private lemma collar (w : Frame (cylinder Y)) :
    Collared (meridianSplit Y).cutPiece w (chamber p q).site.ends.points.w ↔
      Collared Y.cylinder w (intervalColor p q).site.ends.points.w := by
  unfold Collared
  refine exists_congr fun d => ?_
  let M := (meridianSplit Y).cutPiece
  let e : Y.cylinder.bd.X → M.bd.X := Sum.inl
  have s : Surjective (Prod.map e (id (α := OpenUnit))) :=
    (EmptyExtension.surjective_inl _).prodMap surjective_id
  rw [s.forall]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  have h : LocalDiffeoAt Y.cylinder.bd M.bd e x.1 := hereInl ..
  have he := h.prod (localDiffeoAt_id (A := openUnitInterval) (x := x.2))
  have g (z) : LocalDiffeoAt (M.bd.prod openUnitInterval) (cylinder Y) M.body.innerCollar z :=
    M.body.collar_local z
  rw [← he.cancel, he.smoothAt.pullFrame_comp (g _).smoothAt,
      he.smoothAt.pullFrame_comp smoothAt_fst,
    ← pullback_boundary, smoothAt_fst.pullFrame_comp h.smoothAt]
  rfl

def asChamber : UnaryOp (intervalColor p q).site (chamber p q).site where
  underlying := {
    s := Manifold.Collars.OrientedEmbedding.refl Y.cylinder.inside
    obj a := ⟨a.w, a.neat, (collar ..).mpr a.collar, a.relCompact⟩
    inner _ := pullFrame_id _
    outside _ _ x h := (h ⟨x, rfl⟩).elim }
  phaseData a := ⟨a.phase, a.compatiblePhase, ends_agree _ _ (a.compatiblePhase.bare_eq_one rfl), a.compactSupport⟩
  «over» _ := rfl
  out _ _ x h := (h ⟨x, rfl⟩).elim

def asAction : UnaryOp (chamber p q).site (intervalColor p q).site where
  underlying := {
    s := Manifold.Collars.OrientedEmbedding.refl Y.cylinder.inside
    obj a := ⟨a.w, a.neat, (collar ..).mp a.collar, a.relCompact⟩
    inner _ := pullFrame_id _
    outside _ _ x h := (h ⟨x, rfl⟩).elim }
  phaseData a := ⟨a.phase, a.compatiblePhase, ends_agree _ _ (a.compatiblePhase.bare_eq_one rfl), a.compactSupport⟩
  «over» _ := rfl
  out _ _ x h := (h ⟨x, rfl⟩).elim

lemma action_chamber (a) : (asAction p q).obj ((asChamber p q).obj a) = a := rfl

lemma chamber_action (a) : (asChamber p q).obj ((asAction p q).obj a) = a := rfl

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open Filter _root_.Topology
open scoped ContDiff

private lemma glue (x : ℝ) (p q : Manifold.Collars.IncreasingDiffeo) (e : p.fn =ᶠ[𝓝 x] q.fn) :
    ∃ r : Manifold.Collars.IncreasingDiffeo, (∀ y ≤ x, r y = p y) ∧ (∀ y ≥ x, r y = q y) := by
  let f y := if y ≤ x then p y else q y
  have l y (h : y ≤ x) : f y = p y := ite_eq_left h
  have t y (h : y ≥ x) : f y = q y := by
    rcases h.eq_or_lt with h|h
    · rw [← h]; exact (l _ le_rfl).trans e.self_of_nhds
    · exact ite_eq_right h.not_ge
  have s y : ContDiffAt ℝ ∞ f y ∧ 0 < deriv f y := by
    obtain ⟨r, h⟩ : ∃ r : Manifold.Collars.IncreasingDiffeo, f =ᶠ[𝓝 y] r.fn := by
      rcases lt_trichotomy y x with h|rfl|h
      · exact ⟨p, (eventually_le_nhds h).mono fun _ hz => l _ hz⟩
      · refine ⟨p, e.mono fun z ez => ?_⟩
        unfold f; split
        · rfl
        · exact ez.symm
      · exact ⟨q, (eventually_ge_nhds h).mono fun _ hz => t _ hz⟩
    exact ⟨r.smooth.contDiffAt.congr_of_eventuallyEq h, by rw [h.deriv_eq]; exact r.speed _⟩

  have sf := contDiff_iff_contDiffAt.mpr fun y => (s y).1
  exact ⟨⟨f, sf, fun y => (s y).2, sf.continuous.surjective
    (q.top.congr' ((eventually_ge_atTop x).mono fun _ h => (t _ h).symm))
    (p.bot.congr' ((eventually_le_atBot x).mono fun _ h => (l _ h).symm))⟩, l, t⟩

def baseStrip (b : Bool) : CollarProfile :=
  ⟨Manifold.Collars.IncreasingDiffeo.affine (3/8) (-(endpoint b)*5/8) (by norm_num),
    by cases b <;> norm_num [Manifold.Collars.IncreasingDiffeo.affine, endpoint],
    by cases b <;> norm_num [Manifold.Collars.IncreasingDiffeo.affine, endpoint]⟩

lemma baseStrip_e : baseStrip true (-1) = -1 := by
  norm_num [baseStrip, Manifold.Collars.IncreasingDiffeo.affine, endpoint]

lemma baseStrip_w : baseStrip false 1 = 1 := by
  norm_num [baseStrip, Manifold.Collars.IncreasingDiffeo.affine, endpoint]

lemma slot_eq (b : Bool) :
    (meridianSplit Y).slot b = Prod.map id (baseStrip b).bandMap := by
  funext ⟨x, t⟩
  refine ((meridianSplit Y).face_slot b x t).trans ?_
  cases b
  · refine (cylinder_rise_inr x (deep _ t)).trans
      (Prod.ext rfl (Subtype.ext ?_))
    change -((deep false t).val-1) = 3/8*t.val + (- -1)*5/8
    rw [deep_false, contractProfile_apply, halfProfile_apply, endpoint]; ring
  · refine (cylinder_rise_inl x (deep _ t)).trans
      (Prod.ext rfl (Subtype.ext ?_))
    change (deep true t).val-1 = 3/8*t.val + (-1)*5/8
    rw [deep_true, contractProfile_apply, halfProfile_apply, endpoint]; ring

variable {b : Bool}

private lemma exists_strip_extension (u : SideAttachment b) :
    ∃ r : CollarProfile, (∀ t ∈ Icc (-1 : ℝ) 1, r (baseStrip b t) = baseStrip b (u.profile t)) ∧
      EqOn r.bandMap id (range (baseStrip b).bandMap)ᶜ := by
  let a := baseStrip b
  have e := (CollarProfile.fixesEnd_one_iff _ _).mp u.fixesEnd
  let q : Manifold.Collars.IncreasingDiffeo := (a.symm.trans u.profile.toIncreasingDiffeo).trans a.toIncreasingDiffeo
  have k t : q (a t) = a (u.profile t) := by
    change a (u.profile (a.symm (a t))) = _
    rw [a.left]
  have h : q.fn =ᶠ[𝓝 (a (endpoint b))] id := by
    have j : Tendsto a.symm.fn (𝓝 (a (endpoint b))) (𝓝 (endpoint b)) := by
      simpa only [ContinuousAt, a.left] using a.symm.continuous.continuousAt (x := a (endpoint b))
    filter_upwards [j.eventually e] with y hy using (congrArg a.fn hy).trans (a.right y)
  cases b
  · have top : a 1 = 1 := baseStrip_w
    obtain ⟨r, l, g⟩ := glue (a (-1)) .refl q h.symm
    have m t (ht : -1 ≤ t) := (g _ (a.mono ht)).trans (k t)
    have high : r 1 ≤ 1 := by
      calc r 1 = a (u.profile 1) := (congrArg r.fn top).symm.trans (m _ (by norm_num))
           _ ≤ 1 := (a.mono u.profile.high).trans a.high
    refine ⟨⟨r, (l _ a.low).ge, high⟩, fun t ht => m _ ht.1, ?_⟩
    rw [CollarProfile.range_bandMap]
    exact fun t ht => Subtype.ext (l _ (not_lt.mp fun hs =>
      ht ⟨hs, top.symm ▸ t.prop.2⟩))
  · have low : a (-1) = -1 := baseStrip_e
    obtain ⟨r, g, l⟩ := glue (a 1) q .refl h
    have m t (ht : t ≤ 1) := (g _ (a.mono ht)).trans (k t)
    have low' : -1 ≤ r (-1) := by
      calc (-1:ℝ) ≤ a (u.profile (-1)) := a.low.trans (a.mono u.profile.low)
           _ = r (-1) := (m _ (by norm_num)).symm.trans (congrArg r.fn low)
    refine ⟨⟨r, low', (l _ a.high).le⟩, fun t ht => m _ ht.2, ?_⟩
    rw [CollarProfile.range_bandMap]
    exact fun t ht => Subtype.ext (l _ (not_lt.mp fun hs =>
      ht ⟨low.symm ▸ t.prop.1, hs⟩))

def outerStrip (u : SideAttachment b) := baseStrip b * u.intervalProfile

def middleStrip (u : SideAttachment b) : CollarProfile := (exists_strip_extension u).choose

lemma middleStrip_baseStrip (u : SideAttachment b) :
    ∀ t ∈ Icc (-1 : ℝ) 1, middleStrip u (baseStrip b t) = baseStrip b (u.profile t) :=
  (exists_strip_extension u).choose_spec.1

lemma middleStrip_belt (u : SideAttachment b) (t : Band) :
    (middleStrip u).bandMap ((baseStrip b).bandMap t) = (baseStrip b).bandMap
      (u.profile.bandMap t) :=
  Subtype.ext (middleStrip_baseStrip u _ ⟨t.prop.1.le, t.prop.2.le⟩)

lemma middleStrip_e (u : SideAttachment true) :
    middleStrip u (-1) = baseStrip true (u.profile (-1)) := by
  simpa only [baseStrip_e] using middleStrip_baseStrip u (-1) (by norm_num)

lemma middleStrip_w (u : SideAttachment false) :
    middleStrip u 1 = baseStrip false (u.profile 1) := by
  simpa only [baseStrip_w] using middleStrip_baseStrip u 1 (by norm_num)

def entry (u : SideAttachment true) : VerticalStack.Pair :=
  ⟨outerStrip u, middleStrip u, by unfold CollarProfile.Before; rw [middleStrip_e]; exact (baseStrip true).mono u.east⟩

def exit (u : SideAttachment false) : VerticalStack.Pair :=
  ⟨middleStrip u, outerStrip u, by unfold CollarProfile.Before; rw [middleStrip_w]; exact (baseStrip false).mono u.west⟩

abbrev slot (Y : Manifold.Collars.OrientedManifold 2) (s : CollarProfile) :=
  Prod.map (id (α := Y.X)) s.bandMap

lemma slot_decomposition (u : SideAttachment b) {f g}
    (h : (meridianSplit Y).InsertsCylinder u f g) :
    f = slot Y (outerStrip u) ∧ g = slot Y (middleStrip u) := by
  refine ⟨by rw [h.slot_eq_reparametrized, slot_eq]; rfl, ?_⟩
  funext z
  by_cases hz : z ∈ range ((meridianSplit Y).slot b)
  · obtain ⟨⟨y, t⟩, rfl⟩ := hz
    rw [h.reparametrization.slot, u.profiles_self, slot_eq]
    exact Prod.ext rfl (middleStrip_belt u t).symm
  rw [h.fixes hz]
  rw [slot_eq] at hz
  exact Prod.ext rfl ((exists_strip_extension u).choose_spec.2 (show z.2 ∉
        range (baseStrip b).bandMap from
    fun ⟨t, ht⟩ => hz ⟨(z.1, t), Prod.ext rfl ht⟩)).symm

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.CapPairing
open Manifold.Gluing Manifold.Cutting Set Function
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.PhasedTangle hiding CollarDomain
open Skein.Cylinder
open Skein.Collar Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2}

open Skein.SeamAction

variable (p q r : SurfacePoints .bare Y) (P : VerticalStack.Pair)

lemma read_front (t : Band) (h : t.val ≤ P.lowerProfile (-1)) :
    GapLabels (stackUnaryExpression p q r P).expression id p t := by
  apply (canonicalLabels .bare Y).realization.labels_at_gaps
    (@VerticalStack.stackSchedule (labelGrammar .bare Y) p q r P) () t 0 _ p rfl
  exact ⟨fun _ => h, fun _ => (h.trans (P.lowerProfile.mono (by norm_num))).trans P.before, rfl⟩

lemma read_mid (t : Band) (h : P.lowerProfile 1 ≤ t.val) (k : t.val ≤ P.upperProfile (-1)) :
    GapLabels (stackUnaryExpression p q r P).expression id q t := by
  apply (canonicalLabels .bare Y).realization.labels_at_gaps
    (@VerticalStack.stackSchedule (labelGrammar .bare Y) p q r P) () t 1 _ q rfl
  exact ⟨fun _ => h, fun _ => k, rfl⟩

lemma read_back (t : Band) (h : P.upperProfile 1 ≤ t.val) :
    GapLabels (stackUnaryExpression p q r P).expression id r t := by
  apply (canonicalLabels .bare Y).realization.labels_at_gaps
    (@VerticalStack.stackSchedule (labelGrammar .bare Y) p q r P) () t 2 _ r rfl
  exact ⟨fun _ => le_trans P.before ((P.upperProfile.mono (by norm_num)).trans h), fun _ => h, rfl⟩

abbrev east (u : SideAttachment true) := (meridianSplit Y).leftOperation p q r u

abbrev west (u : SideAttachment false) := (meridianSplit Y).rightOperation p q r u

private lemma east_front (u : SideAttachment true) (t : Band) (h : t.val ≤ u.intervalProfile (-1)) :
    GapLabels (east p q r u).expression ((meridianSplit Y).slot true) p t := by
  apply ((meridianSplit Y).realization (incidenceDiagramMarkingAssignment .bare Y)).labels_at_gaps
    (@SingleSeam.left (incidenceDiagram .bare Y) p q r u) true t 0 _ p rfl
  exact ⟨fun _ => h, fun _ => (h.trans (u.intervalProfile.mono (by norm_num))).trans u.east, rfl⟩

private lemma west_back (u : SideAttachment false) (t : Band) (h : u.intervalProfile 1 ≤ t.val) :
    GapLabels (west p q r u).expression ((meridianSplit Y).slot false) r t := by
  apply ((meridianSplit Y).realization (incidenceDiagramMarkingAssignment .bare Y)).labels_at_gaps
    (@SingleSeam.right (incidenceDiagram .bare Y) p q r u) false t 2 _ r rfl
  exact ⟨fun _ => le_trans u.west ((u.intervalProfile.mono (by norm_num)).trans h), fun _ => h, rfl⟩

private lemma gap {b} {u : SideAttachment b} {f g} (h : (meridianSplit Y).InsertsCylinder u f g)
    {z} (hf : z ∉ range f) (hg : z ∉ range g) :
    ∃ y t, z = (meridianSplit Y).slot b (y, t) ∧
      (t.val ≤ u.intervalProfile (-1) ∨ u.intervalProfile 1 ≤ t.val) ∧
      (t.val ≤ u.profile (-1) ∨ u.profile 1 ≤ t.val) := by

  obtain ⟨⟨y, t⟩, rfl⟩ : z ∈ range ((meridianSplit Y).slot b) :=
    by_contradiction fun no => hg ⟨z, h.fixes no⟩
  refine ⟨_, _, rfl, ?_, ?_⟩
  · by_contra! k
    obtain ⟨s,rfl⟩ : t ∈ range u.intervalProfile.bandMap := by rw [CollarProfile.range_bandMap]; exact k
    rw [h.slot_eq_reparametrized] at hf
    exact hf ⟨(y, s), rfl⟩
  · by_contra! k
    obtain ⟨s,rfl⟩ : t ∈ range u.profile.bandMap := by rw [CollarProfile.range_bandMap]; exact k
    exact hg ⟨(meridianSplit Y).slot b (y, s), by rw [h.reparametrization.slot, u.profiles_self]⟩

variable {p r}

private lemma frames_agree_on_gap {b t} (y : Y.X)
    {a c : BoundaryColor .bare} {f : BinaryExpression a c (chamber p r)}
    (i : PhasedTangle a.site) (j : PhasedTangle c.site)
    (k : PhasedTangle (intervalColor p q).site) (l : PhasedTangle (intervalColor q r).site)
      (v : SurfacePoints .bare Y)
    (hf : GapLabels f.expression ((meridianSplit Y).slot b) v t)
    (hg : GapLabels (stackUnaryExpression p q r P).expression id v ((baseStrip b).bandMap t)) :
    (f.two.obj i j).tangle.w ((meridianSplit Y).slot b (y, t)) =
      ((stackUnaryExpression p q r P).two.obj k l).tangle.w ((meridianSplit Y).slot b (y, t)) := by
  rw [slot_eq] at *
  let z := (y, (baseStrip b).bandMap t)
  have h := hf.localDiffeo y
  have h₁ : (f.two.obj i j).tangle.w z = pullFrame (cylinder Y) Prod.fst v.points.w z := by
    apply h.cancel.mp
    refine Eq.trans ?_ (h.smoothAt.pullFrame_comp smoothAt_fst v.points.w).symm
    exact congrArg Fiber.frame (hf.two_field i j y)
  have h₂ : pullFrame (cylinder Y) id ((stackUnaryExpression p q r P).two.obj k l).tangle.w z =
      pullFrame (cylinder Y) Prod.fst v.points.w z :=
    congrArg Fiber.frame (hg.two_field _ _ y)
  rw [pullFrame_id] at h₂
  exact h₁.trans h₂.symm

variable {q}

lemma east_off (u : SideAttachment true) {z}
    (l : z ∉ range (east p q r u).two.leftEmbedding.f)
    (r' : z ∉ range (east p q r u).two.rightEmbedding.f)
    (i j k m) :
    ((east p q r u).two.obj i j).tangle.w z =
      ((stackUnaryExpression p q r (entry u)).two.obj k m).tangle.w z := by
  obtain ⟨y, t, rfl, a, h⟩ := gap ((meridianSplit Y).leftOperation_insertsCylinder p q r u) l r'
  rw [show u.profile 1 = 1 from u.fixesEnd.endpoint_eq] at h
  have hh := h.resolve_right (not_le.mpr t.prop.2)
  by_cases s : t.val ≤ u.intervalProfile (-1)
  · exact frames_agree_on_gap _ _ y i j k m p (east_front _ _ _ _ _ s)
      (read_front _ _ _ _ _ ((baseStrip true).mono s))
  have k' := a.resolve_left s
  exact frames_agree_on_gap _ _ y i j k m q ((meridianSplit Y).leftOperation_read _ _ _ _ _ k' hh)
    (read_mid _ _ _ _ _ ((baseStrip true).mono k') (((baseStrip true).mono hh).trans (middleStrip_e _).ge))

lemma west_off (u : SideAttachment false) {z}
    (l : z ∉ range (west p q r u).two.leftEmbedding.f)
    (r' : z ∉ range (west p q r u).two.rightEmbedding.f)
    (i j k m) :
    ((west p q r u).two.obj i j).tangle.w z =
      ((stackUnaryExpression p q r (exit u)).two.obj k m).tangle.w z := by
  obtain ⟨y, t, rfl, a, h⟩ := gap ((meridianSplit Y).rightOperation_insertsCylinder p q r u) l r'
  rw [show u.profile (-1) = -1 from u.fixesEnd.endpoint_eq] at h
  have hh := h.resolve_left (not_le.mpr t.prop.1)
  by_cases s : u.intervalProfile 1 ≤ t.val
  · exact frames_agree_on_gap _ _ y i j k m r (west_back _ _ _ _ _ s)
      (read_back _ _ _ _ _ ((baseStrip false).mono s))
  have k' := a.resolve_right s
  exact frames_agree_on_gap _ _ y i j k m q ((meridianSplit Y).rightOperation_read _ _ _ _ _ hh k')
    (read_mid _ _ _ _ _ ((middleStrip_w _).le.trans ((baseStrip false).mono hh)) ((baseStrip false).mono k'))

variable (p q r)

lemma stack_l : (stackUnaryExpression p q r P).two.leftEmbedding.f = slot Y P.lowerProfile := by
  rw [(stackUnaryExpression p q r P).two_l _ ((stackPlacement ..).has (stackPlacement_mem ..))]
  exact stackPlacement_l ..

lemma stack_r : (stackUnaryExpression p q r P).two.rightEmbedding.f = slot Y P.upperProfile := by
  rw [(stackUnaryExpression p q r P).two_r _ ((stackPlacement ..).has (stackPlacement_mem ..))]
  exact stackPlacement_r ..

lemma east_l (u : SideAttachment true) :
    (east p q r u).two.leftEmbedding.f = (stackUnaryExpression p q r
        (entry u)).two.leftEmbedding.f :=
  (slot_decomposition u ((meridianSplit Y).leftOperation_insertsCylinder p q r u)).1.trans
    (stack_l p q r (entry u)).symm

lemma east_r (u : SideAttachment true) :
    (east p q r u).two.rightEmbedding.f = (stackUnaryExpression p q r
        (entry u)).two.rightEmbedding.f :=
  (slot_decomposition u ((meridianSplit Y).leftOperation_insertsCylinder p q r u)).2.trans
    (stack_r p q r (entry u)).symm

lemma west_l (u : SideAttachment false) :
    (west p q r u).two.leftEmbedding.f = (stackUnaryExpression p q r
        (exit u)).two.rightEmbedding.f :=
  (slot_decomposition u ((meridianSplit Y).rightOperation_insertsCylinder p q r u)).1.trans
    (stack_r p q r (exit u)).symm

lemma west_r (u : SideAttachment false) :
    (west p q r u).two.rightEmbedding.f = (stackUnaryExpression p q r
        (exit u)).two.leftEmbedding.f :=
  (slot_decomposition u ((meridianSplit Y).rightOperation_insertsCylinder p q r u)).2.trans
    (stack_l p q r (exit u)).symm

variable {p q r}

lemma eq_of_wire_eq {s : PhasedSite .bare} {a b : PhasedTangle s}
    (h : a.tangle.w = b.tangle.w) : a = b :=
  PhasedTangle.ext h ((a.compatiblePhase.bare_eq_one rfl).trans
      (b.compatiblePhase.bare_eq_one rfl).symm)

private lemma compare {f : Y.cylinder.inside.X → Y.cylinder.inside.X}
    {g} (hf : ∀ x, LocalDiffeoAt (cylinder Y) (cylinder Y) f x)
    (e : f = g) {w w' p : Frame (cylinder Y)}
    (h : pullFrame (cylinder Y) f w = p)
    (k : pullFrame (cylinder Y) g w' = p)
    {z} (m : z ∈ range f) :
    w z = w' z := by
  subst g; obtain ⟨x, rfl⟩ := m
  exact (hf x).cancel.mp (congrFun (h.trans k.symm) x)

lemma east_chain (u : SideAttachment true)
    (i : PhasedTangle (intervalColor p q).site) (j : PhasedTangle (chamber q r).site) :
    (asAction p r).obj ((east p q r u).two.obj i j) =
    (stackUnaryExpression p q r (entry u)).two.obj i ((asAction q r).obj j) := by
  let f := (east p q r u).two
  let g := (stackUnaryExpression p q r (entry u)).two
  let k := (asAction q r).obj j
  refine eq_of_wire_eq (funext fun z => ?_)
  by_cases l : z ∈ range f.leftEmbedding.f
  · exact compare f.leftEmbedding.preservesOrientation.regular (east_l p q r u)
      (f.underlying.innerL i.tangle j.tangle) (g.underlying.innerL i.tangle k.tangle) l
  by_cases w : z ∈ range f.rightEmbedding.f
  · exact compare f.rightEmbedding.preservesOrientation.regular (east_r p q r u)
      (f.underlying.innerR i.tangle j.tangle) (g.underlying.innerR i.tangle k.tangle) w
  exact east_off u l w i j i k

lemma west_chain (u : SideAttachment false)
    (i : PhasedTangle (intervalColor q r).site) (j : PhasedTangle (chamber p q).site) :
    (asAction p r).obj ((west p q r u).two.obj i j) =
    (stackUnaryExpression p q r (exit u)).two.obj ((asAction p q).obj j) i := by
  let f := (west p q r u).two
  let g := (stackUnaryExpression p q r (exit u)).two
  let k := (asAction p q).obj j
  refine eq_of_wire_eq (funext fun z => ?_)
  by_cases l : z ∈ range f.leftEmbedding.f
  · exact compare f.leftEmbedding.preservesOrientation.regular (west_l p q r u)
      (f.underlying.innerL i.tangle j.tangle) (g.underlying.innerR k.tangle i.tangle) l
  by_cases w : z ∈ range f.rightEmbedding.f
  · exact compare f.rightEmbedding.preservesOrientation.regular (west_r p q r u)
      (f.underlying.innerR i.tangle j.tangle) (g.underlying.innerL k.tangle i.tangle) w
  exact west_off u l w i j k i

end Annulus.CapPairing

end

end OAI.Geometry.ExoticSphere
