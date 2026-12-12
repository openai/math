import OAI.Geometry.Skein.Projection.SeparatedInputs
import OAI.Geometry.Skein.TangleMovie.Locality
import OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation
import OAI.Geometry.Skein.TangleMovie.SeparatingPlane

/-!
Compatible presentations of the two halves of a split link identify the cut product with the Künneth
pairing. Its linearization is bijective.
-/

namespace OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

noncomputable section
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles Projection Projection.BallEvaluation
open Skein MovieEvaluation BallOperations
open _root_.OAI.Geometry.Skein.DiskReading (Filling IndexedFilling includeLabel Slot EvaluationLaws)
open SignedMovie

open Lee.BasedTangle Lee.Diagram

section drop
/-- Drop the trailing unit. -/
def rightUnitMap (X : FilteredComplex) : FilteredMap (X.tensor .unitComplex) X :=
  .evaluate (.layout (.right X))

variable {X Y : FilteredComplex}

lemma realizes_rightUnitMap (s : ClosedTangles.RealizedComplex X) :
    SignedMovie.Realizes (s.pair .vacuum) s (.identity s.word) (rightUnitMap X) := by
  have h := (Realizes.right s).1
  refine ⟨.layout (.right X), ?_, ?_⟩
  · change ClosedTangles.Realizes _ _ _ (.identity (s.word.cat ClosedTangles.emptyWord)) at h
    rw [Word.cat_nil] at h
    exact h
  · change _ = Gauge.normalize (s.word.cat ClosedTangles.emptyWord) s.word (rightUnitMap _)
    unfold Gauge.normalize
    rw [Word.cat_nil, show (rightUnitMap _).shift = 0 from rfl, Gauge.scalar_self,
        FilteredMap.scale_one]

lemma rightUnitMap_pair (x : Homology X) :
    (rightUnitMap X).homologyMap (Homology.pair _ _ x Homology.unit) = x := by
  have h : (rightUnitMap X).homologyMap.comp ((Homology.pair _ _).flip Homology.unit) = .id := by
    refine Homology.hom_ext fun t z c => ?_
    change (rightUnitMap X).homologyMap (Homology.pair _ _ (Homology.cycleClass _ _ c)
      (Homology.cycleClass _ _ FilteredComplex.vacuum_isCycle)) = Homology.cycleClass _ _ c
    rw [Homology.pair_cycleClass, FilteredMap.homologyMap_cycleClass]
    exact Homology.toTotal_injective _ (by
      rw [Homology.toTotal_cycleClass, Homology.toTotal_cycleClass]
      exact congrArg _ (FilteredComplex.BasisIso.right_pair ..))
  exact LinearMap.congr_fun h x

variable {p : ClosedMap}

lemma precompose_rightUnitMap {s : ClosedTangles.RealizedComplex X}
    {t : ClosedTangles.RealizedComplex Y} {a : FilteredMap X Y}
    (r : SignedMovie.Realizes s t p a) : SignedMovie.Realizes (s.pair .vacuum) t p
      ((rightUnitMap X).thenMap a) := by
  have h := (realizes_rightUnitMap s).comp r
  rwa [←r.endpoints.1, MovieMap.identity_comp] at h

def tensorRightUnitMap (X Y : FilteredComplex) := (FilteredMap.id X).tensor (rightUnitMap Y)

lemma precompose_tensorRightUnitMap {Z : FilteredComplex} {s : ClosedTangles.RealizedComplex X}
    {t : ClosedTangles.RealizedComplex Y} {w : ClosedTangles.RealizedComplex Z}
    {a : FilteredMap (X.tensor Y) Z}
    (r : SignedMovie.Realizes (s.pair t) w p a) :
    SignedMovie.Realizes (s.pair (t.pair .vacuum)) w p ((tensorRightUnitMap X Y).thenMap a) := by
  have h := ((Realizes.id s).tensor (realizes_rightUnitMap t)).comp r
  rw [MovieMap.horizontal_identity] at h
  have k : s.word.cat t.word = p.source := r.endpoints.1.symm
  rw [k, MovieMap.identity_comp] at h
  exact h

end drop

variable {V : GradedSpaces} (v : LabelSystem V)
variable {K L R : FramedLink} {s : LinkPresentation L} {z : LinkPresentation K}
  {f : UnaryDrawing L K}

open Locality (unaryDrawing nullaryDrawing)

theorem evaluate_unary {a} (h : LinkPresentation.RepresentsUnary s z f a)
    (i) (x : V.Component L i) :
    v.presentationEquiv z (unaryDrawing (H := ballData v) f i x).evaluation =
    a.homologyMap (v.presentationEquiv s (V.includeComponent _ i x)) := by
  obtain ⟨_, w, g⟩ := h
  let i' := InputTensor.cons
    (v := v) ⟨f.ball 0, L, i, x⟩ s .nil
  have t := i'.evaluation_eq (f := unaryDrawing f i x) (z := z) ⟨_, w, precompose_rightUnitMap g⟩
  rw [FilteredMap.homologyMap_thenMap, LinearMap.comp_apply, rightUnitMap_pair] at t; exact t

def lowArityEvaluation : Locality.LowArityEvaluation (ballData v) where
  unaryMap := v.unaryMap
  nullaryValue := v.nullaryValue
  unaryMap_incl {L K} f i x :=
    let h := (v.presentation L).represents_unaryMap (v.presentation K) f
    (v.presentationEquiv (v.presentation K)).injective <|
      (v.unaryMap_in_presentation h _).trans (evaluate_unary v h i x).symm
  nullaryValue_eq {K} f :=
    let h := (v.presentation K).represents_nullaryMap f
    (v.presentationEquiv (v.presentation K)).injective <|
      (v.nullaryValue_in_presentation h).trans (InputTensor.nil.evaluation_eq
        (v := v) (f := nullaryDrawing (ballData v) f) (z := v.presentation K) h).symm

theorem evaluate_binary {f : DiskReading.Filling (ballData v) K} {t : LinkPresentation R}
    (u w) {a}
    (r : NormalizedEvaluation.RepresentsMap (s.realization.pair t.realization) [s.inputBall u,
          t.inputBall w] z f.sheet a)
    (i j) (x : V.Component L i) (y : V.Component R j)
    (o : f.holes = [⟨u, L, i, x⟩, ⟨w, R, j, y⟩]) :
    v.presentationEquiv z f.evaluation =
      a.homologyMap (Homology.pair _ _ (v.presentationEquiv s (V.includeComponent _ i x))
          (v.presentationEquiv t (V.includeComponent _ j y))) := by
  obtain ⟨_, g, h⟩ := r
  have t := InputTensor.cons ⟨u, L, i, x⟩ s (.cons ⟨w, R, j, y⟩ t (v := v) .nil)
  rw [←o] at t
  have k := t.evaluation_eq (f := f) (z := z) ⟨_, g, precompose_tensorRightUnitMap h⟩

  rw [FilteredMap.homologyMap_thenMap, tensorRightUnitMap, LinearMap.comp_apply,
      FilteredMap.homologyMap_tensor, FilteredMap.homologyMap_id, rightUnitMap_pair] at k
  exact k

theorem evaluate_splitDrawing (d : BinaryDrawing L R K) {t : LinkPresentation R} {a}
    (r : NormalizedEvaluation.RepresentsMap (s.realization.pair t.realization)
       [s.inputBall (d.left.ball 0), t.inputBall (d.right.ball 0)]
       z d.drawing.surface a)
    (x y) :
    v.presentationEquiv z (Locality.splitProduct (evaluationLaws v) d.split (v.unaryMap d.left x)
        (v.unaryMap d.right y)) =
    a.homologyMap (Homology.pair _ _ (v.presentationEquiv s x) (v.presentationEquiv t y)) := by
  let k := Locality.splitProduct (evaluationLaws v) d.split
  let M := v.presentationEquiv z
  let p := Homology.pair s.complex t.complex
  refine Locality.ext_on_pieces (H := ballData v)
    (l := M.toLinearMap.comp ((k.flip (v.unaryMap d.right y)).comp (v.unaryMap d.left)))
    (r := a.homologyMap.comp ((p.flip (v.presentationEquiv t y)).comp (v.presentationEquiv s).toLinearMap))
    (fun i x => ?_) x
  let h := includeLabel (ballData v) L i x
  refine Locality.ext_on_pieces (H := ballData v)
    (l := M.toLinearMap.comp ((k (v.unaryMap d.left h)).comp (v.unaryMap d.right)))
    (r := a.homologyMap.comp ((p (v.presentationEquiv s h)).comp (v.presentationEquiv t).toLinearMap))
    (fun j y => ?_) y
  have e : Locality.splitProduct (evaluationLaws v) d.split (v.unaryMap d.left h)
      (v.unaryMap d.right (includeLabel (ballData v) _ _ y)) = (Locality.binaryDrawing d i j x y).evaluation :=
    (congrArg₂ (fun x y => k x y)
      ((lowArityEvaluation v).unaryMap_incl d.left i x) ((lowArityEvaluation v).unaryMap_incl d.right j y)).trans
      (Locality.evaluate_division _ d.split (Locality.divides_binaryDrawing d i j x y)).symm
  exact (congrArg M e).trans <| evaluate_binary v (f:=Locality.binaryDrawing d i j x y)
    (s := s) (t := t) _ _ r i j x y rfl

end

end OAI.Geometry.Skein.TangleMovie.NormalizedEvaluation

/-! ## Aligned sphere diagrams and exact placement -/

namespace OAI.Geometry.Skein.TangleMovie.SplitLink

noncomputable section
open scoped ContDiff _root_.Topology Classical _root_.Manifold
open Set Filter
open Lee.Diagram
open Skein
open Projection Projection.BallEvaluation
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (frame_negativeLink negativeLink AvoidsEquator avoidsEquator_neg)

abbrev normalInCoords (q : Axioms.Normal) := q ∘L euclideanEquiv.toContinuousLinearMap

/-- Common presentation of the outgoing link and its two parts. Sphere placement and extension
over the ball, preserving sides. -/
structure Placement (q : Axioms.Normal) {K A B : FramedLink} (Y : PresentsLink K)
    (u : PresentsLink A) (v : PresentsLink B)
    (f : Projection.AmbientHomeomorph) : Prop where
  positiveExtension : PositiveExtension f Y.chart
  aligns_normal (x) : SameSign (normalInCoords q (f x)) x.2.1
  left_chart_eq : u.chart = Y.chart
  right_chart_eq : v.chart = Y.chart
  separates_curves : HorizontalSplit 0 u.link.curve v.link.curve Y.link.curve

def CompatiblePresentations (q : Axioms.Normal) {K A B : FramedLink} (Y : PresentsLink K)
    (u : PresentsLink A) (v : PresentsLink B) :=
  ∃ f, Placement q Y u v f

variable {q : Axioms.Normal} {K : FramedLink} {L M N : GenericLink}

lemma framedSheet_union {a b t : FramedSheet} {q : Axioms.Normal}
    (m : Separated q a) (n : Separated (-q) b) (e : t.frame = a.frame + b.frame) :
    coordinateSurface a + coordinateSurface b = coordinateSurface t := by
  apply FramedSurface.eq_of_agreeAt
  intro x
  refine ⟨?_, ?_⟩
  · change euclideanEquiv x ∈ (a.support ∪ b.support) ↔ euclideanEquiv x ∈ t.support
    rw[m.support n t e]
  apply ContinuousLinearMap.ext; intro y
  unfold coordinateSurface

  change (planeEquiv.symm ((a.frame _) _) + planeEquiv.symm ((b.frame _) _)) =
    planeEquiv.symm ((t.frame _) _)
  rw[e, Pi.add_apply, add_apply, map_add]

lemma cone_union {A B : FramedLink} (e : RimSplit q K A B) :
    (coordinateSurface A.cone + coordinateSurface B.cone) = coordinateSurface K.cone ∧
    (∀ x ∈ (coordinateSurface A.cone).support, normalInCoords q x < 0) ∧
    (∀ x ∈ (coordinateSurface B.cone).support, 0 < normalInCoords q x) := by
  have h {q C D} (e : RimSplit q K C D) : Separated q C.cone := by
    intro x y
    obtain ⟨⟨r, u⟩, rfl⟩ := (show ∃ p, x = RadialCoordinates.radial p from
      ⟨_, (RadialCoordinates.radial.apply_symm_apply (show x ≠ 0 from fun b => C.zero_not_mem_cone (b ▸ y))).symm⟩)
    rw [RadialCoordinates.radial_apply, map_smul]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) (by_contra fun l => C.sheet.frame_ne.mpr
      ((C.cone_radial r u).mp y) ?_)
    exact ((congrArg (fun p : FramedLink => p.sheet.frame u) e.left.symm).trans
      ((frame_negativeLink e.separated u).trans (ite_eq_right l)))
  exact ⟨framedSheet_union (h e) (h e.swap) e.cone_add.symm,
    fun _ i => h e _ i, fun _ i => neg_lt_zero.mp (h e.swap _ i)⟩

/-- Walls in matching halves determine walls in the aligned chart. -/
lemma pullsBack_negativeHalf {W Z U V : FramedSurface} {F : SpaceTime → SpaceTime} {x : SpaceTime}
    {k l : SpaceTime→ℝ}
    (h : PullsBackAt (W+Z) (U+V) F x)
    (p : Z.ZeroOffSupport) (m : V.ZeroOffSupport)
    (a : SameSign (k (F x)) (l x))
    (left : F x ∈ W.support → k (F x) < 0)
    (right : F x ∈ Z.support → 0 < k (F x))
    (l₁ : x ∈ U.support → l x < 0)
    (r₁ : x ∈ V.support → 0 < l x) :
    PullsBackAt W U F x := by
  by_cases j : l x < 0
  swap
  · exact .of_not_mem (fun e => j (a.neg_iff.mp (left e))) fun e => j (l₁ e)
  have u : F x ∉ Z.support := mt right ((a.neg_iff.mpr j).not_gt)
  have v : x ∉ V.support := mt r₁ j.not_gt
  refine ⟨((or_iff_left u).symm.trans h.mem).trans (or_iff_left v), fun e => h.locallyInvertible
      (.inl e), ?_⟩
  intro z
  have e : (W+Z).conormal (F x) = W.conormal (F x) := by
    change _+Z.conormal (F x) = _
    rw [p _ u, add_zero]
  exact (congrArg (fun i => i ∘L fderiv ℝ F x) e.symm).trans ((h.conormal_eq (.inl z)).trans
    (show U.conormal x + V.conormal x = _ by rw[m _ v,add_zero]))

lemma SameSign.neg {x y : ℝ} (h : SameSign x y) : SameSign (-x) (-y) :=
  ⟨by simpa using h.zero_iff, by simpa using h.pos_iff⟩

variable {Y : PresentsLink K}

lemma exists_half_presentations {A B : FramedLink} {F}
    (e : RimSplit q K A B)
    (u : PositiveExtension F Y.chart)
    (s : ∀ x, SameSign (normalInCoords q (F x)) x.2.1)
    (d : HorizontalSplit 0 L.curve M.curve Y.link.curve) :
    ∃ a : PresentsLink A, ∃ b : PresentsLink B,
      Placement q Y a b F ∧ a.link = L ∧ b.link = M := by
  obtain ⟨j, l, r⟩ := cone_union e
  have h (x) :
      PullsBackAt (coordinateSurface A.cone+coordinateSurface B.cone) (L.Cone 0+M.Cone 0) Y.chart
        x :=
    j.symm ▸ (add_cones d).symm ▸ (Y.surface_eq ▸ Y.pullsBack x)
  have i (x) (g : x ∈ (L.Cone 0).support) : x.2.1 < 0 := by
    obtain ⟨p, _, c, f⟩ := L.shell g
    rw [add_zero] at f
    rw [f]
    exact mul_neg_of_pos_of_neg p (d.left_lt _ c)
  have k (x) (g : x ∈ (M.Cone 0).support) : 0 < x.2.1 := by
    obtain ⟨p, _, c, f⟩ := M.shell g
    rw [add_zero] at f
    rw [f]
    exact mul_pos p (d.right_gt _ c)
  refine ⟨⟨⟨⟨L, Y.chart, Y.locallyInvertible⟩, _, regularCone A, Y.radial, Y.positiveAtInfinity,
          ?_⟩, rfl⟩,
    ⟨⟨⟨M, Y.chart, Y.locallyInvertible⟩, _, regularCone B, Y.radial, Y.positiveAtInfinity, ?_⟩, rfl⟩, ⟨u, s, rfl, rfl, d⟩, rfl, rfl⟩
  · exact fun x => pullsBack_negativeHalf (h x) (zeroOffSupport_coordinateSurface _)
      (M.zeroOffSupport_cone _) (k := normalInCoords q) (l := fun x => x.2.1)
      (sameSign_radial_part u Y.radial _ s _) (l _) (r _) (i _) (k _)
  intro x
  have v := h x; rw[add_comm, add_comm (L.Cone _)] at v
  exact pullsBack_negativeHalf v (zeroOffSupport_coordinateSurface _) (L.zeroOffSupport_cone _)
    (k := fun y => - normalInCoords q y) (l := fun y => -y.2.1)
    (sameSign_radial_part u Y.radial _ s _).neg (fun g => neg_lt_zero.mpr (r _ g))
    (fun g => neg_pos.mpr (l _ g)) (fun g => neg_lt_zero.mpr (k _ g))
    (fun g => neg_pos.mpr (i _ g))

open RadialCoordinates

theorem exists_compatiblePresentations (n : q ≠ 0) (j : AvoidsEquator q K) :
    ∃ (Y : PresentsLink K) (u : PresentsLink (negativeLink q K))
      (v : PresentsLink (negativeLink (-q) K)), CompatiblePresentations q Y u v := by
 let f := q
 let q := f ∘L euclideanEquiv.toContinuousLinearMap
 have m : q ≠ 0 := fun y => n (ContinuousLinearMap.ext fun x => by
    obtain ⟨_, rfl⟩ := euclideanEquiv.surjective x
    exact DFunLike.congr_fun y _)

 have a(x : SpaceTime)(p : x ∈ (coordinateSurface K.cone).support) : q x ≠ 0 := by
     change euclideanEquiv x ∈ K.cone.support at p
     intro l;change f (euclideanEquiv x) = 0 at l
     obtain ⟨t, z, u⟩ : ∃t, ∃z : ThreeSphere, euclideanEquiv x = radial (t, z) :=
       ⟨_, _, (radial.apply_symm_apply
        (show euclideanEquiv x ≠ 0 from fun b => K.zero_not_mem_cone (b ▸ p))).symm⟩
     rw[u, K.cone_radial] at p
     apply j _ p
     rw[u, radial_apply, map_smul, smul_eq_mul] at l
     exact (mul_eq_zero.mp l).resolve_left (Real.exp_pos t).ne'
 obtain ⟨F, H, N, d, u, w, y⟩ := exists_cone_with_normal (regularCone K) q fun _ => a
 let Y : PresentsLink K :=
   ⟨⟨⟨N, H, d.locallyInvertible⟩, _, regularCone _, d, u.positiveAtInfinity, w⟩, rfl⟩

 have e : ∀x ∈ N.curve.support, x.1 ≠ 0 := by
    intro x r l
    have i : (1, x) ∈ (N.Cone 0).support := (N.radial_pullback (x := (1, x)) zero_lt_one).1.mpr

       (show GenericLink.radialCoordinate 0 (1, x) ∈ N.curve.support by simpa[GenericLink.radialCoordinate] using r)
    exact a _ ((w _).mem.mpr i) ((sameSign_radial_part u d q (y m) (1, x)).zero_iff.mpr l)

 obtain ⟨_, _, g⟩ := exists_horizontalSplit N e
 obtain ⟨a, b, z, _⟩ := exists_half_presentations (Y := Y) (RimSplit.mk n j rfl rfl) u (y m) g
 exact ⟨Y, a, b, F, z⟩

end

end OAI.Geometry.Skein.TangleMovie.SplitLink

namespace OAI.Geometry.Skein.TangleMovie.SplitLink

noncomputable section
open scoped ContDiff _root_.Topology Classical _root_.Manifold
open Set Filter
open Lee.Diagram
open Skein
open Projection Projection.BallEvaluation
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (frame_negativeLink negativeLink AvoidsEquator avoidsEquator_neg)

open Function Projection.TranslatedVertex

structure HalfSpaceDrawing (q : Axioms.Normal) (Y : ConePresentation) (l : ConeChart)
    (B : ConeChart) (W : FramedSurface) (F : Projection.AmbientHomeomorph)
    (k : InputBall) (g : Projection.EmbeddedBall) (a : UnaryDrawing k.link Y.rimLink) : Prop where
  in_halfSpace : SupportedOnSide q a
  port_eq : a.ball 0 = k.port
  matches_input : k.Represents g
  represents : ConeEquivalence F [l] [g.coneChart] B Y.toConeChart W (coordinateSurface a.surface)

namespace HalfSpaceDrawing
variable {Y : ConePresentation} {q : Axioms.Normal} {l B : ConeChart} {W : FramedSurface}
  {F G : Projection.AmbientHomeomorph}
    {g : Projection.EmbeddedBall} {k : InputBall} {a : UnaryDrawing k.link Y.rimLink}

lemma comp {m A V} (d : ConeEquivalence G [m] [l] A B V W)
    (r : HalfSpaceDrawing q Y l B W F k g a) :
    HalfSpaceDrawing q Y m A V (G*F) k g a :=
  ⟨r.in_halfSpace, r.port_eq, r.matches_input, d.mul r.represents⟩

lemma representsMap {p} (w : SurfaceMap [l] B W p) (r : HalfSpaceDrawing q Y l B W F k g a) :
    RepresentsMap Y [k] a.surface p :=
  ⟨[g], .cons r.matches_input .nil, w.transport r.represents⟩

end HalfSpaceDrawing

def HasHalfSpaceDrawing (q : Axioms.Normal) (Y : ConePresentation) (l B : ConeChart)
    (W : FramedSurface) (F : Projection.AmbientHomeomorph) :=
  ∃ k g a, HalfSpaceDrawing q Y l B W F k g a

variable {q : Axioms.Normal} {Y : ConePresentation} {l B : ConeChart} {W : FramedSurface}

abbrev nonnegativeHalfSpace (q : Axioms.Normal) := {x | 0 ≤ normalInCoords q x}

lemma singleton_of_length_one {α : Type*} {l : List α} (h : l.length = 1) : ∃x, l=[x] := by
   rcases l with _|⟨_,_|_⟩<;>simp_all

lemma shrink_inputBall {g : Projection.EmbeddedBall}
    (h : AvoidingCenters (nonnegativeHalfSpace q) [g] Y W) :
    ∃ j, MatchesCharts 1 [g.coneChart] [EmbeddedBall.coneChart j] Y.toConeChart Y.toConeChart ∧
      AvoidingBalls (nonnegativeHalfSpace q) [j] Y W := by
  obtain ⟨r, w, i⟩ := h.exists_avoidingBalls
  have m := w.inputs.length_eq
  have ⟨j, e⟩ : ∃ j, r=[j] := singleton_of_length_one (by simpa using m.symm)
  subst e
  exact ⟨_, w, i⟩

lemma exists_halfSpaceDrawing {F : Projection.AmbientHomeomorph} {g : Projection.EmbeddedBall}
    {U : FramedSurface}
    {p} (w : SurfaceMap [l] B W p)
    (h : ConeEquivalence F [l] [g.coneChart] B Y.toConeChart W U)
    (k : AvoidingBalls (nonnegativeHalfSpace q) [g] Y U) :
    HasHalfSpaceDrawing q Y l B W F := by
  obtain ⟨r, e, n, b, D, d, u⟩ := k.exists_avoidingDraw (w.transport h)
  have ⟨t, i⟩ : ∃ t, r=[t] := singleton_of_length_one e.length_eq
  subst r
  have a := d.links
  have y := d.apertures
  have m:n=1 := by simpa using congrArg List.length a.symm
  subst n
  have p : b = (fun _ => t.link) := by
    funext i; fin_cases i
    simpa [List.ofFn_succ] using a.symm
  subst b
  refine ⟨_, g, D, ?_, by simpa [List.ofFn_succ] using y.symm, by cases e; assumption, (u.symm ▸ h)⟩
  have r {x} (p : x ∈ D.surface.support ∪ D.ballUnion) : q x < 0 := by
    obtain ⟨_, rfl⟩ := euclideanEquiv.surjective x
    exact not_le.mp (disjoint_left.mp d.misses p)
  exact ⟨fun i _ v => r (.inr (mem_iUnion.mpr ⟨i, v⟩)), fun _ v => r (.inl v)⟩

omit q Y W in
lemma exists_compression_region {q : Set SpaceTime} {l : List Projection.EmbeddedBall}
    {Y : ConePresentation} {W : FramedSurface}
(qc:IsClosed q)(ray:∀x,∀t:ℝ,0<t → (t•x∈q ↔ x∈q))
   (w : ConicalSurface (l.map EmbeddedBall.coneChart) Y.toConeChart W)
   (a : Disjoint W.support q)(b : ∀g ∈ l, (Projection.EmbeddedBall.center g) ∉ q) :
 ∃S : Set SpaceTime, IsCompact S ∧
 ∀F : Projection.AmbientHomeomorph, RadialDilation.Steps F → (∀x ∈ S, euclideanRadius (F x) < 1)→
 ∃U r, AvoidingCenters q r Y U ∧ ConeEquivalence F.symm (l.map EmbeddedBall.coneChart) (r.map EmbeddedBall.coneChart) Y.toConeChart Y.toConeChart W U := by

 obtain ⟨S, d, e⟩ :=
   mem_cocompact.mp (show ∀ᶠ z in cocompact SpaceTime, W.AgreeAt Y.surface z from by
    rw [←Y.chart.map_cocompact, eventually_map]
    filter_upwards [w.outputCone] with x u
    have m : PullsBackAt W Y.surface id (Y.chart x) := by
       rw [←Y.chart.symm_apply_apply x] at u
       exact (u.comp (Y.pullsBack x).inv).resp
         (Eventually.of_forall fun _ => (Y.chart.apply_symm_apply _).symm)
    erw [←W.pullback_id];exact m.agrees_pullback w.zeroOffSupport Y.regularCone.zeroOffSupport)

 refine ⟨_, (d.union ((List.finite_toSet l).image Projection.EmbeddedBall.center).isCompact), ?_⟩
 rintro F ⟨f, _, n, i⟩ j

 let atop := fun g : Projection.EmbeddedBall =>
    (show Projection.EmbeddedBall from ⟨g.cone, F * g.chart, f.toSmoothInvertible.mul g.smoothInvertible,
      LocallyInvertible.pos_comp (f := F) (g := g.chart) (f.locallyInvertible _) (g.smoothInvertible.locallyInvertible _) (f.pos _) g.positive_det⟩)
 let r := l.map atop
 have h :
     MatchesCharts F (r.map EmbeddedBall.coneChart) (l.map EmbeddedBall.coneChart) Y.toConeChart
       Y.toConeChart := by
    refine ⟨?_, rfl, (Tendsto.eventually Y.chart.map_cocompact.le f.large.eventually),
        fun _ _ => f.locallyInvertible _⟩
    unfold r
    rw [List.forall₂_map_left_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact forall₂_refl _ fun _ _ => ⟨rfl, 1, one_pos, Eventually.of_forall fun _ => by rw [one_smul];rfl⟩

 let k := h.inv.conicalSurface w
 let V := h.inv.coneEquivalence w
 have y(x): (F x)∈q↔x∈q:=by rw[(i x).2,ray _ _ (i x).1]

 refine ⟨W.pullback F.symm, r, ⟨k, ?_, ?_, disjoint_left.mpr ?_, ?_⟩, V⟩

 · intro x m
   obtain ⟨z, rfl⟩ := F.surjective x
   have d' : z ∉ S := fun u => m.not_gt (j _ (.inl u))

   rw[←F.map_nhds_eq, eventually_map]
   filter_upwards [d.isClosed.isOpen_compl.eventually_mem d'] with u l
   have g := Y.regularCone.pullback_scale (p := u) (f := id) differentiableAt_id
      ((n.differentiable (by simp)) _) (i _).1
   have M : PullsBackAt Y.surface W F u := PullsBackAt.make (f.locallyInvertible _)
        (show (Y.surface.pullback F).AgreeAt _ _ from by
          rw [show (F : SpaceTime→SpaceTime) = _ from funext fun x => (i x).2]
          erw[Y.surface.pullback_id] at g
          exact g.trans (e l).symm)
   exact (M.inv.agrees_pullback w.zeroOffSupport Y.regularCone.zeroOffSupport)
 · intro g u
   obtain ⟨_, t, rfl⟩ := List.mem_map.mp u
   exact j _ (.inr ⟨_, t, rfl⟩)
 · intro x m n
   exact disjoint_left.mp a m ((y (F.symm x)).mp (by rwa[F.apply_symm_apply]))
 intro g u
 obtain ⟨_, t, rfl⟩ := List.mem_map.mp u
 exact qc.isOpen_compl.eventually_mem <| mt (y _).mp (b _ t)

def DrawableAfterCompression (q : Axioms.Normal) (Y : ConePresentation) (l B : ConeChart)
    (W : FramedSurface) (F : Projection.AmbientHomeomorph) :=
  ∃ S : Set SpaceTime, IsCompact S ∧
    ∀G : Projection.AmbientHomeomorph, RadialDilation.Steps G → (∀x ∈ S, euclideanRadius (G x) <
        1) →
    HasHalfSpaceDrawing q Y l B W (F*G.symm)

lemma drawable_of_negative {g : Projection.EmbeddedBall} {p}
    (c : ConicalSurface [g.coneChart] Y.toConeChart W)
    (w : SurfaceMap [g.coneChart] Y.toConeChart W p)
    (m : ∀ x ∈ W.support, normalInCoords q x < 0)
    (a : normalInCoords q g.center < 0) :
    DrawableAfterCompression q Y g.coneChart Y.toConeChart W 1 := by
  have b := exists_compression_region (q := nonnegativeHalfSpace q) (Y := Y) (l := [g]) (W := W)
    (isClosed_le continuous_const (normalInCoords q).continuous)
    (fun x t h => show 0 ≤ normalInCoords q (t•x) ↔ 0 ≤ normalInCoords q x by
      rw [map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left h]) c
    (disjoint_left.mpr fun _ h => (m _ h).not_ge) (fun _ h => List.mem_singleton.mp h ▸ a.not_ge)
  obtain ⟨_, e, d⟩ := b
  refine ⟨_, e, fun G h f => ?_⟩
  obtain ⟨U, r, i, j⟩ := d G h f
  have ⟨k, b⟩ := singleton_of_length_one (l := r) (by simpa using j.inputs.length_eq.symm)
  subst r
  obtain ⟨_, u, p⟩ := shrink_inputBall i
  have v :=
    exists_halfSpaceDrawing w (j.mul (show ConeEquivalence 1 _ _ _ _ U U from ⟨u,
            PullsBackAt.refl _⟩)) p
  erw [mul_one] at v
  rw [one_mul];exact v

/- Apply to a single wedge. -/
open Lee.BasedTangle in
lemma cylinder_represents_id (L : GenericLink) (y : Space) :
    let l : List LocatedLink := [(L, y)]
    PositiveOrderedCones l L (shiftedCone L y) ∧ LimitingMovieMap (shiftedCone L y)
      (MovieMap.identity (closedWord L.curve)) := by
  intro l
  refine ⟨⟨⟨by simp[l], zeroOffSupport _ _, ?_, ?_, agreeAtInfinity L y⟩,
    fun _ h => (mem_cone h).1⟩, (show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).mono fun a k => (eventually_gt_atTop a).mono fun b c => TranslatedVertex.identity_map L y a b k c⟩
  · exact fun x i => regularAt _ _ _ (i (L, y) (List.mem_singleton_self _))
  exact fun _ m => List.mem_singleton.mp m ▸ agreesNearVertex L y

variable {F : Projection.AmbientHomeomorph} {y : Space}

lemma cylinder_drawable (n : PositiveExtension F Y.chart)
    (h : ∀ x ∈ (shiftedCone Y.link y).support, normalInCoords q (F x) < 0)
    (m : normalInCoords q (F (GenericLink.vertex y)) < 0) :
    DrawableAfterCompression q Y (LocatedLink.translatedChart (Y.link, y)) (standardChart Y.link)
      (shiftedCone Y.link y) F.symm := by
  let g : Projection.EmbeddedBall :=
    ⟨Y.link.parametrizedCone, F * translation (GenericLink.vertex y), n.smoothInvertible.mul
        (translation_smoothInvertible _),
    LocallyInvertible.pos_comp (f := F) (g := translation _) (n.smoothInvertible.locallyInvertible _) ((translation_smoothInvertible _).locallyInvertible _) (n.smoothInvertible.pos n.positive_det _) (MatrixPaths.post_pos _ _)⟩
  have b :
      MatchesCharts F [g.coneChart] [LocatedLink.translatedChart (Y.link, y)] Y.toConeChart
        (standardChart Y.link) :=
    ⟨.cons ⟨rfl, 1, one_pos, Eventually.of_forall fun _ => by rw[one_smul];rfl⟩ .nil,
      rfl, n.agreesAtInfinity, fun _ _ => n.smoothInvertible.locallyInvertible _⟩
  let i := cylinder_represents_id Y.link y
  let u : SurfaceMap _ (standardChart Y.link) _ _ := ⟨_, _, _, i.1, ConeEquivalence.one .., i.2⟩
  let c := i.1.conicalSurface
  let f := b.inv.coneEquivalence c
  have r := drawable_of_negative (q := q) (Y := Y) (g := g)
    (b.inv.conicalSurface c)
    (u.transport f)
    (fun x e => (F.apply_symm_apply x ▸ h _ e))
    (by change normalInCoords q (F (0+_)) < 0;rw[zero_add];exact m)
  obtain ⟨_, t, r⟩ := r
  refine ⟨_, t, fun G h k => ?_⟩
  have j := r G h k
  rw[one_mul] at j
  obtain ⟨_, _, _, z⟩ := j
  exact ⟨_, _, _, HalfSpaceDrawing.comp f z⟩

end

end OAI.Geometry.Skein.TangleMovie.SplitLink

/-! ## See the same tensor from the pair and from the parts -/

namespace OAI.Geometry.Skein.TangleMovie.SplitLink

noncomputable section
open scoped ContDiff _root_.Topology Classical _root_.Manifold
open Set Filter
open Lee.Diagram
open Skein
open Projection Projection.BallEvaluation
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (frame_negativeLink negativeLink AvoidsEquator avoidsEquator_neg)

open Projection.TranslatedVertex
variable {q : Axioms.Normal} {K A B : FramedLink}
    {Y : PresentsLink K} {u : PresentsLink A} {v : PresentsLink B}

section
variable {F y z}

/-- Assemble the straightening charts. -/
theorem pair_represents_id
    {g h k r}
    {a : UnaryDrawing (InputBall.link k) A} {b : UnaryDrawing (InputBall.link r) B}
    (j : u.chart = Y.chart)
    (d : HalfSpaceDrawing q u.conePresentation (LocatedLink.translatedChart (u.link, y))
        (standardChart u.link) (shiftedCone u.link y) F k g a)
    (e : HalfSpaceDrawing (-q) v.conePresentation (LocatedLink.translatedChart (v.link, z))
        (standardChart v.link) (shiftedCone v.link z) F r h b) :
    ConeEquivalence F [LocatedLink.translatedChart (u.link, y), LocatedLink.translatedChart
        (v.link, z)] [g.coneChart, h.coneChart]
      (standardChart Y.link) Y.toConeChart
      (shiftedCone u.link y+shiftedCone v.link z) (coordinateSurface a.surface+coordinateSurface
          b.surface) := by
  refine ⟨⟨List.Forall₂.cons (by have := d.represents.inputs; cases this; assumption) e.represents.inputs, rfl, ?_, fun x i => d.represents.locallyInvertible x (fun t m => i _ (by simp [List.mem_singleton.mp m]))⟩, ?_⟩
  · rw [←j]
    exact d.represents.agreesAtInfinity
  intro x
  let i := d.represents.pull x
  let l := e.represents.pull x
  have f :=
    (i.agrees_pullback (zeroOffSupport _ _) (zeroOffSupport_coordinateSurface _)).add
      (l.agrees_pullback (zeroOffSupport _ _) (zeroOffSupport_coordinateSurface _))
  exact ⟨f.1, fun z => z.elim i.locallyInvertible l.locallyInvertible, fun _ => f.2⟩

end

open Lee.BasedTangle

def splitDrawing {k r : InputBall} (p : RimSplit q K A B)
    (a : UnaryDrawing k.link A) (b : UnaryDrawing r.link B)
    (w : SupportedOnSide q a) (t : SupportedOnSide (-q) b) : BinaryDrawing k.link r.link K :=
  ⟨q, A, B, p, a, b, w, t⟩

structure IdentityPair (Y : PresentsLink K) (u : PresentsLink A) (v : PresentsLink B)
    (p : RimSplit q K A B)
    (k r : InputBall)
    (a : UnaryDrawing k.link A) (b : UnaryDrawing r.link B) : Prop where
  instL : SupportedOnSide q a
  instR : SupportedOnSide (-q) b
  left_port_eq : a.ball 0 = k.port
  right_port_eq : b.ball 0 = r.port
  left_represents_id : RepresentsMap u.conePresentation [k] a.surface (MovieMap.identity (closedWord u.link.curve))
  right_represents_id : RepresentsMap v.conePresentation [r] b.surface (MovieMap.identity (closedWord v.link.curve))
  pair_represents_id : RepresentsMap Y.conePresentation [k, r] (splitDrawing p a b instL instR).drawing.surface (MovieMap.identity (closedWord Y.link.curve))

lemma exists_identityPair (p : RimSplit q K A B) (s : CompatiblePresentations q Y u v) :
    ∃ k r a b, IdentityPair Y u v p k r a b := by
  obtain ⟨F, c⟩ := s
  let y : Space := (-1, 0)
  let z : Space := (1, 0)
  have y' : y.1 < 0 := neg_one_lt_zero
  have z' : 0 < z.1 := zero_lt_one
  obtain ⟨S, w, i⟩ := cylinder_drawable (q := q) (y := y) (Y := u.conePresentation)
    (show PositiveExtension F u.chart from c.left_chart_eq.symm ▸ c.positiveExtension)
    (fun x m => (c.aligns_normal x).neg_iff.mpr (by
      obtain ⟨h, _, g, r⟩ := mem_cone m
      rw [r]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (c.separates_curves.left_lt _ g))
        (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) y'.le)))
    ((c.aligns_normal _).neg_iff.mpr y')
  obtain ⟨T, t, j⟩ := cylinder_drawable (q := -q) (y := z) (Y := v.conePresentation)
    (show PositiveExtension F v.chart from c.right_chart_eq.symm ▸ c.positiveExtension)
    (fun x m => neg_lt_zero.mpr ((c.aligns_normal x).pos_iff.mpr (by
      obtain ⟨h, _, g, r⟩ := mem_cone m
      rw [r]
      exact add_pos_of_pos_of_nonneg (mul_pos h (c.separates_curves.right_gt _ g))
        (mul_nonneg (Real.smoothTransition.nonneg _) z'.le))))
    (neg_lt_zero.mpr ((c.aligns_normal _).pos_iff.mpr z'))
  obtain ⟨G, h, f⟩ := RadialDilation.compress (w.union t)
  obtain ⟨k, g, a, d⟩ := i G h (fun _ h => f _ (.inl h))
  obtain ⟨r, l, b, e⟩ := j G h (fun _ h => f _ (.inr h))

  refine ⟨_, _, _, _, d.in_halfSpace, e.in_halfSpace, d.port_eq, e.port_eq, d.representsMap ?_,
      e.representsMap ?_,[g, l], ?_, ?_⟩
  · exact ⟨_, _, _, (cylinder_represents_id _ _).1, ConeEquivalence.one ..,
        (cylinder_represents_id _ _).2⟩
  · exact ⟨_, _, _, (cylinder_represents_id _ _).1, ConeEquivalence.one ..,
        (cylinder_represents_id _ _).2⟩
  · exact .cons d.matches_input (.cons e.matches_input .nil)
  rw [←framedSheet_union d.in_halfSpace.sheet e.in_halfSpace.sheet
    (show (splitDrawing p a b d.in_halfSpace e.in_halfSpace).drawing.surface.frame = _ from rfl)]
  apply SurfaceMap.transport _ (pair_represents_id (Y := Y) c.left_chart_eq d e)
  obtain ⟨m, n, _⟩ := TranslatedVertex.slice y' z' c.separates_curves
  rw[←m.ends n|>.2]
  exact ⟨_, _, _, m, ConeEquivalence.one .., n⟩

end

end OAI.Geometry.Skein.TangleMovie.SplitLink

/-! ## Tensor recording in any aligned placement -/

namespace OAI.Geometry.Skein.TangleMovie.SplitLink

noncomputable section
open scoped ContDiff _root_.Topology Classical _root_.Manifold
open Set Filter
open Lee.Diagram
open Skein
open Projection Projection.BallEvaluation
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (frame_negativeLink negativeLink AvoidsEquator avoidsEquator_neg)

open SignedMovie Lee Lee.Khovanov Lee.Khovanov.ClosedTangles

variable {V : GradedSpaces} (v : LabelSystem V)
variable {q : Axioms.Normal} {K A B : FramedLink}
variable {s : LinkPresentation A} {t : LinkPresentation B} {z : LinkPresentation K}

section InputPresentations
variable {k r : InputBall}

lemma input_invariants (s : LinkPresentation A) (k : InputBall) {U}
    (h : RepresentsMap s.cone [k] U (MovieMap.identity (closedWord s.cone.link.curve))) :
    closedWord s.cone.link.curve = closedWord k.presentation.link.curve ∧
      k.presentation.link.curve.framingNumber = s.cone.link.curve.framingNumber := by
  refine ⟨h.ends.1.trans (Word.cat_nil ..), ?_⟩
  obtain ⟨_, j, w⟩ := h
  have y : totalFraming ([k].map InputBall.genericLink) = _ :=
    (congrArg totalFraming j.keys.symm).trans w.framing_sum
  simpa [totalFraming] using! y

def inputPresentation (s : LinkPresentation A) (k) (U)
    (h : RepresentsMap s.cone [k] U (MovieMap.identity (closedWord s.cone.link.curve))) :
    LinkPresentation k.link where
  linkCone := ⟨k.presentation.toParametrizedCone, k.presentation.surface_eq⟩
  complex := s.complex
  realization := s.realization
  word_eq := s.word_eq.trans (input_invariants _ _ h).1
  shift_eq_framing := s.shift_eq_framing.trans (input_invariants _ _ h).2.symm

theorem matches_tensorProjection {S W E}
    (h : RepresentsMap s.cone [k] S (MovieMap.identity (closedWord s.cone.link.curve)))
    (m : RepresentsMap t.cone [r] W (MovieMap.identity (closedWord t.cone.link.curve)))
    (e : RepresentsMap z.cone [k, r] E (MovieMap.identity (closedWord z.cone.link.curve))) :
    MatchesProjection z (s.realization.pair t.realization) ∧
    (s.realization.pair t.realization).realization.shift = z.linkCone.link.curve.framingNumber := by
  obtain ⟨a, u⟩ := input_invariants _ _ h
  obtain ⟨b, w⟩ := input_invariants _ _ m
  refine ⟨⟨?_⟩, ?_⟩
  · change s.realization.word.cat t.realization.word = _
    rw[s.word_eq, t.word_eq]
    erw [a, b]
    rw[←Word.cat_nil (closedWord r.presentation.link.curve)]
    exact e.ends.1.symm
  change s.realization.realization.shift+t.realization.realization.shift = _
  rw[s.shift_eq_framing, t.shift_eq_framing]
  erw [←u, ←w]
  obtain ⟨_, d, p⟩ := e
  have y : totalFraming ([k, r].map InputBall.genericLink) = _ :=
    (congrArg totalFraming d.keys.symm).trans p.framing_sum
  simpa [totalFraming] using! y

theorem labelEquiv_unary (s : LinkPresentation A)
    {d : UnaryDrawing k.link A}
    (h : RepresentsMap s.cone [k] d.surface (MovieMap.identity (closedWord s.cone.link.curve)))
    (b : d.ball 0 = k.port) (x : V.Total k.link) :
    v.presentationEquiv s (v.unaryMap d x) = v.presentationEquiv (inputPresentation s k _ h) x := by
  have m : LinkPresentation.RepresentsUnary (inputPresentation s k _ h) s d (.id _) :=
    ⟨_, by rw [b];erw [s.word_eq]; exact h, Realizes.id _⟩
  exact (v.unaryMap_in_presentation m x).trans (by erw [FilteredMap.homologyMap_id];rfl)

end InputPresentations

theorem product_eq_pairLabels (p : RimSplit q K A B)
    (d : CompatiblePresentations q z.linkCone s.linkCone t.linkCone) :
    ∃ i : MatchesProjection z (s.realization.pair t.realization), i.gradingShift = 0 ∧
    ∀ x y,
      Locality.splitProduct (NormalizedEvaluation.evaluationLaws v) p x y =
      i.pairLabels v (v.presentationEquiv s x) (v.presentationEquiv t y) := by
  obtain ⟨k, r, a, b, e⟩ := exists_identityPair p d
  obtain ⟨i, w⟩ :=
    matches_tensorProjection (s := s) (t := t) (z := z) e.left_represents_id e.right_represents_id
      e.pair_represents_id
  refine ⟨i, sub_eq_zero.mpr w, fun x y => ?_⟩
  let u := (inputPresentation s k _ e.left_represents_id)
  let f := inputPresentation t r _ e.right_represents_id
  obtain ⟨X, h⟩ := (v.presentationEquiv u).surjective (v.presentationEquiv s x)
  obtain ⟨Y, j⟩ := (v.presentationEquiv f).surjective (v.presentationEquiv t y)
  apply (v.presentationEquiv z).injective
  rw [i.pairLabels_eq, i.labelEquiv_apply]
  refine Eq.trans ?_ (Eq.trans (NormalizedEvaluation.evaluate_splitDrawing v (z := z) (s := u)
        (t := f)
    (splitDrawing p a b e.instL e.instR) (a := i.comparison)
    ⟨.identity (s.realization.pair t.realization).word, ?_, ?_⟩ X Y) ?_)
  · have l :=
      (v.presentationEquiv s).injective ((labelEquiv_unary v s e.left_represents_id e.left_port_eq
            X).trans h)
    have r :=
      (v.presentationEquiv t).injective ((labelEquiv_unary v t e.right_represents_id e.right_port_eq
            Y).trans j)
    rw [←l, ←r];rfl
  · rw [i.word_eq]
    erw [e.left_port_eq, e.right_port_eq]; exact e.pair_represents_id
  · have l := (Realizes.id _).change_target i.presentation_word_eq
    rw [FilteredMap.id_thenMap] at l
    exact l
  erw[h, j]
  rfl

open Locality

open scoped TensorProduct

lemma cut_eq_pairLabels (n : q ≠ 0) (p : AvoidsEquator q K)
    {s : LinkPresentation (negativeLink q K)} {t : LinkPresentation (negativeLink (-q) K)}
    (d : CompatiblePresentations q z.linkCone s.linkCone t.linkCone) :
    ∃i : MatchesProjection z (s.realization.pair t.realization), i.gradingShift = 0 ∧
    ∀ x y, cutProduct (NormalizedEvaluation.evaluationLaws v) q K x y =
      i.pairLabels v (v.presentationEquiv s x) (v.presentationEquiv t y) := by
  let e := RimSplit.mk n p rfl rfl
  rw [cutProduct_eq_splitProduct (NormalizedEvaluation.evaluationLaws v) e]
  exact product_eq_pairLabels v (s := s) (t := t) (z := z) e d

private lemma exists_tensor_presentation (n : q ≠ 0) (p : AvoidsEquator q K) :
    ∃ (s : LinkPresentation (negativeLink q K)) (t : LinkPresentation (negativeLink (-q) K))
      (z : LinkPresentation K)
    (i : MatchesProjection z (s.realization.pair t.realization)), ∀ x y,
    cutProduct (NormalizedEvaluation.evaluationLaws v) q K x y =
      i.pairLabels v (v.presentationEquiv s x) (v.presentationEquiv t y) := by
  obtain ⟨Y, A, B, d⟩ := exists_compatiblePresentations n p
  obtain ⟨i, _, e⟩ := cut_eq_pairLabels v n p
    (z := LinkPresentation.ofCone Y) (s := LinkPresentation.ofCone A) (t := LinkPresentation.ofCone B) d
  exact ⟨_, _, _, i, e⟩

theorem cut_ne_zero {x y} (p : AvoidsEquator q K) (n : q ≠ 0) (a : x ≠ 0) (b : y ≠ 0) :
    cutProduct (NormalizedEvaluation.evaluationLaws v) q K x y ≠ 0 := by
  obtain ⟨s, t, z, i, e⟩ := exists_tensor_presentation v n p
  rw [e]; exact i.pairLabels_ne_zero v (by erw [map_ne_zero_iff _ (v.presentationEquiv s).injective];exact a)
    (by erw [map_ne_zero_iff _ (v.presentationEquiv t).injective];exact b)

theorem mem_span_cut (y : V.Total K) (p : AvoidsEquator q K) (n : q ≠ 0) :
    y ∈ Submodule.span ℂ
      {z : V.Total K | ∃ i j x w, z = cutProduct (NormalizedEvaluation.evaluationLaws v) q K (V.includeComponent _ i x) (V.includeComponent _ j w)} := by
  obtain ⟨s, t, z, i, e⟩ := exists_tensor_presentation v n p
  suffices Submodule.span ℂ
      {z : V.Total K | ∃ i j x w, z = cutProduct (NormalizedEvaluation.evaluationLaws v) q K (V.includeComponent _ i x) (V.includeComponent _ j w)} = ⊤ by rw [this]; exact Submodule.mem_top
  refine i.span_pairLabels v ?_
  intro j k a b
  obtain ⟨x, h⟩ : ∃ x, v.presentationEquiv s (V.includeComponent _ j x) = Homology.incl _ j a := by
    obtain ⟨u, g⟩ := (v.presentationEquiv s).surjective (Homology.incl _ j a)
    obtain ⟨x, rfl⟩ := v.homogeneous_presentationEquiv_iff.mpr ⟨a, g.symm⟩
    exact ⟨_, g⟩
  obtain ⟨w, g⟩ : ∃ w, v.presentationEquiv t (V.includeComponent _ k w) = Homology.incl _ k b := by
    obtain ⟨u, g⟩ := (v.presentationEquiv t).surjective (Homology.incl _ k b)
    obtain ⟨x, rfl⟩ := v.homogeneous_presentationEquiv_iff.mpr ⟨b, g.symm⟩
    exact ⟨_, g⟩
  exact Submodule.subset_span ⟨j, k, x, w, (by erw [e, h, g])⟩

end

end OAI.Geometry.Skein.TangleMovie.SplitLink
