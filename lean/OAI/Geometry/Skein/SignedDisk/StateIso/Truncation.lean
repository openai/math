import OAI.Geometry.Skein.SignedDisk.StateIso.ConeInsertion

/-!
Cylinder representatives with conical inputs yield an ordinary movie between two truncation levels.
-/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

attribute [local irreducible] timeDiffeo base unscaledCoords cylinderToEuclidean scaledDiffeo

abbrev InsertedLabel :=
  LabelledBall Khovanov.SignedOperations.ballOperations (fillingAmbient OrientedCylinder)

abbrev InputPoint := ConeMovie.PortLabel × ℝ

def representsLabel (f : CylinderPoints → SpaceTime) (i : InsertedLabel) (p : InputPoint) :=
  i.lbl = p.1.toLabel ∧
    ∀ᶠ x in 𝓝 (0 : AmbientSpace), euclideanEquiv (f (i.c x)) = euclideanEquiv (abscissa p.2) +
      chartRadius.val • x

abbrev RepresentsLabels (f : CylinderPoints → SpaceTime) := List.Forall₂ (representsLabel f)

variable {u : GenericLink} {g : Bidegree}

abbrev GradedLabels := StateIso.GradedLabel Khovanov.SignedOperations.ballOperations

def arg (l : GradedLabels u g) : ConeMovie.PortLabel := ⟨portLabel l, ConeMovie.normalizedDiagram u⟩

lemma zero_closed : (0 : AmbientSpace) ∈ closedDisk 4 := Metric.ball_subset_closedBall tip_in

lemma RepresentsLabels.byList {m : CylinderPoints → CylinderPoints} {xs ys : List InsertedLabel}
    {ps : List InputPoint} {f : CylinderPoints → SpaceTime}
    (h : RepresentsLabels (f ∘ m) xs ps) (k : List.Forall₂ (LabelledBall.Reparametrization m) xs
        ys) :
    RepresentsLabels f ys ps := by
  induction k generalizing ps with
  | nil => cases h; exact .nil
  | cons i _ ih =>
    cases h with
    | cons ec h =>
      obtain ⟨e, c⟩ := ec
      refine .cons ⟨i.1.symm.trans e, ?_⟩ (ih h)
      filter_upwards [i.2 _ zero_closed, c] with x a b
      rw [← a]
      exact b

abbrev preset (r : OpenUnit) := unscaledCoords r ∘ lowMap

lemma inputBall_representsLabels {f : CylinderPoints → SpaceTime} {b : ℝ} (l : GradedLabels u g)
    (k : f =ᶠ[𝓝 portOrigin] fun p => abscissa b + localCoords p) :
    RepresentsLabels f (generatorDrawing l).list [(arg l, b)] := by
  refine .cons ⟨rfl, ?_⟩ .nil
  filter_upwards [portChart_tendsto_zero.eventually k, portChart_localCoords] with x e c
  change euclideanEquiv (f (portChart x)) = _
  rw [e, map_add]
  exact congrArg _ c

lemma inputBall_preset (l : GradedLabels u g) (r) :
    RepresentsLabels (preset r) (generatorDrawing l).list [(arg l, 0)] :=
  inputBall_representsLabels l ((unscaledCoords_localCoords r).trans
      (.of_forall fun _ => (zero_add _).symm))

lemma RepresentsLabels.append {f} {xs ys ps qs}
    (h : RepresentsLabels f xs ps) (k : RepresentsLabels f ys qs) :
    RepresentsLabels f (xs ++ ys) (ps ++ qs) := by
  induction h with
  | nil => exact k
  | cons i _ ih => exact .cons i ih

lemma side_representsLabels {s : EmptySlot} {b : ℝ} (h : Side s b) (w : |b| = 1)
    (l : GradedLabels u g) (xs : List InsertedLabel)
    (k : (generatorDrawing l).Sends (slide s) xs) :
    ∀ᶠ r in atTop, RepresentsLabels (preset r) xs [(arg l, b)] := by
  have ct : Continuous s.f :=
    continuous_iff_continuousAt.mpr fun x => (emptySlot_here s x).continuous
  refine (offset ct w h).mono fun r j => RepresentsLabels.byList ?_ k
  exact inputBall_representsLabels l j

lemma sole_representsLabels {a b c : ClosedTangle}
    {d : Films Khovanov.SignedOperations.ballOperations b c}
    {s : Films Khovanov.SignedOperations.ballOperations a b}
      {t : Films Khovanov.SignedOperations.ballOperations a c} {r : OpenUnit} {ps}
    (j : Join d s t) (n : d.val.list = []) (k : RepresentsLabels (preset r) s.val.list ps) :
    RepresentsLabels (unscaledCoords r) t.val.list ps := by
  obtain ⟨l, m, i, h, e⟩ := j.2.2.2
  rw [Filling.Sends, n] at i
  cases i
  rw [e]
  exact k.byList h

def Aligned (ps : List InputPoint) := ps.Pairwise fun a b => a.2 < b.2

def Small (c : OpenUnit) (ps : List InputPoint) :=
  ∀ p ∈ ps, ‖c.val • euclideanEquiv (abscissa p.2)‖ < 1/2

lemma small_ps (ps) : ∀ᶠ c in atBot, Small c ps := by
  let f := fun p : InputPoint => euclideanEquiv (abscissa p.2)
  refine (small_zoom (ps.finite_toSet.image f).isCompact).mono fun _ k p i => ?_
  exact k _ (mem_image_of_mem _ i)

variable {L : FramedLink}

namespace PortIndex
variable (d : BallOperation Khovanov.SignedOperations.ballOperations L) (r c : OpenUnit)

abbrev name (i : Fin d.n) : Label Khovanov.SignedOperations.ballOperations :=
  ⟨d.l i, d.g i, d.input i⟩

def Corresponds (i : Fin d.n) (j : InsertedLabel) :=
  ((cylinderToBall r c).item j).lbl = name d i ∧ ∀ z ∈ closedDisk 4,
    toOpenBall ∘ (d.d.ball i).chart =ᶠ[𝓝 z] ((cylinderToBall r c).item j).c

def Reads (i : Fin d.n) (p : InputPoint) :=
  name d i = p.1.toLabel ∧ ConeMovie.RadialPort (d.d.ball i) ∧
    ConeMovie.center (d.d.ball i) = c.val • abscissa p.2

lemma inside (i : Fin d.n) :
    ballInclusion ∘ toOpenBall ∘ (d.d.ball i).chart =ᶠ[𝓝 (0 : AmbientSpace)]
      (d.d.ball i).chart := by
  filter_upwards [Metric.isOpen_ball.mem_nhds tip_in] with x m
  dsimp only [Function.comp_apply]
  rw [toOpenBall, dite_eq_left (d.d.interior i ⟨_, Metric.ball_subset_closedBall m, rfl⟩)]

lemma read {i : Fin d.n} {j : InsertedLabel} {p : InputPoint}
    (k : Corresponds d r c i j) (l : representsLabel (unscaledCoords r) j p)
    (sm : ‖c.val • euclideanEquiv (abscissa p.2)‖ < 1/2) :
    Reads d c i p := by
  refine ⟨k.1.symm.trans l.1, ConeMovie.radialPort (mul_zero _)
    (mul_pos c.prop.1 chartRadius.prop.1) ?_⟩
  let f (x : AmbientSpace) := euclideanEquiv (c.val • abscissa p.2) + (c.val * chartRadius.val) • x
  have m : Tendsto f (𝓝 0) (𝓝 (c.val • euclideanEquiv (abscissa p.2))) := by
    rw [show c.val • euclideanEquiv (abscissa p.2) = f 0 by unfold f; rw [smul_zero, add_zero, map_smul]]
    unfold f
    exact Continuous.tendsto (by fun_prop) _
  filter_upwards [m.eventually (radialDiffeo_symm_near sm), inside d i, k.2 _ zero_closed, l.2]
    with x g a e z
  rw [← a, Function.comp_apply, e]
  change ballInclusion (radialDiffeo.symm (cylinderToEuclidean r c (j.c x))) = f x
  rw [cylinderToEuclidean_eq, z, smul_add, smul_smul, ← map_smul]
  exact g

lemma rows {is js ps} (k : List.Forall₂ (Corresponds d r c) is js)
    (l : RepresentsLabels (unscaledCoords r) js ps) (sm : Small c ps) :
    List.Forall₂ (Reads d c) is ps := by
  induction k generalizing ps with
  | nil => cases l; exact .nil
  | cons i _ ih =>
    cases l with
    | cons j l =>
      exact .cons (read d r c i j (sm _ List.mem_cons_self))
        (ih l (fun _ m => sm _ (List.mem_cons_of_mem _ m)))

lemma witness {is ps} (l : List.Forall₂ (Reads d c) is ps) {i} (m : i ∈ is) :
    ∃ p ∈ ps, Reads d c i p := by
  induction l with
  | nil => cases m
  | cons r _ ih =>
    rcases List.mem_cons.mp m with e|m
    · exact ⟨_, List.mem_cons_self, e.symm ▸ r⟩
    obtain ⟨_, w, h⟩ := ih m
    exact ⟨_, List.mem_cons_of_mem _ w, h⟩

lemma order {is ps} (l : List.Forall₂ (Reads d c) is ps) (a : Aligned ps) :
    is.map (name d) = (ps.map Prod.fst).map ConeMovie.PortLabel.toLabel ∧
    is.Pairwise (fun i j => ConeMovie.LeftOf (d.d.ball i) (d.d.ball j)) := by
  induction l with
  | nil => exact ⟨rfl,.nil⟩
  | cons i t ih =>
    obtain ⟨g, w⟩ := List.pairwise_cons.mp a
    obtain ⟨e, l⟩ := ih w
    refine ⟨congrArg₂ _ i.1 e, List.pairwise_cons.mpr ⟨fun j m => ?_, l⟩⟩
    obtain ⟨p, s, h⟩ := witness d c t m
    rw [ConeMovie.LeftOf, i.2.2, h.2.2]
    exact mul_lt_mul_of_pos_left (g p s) c.prop.1

end PortIndex

abbrev CylinderDrawing :=
  TangleCategory.Filling Khovanov.SignedOperations.ballOperations (fillingAmbient OrientedCylinder)

structure RealizesDrawing (u : GenericLink) (r c : OpenUnit) (s : CylinderDrawing)
    (args : List ConeMovie.PortLabel) : Prop where
  narrow : SupportedInside r s.w
  captures (d : BallOperation Khovanov.SignedOperations.ballOperations (ConeMovie.boundaryLink u))
    (k : TangleCategory.Represents d ((cylinderToBall r c).pushforwardDrawing s)) :
    BallEvaluation.coordinateSurface d.d.surface = wall (transportedFrame r c s.w) ∧
    ConeMovie.OrderedCones (List.ofFn d.d.ball) d.d.surface ∧
    ConeMovie.labels d = args.map ConeMovie.PortLabel.toLabel

lemma realizesDrawing {r c : OpenUnit} {s : CylinderDrawing} {ps}
    (n : SupportedInside r s.w) (z : ConicalImage u s.w r c)
    (q : InitiallyZero s.w timeOrigin) (sm : Small c ps) (a : Aligned ps)
    (l : RepresentsLabels (unscaledCoords r) s.list ps) :
    RealizesDrawing u r c s (ps.map Prod.fst) := by
  refine ⟨n, fun d k => ?_⟩
  have e := z.frame_pullback c k
  have k' := k.2
  rw [BallOperation.Items, OrientedDiffeo.pushforwardDrawing_list, List.forall₂_map_right_iff] at k'
  have w := PortIndex.rows d r c k' l sm
  obtain ⟨labels, pair⟩ := PortIndex.order d c w a
  refine ⟨e, ⟨q.pos c e, ?_, ?_⟩, ?_⟩
  · rw [List.ofFn_eq_map]
    exact List.pairwise_map.mpr pair
  · intro port m
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp m
    obtain ⟨_, _, _, r, _⟩ := PortIndex.witness d c w (List.mem_finRange i)
    exact r
  · rw [ConeMovie.labels, List.ofFn_eq_map]
    exact labels

abbrev Scales := OpenUnit × OpenUnit

def scaleFilter : Filter Scales := atTop.curry atBot

lemma filter_neBot : scaleFilter.NeBot := by
  refine ⟨fun e => ?_⟩
  have h : ∀ᶠ _ in scaleFilter, False := by rw [e]; simp
  obtain ⟨_, k⟩ := (eventually_curry_iff.mp h).exists
  obtain ⟨_, j⟩ := k.exists
  exact j

lemma above {p : OpenUnit → Prop} (h : ∀ᶠ r in atTop, p r) :
    ∀ᶠ rc in scaleFilter, p rc.1 :=
  eventually_curry_iff.mpr (h.mono fun _ k => .of_forall fun _ => k)

lemma below {p : OpenUnit → Prop} (h : ∀ᶠ c in atBot, p c) :
    ∀ᶠ rc in scaleFilter, p rc.2 :=
  eventually_curry_iff.mpr (.of_forall fun _ => h)

variable {a : ClosedTangle}

lemma PresentsLink.focus (h : PresentsLink a u) (s : Films Khovanov.SignedOperations.ballOperations StateIso.emptyTangle a) :
    ∀ᶠ rc in scaleFilter, SupportedInside rc.1 s.val.w ∧ ConicalImage u s.val.w rc.1 rc.2 :=
  (above (supportedInside_film s)).and (eventually_curry_iff.mpr
    ((supportBound a).mono fun _ k => h.eventually_conicalImage _ k s))

lemma PresentsLink.capture (h : PresentsLink a u)
    (s : Films Khovanov.SignedOperations.ballOperations StateIso.emptyTangle a)
    (q : InitiallyZero s.val.w timeOrigin) {ps} (b : Aligned ps)
    (l : ∀ᶠ r in atTop, RepresentsLabels (unscaledCoords r) s.val.list ps) :
    ∀ᶠ rc in scaleFilter, RealizesDrawing u rc.1 rc.2 s.val (ps.map Prod.fst) := by
  filter_upwards [h.focus s, above l, below (small_ps ps)] with _ m k sm
  exact realizesDrawing m.1 m.2 q sm b k

end

end OAI.Geometry.Skein.SignedDisk.StateIso

/-! Special elements represented on the cylinder. -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

attribute [local irreducible] unscaledCoords base timeDiffeo cylinderToEuclidean cylinderToBall
  scaledDiffeo

abbrev State (a : ClosedTangle) :=
  Hom Khovanov.SignedOperations.ballOperations StateIso.emptyTangle a

abbrev StateDrawing (a : ClosedTangle) :=
  Films Khovanov.SignedOperations.ballOperations StateIso.emptyTangle a

abbrev Clear (a b : ClosedTangle) := UnlabelledFilm Khovanov.SignedOperations.ballOperations a b

variable {g g' : Bidegree} {u v : GenericLink} {a b : ClosedTangle}

def labelState (h : PresentsLink a u) (l : GradedLabels u g) : State a := mkClass (labelMovie h l)

variable (c : FilmComposition Khovanov.SignedOperations.ballOperations)
  (z : Placements Khovanov.SignedOperations.ballOperations)

def path (e : a = b) : Hom Khovanov.SignedOperations.ballOperations a b := e ▸ c.id a

lemma path_post {d : ClosedTangle} (e : a = b) (t : Films Khovanov.SignedOperations.ballOperations b
      d) :
    ∃ m : Films Khovanov.SignedOperations.ballOperations a d, m.val = t.val ∧
      c.comp (mkClass t) (path c e) = mkClass m := by
  cases e
  exact ⟨t, rfl, c.right _⟩

abbrev emptyStackUnitor := path c (stackTangles_emptyTangle z.toTangleOperations).symm

abbrev stacked := stackTangles z.toTangleOperations

def stackStates (x : State a) (y : State b) : State (stacked z a b) :=
  c.comp (z.two (stack z.toTangleOperations) x y) (emptyStackUnitor c z)

lemma emptyStackUnitor_clear :
    ∃ d : Clear StateIso.emptyTangle (stacked z StateIso.emptyTangle StateIso.emptyTangle),
      d.val.val.w = 0 ∧ mkClass d.val = emptyStackUnitor c z := by
  suffices p : ∀ b (e : StateIso.emptyTangle = b), ∃ d : Clear StateIso.emptyTangle b,
      d.val.val.w = 0 ∧ mkClass d.val = path c e from p _ _
  intro b e
  cases e
  obtain ⟨d, v, f⟩ := c.id_eq StateIso.emptyTangle
  exact ⟨⟨d, v.1⟩, v.2, f.symm⟩

def HasDrawing (u : GenericLink) (rc : Scales) (x : State a) (args : List ConeMovie.PortLabel)
    (test : TangleCategory.Frame SmoothCylinder → Prop) :=
  ∃ s : StateDrawing a, x = mkClass s ∧ test s.val.w ∧ RealizesDrawing u rc.1 rc.2 s.val args

lemma unit_drawing (h : PresentsLink StateIso.emptyTangle u) :
    ∀ᶠ rc in scaleFilter, HasDrawing u rc (c.id StateIso.emptyTangle) [] AllSlicesSharp := by
  obtain ⟨s, p, e⟩ := c.id_eq StateIso.emptyTangle
  have q : InitiallyZero s.val.w timeOrigin := by
    rw [p.2]
    exact fun _ _ _ => rfl
  refine (h.capture s q (ps := []) .nil (.of_forall fun _ => ?_)).mono
    fun _ snap => ⟨s, e, ?_, snap⟩
  · rw [p.1]
    exact .nil
  · rw [p.2]
    exact h.product

include c in
lemma lift_drawing (h : PresentsLink a u) (s : StateDrawing a) (q : InitiallyZero s.val.w portTime)
    (br : AllSlicesSharp s.val.w)
    {ps} (o : Aligned ps)
    (l : ∀ᶠ r in atTop, RepresentsLabels (preset r) s.val.list ps) :
    ∀ᶠ rc in scaleFilter, HasDrawing u rc (mkClass s) (ps.map Prod.fst) AllSlicesSharp := by
  obtain ⟨d, p, e⟩ := c.id_eq a
  obtain ⟨t, j, v⟩ := c.comp_eq d s
  rw [← e, c.left] at v
  refine (h.capture t ((isTemporalStack j).initiallyZero q) o
    (l.mono fun _ => sole_representsLabels j p.1)).mono fun _ snap => ⟨t, v, ?_, snap⟩
  exact (isTemporalStack j).allSlicesSharp h br (p.2.symm ▸ h.product)

include c in
lemma portTime_drawing (h : PresentsLink a u) :
    ∀ᶠ rc in scaleFilter, ∀ {g} (l : GradedLabels u g), HasDrawing u rc (labelState h l)
      [arg l] AllSlicesSharp := by
  obtain ⟨d, p, e⟩ := c.id_eq a
  obtain ⟨t, j, _⟩ := c.comp_eq d (labelMovie h (0 : GradedLabels u 0))
  refine (h.focus t).mono ?_
  rintro rc ⟨n, m⟩ g l
  obtain ⟨s, j', v⟩ := c.comp_eq d (labelMovie h l)
  rw [← e, c.left] at v
  have sub := isTemporalStack j'
  rw [(isTemporalStack j).unique sub] at n m
  refine ⟨s, v, (isTemporalStack j').allSlicesSharp h h.pulledCone_allSlicesSharp ?_, ?_⟩
  · rw [p.2]; exact h.product
  exact realizesDrawing n m ((isTemporalStack j').initiallyZero (pulledCone_initiallyZero u))
    (by
      intro pin i
      cases (List.mem_singleton.mp i).symm
      change ‖_ • euclideanEquiv (0 : SpaceTime)‖ < _
      norm_num)
    (by simp [Aligned]) (sole_representsLabels j' p.1 (inputBall_preset l _))

lemma stacked_drawing {w : GenericLink} (h : PresentsLink a u) (k : PresentsLink b v)
    (t : PresentsLink (stacked z a b) w)
    (x : GradedLabels u g) (y : GradedLabels v g') :
    ∀ᶠ rc in scaleFilter, HasDrawing w rc (stackStates c z (labelState h x) (labelState k y))
      [arg x, arg y] AllSlicesSharp := by
  obtain ⟨d, l, r, e, L, R, f, g⟩ :=
    z.binary (stack z.toTangleOperations) (labelMovie h x) (labelMovie k y)
  obtain ⟨m, i, j⟩ := path_post c (stackTangles_emptyTangle z.toTangleOperations).symm d
  have eq : stackStates c z (labelState h x) (labelState k y) = mkClass m :=
    (congrArg (fun h => c.comp h _) g).trans j
  rw [eq]
  have w := isSpatialStack z.toTangleOperations L R f
  refine lift_drawing c t m (by rw [i]; exact w.initiallyZero (pulledCone_initiallyZero u) (pulledCone_initiallyZero v))
    (by rw [i]; exact w.allSlicesSharp h.pulledCone_allSlicesSharp k.pulledCone_allSlicesSharp)
    (ps := [(arg x, -1), (arg y, 1)]) (by norm_num [Aligned]) ?_
  rw [i, e]
  filter_upwards [side_representsLabels (sideL _) (by norm_num) x l L.1,
    side_representsLabels (sideR _) (by norm_num) y r R.1]
      using fun _ h₁ h₂ => RepresentsLabels.append h₁ h₂

abbrev middleInclusion : CylinderPoints → CylinderPoints := upMap ∘ lowMap

abbrev middleInterval := upper ∘ lower

structure ContainsMovie (m : Clear a b) (w : TangleCategory.Frame SmoothCylinder) : Prop where
  back : pullFrame SmoothCylinder middleInclusion w = m.val.val.w
  other : ∀ t, SharpSlice w t ∨ t ∈ range middleInterval

lemma movie_drawing (h : PresentsLink a u) (k : PresentsLink b v)
    (m : Clear a b) (x : GradedLabels u g) :
    ∀ᶠ rc in scaleFilter, HasDrawing v rc (c.comp (mkClass m.val) (labelState h x))
      [arg x] (ContainsMovie m) := by
  obtain ⟨d, p, e⟩ := c.id_eq b
  obtain ⟨s, j, v₁⟩ := c.comp_eq d m.val
  rw [← e, c.left] at v₁
  obtain ⟨t, j', v₂⟩ := c.comp_eq s (labelMovie h x)
  rw [v₁, labelState, v₂]
  have q := (isTemporalStack j').initiallyZero (pulledCone_initiallyZero u)
  have n : s.val.list = [] := by
    obtain ⟨_, _, w, z, i⟩ := j.2.2.2
    rw [Filling.Sends, p.1] at w
    rw [Filling.Sends, m.prop] at z
    cases w; cases z; exact i
  refine (k.capture t q (ps := [(arg x, 0)]) (by simp [Aligned])
    (.of_forall fun _ => sole_representsLabels j' n (inputBall_preset x _))).mono
      fun _ snap => ⟨t, rfl, ?_, snap⟩
  constructor
  · rw [← (isTemporalStack j).low, ← (isTemporalStack j').up]
    exact funext fun _ => ((low_here _).smoothAt.pullFrame_comp (up_here _).smoothAt _).symm
  intro t
  rcases halve t with ⟨⟨t,rfl⟩⟩ | (rfl | ⟨t,rfl⟩)
  · exact .inl ((isTemporalStack j').low_sharpSlice (h.pulledCone_allSlicesSharp t))
  · exact .inl ((isTemporalStack j').seam h)
  rcases halve t with ⟨⟨t,rfl⟩⟩ | (rfl | ⟨t,rfl⟩)
  · exact .inr ⟨t, rfl⟩
  · exact .inl ((isTemporalStack j').up_sharpSlice ((isTemporalStack j).seam k))
  · left
    apply (isTemporalStack j').up_sharpSlice
    apply (isTemporalStack j).up_sharpSlice
    rw [p.2]
    exact k.product t

end

end OAI.Geometry.Skein.SignedDisk.StateIso

/-! The middle clear movie in enclosure coordinates. -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

attribute [local irreducible] unscaledCoords base timeDiffeo cylinderToEuclidean cylinderToBall
  scaledDiffeo
open scoped ContDiff

abbrev toMovieSpace : CylinderPoints → SpaceTime := TangleCategory.movieChart.map

lemma toMovieSpace_here (x) : LocalDiffeoAt SmoothCylinder MovieSpace toMovieSpace x :=
  TangleCategory.movieChart.here x

variable {a b : ClosedTangle}

structure ExtendsMovie (m : Clear a b) (Z : TangleCategory.Frame MovieSpace) : Prop where
  back : pullFrame SmoothCylinder toMovieSpace Z = m.val.val.w
  cover : ∀ p ∈ TangleCategory.support Z, p.1 ∈ Ioo (-1) 1 → p ∈ range toMovieSpace

lemma middleInclusion_here (x) : LocalDiffeoAt SmoothCylinder SmoothCylinder middleInclusion x :=
  (up_here _).comp (low_here x)

variable (c : OpenUnit)

def timeScale (t : ℝ) := (c.val/4) * t + c.val

def timeWindow := Ioo (timeScale c (-1)) (timeScale c 1)

lemma timeScale_mono : StrictMono (timeScale c) :=
  fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left h (div_pos c.prop.1 (by norm_num))) _

lemma timeScale_timeWindow (t) : timeScale c t ∈ timeWindow c ↔ t ∈ Ioo (-1) 1 :=
  and_congr ((timeScale_mono c).lt_iff_lt) ((timeScale_mono c).lt_iff_lt)

def reparametrize : Diffeo MovieSpace MovieSpace where
  toFun p := (timeScale c p.1, c.val • p.2)
  invFun p := ((p.1 - c.val) / (c.val/4), c.val⁻¹ • p.2)
  left_inv p := Prod.ext (by simp [timeScale, c.prop.1.ne']) (inv_smul_smul₀ c.prop.1.ne' _)
  right_inv p := Prod.ext (by
    dsimp [timeScale]
    rw [mul_div_cancel₀ _ (div_ne_zero c.prop.1.ne' (by norm_num)),sub_add_cancel])
      (smul_inv_smul₀ c.prop.1.ne' _)
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun p : SpaceTime => (timeScale c p.1, c.val • p.2)) by
    unfold timeScale; fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞
    (fun p : SpaceTime => ((p.1 - c.val) / (c.val/4), c.val⁻¹ • p.2)) by fun_prop).contMDiff

def timeDerivative : SpaceTime →L[ℝ] SpaceTime :=
  ((c.val/4) • ContinuousLinearMap.fst ℝ ℝ Projection.Space).prod
    (c.val • ContinuousLinearMap.snd ℝ ℝ Projection.Space)

lemma reparametrize_jet (p) :
    derivAt MovieSpace MovieSpace (reparametrize c) p = timeDerivative c :=
  (d_self MovieSpace.atlas.dim MovieSpace.atlas.dim _ _).trans
    ((((hasFDerivAt_fst.const_smul (c.val/4)).add_const c.val).prodMk
      (hasFDerivAt_snd.const_smul c.val)).fderiv)

lemma slot_clock (t : OpenUnit) : clock (middleInterval t) = 3/4 + t.val/2 := by
  rw [clock_eq_normalized]
  · change 2*((1+t.val/2)/2)-1/4 = _
    ring
  change (1+t.val/2)/2 ∈ Ioo _ _
  constructor <;> linarith [t.prop.1, t.prop.2]

lemma slot_realTime (t : OpenUnit) :
    realTime c (middleInterval t) = timeScale c (2*t.val-1) := by
  rw [realTime, slot_clock, timeScale]
  ring

lemma slot_inside (t : OpenUnit) : realTime c (middleInterval t) ∈ timeWindow c := by
  rw [slot_realTime, timeScale_timeWindow]
  constructor <;> linarith [t.prop.1, t.prop.2]

lemma slot_exists {s} (h : realTime c s ∈ timeWindow c) : s ∈ range middleInterval := by
  obtain ⟨p, e⟩ : ∃ p, reparametrize c p = (realTime c s, 0) := (reparametrize c).surjective _
  have v : timeScale c p.1 = realTime c s := congrArg Prod.fst e
  obtain ⟨l, u⟩ := (timeScale_timeWindow c p.1).mp (v.symm ▸ h)
  refine ⟨⟨(p.1+1)/2, by constructor <;> linarith⟩, (realTime_mono c).injective ?_⟩
  rw [slot_realTime, ← v]
  exact congrArg _ (by dsimp; ring)

lemma timeScale_germ (r : OpenUnit) (p : CylinderPoints) (h : thickness p.1 < r.val) :
    scaledDiffeo r c ∘ middleInclusion =ᶠ[𝓝 p] reparametrize c ∘ toMovieSpace := by
  filter_upwards [continuousAt_fst.eventually (base_near h)] with ⟨x, t⟩ i
  have slot : spread (clock (middleInterval t)) (base r x) = boxCoords x := by
    rw [spread_mid]
    · exact i
    all_goals rw [slot_clock]; linarith [t.prop.1, t.prop.2]
  change scaledDiffeo r c (x, middleInterval t) = (timeScale c (2*t.val-1), c.val • boxCoords x)
  rw [scaledDiffeo_eq, unscaledCoords_eq, slot]
  exact Prod.ext (slot_realTime c t) rfl

variable {m : Clear a b} {r : OpenUnit} {w : TangleCategory.Frame SmoothCylinder}
  {Z W : TangleCategory.Frame MovieSpace}

lemma ContainsMovie.off (k : ContainsMovie m w) (n : SupportedInside r w) {s}
    (h : s ∉ timeWindow c) : ((wall (transportedFrame r c w)).slice s).generic := by
  obtain ⟨t, rfl⟩ := realTime_onto c s
  rcases k.other t with l | ⟨t,rfl⟩
  · exact l.transportedFrame c n
  · exact (h (slot_inside c t)).elim

lemma ContainsMovie.matches (k : ContainsMovie m w) (n : SupportedInside r w)
    (h : ExtendsMovie m Z) (e : pullFrame MovieSpace (reparametrize c) W = Z)
    (p : SpaceTime) (i : p.1 ∈ timeWindow c) :
    transportedFrame r c w p = W p := by
  let f := scaledDiffeo r c ∘ middleInclusion
  let g := reparametrize c ∘ toMovieSpace
  have F (x) : LocalDiffeoAt SmoothCylinder MovieSpace f x :=
    (localDiffeoAt_diffeo _ _).comp (middleInclusion_here x)
  have G (x) : LocalDiffeoAt SmoothCylinder MovieSpace g x :=
    (localDiffeoAt_diffeo _ _).comp (toMovieSpace_here x)
  have u (x) : pullFrame SmoothCylinder f (transportedFrame r c w) x = m.val.val.w x := by
    unfold f
    rw [← (middleInclusion_here _).smoothAt.pullFrame_comp (localDiffeoAt_diffeo _ _).smoothAt,
      transportedFrame, return_send, k.back]
  have v (x) : pullFrame SmoothCylinder g W x = m.val.val.w x := by
    unfold g
    rw [← (toMovieSpace_here _).smoothAt.pullFrame_comp (localDiffeoAt_diffeo _ _).smoothAt, e,
        h.back]
  have near (x) (hx : x ∈ TangleCategory.support m.val.val.w) : f =ᶠ[𝓝 x] g := by
    have a := ((middleInclusion_here x).same (congrFun k.back x)).mp hx
    exact timeScale_germ c r x (n (middleInclusion x) a)
  have atPt (x) (hx : x ∈ TangleCategory.support m.val.val.w) :
      transportedFrame r c w (f x) = W (f x) :=
    (F x).cancel.mp ((u x).trans ((pullFrame_germ W (near x hx)).trans (v x)).symm)
  by_cases a : p ∈ TangleCategory.support (transportedFrame r c w)
  · obtain ⟨⟨x, t⟩, rfl⟩ : ∃ y, scaledDiffeo r c y = p := (scaledDiffeo r c).surjective _
    rw [floor_eq] at i
    obtain ⟨s, rfl⟩ := slot_exists c i
    exact atPt (x, s) (((F _).same (u _)).mpr a)
  by_cases b : p ∈ TangleCategory.support W
  · obtain ⟨q, rfl⟩ : ∃ q, reparametrize c q = p := (reparametrize c).surjective _
    have t := ((localDiffeoAt_diffeo _ q).same (congrFun e q)).mpr b
    obtain ⟨x, rfl⟩ := h.cover q t ((timeScale_timeWindow c q.1).mp i)
    have hx := ((G x).same (v x)).mpr b
    change transportedFrame r c w (g x) = W (g x)
    rw [← (near x hx).eq_of_nhds]
    exact atPt x hx
  exact (not_not.mp a).trans (not_not.mp b).symm

end

end OAI.Geometry.Skein.SignedDisk.StateIso
