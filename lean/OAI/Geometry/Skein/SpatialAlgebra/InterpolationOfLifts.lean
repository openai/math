import OAI.Geometry.Skein.SpatialAlgebra.PhaseLifts

/-!
Interpolation of prism lifts modulo a discrete group gives a resolution of the underlying unphased
diagram.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle OAI.Topology.HermitianLine OAI.CategoryTheory.DG EnhancedSewing
  _root_.CategoryTheory Category

open _root_.CategoryTheory.Prod Functor

variable {A : Type} [AddCommGroup A]
  {X : SingleObject A × Topology.Prismᵒᵖ ⥤ Type} {Y : Topology.Prismᵒᵖ ⥤ Type}

/-- Arrow acting in a skew prism diagram. -/
abbrev act {p q : Topology.Prismᵒᵖ} (g : A) (r : p ⟶ q) :
    (default, p) ⟶ ((default : SingleObject A), q) :=
  (show (default : SingleObject A) ⟶ default from g) ×ₘ r

structure LiftInterpolation (f : X ⟶ snd _ _ ⋙ Y) where
  difference {p} (x y : X.obj (default, p))
    (e : f.app _ x = f.app _ y) : A
  track {p q x y x' y'} {e e'} (r : p ⟶ q) (g : A) :
    X.map (act (0 : A) r) x = x' → X.map (act g r) y = y' →
    difference x' y' e' = difference x y e + g
  interpolate {p} (x y : X.obj (default, p))
    (e : f.app _ x = f.app _ y) (z : difference x y e = 0)
    (t : p.unop ⟶ Topology.Prism.interval) : X.obj (default, p)
  interpolation_over {p} (x y : X.obj (default, p)) e z t :
    f.app _ (interpolate x y e z t) = f.app _ x
  first {p} (x y : X.obj (default,p)) e z :
    interpolate x y e z (Topology.Prism.const _ 0) = x
  last {p} (x y : X.obj (default, p)) e z :
    interpolate x y e z (Topology.Prism.const _ 1) = y
  natural {p q x y x' y'} {e e' z z'} (r : p ⟶ q) (t : p.unop ⟶ Topology.Prism.interval) :
    X.map (act (0 : A) r) x = x' → X.map (act (0 : A) r) y = y' →
    X.map (act (0 : A) r) (interpolate x y e z t) = interpolate x' y' e' z' (r.unop ≫ t)

namespace LiftInterpolation
variable {f : X ⟶ snd _ _ ⋙ Y} (s : LiftInterpolation f) {p q u : Topology.Prismᵒᵖ}

abbrev obj (X : SingleObject A × Topology.Prismᵒᵖ ⥤ Type) (p : Topology.Prismᵒᵖ) :=
  X.obj (default, p)

def transport (X : SingleObject A × Topology.Prismᵒᵖ ⥤ Type) (g : A) (r : p ⟶ q) (x : obj X p) :
    obj X q :=
  X.map (act g r) x

lemma go_id (x : obj X p) : transport X 0 (𝟙 _) x = x :=
  X.map_id_apply _ x

lemma go_comp (g h : A) (r : p ⟶ q) (r' : q ⟶ u) (x : obj X p) :
    transport X h r' (transport X g r x) = transport X (g+h) (r ≫ r') x :=
  (X.map_comp_apply (act g r) (act h r') x).symm

lemma app_go (f : X ⟶ snd _ _ ⋙ Y) (g : A) (r : p ⟶ q) (x : obj X p) :
    f.app _ (transport X g r x) = Y.map r (f.app _ x) :=
  f.naturality_apply (act g r) x

def align (x y : obj X p) (e : f.app _ x = f.app _ y) :=
  transport X (-s.difference x y e) (𝟙 _) y

lemma align_e (x y : obj X p) (e) : f.app _ x = f.app _ (s.align x y e) := by
  rw [align, app_go, Y.map_id_apply, e]

lemma align_z (x y : obj X p) (e) :
    s.difference x (s.align x y e) (s.align_e ..) = 0 :=
  (s.track (e := e) _ _ (go_id x) rfl).trans (add_neg_cancel _)

lemma align_last (x y : obj X p) (e) :
    transport X (s.difference x y e) (𝟙 _) (s.align x y e) = y := by
  rw [align, go_comp, neg_add_cancel, id_comp, go_id]

lemma align_natural {x y : obj X p} {x' y' : obj X q} {e e'}
    (g : A) (r : p ⟶ q)
    (hx : transport X 0 r x = x') (hy : transport X g r y = y') :
    transport X 0 r (s.align x y e) = s.align x' y' e' := by
  have d := s.track (e := e) (e' := e') r g hx hy
  subst y'
  rw [align, align, d, go_comp, go_comp, id_comp, comp_id, add_zero,
    neg_add_rev, add_neg_cancel_left]

def bridge (x y : obj X p) (e : f.app _ x = f.app _ y) (t : p.unop ⟶ Topology.Prism.interval) :
    obj X p :=
  s.interpolate x (s.align x y e) (s.align_e ..) (s.align_z ..) t

lemma bridge_natural {x y : obj X p} {x' y' : obj X q} {e e'}
    (g : A) (r : p ⟶ q) (t : p.unop ⟶ Topology.Prism.interval)
    (hx : transport X 0 r x = x') (hy : transport X g r y = y') :
    transport X 0 r (s.bridge x y e t) = s.bridge x' y' e' (r.unop ≫ t) :=
  s.natural _ _ hx (s.align_natural g r hx hy)

abbrev cyl : Topology.Prismᵒᵖ ⥤ Topology.Prismᵒᵖ :=
  sectL _ (.op Topology.Prism.interval) ⋙ PrismAction.join

abbrev grow (p) : p ⟶ cyl.obj p := PrismAction.inL _ _

abbrev time (p) : (cyl.obj p).unop ⟶ Topology.Prism.interval := Topology.Prism.snd _ _

abbrev stop (p) (t : Topology.Prism.interval) : cyl.obj p ⟶ p := (Topology.Prism.onLeft _ t).op

def stretch (x y : obj X p) (e : f.app _ x = f.app _ y) : obj X (cyl.obj p) :=
  s.bridge (transport X 0 (grow p) x) (transport X 0 (grow p) y) (by rw [app_go, app_go, e])
    (time p)

lemma stretch_generatedLocal (x y : obj X p) (e) :
    f.app _ (s.stretch x y e) = Y.map (grow p) (f.app _ y) := by
  rw [stretch, bridge, s.interpolation_over, app_go, e]

lemma stop_stretch (x y : obj X p) (e) (t : Topology.Prism.interval) :
    transport X 0 (stop p t) (s.stretch x y e) =
      s.bridge x y e (Topology.Prism.const _ t) := by
  have h (z : obj X p) :
      transport X 0 (stop p t) (transport X 0 (grow p) z) = z := by
    rw [go_comp, add_zero]
    exact go_id _
  exact s.bridge_natural 0 (stop p t) (time p) (h x) (h y)

lemma stretch_first (x y : obj X p) (e) :
    transport X 0 (stop p 0) (s.stretch x y e) = x := by
  rw [stop_stretch,bridge,s.first]

lemma stretch_last (x y : obj X p) (e) :
    transport X (s.difference x y e) (stop p 1) (s.stretch x y e) = y := by
  have h := go_comp 0 (s.difference x y e) (stop p 1) (𝟙 _) (s.stretch x y e)
  rw [stop_stretch, bridge, s.last, align_last, zero_add, comp_id] at h
  exact h.symm

lemma stretch_natural {x y : obj X p} {x' y' : obj X q} {e e'}
    (g : A) (r : p ⟶ q)
    (hx : transport X 0 r x = x') (hy : transport X g r y = y') :
    transport X 0 (cyl.map r) (s.stretch x y e) = s.stretch x' y' e' := by
  have h (z : obj X p) (a : A) :
      transport X a (cyl.map r) (transport X 0 (grow p) z) =
      transport X 0 (grow q) (transport X a r z) := by rw [go_comp,go_comp, zero_add,add_zero]; rfl
  subst x' y'
  exact s.bridge_natural g (cyl.map r) (time p) (h x 0) (h y g)

abbrev image (f : X ⟶ snd _ _ ⋙ Y) (x : obj X p) : Y.Elements :=
  Y.elementsMk p (f.app _ x)

abbrev Over (f : X ⟶ snd _ _ ⋙ Y) (x : obj X p) :=
  StructuredArrow (image f x) (mapElements _ f)

namespace Over
variable {x : obj X p} {a b c : Over f x}

abbrev prism (a : Over f x) := a.right.1.2

abbrev val (a : Over f x) : obj X a.prism := a.right.2

abbrev edge (a : Over f x) : p ⟶ a.prism := a.hom.1

lemma along (a : Over f x) :
    Y.map a.edge (f.app _ x) = f.app _ a.val :=
  a.hom.2

def make {x : obj X p} (r : p ⟶ q) (y : obj X q)
    (e : Y.map r (f.app _ x) = f.app _ y) : Over f x :=
  StructuredArrow.mk (C := X.Elements) (Y := (X.elementsMk (default, q) y : X.Elements)) ⟨r, e⟩

abbrev shiftCategory (h : a ⟶ b) : A := h.right.1.1

abbrev path (h : a ⟶ b) : a.prism ⟶ b.prism := h.right.1.2

lemma edge_path (h : a ⟶ b) : a.edge ≫ path h = b.edge :=
  congrArg CategoryTheory.Functor.Elements.Hom.hom (StructuredArrow.w h)

lemma moves (h : a ⟶ b) :
    transport X (shiftCategory h) (path h) a.val = b.val :=
  h.right.2

lemma ext {g h : a ⟶ b} (hg : shiftCategory g = shiftCategory h) (hp : path g = path h) :
    g = h :=
  StructuredArrow.hom_ext _ _ (CategoryTheory.Functor.Elements.Hom.ext (Prod.hom_ext hg hp))

def hom (g : A) (r : a.prism ⟶ b.prism)
    (m : transport X g r a.val = b.val)
    (w : a.edge ≫ r = b.edge) : a ⟶ b :=
  StructuredArrow.homMk ⟨act g r, m⟩ (CategoryTheory.Functor.Elements.Hom.ext w)

abbrev fiber (a : Over f x) : obj X a.prism :=
  transport X 0 a.edge x

lemma pair (a : Over f x) : f.app _ a.fiber = f.app _ a.val :=
  (app_go ..).trans a.along

lemma fiber_natural (h : a ⟶ b) :
    transport X 0 (path h) a.fiber = b.fiber := by
  rw [Over.fiber, go_comp, add_zero, edge_path]

variable (f x)

def root : Over f x :=
  make (𝟙 p) x (Y.map_id_apply _ _)

def center : Over f x ⥤ Over f x where
  obj a := make a.edge a.fiber (app_go ..).symm
  map {a b} h := hom 0 (path (a := a) (b := b) h) (fiber_natural h) (edge_path h)
  map_id _ := ext rfl rfl
  map_comp _ _ := ext (zero_add _).symm rfl

def inCenter : (const _).obj (root f x) ⟶ center f x where
  app a := hom 0 a.edge rfl (id_comp _)
  naturality _ _ h := ext rfl (edge_path h).symm

variable {f}

def slide : Over f x ⥤ Over f x where
  obj a := make (a.edge ≫ grow _) (s.stretch a.fiber a.val a.pair) (by
    rw [stretch_generatedLocal, Y.map_comp_apply, along])
  map {a b} h := hom 0 (cyl.map (path h))
    (s.stretch_natural (e := a.pair) (e' := b.pair) (shiftCategory h) (path h) (fiber_natural h) (moves h))
    (congrArg (· ≫ grow _) (edge_path h))
  map_id _ := ext rfl rfl
  map_comp _ _ := ext (zero_add _).symm rfl

def retractSlide : slide s x ⟶ center f x where
  app a := hom 0 (stop a.prism 0) (s.stretch_first _ _ a.pair) rfl
  naturality _ _ _ := ext rfl rfl

def outward : slide s x ⟶ 𝟭 _ where
  app a := hom (s.difference a.fiber a.val a.pair) (stop a.prism 1)
    (s.stretch_last _ _ a.pair) rfl
  naturality a b h :=
    ext ((zero_add _).trans (s.track (e := a.pair) (e' := b.pair) (path h) (shiftCategory h) (fiber_natural h) (moves h))) rfl

end Over

include s

theorem uFinal (surj : ∀ p, Function.Surjective (f.app (default, p))) :
    HomotopyFinal (mapElements _ f) := by
  rintro @⟨p, y⟩
  obtain ⟨x, rfl⟩ := surj p y
  exact Aspheric.zigzag <|
    (Zigzag.of_hom (Over.outward s x)).symm.trans <|
    (Zigzag.of_hom (Over.retractSlide s x)).trans <|
    (Zigzag.of_hom (Over.inCenter f x)).symm

theorem matchesD (surj : ∀ p, Function.Surjective (f.app (default, p))) :
    DiscreteHocolimEquiv _ f :=
  .of_homotopyFinal (s.uFinal surj)

end LiftInterpolation

namespace SignatureList

variable (B : SignatureList .lifted) (x : GlobalEnvelope .lifted)

abbrev ArrowsToRow (p : Topology.Prismᵒᵖ) := x ⟶ B.row p

def liftableMaps :
    Subfunctor (B.forgetPhase.constantRow ⋙ (forgetFunctor.obj x).representable) where
  obj p := {g | IsLiftable (x := x) (y := B.row p) g}
  map r := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f ≫ B.constantRow.map r, by rw [forgetFunctor.map_comp, forgetFunctor_map]; rfl⟩

def liftProjection : B.twistedRow ⋙ x.representable ⟶ snd _ _ ⋙ (B.liftableMaps x).toFunctor where
  app _ := ↾fun f => ⟨forgetFunctor.map f, isLiftable_forgetFunctor f⟩
  naturality i j h := by
    refine ConcreteCategory.ext_apply fun f => Subtype.ext ?_
    change forgetFunctor.map (f ≫ B.twistedRow.map h) = _
    rw [forgetFunctor.map_comp, twistedRow_forgetFunctor]
    rfl

lemma liftProjection_surj (p) :
    Function.Surjective ((B.liftProjection x).app (default, p)) := by
  rintro ⟨_, f, rfl⟩
  exact ⟨f, rfl⟩

def NoCompactChamberInteriorComponent := ∀ i, NoCompactInteriorComponent (B.chamber i)

private lemma time_ct {P : Topology.Prism} (r : P ⟶ Topology.Prism.interval) :
    Continuous (fun p => (r p : ℝ)) := by
  obtain ⟨g, h, e⟩ := Topology.Prism.piecewiseLinear r
  have t : (Topology.AffinePlot.top _).Piecewise g P.s :=
    h.by_piece fun _ ht _ => by
      rintro ⟨a, ha⟩
      exact .one ht (a.continuous_of_finiteDimensional.continuousOn.congr ha)
  exact (congrArg Continuous (funext e)).mp t.continuousOn.domRestrict

variable {B x} (n : ObjectTuple x.underlying) {p q : Topology.Prismᵒᵖ}

abbrev outputAt (a : B.ArrowsToRow x p) (i) :
    ObjectFamily (constantFamily p.unop (B.background i)) :=
  actOnObjects a.underlying n i

def phaseShift (a b : B.ArrowsToRow x p) (e : forgetFunctor.map a = forgetFunctor.map b)
    (i : Fin B.n) (t : p.unop) : GaugeShift (B.chamber i) :=
  delta ((outputAt n a i).get t) ((outputAt n b i).get t) (by
    have h :
        objectTuple (actOnObjects a.underlying n) = objectTuple (actOnObjects b.underlying n) := by
      rw [objectTuple_actOnObjects, objectTuple_actOnObjects]
      exact congrArg (fun f => actOnObjects f.underlying (objectTuple n)) e
    exact congrArg (fun v => ObjectFamily.get v t) (congrFun h i))

theorem phaseShift_pp (a b : B.ArrowsToRow x p) (e) (i) :
    GaugeShiftPlot (phaseShift n a b e i) :=
  (outputAt n a i).pp.delta (outputAt n b i).pp p.unop.cell _

def difference (a b : B.ArrowsToRow x p) (e : forgetFunctor.map a = forgetFunctor.map b) :
    B.ShiftGroup :=
  fun i => (phaseShift n a b e i p.unop.point).cohomologyClass

lemma phaseShift_position (a b : B.ArrowsToRow x p) (e) (i) (t) :
    (phaseShift n a b e i t).cohomologyClass = difference n a b e i :=
  haveI := p.unop.cell.convex.contractibleSpace p.unop.cell.nonempty
  haveI := isCompact_iff_compactSpace.mp p.unop.cell.compact
  (phaseShift_pp n a b e i).cohomologyClass_constant _ _

lemma phaseShift_constantRow (a b : B.ArrowsToRow x p) (r : p ⟶ q) (e e') (i) (t : q.unop) :
    phaseShift n (a ≫ B.constantRow.map r) (b ≫ B.constantRow.map r) e' i t =
    phaseShift n a b e i (r.unop t) :=
  rfl

lemma difference_twistedRow (a b : B.ArrowsToRow x p) (r : p ⟶ q) (g : B.ShiftGroup) (e e') :
    difference n (a ≫ B.constantRow.map r) (b ≫ B.twistedRow.map (act g r)) e' =
      difference n a b e + g := by
  funext i
  have h (t : q.unop) :
      phaseShift n (a ≫ B.constantRow.map r) (b ≫ B.twistedRow.map (act g r)) e' i t =
      GaugeShift.representative (g i) * phaseShift n a b e i (r.unop t) := by
    apply gaugeShift_free ((outputAt n a i).get (r.unop t))
    beta_reduce
    unfold phaseShift
    erw [gaugeShift_delta, gaugeShift_mul, gaugeShift_delta]
    rfl
  rw [Pi.add_apply, ← phaseShift_position _ _ _ _ _ q.unop.point,
    h, GaugeShift.cohomologyClass_mul, GaugeShift.representative_cohomologyClass, phaseShift_position]
  exact add_comm ..

private lemma ramp_congr {M : Manifold.Collars.CollaredPiece 2} {v w : GaugeShift M} (h : v = w)
    {z z' t} :
    v.interpolate z t = w.interpolate z' t := by subst w; rfl

section

variable (vent : B.NoCompactChamberInteriorComponent) (a b : B.ArrowsToRow x p) (e : forgetFunctor.map a =
    forgetFunctor.map b)
    (z : difference n a b e = 0)

private lemma phaseShift_zero (z : difference n a b e = 0) (i) (t) :
    (phaseShift n a b e i t).cohomologyClass = 0 := by
  rw [phaseShift_position, z]; rfl

include vent z

private lemma tween_aux (r : p.unop ⟶ Topology.Prism.interval) :
    ∃ c : B.ArrowsToRow x p, forgetFunctor.map c = forgetFunctor.map a ∧
      ∀ i t, (outputAt n c i).get t =
        gaugeShift ((phaseShift n a b e i t).interpolate (phaseShift_zero n a b e z i t) (r t : ℝ))
          ((outputAt n a i).get t) := by
  have := p.unop.cell.convex.contractibleSpace p.unop.cell.nonempty
  have := isCompact_iff_compactSpace.mp p.unop.cell.compact
  let v : ObjectTuple (B.row p).underlying := fun i =>
    ⟨_, ((phaseShift_pp n a b e i).interpolate (vent i)
      (phaseShift_zero n a b e z i) (time_ct r)).gaugeShift (outputAt n a i).pp⟩
  obtain ⟨c, ⟨m, h⟩, _⟩ :=
    lift_place n (forgetFunctor.map a) v (objectTuple_actOnObjects a.underlying n).symm
  exact ⟨c, m, fun i t => congrArg (fun w => ObjectFamily.get w t) (congrFun h i)⟩

def interpolate (r : p.unop ⟶ Topology.Prism.interval) : B.ArrowsToRow x p :=
  (tween_aux n vent a b e z r).choose

lemma tween_eq (r) :
    forgetFunctor.map (interpolate n vent a b e z r) = forgetFunctor.map a :=
  (tween_aux n vent a b e z r).choose_spec.1

lemma outputAt_interpolate (r) (i) (t) :
    (outputAt n (interpolate n vent a b e z r) i).get t =
      gaugeShift ((phaseShift n a b e i t).interpolate (phaseShift_zero n a b e z i t) (r t : ℝ))
        ((outputAt n a i).get t) :=
  (tween_aux n vent a b e z r).choose_spec.2 i t

lemma tween_zero :
    interpolate n vent a b e z (Topology.Prism.const _ 0) = a := by
  refine lift_ext n (tween_eq ..) (funext fun i => ObjectFamily.ext fun t => ?_)
  refine (outputAt_interpolate n vent a b e z _ i t).trans ?_
  erw [GaugeShift.interpolate_zero, gaugeShift_one]

lemma tween_one :
    interpolate n vent a b e z (Topology.Prism.const _ 1) = b := by
  refine lift_ext n ((tween_eq ..).trans e) (funext fun i => ObjectFamily.ext fun t => ?_)
  refine (outputAt_interpolate n vent a b e z _ i t).trans ?_
  erw [GaugeShift.interpolate_one]
  exact gaugeShift_delta ..

lemma tween_constantRow (r) (u : p ⟶ q) (e' z') :
    interpolate n vent a b e z r ≫ B.constantRow.map u =
      interpolate n vent (a ≫ B.constantRow.map u) (b ≫ B.constantRow.map u) e' z'
        (u.unop ≫ r) := by
  refine lift_ext n (by erw [forgetFunctor.map_comp, tween_eq, tween_eq, forgetFunctor.map_comp])
    (funext fun i => ObjectFamily.ext fun t => ?_)
  refine (outputAt_interpolate n vent a b e z r i (u.unop t)).trans (Eq.trans ?_
    (outputAt_interpolate n vent (a ≫ B.constantRow.map u) (b ≫ B.constantRow.map u) e' z' _ i t).symm)
  apply congrArg (fun h => gaugeShift h ((outputAt n a i).get (u.unop t)))
  exact ramp_congr (phaseShift_constantRow n a b u e e' i t).symm

end

include n

def liftInterpolation (vent : B.NoCompactChamberInteriorComponent) : LiftInterpolation (B.liftProjection x) where
  difference a b e := difference n a b (congrArg Subtype.val e)
  track {p q a b a' b'} _ _ r g ha hb := by
    change a ≫ B.twistedRow.map (act (0 : B.ShiftGroup) r) = a' at ha
    erw [twistedRow_plain] at ha
    change b ≫ B.twistedRow.map (act g r) = b' at hb
    subst a' b'
    exact difference_twistedRow ..
  interpolate a b e z := interpolate n vent a b (congrArg Subtype.val e) z
  interpolation_over _ _ _ _ _ := Subtype.ext (tween_eq ..)
  first _ _ _ _ := tween_zero ..
  last _ _ _ _ := tween_one ..
  natural {p q a b a' b'} {e _ z _} r t ha hb := by
    change a ≫ B.twistedRow.map (act (0 : B.ShiftGroup) r) = a' at ha
    change b ≫ B.twistedRow.map (act (0 : B.ShiftGroup) r) = b' at hb
    change interpolate n vent a b (congrArg Subtype.val e) z t ≫
      B.twistedRow.map (act (0 : B.ShiftGroup) r) = _
    erw [twistedRow_plain] at ha hb ⊢
    subst a' b'
    exact tween_constantRow ..

theorem matchesD_liftProjection (vent : B.NoCompactChamberInteriorComponent) :
    DiscreteHocolimEquiv _ (B.liftProjection x) :=
  (liftInterpolation n vent).matchesD (liftProjection_surj B x)

end SignatureList

def forgetful (x : GlobalEnvelope .lifted) :
    x.representable ⟶ forgetFunctor ⋙ (forgetFunctor.obj x).representable where
  app _ := ↾fun g => forgetFunctor.map g
  naturality _ _ _ := ConcreteCategory.ext_apply fun _ => forgetFunctor.map_comp ..

variable {x : GlobalEnvelope .lifted} (n : ObjectTuple x.underlying)

namespace SignatureList

private lemma only_uFinal (B : SignatureList .lifted) [Subsingleton B.ShiftGroup] :
    HomotopyFinal (sectR (default : B.ShiftCategory) Topology.Prismᵒᵖ) := by
  have (i j : B.ShiftCategory) : Subsingleton (i ⟶ j) := inferInstanceAs (Subsingleton B.ShiftGroup)
  have h :
      snd B.ShiftCategory Topology.Prismᵒᵖ ⊣ sectR (default : B.ShiftCategory) Topology.Prismᵒᵖ :=
    Adjunction.mkOfHomEquiv {
      homEquiv := fun _ _ => {
        toFun := fun f => act (0 : B.ShiftGroup) f
        invFun := fun f => f.2
        left_inv := fun _ => rfl
        right_inv := fun _ => Prod.hom_ext (Subsingleton.elim ..) rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => Prod.hom_ext (Subsingleton.elim ..) rfl }
  exact HomotopyFinal.of_adjunction h

private def front (B : SignatureList .lifted) (x : GlobalEnvelope .lifted) :
    B.constantRow ⋙ x.representable ≅ sectR default _ ⋙ B.twistedRow ⋙ x.representable :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun r => by
    erw [id_comp, comp_id]
    exact congrArg x.representable.map (B.twistedRow_plain _ _ _ r).symm)

/-- Include hits into all bare placements (erased steady slots). -/
def includeLifts (B : SignatureList .lifted) (x : GlobalEnvelope .lifted) :
    (B.liftableMaps x).toFunctor ⟶ B.constantRow ⋙ forgetFunctor ⋙
      (forgetFunctor.obj x).representable where
  app _ := ↾Subtype.val
  naturality _ _ r := by
    refine ConcreteCategory.ext_apply fun a => ?_
    exact congrArg (fun f => a.val ≫ f) (B.forgetFunctor_map r).symm

include n

lemma iso_file (a : DiskTest .lifted) : IsIso ((underlyingList a).includeLifts x) := by
  have (p : Topology.Prismᵒᵖ) : IsIso (((underlyingList a).includeLifts x).app p) :=
    (isIso_iff_bijective _).mpr ⟨Subtype.val_injective, fun g => ⟨⟨g, isLiftable_underlyingList n a p g⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

theorem resolves_underlyingList (a : DiskTest .lifted) :
    Resolves (whiskerLeft (underlyingList a).constantRow (forgetful x)) := by
  have := vacant 1
  have : Subsingleton (underlyingList a).ShiftGroup :=
    inferInstanceAs (Subsingleton (Fin a.n → Hc diskCylinder.inside.X 1))
  have := iso_file n a
  let B := underlyingList a
  have left : DiscreteHocolimEquiv _ (B.front x).hom :=
    DiscreteHocolimEquiv.of_preservesHocolim (B.front x).hom (B.only_uFinal.preservesHocolim _)
  have mid := matchesD_liftProjection (B := B) n (fun _ => diskCylinder_vented)
  have half : Resolves (X' := (B.liftableMaps x).toFunctor)
      ((B.front x).hom ≫ whiskerLeft _ (B.liftProjection x)) := left.trans mid
  have full := Resolves.trans half (Resolves.iso ((underlyingList a).includeLifts x))
  exact full

end SignatureList

private lemma resolves_pre {I J : Type} [SmallCategory I] [SmallCategory J]
    {X Y : J ⥤ Type} (f : X ⟶ Y) (hf : Resolves f)
    (u : I ⥤ J) (hu : HomotopyFinal u) :
    Resolves (whiskerLeft u f) := by
  apply ((hu.preservesHocolim (Y ⋙ discreteSSet)).prefix_iff (𝟭 I) _).mp
  have m := ((hu.preservesHocolim (X ⋙ discreteSSet)).paste_iff (𝟭 J)
    (Z := Y ⋙ discreteSSet) (ho (whiskerRight f discreteSSet))).mpr hf
  rw [res_ho] at m
  exact m

/-- Transport resolution across isomorphic precompositions. -/
private lemma resolves_whisker {I : Type} [SmallCategory I]
    {y z : I ⥤ GlobalEnvelope .lifted} (e : y ≅ z)
    {X Y : GlobalEnvelope .lifted ⥤ Type} (f : X ⟶ Y)
    (hz : Resolves (whiskerLeft z f)) :
    Resolves (whiskerLeft y f) := by
  apply ((Resolves.iso (whiskerRight e.hom Y)).before_iff _).mp
  rw [show whiskerLeft y f ≫ whiskerRight e.hom Y =
      whiskerRight e.hom X ≫ whiskerLeft z f from
    NatTrans.ext (funext fun _ => (f.naturality _).symm)]
  exact Resolves.trans (Resolves.iso _) hz

private def prismExtension_iso (B : SignatureList .lifted) (p : Topology.Prismᵒᵖ) :
    (B.row p).prismExtension ≅ (sectR p _ ⋙ PrismAction.join) ⋙ B.constantRow :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    erw [id_comp, comp_id, Envelope.prismExtension_map])

variable {I : Type} [SmallCategory I]

private def branch (y : I ⥤ GlobalEnvelope .lifted) (i : I) :
    sectR i _ ⋙ Envelope.prismDiagram y ≅ (y.obj i).prismExtension :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun r => by
    erw [id_comp, comp_id]
    exact congrArg (fun f : y.obj i ⟶ y.obj i => (Envelope.extendPrism (allSignatures .lifted)).map (f ×ₘ r)) (y.map_id i))

include n

theorem resolves_slots (y : I ⥤ GlobalEnvelope .lifted) (hy : Envelope.HasPrismExtension y)
    (slots : ∀ i, ∃ (a : DiskTest .lifted) (p : Topology.Prismᵒᵖ), y.obj i =
        (underlyingList a).row p) :
    Resolves (whiskerLeft y (forgetful x)) := by
  obtain ⟨m, r, e, _⟩ := hy
  apply PrismAction.FiberHocolimIso.totalIso _ r
  intro i
  rw [res_ho]
  suffices h : Resolves (whiskerLeft (m.rays i ⋙ y) (forgetful x)) from h
  apply resolves_whisker ((isoWhiskerLeft (sectR i _) e) ≪≫ branch y i)
  obtain ⟨a, p, d⟩ := slots i
  rw [d]
  apply resolves_whisker (prismExtension_iso (underlyingList a) p)
  exact resolves_pre _ (SignatureList.resolves_underlyingList n a) _
    (PrismAction.homotopyFinal_join_left p)

end

end OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit
