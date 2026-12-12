import OAI.Geometry.ExoticSphere.Sweep.Stacking

/-!
Cups and caps satisfying the two snake identities give duals in the category of stacked wires.
-/

/-!
## Duals in the strictified category

Give a grade-zero cup and cap.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X]
variable {C : Interpretation X} {W : FunctorialAction C} (D : Transport W True)
variable {a b c d : Word X U} {x y z : Stack.Term X U}
variable {D}

lemma graded_zero_comp {f : Stack.Hom D b c} {g : Stack.Hom D a b} (hf : Morita.Homogeneous 0 f)
    (hg : Morita.Homogeneous 0 g) :
    Morita.Homogeneous 0 (f ⋇ g) :=
  zero_add (0 : Degree) ▸ comp_graded hf hg

def post {f : Stack.Hom D b c} (h : Morita.Homogeneous 0 f) :
    Morita.CohomologyMap (homComplex D a b) (homComplex D a c) where
  toLinearMap := comp f
  graded {i} _ hg := zero_add i ▸ comp_graded h hg

def pre {f : Stack.Hom D a b} (h : Morita.Homogeneous 0 f) :
    Morita.CohomologyMap (homComplex D b c) (homComplex D a c) where
  toLinearMap := comp.flip f
  graded {i} g hg := (show Morita.Homogeneous i (g ⋇ f) from add_zero i ▸ comp_graded hg h)

def IsInvertible (f : Stack.Hom D a b) : Prop :=
  ∃ g : Stack.Hom D b a, g ⋇ f = identity D a ∧ f ⋇ g = identity D b

lemma isInvertible_coordinate (s : Realization a x) (t : Realization b y) (f : Stack.Hom D a b) :
    IsInvertible f ↔ Morita.IsInvertible (coordinate D s t f) := by
  constructor
  · rintro ⟨g, h, k⟩
    exact ⟨coordinate D t s g, by rw [← coordinate_comp,k,coordinate_self],
      by rw [← coordinate_comp,h,coordinate_self]⟩
  · rintro ⟨h, m, n⟩
    exact ⟨ofCoordinate D t s h,
      (coordinate_bij D s s).1 (by rw [coordinate_comp s t, coordinate_ofCoordinate, n, coordinate_self]),
      (coordinate_bij D t t).1 (by rw [coordinate_comp t s,coordinate_ofCoordinate,m,coordinate_self])⟩

lemma IsInvertible.postInj (c : Word X U) {f : Stack.Hom D a b} (h : IsInvertible f) :
    Injective (fun u : Stack.Hom D c a => f ⋇ u) := by
  obtain ⟨g, hg, _⟩ := h
  exact LeftInverse.injective (g := fun v => g ⋇ v) (fun _ =>
    (comp_assoc ..).symm.trans (by rw [hg,identity_comp]))

lemma IsInvertible.preInj (c : Word X U) {f : Stack.Hom D a b} (h : IsInvertible f) :
    Injective (fun u : Stack.Hom D b c => u ⋇ f) := by
  obtain ⟨g, _, hg⟩ := h
  exact LeftInverse.injective (g := fun v => v ⋇ g) (fun _ =>
    (comp_assoc ..).trans (by rw [hg,comp_identity]))

lemma IsInvertible.back {f : Stack.Hom D a b} (h : IsInvertible f) (hf : Morita.Homogeneous 0 f) :
    ∃ g : Stack.Hom D b a, Morita.Homogeneous 0 g ∧ g ⋇ f = identity D a ∧ f ⋇ g =
      identity D b := by
  have inj := h.postInj b
  obtain ⟨g, hg, k⟩ := h
  exact ⟨g, (post hf).reflects_degree inj
    (show Morita.Homogeneous 0 (f ⋇ g) from k.symm ▸ identity_graded D b), hg, k⟩

abbrev Cup (D : Transport W True) (a b : Word X U) := Stack.Hom D nil (a ◆ b)

abbrev Cap (D : Transport W True) (a b : Word X U) := Stack.Hom D (b ◆ a) nil

def leftZigzag (u : Cup D a b) (v : Cap D c b) : Stack.Hom D c a :=
  comp (b := a ◆ b ◆ c)
    (whiskerLeft a (b := b ◆ c) (c := nil) v)
    (whiskerRight c (a := nil) (b := a ◆ b) u)

def rightZigzag (u : Cup D a b) (v : Cap D a c) : Stack.Hom D c b :=
  comp (b := c ◆ a ◆ b)
    (whiskerRight b (a := c ◆ a) (b := nil) v)
    (whiskerLeft c (b := nil) (c := a ◆ b) u)

lemma leftZigzag_graded {u : Cup D a b} {v : Cap D c b} (hu : Morita.Homogeneous 0 u)
    (hv : Morita.Homogeneous 0 v) :
    Morita.Homogeneous 0 (leftZigzag u v) :=
  graded_zero_comp (a := c) (b := a ◆ b ◆ c) (c := a)
    ((whiskerLeft a (b := b ◆ c) (c := nil)).map_degree hv)
    ((whiskerRight c (a := nil) (b := a ◆ b)).map_degree hu)

lemma rightZigzag_graded {u : Cup D a b} {v : Cap D a c} (hu : Morita.Homogeneous 0 u)
    (hv : Morita.Homogeneous 0 v) :
    Morita.Homogeneous 0 (rightZigzag u v) :=
  graded_zero_comp (a := c) (b := c ◆ a ◆ b) (c := b)
    ((whiskerRight b (a := c ◆ a) (b := nil)).map_degree hv)
    ((whiskerLeft c (b := nil) (c := a ◆ b)).map_degree hu)

def leftZigzagMap {u : Cup D a b} (hu : Morita.Homogeneous 0 u) :
    Morita.CohomologyMap (homComplex D (b ◆ c) nil) (homComplex D c a) :=
  without_expected_type (pre (c := a) ((whiskerRight c).map_degree hu)).comp (whiskerLeft a)

structure Duality (D : Transport W True) (a b : Word X U) where
  coev : Cup D a b
  ev : Cap D a b
  coev_graded : Morita.Homogeneous 0 coev
  ev_graded : Morita.Homogeneous 0 ev
  zig : leftZigzag coev ev = identity D a
  zag : rightZigzag coev ev = identity D b

def postCup (u : Cup D a b) (f : Stack.Hom D b c) : Cup D a c :=
  whiskerLeft a f ⋇ u

def preCap (v : Cap D a b) (f : Stack.Hom D c b) : Cap D a c :=
  v ⋇ whiskerRight a f

lemma postCup_graded {u : Cup D a b} {f : Stack.Hom D b c} (hu : Morita.Homogeneous 0 u)
    (hf : Morita.Homogeneous 0 f) :
    Morita.Homogeneous 0 (postCup u f) := graded_zero_comp ((whiskerLeft a).map_degree hf) hu

lemma preCap_graded {v : Cap D a b} {f : Stack.Hom D c b} (hv : Morita.Homogeneous 0 v)
    (hf : Morita.Homogeneous 0 f) :
    Morita.Homogeneous 0 (preCap v f) := graded_zero_comp hv ((whiskerRight a).map_degree hf)

lemma postCup_comp (u : Cup D a b) (f : Stack.Hom D b c) (g : Stack.Hom D c d) :
    postCup u (g ⋇ f) = postCup (postCup u f) g := by
  rw [postCup, whiskerLeft_comp, comp_assoc]; rfl

lemma preCap_comp (v : Cap D a b) (f : Stack.Hom D c b) (g : Stack.Hom D d c) :
    preCap v (f ⋇ g) = preCap (preCap v f) g := by
  rw [preCap, whiskerRight_comp, ← comp_assoc]; rfl

lemma postCup_id (u : Cup D a b) : postCup u (identity D b) = u := by
  rw [postCup, whiskerLeft_identity, identity_comp]

lemma preCap_id (v : Cap D a b) : preCap v (identity D b) = v := by
  rw [preCap, whiskerRight_identity, comp_identity]

lemma leftZigzag_postCup (u : Cup D a b) (v : Cap D c d) (f : Stack.Hom D b d) :
    leftZigzag (postCup u f) v = leftZigzag u (preCap v f) := by
  rw [leftZigzag, leftZigzag, postCup, preCap, whiskerRight_comp, whiskerLeft_comp,
      whiskerRight_whiskerLeft, comp_assoc]

lemma rightZigzag_postCup (u : Cup D a b) {v : Cap D a d} (hv : Morita.Homogeneous 0 v)
    (f : Stack.Hom D b c) :
    rightZigzag (postCup u f) v = f ⋇ rightZigzag u v := by
  rw [rightZigzag, postCup, whiskerLeft_comp, whiskerLeft_whiskerLeft, ← comp_assoc,
      interchangeL hv, whiskerLeft_nil, comp_assoc]
  rfl

lemma rightZigzag_preCap {u : Cup D a b} (hu : Morita.Homogeneous 0 u) (v : Cap D a c)
    (f : Stack.Hom D d c) :
    rightZigzag u (preCap v f) = rightZigzag u v ⋇ f := by
  rw [rightZigzag, preCap, whiskerRight_comp, whiskerRight_whiskerRight, comp_assoc,
      interchangeR _ hu, whiskerRight_nil, ← comp_assoc]
  rfl

lemma postCup_pair {u : Cup D a b} {g : Cup D c d} (gr : Morita.Homogeneous 0 u ∨
      Morita.Homogeneous 0 g) (v : Cap D c b) :
    postCup u (rightZigzag g v) = whiskerRight d (leftZigzag u v) ⋇ g := by
  have h := gr.elim (fun hu => interchangeL hu g) (fun hg => interchangeR u hg)
  rw [whiskerLeft_nil, whiskerRight_nil] at h
  rw [postCup, rightZigzag, leftZigzag, whiskerLeft_comp, comp_assoc, whiskerLeft_whiskerLeft a b g,
      ← h, ← comp_assoc,
    ← whiskerRight_whiskerLeft a d v, ← whiskerRight_whiskerRight c d u, whiskerRight_comp]

lemma postCup_rightZigzag {u : Cup D a b} (hu : Morita.Homogeneous 0 u)
    (g : Cup D c d) (v : Cap D c b) :
    postCup u (rightZigzag g v) = whiskerRight d (leftZigzag u v) ⋇ g :=
  postCup_pair (.inl hu) v

lemma preCap_rightZigzag {v : Cap D a b} (hv : Morita.Homogeneous 0 v)
    (u : Cup D a b) (g : Cap D a d) :
    preCap v (rightZigzag u g) = g ⋇ whiskerLeft d (leftZigzag u v) := by
  have h := interchangeR g hv
  rw [whiskerRight_nil, whiskerLeft_nil] at h
  rw [preCap, rightZigzag, leftZigzag, whiskerRight_comp, whiskerRight_whiskerRight b a g,
      ← comp_assoc, ← h, comp_assoc,
    ← whiskerLeft_whiskerLeft d a v, whiskerRight_whiskerLeft d a u, whiskerLeft_comp]

lemma leftZigzag_left {u : Cup D a b} (hu : Morita.Homogeneous 0 u) (v : Cap D c b)
    (f : Stack.Hom D d c) :
    leftZigzag u (v ⋇ whiskerLeft b f) = leftZigzag u v ⋇ f := by
  rw [leftZigzag, whiskerLeft_comp, whiskerLeft_whiskerLeft a b f, comp_assoc, ← interchangeL hu,
      whiskerLeft_nil, ← comp_assoc]
  rfl

lemma leftZigzag_right (u : Cup D a b) {v : Cap D c b}
    (hv : Morita.Homogeneous 0 v) (f : Stack.Hom D a d) :
    leftZigzag (whiskerRight b f ⋇ u) v = f ⋇ leftZigzag u v := by
  rw [leftZigzag, whiskerRight_comp, whiskerRight_whiskerRight b c f, ← comp_assoc,
      ← interchangeR _ hv, whiskerRight_nil, comp_assoc]
  rfl

namespace Duality

lemma postCup_bijective (h : Duality D a b) (c : Word X U) :
    Bijective (fun f : Stack.Hom D b c => postCup h.coev f) := by
  have lb (f : Stack.Hom D b c) : rightZigzag (postCup h.coev f) h.ev = f := by
    rw [rightZigzag_postCup _ h.ev_graded, h.zag, comp_identity]
  exact ⟨LeftInverse.injective (g := fun g => rightZigzag g h.ev) lb,
    fun g => ⟨rightZigzag g h.ev, show postCup _ _ = _ from (postCup_rightZigzag h.coev_graded ..).trans
      (by rw [h.zig,whiskerRight_identity,identity_comp])⟩⟩

lemma preCap_bijective (h : Duality D a b) (c : Word X U) :
    Bijective (fun f : Stack.Hom D c b => preCap h.ev f) := by
  have lb (f : Stack.Hom D c b) : rightZigzag h.coev (preCap h.ev f) = f := by
    rw [rightZigzag_preCap h.coev_graded, h.zag, identity_comp]
  exact ⟨LeftInverse.injective (g := rightZigzag h.coev) lb,
    fun g => ⟨rightZigzag h.coev g, (preCap_rightZigzag h.ev_graded ..).trans
      (by rw [h.zig,whiskerLeft_identity,comp_identity])⟩⟩

lemma leftZigzag_bijective (h : Duality D c d) (a : Word X U) :
    Bijective (fun u : Cup D a d => leftZigzag u h.ev) := by
  have lb (u : Cup D a d) : whiskerRight d (leftZigzag u h.ev) ⋇ h.coev = u := by
    rw [← postCup_pair (.inr h.coev_graded), h.zag, postCup_id]
  exact ⟨LeftInverse.injective (g := fun f => whiskerRight d f ⋇ h.coev) lb,
    fun f => ⟨_,(leftZigzag_right h.coev h.ev_graded f).trans (by rw [h.zig,comp_identity])⟩⟩

lemma leftZigzag_bijective_of_postCup (h : Duality D c d) {u : Cup D a b}
    (hu : Bijective (fun f : Stack.Hom D b d => postCup u f)) :
    Bijective (leftZigzag u (c := c)) := by
  rw [← Function.Bijective.of_comp_iff _ (h.preCap_bijective b)]
  have eq : leftZigzag u ∘ (preCap h.ev (c := b)) =
      (fun t => leftZigzag t h.ev) ∘ postCup u :=
    funext fun f => (leftZigzag_postCup u h.ev f).symm
  rw [eq]
  exact (h.leftZigzag_bijective a).comp hu

/-- From one triangle and cup injectivity. -/
lemma from_zig {u : Cup D a b} {v : Cap D a b}
    (hu : Morita.Homogeneous 0 u) (hv : Morita.Homogeneous 0 v)
    (i : Injective (fun f : Stack.Hom D b b => postCup u f))
    (zig : leftZigzag u v = identity D a) :
    Nonempty (Duality D a b) :=
  ⟨⟨u, v, hu, hv, zig, i (by
      beta_reduce; rw [postCup_id, postCup_rightZigzag hu, zig, whiskerRight_identity, identity_comp])⟩⟩

lemma from_universal {u : Cup D a b} (hu : Morita.Homogeneous 0 u)
    (i : Injective (fun f : Stack.Hom D b b => postCup u f))
    (j : Bijective (leftZigzag u (c := a))) :
    Nonempty (Duality D a b) :=
  let ⟨v, hv⟩ := j.2 (identity D a)
  from_zig hu ((leftZigzagMap hu).reflects_degree j.1
    (show Morita.Homogeneous 0 (leftZigzag u v) from hv.symm ▸ identity_graded D a)) i hv

/-- From invertible snake composites. -/
lemma normalizeDuality {u : Cup D a b} {v : Cap D a b}
    (hu : Morita.Homogeneous 0 u) (hv : Morita.Homogeneous 0 v)
    (zi : IsInvertible (leftZigzag u v)) (za : IsInvertible (rightZigzag u v)) :
    Nonempty (Duality D a b) := by
  obtain ⟨f, hf, _, zi⟩ := zi.back (leftZigzag_graded hu hv)
  apply from_zig hu (graded_zero_comp hv ((whiskerLeft b).map_degree hf))
  · intro x y e
    beta_reduce at e
    apply za.preInj b
    beta_reduce
    rw [← rightZigzag_postCup _ hv, ← rightZigzag_postCup _ hv, e]
  · rw [leftZigzag_left hu, zi]

/-- Uniqueness up to isomorphism. -/
lemma unique (h : Duality D a b) (k : Duality D a c) :
    ∃ f : Stack.Hom D b c, Morita.Homogeneous 0 f ∧ IsInvertible f := by
  have fix {b c} (h : Duality D a b) (k : Duality D a c) :
      postCup h.coev (rightZigzag k.coev h.ev) = k.coev := by
    rw [postCup_rightZigzag h.coev_graded, h.zig, whiskerRight_identity, identity_comp]
  have q {b c} (h : Duality D a b) (k : Duality D a c) :
      rightZigzag h.coev k.ev ⋇ rightZigzag k.coev h.ev = identity D b :=
    (h.postCup_bijective b).1 (by beta_reduce; rw [postCup_id, postCup_comp, fix, fix])
  exact ⟨_, rightZigzag_graded k.coev_graded h.ev_graded, rightZigzag h.coev k.ev, q h k, q k h⟩

lemma dual_iso (h : Duality D a b) (k : Duality D a c)
    (s : Realization b x) (t : Realization c y) :
    Nonempty (C.iso x y) := by
  obtain ⟨f, hf, m⟩ := h.unique k
  obtain ⟨v, hv, l, r⟩ := m.back hf
  exact ⟨⟨_, (coordinate D s t).map_degree hf, _, (coordinate D t s).map_degree hv,
    by rw [← coordinate_comp,r,coordinate_self], by rw [← coordinate_comp,l,coordinate_self]⟩⟩

lemma changeSpectator (h : Duality D a b) (s : Realization b x) (t : Realization c y)
    (e : C.iso x y) : Nonempty (Duality D a c) := by
  let f := ofCoordinate D s t e.val
  let g := ofCoordinate D t s e.inv
  have fg : f ⋇ g = identity D c :=
    (coordinate_bij D t t).1 (by unfold f g; rw [coordinate_comp t s, coordinate_ofCoordinate, coordinate_ofCoordinate, e.inverse_laws.1, coordinate_self])
  have gf : g ⋇ f = identity D b :=
    (coordinate_bij D s s).1 (by unfold f g; rw [coordinate_comp s t, coordinate_ofCoordinate, coordinate_ofCoordinate, e.inverse_laws.2, coordinate_self])
  have gu : Morita.Homogeneous 0 (postCup h.coev f) :=
    postCup_graded h.coev_graded ((ofCoordinate D s t).map_degree e.degree)
  exact ⟨⟨_, _, gu, preCap_graded h.ev_graded ((ofCoordinate D t s).map_degree e.inv_degree),
    by rw [leftZigzag_postCup,← preCap_comp,gf,preCap_id,h.zig],
    by rw [rightZigzag_preCap gu,rightZigzag_postCup _ h.ev_graded,h.zag,comp_identity,fg]⟩⟩

end Duality
end Sweep.Stack

end

end OAI.Geometry.ExoticSphere

/-! ## Reading snakes in geometric coordinates -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X]
variable {C : Interpretation X} {W : FunctorialAction C} (D : Transport W True)
variable {a b c d : Word X U} {x y z : Stack.Term X U}

def InvertibleStroke (f : StripStroke C U) : Prop := Morita.IsInvertible f.val

lemma invertibleStroke_realizeHom (s : Layout a) (t : Layout b) (f : Stack.Hom D a b) :
    InvertibleStroke (realizeHom s t f) ↔ IsInvertible f :=
  (isInvertible_coordinate s.realization t.realization f).symm

lemma exists_homogeneous_realizeHom (s : Realization a x) (t : Realization b y) (f : StripStroke C U)
    (h : f.Route x y) (g : f.grade 0) :
    ∃ u : Stack.Hom D a b, Morita.Homogeneous 0 u ∧ realizeHom s.layout t.layout u = f := by
  obtain ⟨v, rfl⟩ := h.write
  exact ⟨_, (ofCoordinate D s t).map_degree (show Morita.Homogeneous 0 v from g),
      realizeHom_ofCoordinate ..⟩

abbrev full (x : Stack.Term X U) : Layout (singleton x) := Layout.here 1

abbrev pairRealization (x y : Stack.Term X U) (i : OrderedPair) :=
  (singletonRealization x).stack (singletonRealization y) i

abbrev pairLayout (x y : Stack.Term X U) (i : OrderedPair) :=
  (full x).stack (full y) i

lemma play_pairLayout (x y : Stack.Term X U) (i : OrderedPair) :
    (pairLayout x y i).evaluate = (windows U i).pair x y :=
  (pairRealization x y i).equation

variable {D} {i r j s : OrderedPair}

def coevaluationRealizeHom (i : OrderedPair) (u : Cup D (singleton x) (singleton y)) :
    StripStroke C U :=
  realizeHom .nil (pairLayout x y i) u

def evaluationRealizeHom (j : OrderedPair) (v : Cap D (singleton x) (singleton y)) :
    StripStroke C U :=
  realizeHom (pairLayout y x j) .nil v

lemma coevaluationRoute (i : OrderedPair) (u : Cup D (singleton x) (singleton y)) :
    (coevaluationRealizeHom i u).Route vacuumTerm ((windows U i).pair x y) :=
  ⟨Layout.evaluate_nil, play_pairLayout ..⟩

lemma evaluationRoute (j : OrderedPair) (v : Cap D (singleton x) (singleton y)) :
    (evaluationRealizeHom j v).Route ((windows U j).pair y x) vacuumTerm :=
  ⟨play_pairLayout .., Layout.evaluate_nil⟩

lemma zigRealizeHom (u : Cup D (singleton x) (singleton y)) (v : Cap D (singleton x) (singleton y))
    (h : Layout.Align i r j s) :
    W.applyContext ((windows U s).right x) (evaluationRealizeHom j v) *
      W.applyContext ((windows U r).left x) (coevaluationRealizeHom i u) =
      realizeHom (.here r.r) (.here s.l) (leftZigzag u v) := by
  have e : realizeHom (Layout.nil.stack (full x) r) ((full x).stack .nil s) (leftZigzag u v) =
      W.applyContext ((windows U s).right x) (evaluationRealizeHom j v) *
      W.applyContext ((windows U r).left x) (coevaluationRealizeHom i u) := by
    rw [leftZigzag, realizeHom_comp _ (((full x).stack (full y) i).stack (full x) r),
      realizeHom_whiskerRight, h.stack_stack, realizeHom_whiskerLeft, show (full x).evaluate = x from Layout.evaluate_full x]
    rfl
  rw [Layout.nil_stack, Layout.stack_nil, full, Layout.rescale_here, Layout.rescale_here] at e
  exact e.symm

lemma zagRealizeHom (u : Cup D (singleton x) (singleton y)) (v : Cap D (singleton x) (singleton y))
    (h : Layout.Align i r j s) :
    W.applyContext ((windows U r).left y) (evaluationRealizeHom i v) *
      W.applyContext ((windows U s).right y) (coevaluationRealizeHom j u) =
      realizeHom (.here s.l) (.here r.r) (rightZigzag u v) := by
  have e : realizeHom ((full y).stack .nil s) (Layout.nil.stack (full y) r) (rightZigzag u v) =
      W.applyContext ((windows U r).left y) (evaluationRealizeHom i v) *
      W.applyContext ((windows U s).right y) (coevaluationRealizeHom j u) := by
    rw [rightZigzag, realizeHom_comp _ (((full y).stack (full x) i).stack (full y) r),
      realizeHom_whiskerRight, h.stack_stack, realizeHom_whiskerLeft, show (full y).evaluate = y from Layout.evaluate_full y]
    rfl
  rw [Layout.nil_stack, Layout.stack_nil, full, Layout.rescale_here, Layout.rescale_here] at e
  exact e.symm

variable (D)

lemma testCoevaluation (x y : Stack.Term X U) (e f : StripStroke C U)
    (l : e.Route vacuumTerm ((windows U .half).pair x y))
    (m : f.Route ((windows U .half).pair y x) vacuumTerm)
    (ge : e.grade 0) (gf : f.grade 0)
    (zi : InvertibleStroke (W.applyContext ((windows U .early).right x) f *
          W.applyContext ((windows U .late).left x) e))
    (za : InvertibleStroke (W.applyContext ((windows U .late).left y) f *
          W.applyContext ((windows U .early).right y) e)) :
    Nonempty (Duality D (singleton x) (singleton y)) := by
  obtain ⟨u, gu, eu⟩ := exists_homogeneous_realizeHom D vacuumRealization (pairRealization x y .half) e l ge
  obtain ⟨v, gv, ev⟩ := exists_homogeneous_realizeHom D (pairRealization y x .half) vacuumRealization f m gf
  change coevaluationRealizeHom .half u = e at eu
  change evaluationRealizeHom .half v = f at ev
  rw [← eu, ← ev, zigRealizeHom u v Layout.thirds_align, invertibleStroke_realizeHom] at zi
  rw [← eu, ← ev, zagRealizeHom u v Layout.thirds_align, invertibleStroke_realizeHom] at za
  exact Duality.normalizeDuality gu gv zi za

namespace TripleLayout

variable {k l m : Sweep.Interval}

def toSlot {k : Sweep.Interval} (h : k ≤ 1) : Skein.CylinderReparam.Interval :=
  ⟨k, by
    rw [Interval.le_iff, Interval.one_lo, Interval.one_hi,
      LittleDisks.Homothety.lo_eq, LittleDisks.Homothety.hi_eq] at h
    rw [Real.norm_eq_abs, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith⟩

def relativeSlot (h : k ≤ l) : Skein.CylinderReparam.Interval := toSlot (Interval.inv_le h)

lemma relativeSlot_mul (h : k ≤ l) (g : l ≤ m) :
    relativeSlot g * relativeSlot h = relativeSlot (h.trans g) :=
  LittleDisks.LittleDisk.ext (show (m⁻¹*l) * (l⁻¹*k) = m⁻¹*k by rw [mul_assoc, mul_inv_cancel_left])

def relativePair (h : k ≤ m) (g : l ≤ m) (e : k.Before l) : OrderedPair :=
  ⟨relativeSlot h, relativeSlot g, (e.mul m⁻¹).before.le⟩

lemma windows_relativePair (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (h : k ≤ m)
    (g : l ≤ m) (e : k.Before l) :
    windows U (relativePair h g e) = pairSlots U h g e :=
  rfl

variable (t : OrderedTriple)

def firstPair : OrderedPair := relativePair t.left_le_first t.middle_le_first t.lm

def lastPair : OrderedPair := relativePair t.middle_le_last t.right_le_last t.mr

def firstGrouping : OrderedPair := relativePair t.first_le t.rh t.first_r

def lastGrouping : OrderedPair := relativePair t.lh t.last_le t.l_last

lemma lastGroupingAlign :
    Layout.Align (firstPair t) (firstGrouping t) (lastPair t) (lastGrouping t) :=
  ⟨relativeSlot_mul t.left_le_first t.first_le,
   (relativeSlot_mul t.middle_le_first t.first_le).trans
     (relativeSlot_mul t.middle_le_last t.last_le).symm,
   (relativeSlot_mul t.right_le_last t.last_le).symm⟩

omit [Nonempty U.X] in
lemma slide_here (x : Stack.Term X U) (g h : Skein.CylinderReparam.Interval) (r : unitInterval) :
    (Layout.here (x := x) g).slide (.here h) r = .here (g.slide h r) := by
  simpa only [Layout.rescale_here] using
    (Layout.slide_rescale (Layout.here (x := x) 1) g h r).symm

lemma directPathSlotMotion (x : Stack.Term X U) :
    t.directPath True x = (Layout.here (x := x) (firstGrouping t).r).comparisonPath
      (.here (lastGrouping t).l) := by
  apply TermPath.ext; funext r
  change ((base U t.hull).window (t.r.move t.l r)).up x =
    ((Layout.here (firstGrouping t).r).slide (.here (lastGrouping t).l) r).evaluate
  rw [slide_here, Layout.evaluate_here]
  suffices (base U t.hull).window (t.r.move t.l r) =
      slotWindow U ((firstGrouping t).r.slide (lastGrouping t).l r.val) from by rw [this]
  apply Window.ext
  change rescaleSlot U (t.hull⁻¹ * (t.r.move t.l r)) =
    rescaleSlot U (interval ((firstGrouping t).r.slide (lastGrouping t).l r.val))
  rw [Interval.mul_move, interval_slide]
  rfl

lemma windows_firstPair (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    windows U (firstPair t) = t.birth U :=
  windows_relativePair ..

lemma windows_lastPair (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    windows U (lastPair t) = t.death U :=
  windows_relativePair ..

lemma windows_firstGrouping (x : Stack.Term X U) :
    (windows U (firstGrouping t)).left x = t.before x := by rw [firstGrouping,windows_relativePair]; rfl

lemma windows_lastGrouping (x : Stack.Term X U) :
    (windows U (lastGrouping t)).right x = t.after x := by rw [lastGrouping,windows_relativePair]; rfl

end TripleLayout

open TripleLayout
variable {D}

lemma Duality.exhibit (h : Duality D (singleton x) (singleton y)) (t : OrderedTriple) :
    ∃ a : DualPair C t x, a.SnakeIdentity D ∧ a.spectator = y := by
  let a : DualPair C t x := {
    spectator := y
    eta := coevaluationRealizeHom (firstPair t) h.coev
    eps := evaluationRealizeHom (lastPair t) h.ev
    birth := by rw [← windows_firstPair]; exact coevaluationRoute _ _
    death := by rw [← windows_lastPair]; exact evaluationRoute _ _
    degree := 0
    homDegree_zero := rfl
    grade_eta := realizeHom_graded _ _ h.coev_graded
    grade_eps := by rw [neg_zero]; exact realizeHom_graded _ _ h.ev_graded }
  refine ⟨a, ?_, rfl⟩
  have e := zigRealizeHom h.coev h.ev (lastGroupingAlign t)
  rw [h.zig, realizeHom_identity, layoutTransport, ← directPathSlotMotion, windows_firstGrouping,
      windows_lastGrouping] at e
  exact e

end Sweep.Stack

end

end OAI.Geometry.ExoticSphere
