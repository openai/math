import OAI.Geometry.Skein.SignedDisk.Motion.Sliding
import OAI.Geometry.Skein.SignedDisk.TangleCategory
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Sliding

/-!
Winding an endpoint and applying cup and cap adjunctions bends an open arrow into a closed state in
both categories.
-/

namespace OAI.Geometry.Skein.SignedDisk.Bending

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein
  TangleCategory.PairedCategories PlanarQuotient

section

variable {D : PairedCategories} {p q r s i j : OrderedConfig} {a b c : DiskTangle p q}
  {u v : DiskTangle r s} {l m : DiskTangle i j}

def Related (R : ComparisonRelation D.cylinders D.placements D.cubes) (x : D.HomPair a b) : Prop :=
  R.Rel x.1 x.2

lemma related_clear (R : ComparisonRelation D.cylinders D.placements D.cubes) {x : D.HomPair a b}
    (h : D.RepresentedByMovie x) : Related R x := by
  obtain ⟨w, rfl⟩ := h
  exact R.clear w

structure CompatibleMap (k : Degree) (f : D.HomPair a b → D.HomPair u v) : Prop where
  add (x y) : f (x+y) = f x + f y
  smul (r : ℂ) (x) : f (r • x) = r • f x
  fst {x y} : x.1 = y.1 → (f x).1 = (f y).1
  snd {x y} : x.2 = y.2 → (f x).2 = (f y).2
  degree {x z} : D.HasDegree z x → D.HasDegree (z+k) (f x)
  related (R) {x} : Related R x → Related R (f x)

namespace CompatibleMap

variable {k d : Degree}

lemma trans {f : D.HomPair a b → D.HomPair u v} {g : D.HomPair u v → D.HomPair l m}
    (s : CompatibleMap k f) (t : CompatibleMap d g) : CompatibleMap (k+d) (fun x => g (f x)) where
  add x y := by rw [s.add,t.add]
  smul r x := by rw [s.smul,t.smul]
  fst h := t.fst (s.fst h)
  snd h := t.snd (s.snd h)
  degree h := by rw [← add_assoc]; exact t.degree (s.degree h)
  related _ _ h := t.related _ (s.related _ h)

lemma also {f : D.HomPair a b → D.HomPair u v} {g : D.HomPair u v → D.HomPair l m}
    (s : CompatibleMap 0 f) (t : CompatibleMap 0 g) : CompatibleMap 0 (fun x => g (f x)) := by
  simpa only [add_zero] using s.trans t

variable [D.Laws]

lemma post {y : D.HomPair b c} (hy : D.HasDegree k y) (ly : D.RepresentedByMovie y)
    (a : DiskTangle p q) :
    CompatibleMap k (fun x : D.HomPair a b => D.comp y x) where
  add x y := by simp only [← compLinear_apply,map_add]
  smul r x := by simp only [← compLinear_apply,map_smul]
  fst h := by simp [comp,h]
  snd h := by simp [comp,h]
  degree h := by rw [add_comm]; exact hy.comp h
  related R _ h := R.comp (related_clear R ly) h

lemma pre {y : D.HomPair a b} (hy : D.HasDegree k y) (ly : D.RepresentedByMovie y)
    (c : DiskTangle p q) :
    CompatibleMap k (fun x : D.HomPair b c => D.comp x y) where
  add x y := by simp only [← compLinear_apply,map_add,LinearMap.add_apply]
  smul r x := by simp only [← compLinear_apply,map_smul,LinearMap.smul_apply]
  fst h := by simp [comp,h]
  snd h := by simp [comp,h]
  degree h := h.comp hy
  related R _ h := R.comp h (related_clear R ly)

lemma left (e : Composition D.cubes.juxtaposition p q r s i j) (a b) (u) :
    CompatibleMap 0 (fun x : D.HomPair a b => D.act e x (D.one u)) where
  add x y := by simp only [← actLinear_apply,map_add,LinearMap.add_apply]
  smul r x := by simp only [← actLinear_apply,map_smul,LinearMap.smul_apply]
  fst h := by simp [act,h]
  snd h := by simp [act,h]
  degree h := h.act (D.hasDegree_one _) e
  related R _ h := R.act _ h (R.unit _)

lemma right (e : Composition D.cubes.juxtaposition p q r s i j) (a) (u v) :
    CompatibleMap 0 (fun x : D.HomPair u v => D.act e (D.one a) x) where
  add x y := by simp only [← actLinear_apply,map_add]
  smul r x := by simp only [← actLinear_apply,map_smul]
  fst h := by simp [act,h]
  snd h := by simp [act,h]
  degree h := by rw [add_comm]; exact (D.hasDegree_one _).act h e
  related R _ h := R.act _ (R.unit _) h

end CompatibleMap

structure CompatibleEquiv (D : PairedCategories) (a b : DiskTangle p q) (u v : DiskTangle r s) where
  layoutAction : Degree
  toFun : D.HomPair a b → D.HomPair u v
  invFun : D.HomPair u v → D.HomPair a b
  forward : CompatibleMap layoutAction toFun
  back : CompatibleMap (-layoutAction) invFun
  left_inv (x) : invFun (toFun x) = x
  right_inv (x) : toFun (invFun x) = x

namespace CompatibleEquiv

variable (P : CompatibleEquiv D a b u v)

def trans (Q : CompatibleEquiv D u v l m) : CompatibleEquiv D a b l m where
  layoutAction := P.layoutAction + Q.layoutAction
  toFun x := Q.toFun (P.toFun x)
  invFun x := P.invFun (Q.invFun x)
  forward := P.forward.trans Q.forward
  back := by simpa only [neg_add_rev] using Q.back.trans P.back
  left_inv x := by rw [Q.left_inv,P.left_inv]
  right_inv x := by rw [P.right_inv,Q.right_inv]

lemma degree_iff (z) (x) : D.HasDegree z x ↔ D.HasDegree (z+P.layoutAction) (P.toFun x) := by
  refine ⟨P.forward.degree, fun h => ?_⟩
  simpa only [left_inv, add_neg_cancel_right] using P.back.degree h

lemma ties_iff (R) (x) : Related R x ↔ Related R (P.toFun x) := by
  refine ⟨P.forward.related R, fun h => ?_⟩
  simpa only [left_inv] using P.back.related _ h

def skeinEquiv :
    TangleCategory.Hom D.coefficients a b ≃ₗ[ℂ] TangleCategory.Hom D.coefficients u v where
  toFun x := (P.toFun (x, 0)).1
  invFun x := (P.invFun (x, 0)).1
  left_inv x := by
    trans (P.invFun (P.toFun (x, 0))).1
    · exact P.back.fst rfl
    · rw [P.left_inv]
  right_inv x := by
    trans (P.toFun (P.invFun (x, 0))).1
    · exact P.forward.fst rfl
    · rw [P.right_inv]
  map_add' x y := by
    simpa using congrArg Prod.fst (P.forward.add (x, 0) (y, 0))
  map_smul' r x := by
    simpa using congrArg Prod.fst (P.forward.smul r (x, 0))

def cubeEquiv : D.cubes.h a b ≃ₗ[ℂ] D.cubes.h u v where
  toFun x := (P.toFun (0, x)).2
  invFun x := (P.invFun (0, x)).2
  left_inv x := by
    trans (P.invFun (P.toFun (0, x))).2
    · exact P.back.snd rfl
    · rw [P.left_inv]
  right_inv x := by
    trans (P.toFun (P.invFun (0, x))).2
    · exact P.forward.snd rfl
    · rw [P.right_inv]
  map_add' x y := by
    simpa using congrArg Prod.snd (P.forward.add (0, x) (0, y))
  map_smul' r x := by
    simpa using congrArg Prod.snd (P.forward.smul r (0, x))

lemma apply_pair (x y) : P.toFun (x, y) = (P.skeinEquiv x, P.cubeEquiv y) :=
  Prod.ext (P.forward.fst (y := (x, 0)) rfl) (P.forward.snd (y := (0, y)) rfl)

lemma degree_fst (z) (x) : Skein.TangleCategory.Homogeneous z x ↔ Skein.TangleCategory.Homogeneous (z+P.layoutAction) (P.skeinEquiv x) := by
  have h := P.degree_iff z (x, 0)
  rw [P.apply_pair, map_zero] at h
  simpa only [HasDegree, Morita.Homogeneous.zero, and_true] using h

lemma degree_snd (z) (x) :
    Morita.Homogeneous z x ↔ Morita.Homogeneous (z+P.layoutAction) (P.cubeEquiv x) := by
  have h := P.degree_iff z (0, x)
  rw [P.apply_pair, map_zero] at h
  simpa only [HasDegree, Skein.TangleCategory.Homogeneous, Submodule.zero_mem, true_and] using h

def wrap {v : ClosedTangle} (P : CompatibleEquiv D a b (SignedDisk.emptyTangle :
        DiskTangle .nil .nil) v) :
    ClosureIso D.cylinders D.placements D.cubes a b where
  y := v
  skeinEquiv := P.skeinEquiv
  modelEquiv := P.cubeEquiv
  δ := P.layoutAction
  skeinDegree := P.degree_fst
  modelDegree := P.degree_snd
  reflects R x y := by
    have h := P.ties_iff R (x, y)
    rw [P.apply_pair] at h
    exact h

end CompatibleEquiv

/-- Apply a unary hole-context. We need it only homwise. -/
structure LayoutAction (D : PairedCategories) (p q r s : OrderedConfig) where
  onTangles : DiskTangle p q → DiskTangle r s
  onMaps {a b : DiskTangle p q} : D.HomPair a b → D.HomPair (onTangles a) (onTangles b)
  compatibleMap {a b : DiskTangle p q} : CompatibleMap 0 (onMaps (a := a) (b := b))

namespace LayoutAction

variable (F : LayoutAction D p q r s) {I : Type}

def comp (G : LayoutAction D r s i j) : LayoutAction D p q i j where
  onTangles a := G.onTangles (F.onTangles a)
  onMaps x := G.onMaps (F.onMaps x)
  compatibleMap := F.compatibleMap.also G.compatibleMap

def onFamily (w : D.MorphismFamily I p q) : D.MorphismFamily I r s where
  src := F.onTangles w.src
  dst := F.onTangles w.dst
  arrows i := F.onMaps (w.arrows i)

/-- Trivial on all tagged pairs, even on the universal arrow-pair. -/
def ActsTrivially (H : LayoutAction D p q p q) : Prop :=
  ∀ (I : Type) (w : D.MorphismFamily I p q), D.EquivalentFamilies (H.onFamily w) w

variable [D.Laws]

lemma ActsTrivially.inverse {H : LayoutAction D p q p q} (h : H.ActsTrivially)
    (a b : DiskTangle p q) :
    ∃ g : D.HomPair (H.onTangles a) (H.onTangles b) → D.HomPair a b,
      CompatibleMap 0 g ∧ Function.LeftInverse g H.onMaps ∧ Function.RightInverse g H.onMaps := by
  have hu : ∃ (l : D.GeometricIso (H.onTangles a) a) (r : D.GeometricIso (H.onTangles b) b),
      ∀ x, D.comp r.val (H.onMaps x) = D.comp x l.val :=
    h (D.HomPair a b) ⟨a, b, id⟩
  obtain ⟨l, r, e⟩ := hu
  refine ⟨fun y => D.comp (D.comp r.val y) l.inv,
    (CompatibleMap.post r.hasDegree r.representedByMovie _).also (CompatibleMap.pre l.hasDegreeInv l.representedByMovieInv _), ?_, ?_⟩
  · intro x
    dsimp only
    rw [e, D.comp_assoc, l.val_inv, D.comp_one]
  · intro x
    rw [← r.cancel_left, e, D.comp_assoc, l.inv_val, D.comp_one]

lemma compatibleEquiv (G : LayoutAction D r s p q) (fg : (F.comp G).ActsTrivially)
    (gf : (G.comp F).ActsTrivially)
    (a b : DiskTangle p q) : Nonempty (CompatibleEquiv D a b (F.onTangles a) (F.onTangles b)) := by
  obtain ⟨g, hg, h, e⟩ := fg.inverse a b
  refine ⟨⟨0, F.onMaps, fun y => g (G.onMaps y), F.compatibleMap, ?_, h, ?_⟩⟩
  · rw [neg_zero]
    exact G.compatibleMap.also hg
  · intro y
    obtain ⟨_, _, h', _⟩ := gf.inverse (F.onTangles a) (F.onTangles b)
    apply h'.injective
    exact congrArg F.onMaps (e (G.onMaps y))

def left (e : Composition D.cubes.juxtaposition p q r s i j) (u : DiskTangle r s) :
    LayoutAction D p q i j where
  onTangles a := e.act a u
  onMaps x := D.act e x (D.one u)
  compatibleMap := CompatibleMap.left e _ _ _

def right (e : Composition D.cubes.juxtaposition p q r s i j) (a : DiskTangle p q) :
    LayoutAction D r s i j where
  onTangles u := e.act a u
  onMaps x := D.act e (D.one a) x
  compatibleMap := CompatibleMap.right e _ _ _

end LayoutAction

variable [D.Laws] {T : D.StackCoherence}

section
variable (S : D.LayoutModel T)

def copy (I : Type) : (S.operations Unit).Comparison (S.operations I) where
  imageClass a := S.classOf (D.passive I a.src)
  source a := S.west_classOf _
  target a := S.east_classOf _
  hasElementaryRep _ := S.classOf_pass (D.degreeZeroFamily_passive I _)
  rel := by
    rintro _ _ _ _ ⟨x, y, _⟩
    exact S.classOf_eq.mpr (x.equivalentFamilies_passive I)
  identityOfEq h := S.classOf_ad I h
  stack a b := S.classOf_object_x I a.src b.src
  beside a b := ⟨S.connectors.any, S.classOf_object_y I S.connectors.any a.src b.src⟩

lemma existsAction (x : (S.operations Unit).Class) (w : x.source = row p) (e : x.target = row q) :
    ∃ a : DiskTangle p q, ∀ I, S.classOf (D.passive I a) = (copy S I).map x := by
  obtain ⟨_, _, a, rfl⟩ := (S.operations Unit).realize x
  exact ⟨S.changeEnds a.src w e, fun I => S.classOf_changeEnds I a.src w e⟩

lemma unitAction (w : row p = row r) (e : row q = row s) :
    ∃ F : LayoutAction D p q r s, ∀ I (x : D.MorphismFamily I p q), S.classOf (F.onFamily x) =
      S.classOf x := by
  refine ⟨(LayoutAction.left (.stack ..) (S.connectors.connector e)).comp
    (LayoutAction.right (.stack ..) (S.connectors.connector w.symm)), ?_⟩
  intro I x
  exact (S.operations I).mkClass_transport x w e

variable {sign : Bool} (C : (S.operations Unit).DualPair sign)
  (w : row p = sign :: row r) (e : row s = (!sign) :: row q)
include C w e

local infixr:70 " ⋓ " => DiagramSystem.Class.tensor

lemma stack_cup :
    ∃ F : LayoutAction D p q r s, ∀ I (x : D.MorphismFamily I p q),
      S.classOf (F.onFamily x) = ((copy S I).dualPair C).bend (row r) (S.classOf x) := by
  obtain ⟨i, hi⟩ := S.connectors.onto [!sign]
  let axis := S.connectors.any
  obtain ⟨a, ha⟩ := existsAction (p := r) (q := D.cat axis i p) S
    (C.cup ⋓ (S.operations Unit).id (row r))
    (by simp) (by simp [row_cat, hi, w])
  obtain ⟨R, hR⟩ := unitAction S (p := r) (q := D.cat axis i q) (s := s) rfl
    (by simp [row_cat, hi, e])
  refine ⟨((LayoutAction.right (.beside axis ..) (T.unit i)).comp
    (LayoutAction.right (.stack ..) a)).comp R, ?_⟩
  intro I x
  change S.classOf (R.onFamily (D.stackFamily (D.passive I a)
    (D.sideFamily axis (D.passive I (T.unit i)) x))) = _
  rw [hR, S.classOf_x, S.classOf_y, S.classOf_unit, hi, ha, DiagramSystem.Comparison.map_tensor,
      DiagramSystem.Comparison.map_id]
  rfl

lemma stack_cap :
    ∃ F : LayoutAction D r s p q, ∀ I (x : D.MorphismFamily I r s),
      S.classOf (F.onFamily x) = ((copy S I).dualPair C).unbend (row q) (S.classOf x) := by
  obtain ⟨i, hi⟩ := S.connectors.onto [sign]
  let axis := S.connectors.any
  obtain ⟨a, ha⟩ := existsAction (p := D.cat axis i s) (q := q) S
    (C.cap ⋓ (S.operations Unit).id (row q))
    (by simp [row_cat, hi, e]) (by simp)
  obtain ⟨R, hR⟩ := unitAction S (p := D.cat axis i r) (r := p) (q := q)
    (by simp [row_cat, hi, w]) rfl
  refine ⟨((LayoutAction.right (.beside axis ..) (T.unit i)).comp
    (LayoutAction.left (.stack ..) a)).comp R, ?_⟩
  intro I x
  change S.classOf (R.onFamily (D.stackFamily
    (D.sideFamily axis (D.passive I (T.unit i)) x) (D.passive I a))) = _
  rw [hR, S.classOf_x, S.classOf_y, S.classOf_unit, hi, ha, DiagramSystem.Comparison.map_tensor,
      DiagramSystem.Comparison.map_id]
  rfl

lemma zigzag_compatibleEquiv (a b : DiskTangle p q) :
    ∃ u v : DiskTangle r s, Nonempty (CompatibleEquiv D a b u v) := by
  obtain ⟨F, hF⟩ := stack_cup S C w e
  obtain ⟨G, hG⟩ := stack_cap S C w e
  refine ⟨_, _, F.compatibleEquiv G ?_ ?_ a b⟩
  · intro I x
    refine S.classOf_eq.mp ?_
    change S.classOf (G.onFamily (F.onFamily x)) = _
    rw [hG, hF]
    exact DiagramSystem.DualPair.unbend_bend _ _ _ _ w rfl
  · intro I x
    refine S.classOf_eq.mp ?_
    change S.classOf (F.onFamily (G.onFamily x)) = _
    rw [hF, hG]
    exact DiagramSystem.DualPair.bend_unbend _ _ _ _ rfl e

end

lemma unitAction_compatibleEquiv (S : D.LayoutModel T) (w : row p = row r) (e : row q = row s)
    (a b : DiskTangle p q) :
    ∃ u v : DiskTangle r s, Nonempty (CompatibleEquiv D a b u v) := by
  obtain ⟨F, hF⟩ := unitAction S w e
  obtain ⟨G, hG⟩ := unitAction S w.symm e.symm
  exact ⟨_, _, F.compatibleEquiv G
    (fun I x => S.classOf_eq.mp ((hG I _).trans (hF I x)))
    (fun I x => S.classOf_eq.mp ((hF I _).trans (hG I x))) a b⟩

lemma west_compatibleEquiv (S : D.LayoutModel T) (coils : ∀ b, (S.operations Unit).DualPair b)
    (a b : DiskTangle p q) :
    ∃ (t : OrderedConfig) (u v : DiskTangle .nil t), Nonempty (CompatibleEquiv D a b u v) := by
  induction h : row p generalizing p q with
  | nil => exact ⟨q, unitAction_compatibleEquiv S (r:=.nil) h rfl a b⟩
  | cons sign row' ih =>
    obtain ⟨r, hr⟩ := S.connectors.onto row'
    obtain ⟨s, hs⟩ := S.connectors.onto ((!sign) :: row q)
    obtain ⟨u, v, ⟨P⟩⟩ := zigzag_compatibleEquiv S (coils sign) (r := r) (by rw [h, hr]) hs a b
    obtain ⟨_, _, _, ⟨Q⟩⟩ := ih u v hr
    exact ⟨_, _, _, ⟨P.trans Q⟩⟩

end

/-! ## Hom to state via adjunction -/

variable {D : PairedCategories} {p q r s i j : OrderedConfig} {a b c : DiskTangle p q}
  {u v : DiskTangle r s} {l m : DiskTangle i j}

variable [D.Laws] {T : D.StackCoherence} (B : D.Duality T)

local notation:70 x " ⊚ " y:70 => D.comp x y
local notation:75 x " ⨳ " y:76 => D.stackMaps x y
local notation "𝟙" => D.one

section
variable {d e : DiskTangle q r}

lemma one_x (a : DiskTangle p q) (d : DiskTangle q r) : 𝟙 a ⨳ 𝟙 d = 𝟙 (D.stack a d) :=
  D.act_one ..

lemma comp_x (g : D.HomPair b c) (f : D.HomPair a b) (d : DiskTangle q r) :
    (g ⊚ f) ⨳ 𝟙 d = g ⨳ 𝟙 d ⊚ f ⨳ 𝟙 d := by
  rw [← D.act_comp _ _ _ _ _ (.inl (D.homogeneousAtZero_one _)), D.one_comp]

lemma x_comp {w : DiskTangle q r} (a : DiskTangle p q) (g : D.HomPair e w) (f : D.HomPair d e) :
    𝟙 a ⨳ (g ⊚ f) = 𝟙 a ⨳ g ⊚ 𝟙 a ⨳ f := by
  rw [← D.act_comp _ _ _ _ _ (.inr (D.homogeneousAtZero_one _)), D.one_comp]

lemma whisker_interchange (x : D.HomPair a b) {y : D.HomPair d e} (h : D.HomogeneousAtZero y) :
    𝟙 b ⨳ y ⊚ x ⨳ 𝟙 d = x ⨳ 𝟙 e ⊚ 𝟙 a ⨳ y := by
  rw [← D.act_comp _ _ _ _ _ (.inl h), D.one_comp, D.comp_one]
  exact D.act_split ..

end

omit [D.Laws] in
lemma slide {d : DiskTangle p q} {x : D.HomPair a b} {y : D.HomPair b d}
    {z : D.HomPair a c} {w : D.HomPair c d}
    (h : y ⊚ x = w ⊚ z) {e} (f : D.HomPair e a) :
    y ⊚ x ⊚ f = w ⊚ z ⊚ f := by
  rw [← comp_assoc, h, comp_assoc]

local notation:max "R" a:max => GeometricIso.val (T.right a)
local notation "A(" a ", " b ", " c ")" => GeometricIso.val (T.assoc a b c)

def bendRight (x : D.HomPair a b) :
    D.HomPair (T.unit p) (D.stack b (B.rev a)) :=
  x ⨳ 𝟙 (B.rev a) ⊚ B.cup a

def unbendRight (a b : DiskTangle p q) (y : D.HomPair (T.unit p) (D.stack b (B.rev a))) :
    D.HomPair a b :=
  R b ⊚ 𝟙 b ⨳ B.cap a ⊚ A(b, B.rev a, a) ⊚ y ⨳ 𝟙 a ⊚ (T.left a).inv

lemma unbend_bendRight (x : D.HomPair a b) :
    unbendRight B a b (bendRight B x) = x := by
  rw [unbendRight, bendRight, comp_x, comp_assoc,
    slide (T.assoc_nat x _ _).eqn, one_x,
    slide (whisker_interchange x (y := B.cap a) ⟨_, B.cap_hasDegree a⟩),
    slide (T.right_nat x).eqn]
  rw [← D.comp_assoc A(_, _, _), ← D.comp_assoc (𝟙 a ⨳ B.cap a), B.triangle,
      comp_assoc, GeometricIso.val_inv, comp_one, GeometricIso.val_inv, comp_one]

lemma pulled_start (a : DiskTangle p q) :
    A(T.unit p, a, B.rev a) ⊚
      (T.left a).inv ⨳ 𝟙 (B.rev a) ⊚ B.cup a ⊚ R (T.unit p)
    = 𝟙 _ ⨳ B.cup a := by
  rw [← (T.left (D.stack a (B.rev a))).cancel_left, ← comp_assoc, T.trimL,
    ← comp_assoc, ← comp_x, GeometricIso.val_inv, one_x, one_comp,
    (T.left_nat (B.cup a)).eqn, T.trim_id]

lemma outer_slide (a b : DiskTangle p q)
    {d : DiskTangle p p} (z : D.HomPair d (D.stack (D.stack (D.stack b (B.rev a)) a) (B.rev a))) :
    A(b, D.stack (B.rev a) a, B.rev a) ⊚
      A(b, B.rev a, a) ⨳ 𝟙 _ ⊚ z =
    𝟙 b ⨳ (T.assoc _ _ _).inv ⊚
      A(b, B.rev a, D.stack a (B.rev a)) ⊚ A(_, _, _) ⊚ z := by
  conv =>
    rhs; rw [← D.comp_assoc A(_, _, _), T.pentagon,
      comp_assoc, ← comp_assoc, ← x_comp, GeometricIso.inv_val, one_x, one_comp, comp_assoc]

lemma bendRight_unbend (a b : DiskTangle p q) (y : D.HomPair (T.unit p) (D.stack b (B.rev a))) :
    bendRight B (unbendRight B a b y) = y := by
  rw [← (T.right (T.unit p)).cancel_right, bendRight, unbendRight]
  simp only [comp_x, comp_assoc]
  rw [← T.trimM, comp_assoc,
    slide (T.assoc_nat _ (B.cap a) _).eqn,
    outer_slide B,
    slide (T.assoc_nat y _ _).eqn,
    one_x, pulled_start B,
    ← whisker_interchange y (y := B.cup a) ⟨_, B.cup_hasDegree a⟩]

  rw [← one_x b (B.rev a),
    slide (T.assoc_nat _ _ (B.cup a)).eqn,
    ← D.comp_assoc (𝟙 b ⨳ (T.assoc _ _ _).inv), ← x_comp,
    ← D.comp_assoc (𝟙 b ⨳ (B.cap a ⨳ 𝟙 _)), ← x_comp, B.triangle_rev,
    ← comp_assoc, ← x_comp, GeometricIso.val_inv_comp,
    ← comp_assoc, T.trimR,
    (T.right_nat y).eqn]

def bend (a b : DiskTangle p q) :
    CompatibleEquiv D a b (T.unit p) (D.stack b (B.rev a)) where
  layoutAction := (0, B.turn a)
  toFun := bendRight B
  invFun := unbendRight B a b
  left_inv := unbend_bendRight B
  right_inv := bendRight_unbend B a b
  forward := by
    unfold bendRight
    simpa only [zero_add] using (CompatibleMap.left (.stack ..) a b (B.rev a)).trans
      (CompatibleMap.pre (B.cup_hasDegree a) (B.cup_representedByMovie a) _)
  back := by
    have h := (CompatibleMap.left (.stack ..) (T.unit p) (D.stack b (B.rev a)) a).also
      (CompatibleMap.pre (T.left a).hasDegreeInv (T.left a).representedByMovieInv _)
    let alpha := T.assoc b (B.rev a) a
    have h' := h.also (CompatibleMap.post alpha.hasDegree alpha.representedByMovie _)
    have h'' := h'.trans (CompatibleMap.post
      ((D.hasDegree_one b).act (B.cap_hasDegree a) (.stack ..))
      ((D.representedByMovie_one b).act (B.cap_representedByMovie a) (.stack ..)) _)
    have neg : (-(0, B.turn a) : Degree) = (0, -B.turn a) := rfl
    unfold unbendRight
    rw [neg]
    simpa only [zero_add, add_zero] using h''.trans
      (CompatibleMap.post (T.right b).hasDegree (T.right b).representedByMovie _)

def closureEquiv (B : D.Duality T) (S : D.LayoutModel T) (coils : ∀ b,
      (S.operations Unit).DualPair b) :
    HasClosures D.cylinders D.placements D.cubes := by
  intro p q a b
  apply Classical.choice
  obtain ⟨_, u, v, ⟨P⟩⟩ := west_compatibleEquiv S coils a b
  have Q := P.trans (bend B u v)
  rw [T.empty] at Q
  exact ⟨Q.wrap⟩

end

end OAI.Geometry.Skein.SignedDisk.Bending

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory TangleCategory.DiskModel

attribute [local instance] BallGerm.isotopyAndCompression BallGerm.ballRealization
  CylinderMovie.hasMovieOperations CylinderReparam.intervalActions
  model_respectsSide hasTraces stackIso laws

def closureEquivalences :
    HasClosures cylinderCategory tanglePlacements tangleCategories.tangleAction :=
  let seats := model.layoutModel Motion.closedSlideMaps
  Bending.closureEquiv model.duality seats fun b =>
    (model.connectorComparison seats rfl Unit).dualPair (Generators.zigzagData b)

end

end OAI.Geometry.Skein.SignedDisk
