import OAI.CategoryTheory.DG.TotalKernel.Birepresentability
import OAI.Geometry.Skein.DualityTests

/-!
Paired lifts test the two actions and the universal classes of a kernel.
-/

namespace OAI.CategoryTheory.DG.CupDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category GrassmannH Function

/-! A two-base kernel can be tested at *paired* lifts. -/

section
variable {A B : DG.DGCat} {p : A ⟶ B} {a a' : A.Obj}

lemma invertibleClass_of_via (f : DGCat.QuasiFullyFaithful p) (x : GrassmannHomH A a a')
    (h : IsInvertibleClass (via p x)) : IsInvertibleClass x := by
  have k := (DGCat.qff_via_iff p).mp f
  obtain ⟨_, l, r⟩ := h.inv
  rename_i u
  obtain ⟨y, rfl⟩ := (k _ _).surjective u
  exact ⟨(pure_iff_of_inj (k a a').injective (fun _ _ => transform_map ..) x).mp h.pure,
    y, (k _ _).injective ((via_mul ..).trans (l.trans (via_ident ..).symm)),
      (k _ _).injective ((via_mul ..).trans (r.trans (via_ident ..).symm))⟩

lemma lift_homologyIso (f : DGCat.QuasiFullyFaithful p) (e : p.obj a' = p.obj a) :
    ∃ x : GrassmannHomH A a a', IsInvertibleClass x ∧
      HEq (via p x) (ident B (p.obj a)) ∧
      ∀ b (v : GrassmannHomH A b a), HEq (via p (x ⋄ₕ v)) (via p v) := by
  have aux (z : B.Obj) (h : z = p.obj a) : ∃ u : GrassmannHomH B (p.obj a) z, IsInvertibleClass u ∧
      HEq u (ident B (p.obj a)) ∧ ∀ b (v : GrassmannHomH B b _), HEq (u ⋄ₕ v) v := by

    subst z
    exact ⟨_, invertibleClass_one _, .rfl, fun b v => heq_of_eq (one_mul _)⟩
  obtain ⟨u, t, k, l⟩ := aux _ e
  obtain ⟨x, rfl⟩ := ((DGCat.qff_via_iff p).mp f a a').surjective u
  exact ⟨x, invertibleClass_of_via f x t, k, fun b v => (heq_of_eq (via_mul ..)).trans (l _ _)⟩

end

structure TwoActions (U V : DG.DGCat) where
  view (u : U.Obj) (v : V.Obj) : Type
  left {u u' v} : GrassmannHomH U u u' → view u v → view u' v
  right {u v v'} : GrassmannHomH V v v' → view u v → view u v'

/-- The information tested on paired sources. No joint surjectivity of the pair in the
intermediate dg categories. -/
structure FiberComparison (K : TotalKernel) {A B U V : DG.DGCat}
    (l : A ⟶ K.base.1) (r : B ⟶ K.base.2)
    (p : A ⟶ U) (q : B ⟶ V)
    {D : Type} (a : D → A.Obj) (b : D → B.Obj)
    (W : TwoActions U V) where
  left_dk : DGCat.DKEquivalence l
  right_dk : DGCat.DKEquivalence r
  left_qff : DGCat.QuasiFullyFaithful p
  right_qff : DGCat.QuasiFullyFaithful q
  cover i j : ∃ d, p.obj (a d) = p.obj i ∧ q.obj (b d) = q.obj j
  compare d : K.EnvelopeFiberH (l.obj (a d)) (r.obj (b d)) →
    W.view (p.obj (a d)) (q.obj (b d))
  bij d : Bijective (compare d)
  compare_left {d e} (x : GrassmannHomH A (a d) (a e)) (y : GrassmannHomH B (b d) (b e))
      (t : q.obj (b e) = q.obj (b d))
      (h : HEq (via q y) (ident V (q.obj (b d)))) (m) :
    HEq (compare e (K.actPairH (via l x) (via r y) m)) (W.left (via p x) (compare d m))
  compare_right {d e} (x : GrassmannHomH A (a d) (a e)) (y : GrassmannHomH B (b d) (b e))
      (t : p.obj (a e) = p.obj (a d))
      (h : HEq (via p x) (ident U (p.obj (a d)))) (m) :
    HEq (compare e (K.actPairH (via l x) (via r y) m)) (W.right (via q y) (compare d m))

namespace FiberComparison

variable {K : TotalKernel} {A B U V : DG.DGCat} {l : A ⟶ K.base.1} {r : B ⟶ K.base.2}
  {p : A ⟶ U} {q : B ⟶ V} {D : Type} {a : D → A.Obj} {b : D → B.Obj}
  {W : TwoActions U V} (L : FiberComparison K l r p q a b W)

structure AtPair (L : FiberComparison K l r p q a b W) (i : A.Obj) (j : B.Obj) where
  compare : K.EnvelopeFiberH (l.obj i) (r.obj j) → W.view (p.obj i) (q.obj j)
  bij : Bijective compare
  compare_left {d} (x : GrassmannHomH A (a d) i) (y : GrassmannHomH B (b d) j)
      (t : q.obj j = q.obj (b d))
      (h : HEq (via q y) (ident V (q.obj (b d)))) (m) :
    HEq (compare (K.actPairH (via l x) (via r y) m)) (W.left (via p x) (L.compare d m))
  compare_right {d} (x : GrassmannHomH A (a d) i) (y : GrassmannHomH B (b d) j)
      (t : p.obj i = p.obj (a d))
      (h : HEq (via p x) (ident U (p.obj (a d)))) (m) :
    HEq (compare (K.actPairH (via l x) (via r y) m)) (W.right (via q y) (L.compare d m))

lemma exists_comparison (i : A.Obj) (j : B.Obj) : Nonempty (AtPair L i j) := by
  obtain ⟨e, h, k⟩ := L.cover i j
  obtain ⟨e₁, t₁, -, n₁⟩ := lift_homologyIso L.left_qff h
  obtain ⟨e₂, t₂, -, n₂⟩ := lift_homologyIso L.right_qff k
  let shift := Equiv.cast (congr (congrArg W.view h) k)
  have ee z : HEq (shift z) z := cast_heq ..
  refine ⟨⟨shift ∘ L.compare e ∘ K.actPairH (via l e₁) (via r e₂),
    shift.bijective.comp ((L.bij e).comp
      (((t₁.via l).tensorHom (t₂.via r)).act_bij K.kernel)),
    ?_, ?_⟩⟩
  · intro d x y t u m
    refine (ee _).trans ?_
    dsimp only [Function.comp_apply]
    rw [← K.actPairH_mul, ← via_mul, ← via_mul]
    refine (L.compare_left _ _ (k.trans t) ((n₂ ..).trans u) m).trans ?_
    congr! 1
    apply n₁
  · intro d x y t u m
    refine (ee _).trans ?_
    dsimp only [Function.comp_apply]
    rw [← K.actPairH_mul, ← via_mul, ← via_mul]
    refine (L.compare_right _ _ (h.trans t) ((n₁ ..).trans u) m).trans ?_
    congr! 1
    apply n₂

variable {d e : D} (m : K.EnvelopeFiberH (l.obj (a d)) (r.obj (b d)))

variable {L} in
lemma AtPair.left {i} (g : AtPair L i (b d)) (x : GrassmannHomH A (a d) i) :
    g.compare (K.left (via l x) m) = W.left (via p x) (L.compare d m) := by
  have h := g.compare_left x (ident ..) rfl (heq_of_eq (via_ident ..)) m
  rw [via_ident] at h
  exact eq_of_heq h

variable {L} in
lemma AtPair.right {j} (g : AtPair L (a d) j) (y : GrassmannHomH B (b d) j) :
    g.compare (K.right (via r y) m) = W.right (via q y) (L.compare d m) := by
  have h := g.compare_right (ident ..) y rfl (heq_of_eq (via_ident ..)) m
  rw [via_ident] at h
  exact eq_of_heq h

lemma match_iff (n : K.EnvelopeFiberH (l.obj (a e)) (r.obj (b e)))
    (x : GrassmannHomH A (a d) (a e)) (y : GrassmannHomH B (b e) (b d)) :
    K.left (via l x) m = K.right (via r y) n ↔
      W.left (via p x) (L.compare d m) = W.right (via q y) (L.compare e n) := by
  obtain ⟨g⟩ := L.exists_comparison (a e) (b d)
  rw [← g.left, ← g.right]
  exact g.bij.injective.eq_iff.symm

lemma biuniversal (h : IsPure 0 m)
    (f : ∀ u, Bijective (fun x : GrassmannHomH U _ u => W.left x (L.compare d m)))
    (g : ∀ v, Bijective (fun y : GrassmannHomH V _ v => W.right y (L.compare d m))) :

    K.Biuniversal m where
  pure := h
  left i := by
    obtain ⟨i, x, t⟩ := L.left_dk.2.invertibleClass i
    refine (K.leftAction _).bij_of_invertibleClass t ?_
    change Bijective (fun x : GrassmannHomH _ _ _ => K.left x m)
    obtain ⟨v⟩ := L.exists_comparison i (b d)
    rw [← ((DGCat.qff_via_iff l).mp L.left_dk.1 (a d) i).of_comp_iff,
        ← (v.bij.of_comp_iff' _)]
    simp_rw [Function.comp_def, v.left]
    exact (f _).comp ((DGCat.qff_via_iff p).mp L.left_qff _ _)
  right j := by
    obtain ⟨j, y, t⟩ := L.right_dk.2.invertibleClass j
    refine (K.rightAction _).bij_of_invertibleClass t ?_
    change Bijective (fun y : GrassmannHomH _ _ _ => K.right y m)
    obtain ⟨v⟩ := L.exists_comparison (a d) j
    rw [← ((DGCat.qff_via_iff r).mp L.right_dk.1 (b d) j).of_comp_iff,
        ← (v.bij.of_comp_iff' _)]
    simp_rw [Function.comp_def, v.right]
    exact (g _).comp ((DGCat.qff_via_iff q).mp L.right_qff _ _)

end FiberComparison

section HomologyPairings

open OAI.Algebra.BigradedComplex BigradedDG

section
variable {X Y Z T : Cochain} {j : ℤ} (p : Pairing X Y Z) {y : Morita.Cohomology Y}
  (h : Morita.Homogeneous (0, j) y)

def rightPairing : ShiftedHomologyMap X Z (-j) where
  toLinearMap := p.H.e.flip y
  gr g x hx := by
    change Morita.Homogeneous (g - (0, -j)) (p.H.e x y)
    rw [show g - (0, -j) = g + (0, j) by ext <;> simp]
    exact p.H.deg hx h

include h

lemma parity_even : Y.coh.parity y = Grassmann.paritySign ∅ • y := by
  rw [Y.coh.parity_G h]
  simp [sign, Grassmann.paritySign]

lemma shiftTarget_map (x : GrassmannH X) :
    shift (-j) (post p x (GrassmannH.pure y)) = GrassmannH.map (rightPairing p h).shiftTarget
      x := by
  induction x using Grassmann.induction with
  | add =>
    rw [(evenLinear_post_left ..).add, (evenLinear_shift ..).add, (evenLinear_map ..).add]
    congr 1
  | gen s x hx =>
    rw [post_monomial_empty' p hx (parity_even h), shift_monomial, GrassmannH.map_monomial]
    rfl

lemma post_monomial (f : T ⟶ X) (z) (s : Grassmann.Support) :
    post p (arrow f (Grassmann.monomial s z)) (GrassmannH.pure y) = Grassmann.monomial s
      (p.H.e (mapH f z) y) := by
  apply (shift_bijective (-j)).injective
  rw [shiftTarget_map p h, arrow, GrassmannH.map_monomial, GrassmannH.map_monomial, shift_monomial]
  rfl

lemma post_bijective (f : T ⟶ X)
    (u : Bijective (fun z : Morita.Cohomology T => p.H.e (mapH f z) y)) :
    Bijective (fun z : GrassmannH T => post p (arrow f z) (GrassmannH.pure y)) := by
  rw [← (shift_bijective (-j)).of_comp_iff']
  simp_rw [Function.comp_def, shiftTarget_map p h, arrow, ← GrassmannH.map_comp]
  exact (map_bij _).mpr u

end

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupCap
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CylinderReparam

variable [IntervalOperations] {h : PhaseMode} {M : Geometry.Manifold.Collars.OrientedManifold 2}
  {F : GlobalDiagram h}
    {r : Mirror F} (c : CupSystem r)

/-- The physical window for a negative edge. -/
def cupActions (F : GlobalDiagram h) (e : Geometry.Skein.Cylinder.Boundary h M) :
    TwoActions (actual F e.rev.signature).toCategory (actual F e.signature).toCategory where
  view u v := (actual F _).grassmannHom (constantDecoration e.src) (Geometry.Skein.CylinderReparam.concat v u rfl .half)
  left {_ _ v} x z := via (push F (slotR (CupSystem.concatReverse e .half) v)) x ⋄ₕ z
  right {u _ _} y z := via (push F (slotL (CupSystem.concatReverse e .half) u)) y ⋄ₕ z

variable {e : Geometry.Skein.Cylinder.Boundary h M}

abbrev cupClass (v : DecoratedTangle e.signature) : (cupActions F e).view v.mirror v :=
  GrassmannH.pure (c.cup v .half)

lemma cup_universal_left (v : DecoratedTangle e.signature) (u : DecoratedTangle e.rev.signature) :
    Bijective (fun x : (actual F _).grassmannHom v.mirror u =>
      (cupActions F e).left x (cupClass c v)) :=
  post_bijective ((actual F _).compPair _ _ _) (c.gr v .half)
    ((push F (slotR (CupSystem.concatReverse e .half) v)).map _ _) (c.reprRight v u)

lemma cup_universal_right (v w : DecoratedTangle e.signature) :
    Bijective (fun x : (actual F _).grassmannHom v w =>
      (cupActions F e).right x (cupClass c v)) :=
  post_bijective ((actual F _).compPair _ _ _) (c.gr v .half)
    ((push F (slotL (CupSystem.concatReverse e .half) v.mirror)).map _ _) (c.reprLeft v w)

structure IsCupClass {u : DecoratedTangle e.rev.signature} {v : DecoratedTangle e.signature}
    (m : (cupActions F e).view u v) : Prop where
  mirror_eq : v.mirror = u
  cupClass_heq : HEq m (cupClass c v)

namespace IsCupClass

variable {c}
  {u u' : DecoratedTangle e.rev.signature} {v v' : DecoratedTangle e.signature}
  {m : (cupActions F e).view u v} {n : (cupActions F e).view u' v'}

lemma left (i : IsCupClass c m) (t) :
    Bijective (fun x : (actual F _).grassmannHom u t => (cupActions F e).left x m) := by
  obtain ⟨rfl, b⟩ := i
  rw [eq_of_heq b]
  exact cup_universal_left ..

lemma right (i : IsCupClass c m) (t) :
    Bijective (fun x : (actual F _).grassmannHom v t => (cupActions F e).right x m) := by
  obtain ⟨rfl, b⟩ := i
  rw [eq_of_heq b]
  exact cup_universal_right ..

omit [IntervalOperations] in
private lemma unital {L L' : Geometry.Manifold.Collars.CollaredPiece 2} {a : Background h L}
    {b : Background h L'}
    (p : Geometry.Skein.PhasedTangle.Unary a b) (x : DecoratedTangle a) :
    CupSystem.mapHom p ((actual F a).one x) = (actual F b).one (applyUnary p x) :=
  Cochain.cl_congr _ ((push F p).map_unit x)

lemma cup_action_eq (i : IsCupClass c m) (j : IsCupClass c n)
    (x : CupSystem.Hom F v v') (y : CupSystem.Hom F u' u)
    (h : ArrowMonoid.tag (CupSystem.reflect r x) = ArrowMonoid.tag y)
    (k : M = Geometry.Manifold.Collars.planeDisk ∨ ArrowMonoid.tag x = 1 ∧ ArrowMonoid.tag y = 1)
    (s : Grassmann.Support) :
    (cupActions F e).right (Grassmann.monomial s x) m = (cupActions F e).left
      (Grassmann.monomial s y) n := by
  obtain ⟨rfl, f⟩ := i
  obtain ⟨rfl, g⟩ := j
  rw [eq_of_heq f, eq_of_heq g]
  let a := slotL (CupSystem.concatReverse e .half) v.mirror
  let b := slotR (CupSystem.concatReverse e .half) v'
  have eq : CupSystem.mapHom a x ⋄ c.cup v .half =
      CupSystem.mapHom b y ⋄ c.cup v' .half := by
    rcases k with rfl|⟨l,r⟩
    · rw [← ArrowMonoid.tag_inj h]
      exact c.mate x
    · cases ArrowMonoid.endpoints _ l
      rw [ArrowMonoid.tag_inj (l.trans (ArrowMonoid.tag_one _).symm),
          ArrowMonoid.tag_inj (r.trans (ArrowMonoid.tag_one _).symm)]
      congr 2
      exact ((unital (F := F) a v).trans (unital (F := F) b v.mirror).symm :)

  exact ((CupDuality.post_monomial ((actual F (Boundary.unit e.src).signature).compPair _ _ _)
      (c.gr v .half) ((push F a).map _ _) x s).trans
    ((congrArg (fun z => Grassmann.monomial s z) eq).trans
      (CupDuality.post_monomial ((actual F (Boundary.unit e.src).signature).compPair _ _ _)
        (c.gr v' .half) ((push F b).map _ _) y s).symm) :)

end IsCupClass

end HomologyPairings

open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
open MarkedDG (strict)

abbrev HomologyHom (A : DG.DGCat) := A.marked.dg.cohomHom

abbrev homTag (A : DG.DGCat) {i j} (x : HomologyHom A i j) := ArrowMonoid.tag x

abbrev mapHomTag {A B : DG.DGCat} (f : A ⟶ B) := (strict f).monoidMap

abbrev send {A B : DG.DGCat} (f : A ⟶ B) {i j} (x : HomologyHom A i j) :
    HomologyHom B (f.obj i) (f.obj j) := mapH (f.map i j) x

variable {A B W T : DG.DGCat}

lemma mapHomTag_apply (f : A ⟶ B) {i j} (x : HomologyHom A i j) :
    mapHomTag f (homTag A x) = homTag B (CupDuality.send f x) := by
  rw [mapHomTag, homTag, MarkedDG.Hom.monoidMap_tag, MarkedDG.strict_map]

lemma send_comp (f : A ⟶ B) (g : B ⟶ T) {i j} (x : HomologyHom A i j) :
    CupDuality.send (f ≫ g) x = CupDuality.send g (CupDuality.send f x) :=
  DFunLike.congr_fun (mapH_comp _ _) x

lemma send_id {i j} (x : HomologyHom A i j) :
    CupDuality.send (𝟙 A) x = x :=
  DFunLike.congr_fun mapH_id x

lemma map_rotate (m : opp.obj B ⟶ T) {i j} (x : HomologyHom B i j) :
    CupDuality.send (rotate m) x = CupDuality.send m x := (send_comp (opInvolution.step B)
        (opp.map m) x).trans
    (congrArg (fun z => CupDuality.send (opp.map m) (show HomologyHom B i j from z)) (send_id x))

lemma opTag_one {i j} (x : HomologyHom A i j) (h : homTag A x = 1) :
    homTag (opp.obj A) x = 1 := by
  cases ArrowMonoid.endpoints _ h
  rw [ArrowMonoid.tag_inj (h.trans (ArrowMonoid.tag_one _).symm)]
  exact ArrowMonoid.tag_one _

lemma homTag_one {i j} (x : HomologyHom A i j)
    (f : A ⟶ opp.obj B) (g : B ⟶ opp.obj A) (sq : f ≫ opp.map g = opInvolution.step A)
    (h : homTag B (CupDuality.send f x) = 1) :
    homTag A x = 1 := by
  have a := opTag_one _ h
  have b := (mapHomTag_apply (opp.map g) (CupDuality.send f x)).symm.trans
    ((congrArg (mapHomTag (opp.map g)) a).trans (map_one _))
  rw [← send_comp] at b
  have b := (congrArg (fun u => homTag _ (CupDuality.send u x)) sq.symm).trans b
  have c : CupDuality.send (opInvolution.step A) x = x := send_id x
  erw [c] at b
  cases ArrowMonoid.endpoints (A := (opp.obj (opp.obj A)).marked.dg) x b
  rw [ArrowMonoid.tag_inj (b.trans (ArrowMonoid.tag_one _).symm)]
  exact ArrowMonoid.tag_one _

lemma monomial_ext {X : Cochain} {x y : X} (h : ∀ s : Grassmann.Support, Grassmann.monomial s x =
      Grassmann.monomial s y) :
    x = y := by
  have a := congrArg (Grassmann.coeff ∅) (h ∅)
  have b := congrArg (Grassmann.coeff {0}) (h {0})
  simp [Grassmann.coeff_monomial, Grassmann.parityProj_apply] at a b
  linear_combination (norm := module) a + b

lemma map_monomial (f : A ⟶ B) {i j} (x : HomologyHom A i j) (s : Grassmann.Support) :
    via f (Grassmann.monomial s x) = Grassmann.monomial s (CupDuality.send f x) :=
  GrassmannH.map_monomial ..

variable {i i' : A.Obj} {j j' : B.Obj}

abbrev HomologyIso (T : DG.DGCat) := Morita.CohomologyIso T.marked.dg

lemma tag_mul_eq (p : A ⟶ T) (q : opp.obj B ⟶ T)
    (m : HomologyIso T (q.obj j) (p.obj i))
    (n : HomologyIso T (q.obj j') (p.obj i'))
    (x : HomologyHom B j' j) (y : HomologyHom A i i')
    (h : ∀ s, (TotalKernel.diag.obj T).left (via p (Grassmann.monomial s y))
        (GrassmannH.pure m.val) =
      (TotalKernel.diag.obj T).right (via (rotate q) (Grassmann.monomial s x)) (GrassmannH.pure n.val)) :
    mapHomTag q (homTag (opp.obj B) x) * homTag T n.val =
    homTag T m.val * mapHomTag p (homTag A y) := by
  have hs (s : Grassmann.Support) :
      GrassmannH.pure n.val ⋄ₕ Grassmann.monomial s (CupDuality.send q x) =
      Grassmann.monomial s (CupDuality.send p y) ⋄ₕ GrassmannH.pure m.val := by
    specialize h s
    rw [CupDuality.map_monomial, CupDuality.map_monomial, map_rotate] at h
    exact (TotalKernel.right_diag (A := T) _ _).symm.trans
      (h.symm.trans (TotalKernel.left_diag (A := T) _ _))
  rw [mapHomTag_apply, mapHomTag_apply, ← ArrowMonoid.tag_mul, ← ArrowMonoid.tag_mul]
  congr 1
  refine monomial_ext fun s => ?_
  specialize hs s
  rw [GrassmannH.mul, GrassmannH.mul,
    post_pure_left _ n.degree, post_pure_right _ _ m.degree, GrassmannH.map_monomial, GrassmannH.map_monomial] at hs
  exact hs

lemma compare {U V : DG.DGCat} {p : A ⟶ U} {q : B ⟶ V}
    {a : A ⟶ W} {b : opp.obj B ⟶ W}
    {rho : V ⟶ opp.obj U}
    (w : W ⟶ U)
    (e : a ≫ w = p) (k : rotate b ≫ opp.map w = q ≫ rho)
    (x : HomologyHom B j' j) (y : HomologyHom A i i')
    (h : mapHomTag b (homTag (opp.obj B) x) = mapHomTag a (homTag A y)) :
    homTag U (CupDuality.send rho (CupDuality.send q x)) = homTag U (CupDuality.send p y) := by
  subst p
  rw [mapHomTag_apply, mapHomTag_apply] at h
  have h' := congrArg (mapHomTag w) h
  rw [mapHomTag_apply, mapHomTag_apply] at h'
  rw [send_comp, ← h']
  calc
    _ = homTag U (CupDuality.send (q ≫ rho) x) := by rw [send_comp]
    _ = homTag U (CupDuality.send (rotate b ≫ opp.map w) x) :=
      congrArg (fun f : B ⟶ opp.obj U => homTag U (CupDuality.send f x)) k.symm
    _ = _ := by rw [send_comp,map_rotate]; rfl

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CupCap
  OAI.Geometry.Skein.CylinderMovie OAI.Geometry.Skein.CylinderReparam
variable [IntervalOperations] {h : PhaseMode} {M : Geometry.Manifold.Collars.OrientedManifold 2}
  {F : GlobalDiagram h}
    {r : Mirror F} {c : CupSystem r} {e : Geometry.Skein.Cylinder.Boundary h M}

variable {p : A ⟶ (actual F e.rev.signature).toCategory} {q : B ⟶ (actual F e.signature).toCategory}
    {l : A ⟶ T} {n : opp.obj B ⟶ T}
    {D : Type} {a : D → A.Obj} {b : D → B.Obj}
    (L : FiberComparison (TotalKernel.diag.obj T) l (rotate n) p q a b (cupActions F e))

variable {f : A ⟶ W} {g : opp.obj B ⟶ W}

lemma FiberComparison.compatible
    (w : W ⟶ (actual F e.rev.signature).toCategory)
    (pos : f ≫ w = p)
    (neg : rotate g ≫ opp.map w = q ≫ CupSystem.reflectFun r e)
    {d d' : D}
    (m : HomologyIso T (n.obj (b d)) (l.obj (a d)))
    (m' : HomologyIso T (n.obj (b d')) (l.obj (a d')))
    (i : IsCupClass c (L.compare d (GrassmannH.pure m.val)))
    (i' : IsCupClass c (L.compare d' (GrassmannH.pure m'.val)))
    {k : ArrowMonoid (opp.obj B).marked.dg} {j : ArrowMonoid A.marked.dg}
    (rk : ArrowMonoid.Represents (A := (opp.obj B).marked.dg) (b d) (b d') k)
    (rj : ArrowMonoid.Represents (a d) (a d') j)
    (t : mapHomTag g k = mapHomTag f j)
    (h₀ : M = Geometry.Manifold.Collars.planeDisk ∨ mapHomTag f j = 1) :
    mapHomTag n k * homTag T m'.val = homTag T m.val * mapHomTag l j := by
  obtain ⟨x, rfl⟩ := rk
  obtain ⟨y, rfl⟩ := rj
  have eq := CupDuality.compare w pos neg x y t
  refine tag_mul_eq l n m m' x y fun s => ?_
  rw [L.match_iff (d := d) (e := d'), CupDuality.map_monomial, CupDuality.map_monomial]
  refine ((i'.cup_action_eq i _ _ eq ?_ s).symm)
  refine h₀.imp_right (fun h => ?_)
  have b : homTag _ (CupDuality.send p y) = 1 := by
    rw [mapHomTag_apply] at h
    have := ((mapHomTag_apply w (CupDuality.send f y)).symm.trans
      ((congrArg (mapHomTag w) h).trans (map_one _)))
    subst p
    rw [send_comp]
    exact this
  exact ⟨homTag_one _ _ _ (Geometry.Skein.MirrorComparison.reflect_sq r e) (eq.trans b), b⟩

end

end OAI.CategoryTheory.DG.CupDuality
