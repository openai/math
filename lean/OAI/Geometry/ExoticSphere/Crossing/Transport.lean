import OAI.Geometry.ExoticSphere.Crossing.Reflection
import OAI.Geometry.Skein.WeightedTangle.CrossingWeights
import OAI.Geometry.Skein.WeightedTangle.IntegralCrossings

/-!
Transport and scaling of the crossing data, with equivariance for both smoothings.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.WeightedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
variable {A B : OrdinaryTheory}

attribute [local irreducible] Cochain.coh

variable {T : TwistedTheory A} {U : TwistedTheory B}

variable {S R : Morita.BundledCategory}

/-- Extension of y by x, last arrow h. -/
def ExtensionBy {x y : S} (h : S.cohomology y x) (z : S) : Prop :=
  ∃ (f : S.cohomology x z) (g : S.cohomology z y), S.PerfectTriangle f g h

/-- Split extension. -/
abbrev SplitExtension (x y z : S) : Prop := ExtensionBy (0 : S.cohomology y x) z

namespace ExtensionBy
variable {x y z x' y' z' : S} {h : S.cohomology y x}

lemma grade (t : ExtensionBy h z) : Morita.Homogeneous step h :=
  let ⟨_, _, u⟩ := t; u.gr₃

lemma unique (d : S.IsComplete) (t : ExtensionBy h z) (u : ExtensionBy h z') : S.Isomorphic z z' :=
  let ⟨_, _, a⟩ := t; let ⟨_, _, b⟩ := u
  let p := d.shift.some.down y
  (a.unrotate p).cofiber.unique (b.unrotate p).cofiber

lemma map (F : S ⥤ₕ R) (t : ExtensionBy h z) : ExtensionBy (F.mapCohomology h) (F.obj z) :=
  let ⟨_, _, a⟩ := t; ⟨_, _, a.map F⟩

lemma iso (t : ExtensionBy h z) (a : S.Iso x x') (b : S.Iso y y') (c : S.Iso z z') :
    ExtensionBy (a.val ⋄ h ⋄ b.inv) z' :=
  let ⟨_, _, v⟩ := t; ⟨_, _, v.conjugate a c b⟩

end ExtensionBy

variable {x y z : S}

lemma SplitExtension.like (t : SplitExtension x y z) {x' y' z' : S}
    (a : S.Isomorphic x x') (b : S.Isomorphic y y') (c : S.Isomorphic z z') :
      SplitExtension x' y' z' := by
  have h := t.iso a.some b.some c.some
  rw [map_zero, LinearMap.zero_apply, map_zero] at h
  exact h

/-- Lower bound for first grade. -/
def HomLowerBound (i : ℤ) (x y : S) : Prop :=
  ∀ ⦃d : Degree⦄ ⦃f : S.cohomology x y⦄, Morita.Homogeneous d f → d.1 < i → f = 0

abbrev NonnegativeEnd (x : S) := HomLowerBound 0 x x

namespace HomLowerBound
variable {i : ℤ}

lemma pure {d} {f : S.cohomology x y} (b : LeadingHom d f) :
    HomLowerBound d.1 x y :=
  fun _ _ g l => by_contra fun n => l.ne (b.bound g n).1

lemma mono {j : ℤ} (h : HomLowerBound i x y) (l : j ≤ i) : HomLowerBound j x y :=
  fun _ _ g w => h g (w.trans_le l)

lemma pull {x' y' : R} (h : HomLowerBound i x' y')
    {F : Morita.CohomologyMap (S.homComplex x y) (R.homComplex x' y')} (hf : Function.Injective F) :
    HomLowerBound i x y :=
  fun _ _ g w => hf ((h (F.map_degree g) w).trans (map_zero _).symm)

lemma change (h : HomLowerBound i x y) {x' y' : S} {d e j}
    (a : S.ShiftedIso x x' d) (b : S.ShiftedIso y y' e)
    (r : -e.1 + j + d.1 ≤ i) :
    HomLowerBound j x' y' := by
  intro k u g w
  by_contra n
  refine a.crossing_right_ne (b.symm.crossing_left_ne n)
    (h ((b.grInv.mul g).mul a.gr) ?_)
  simpa only [Prod.fst_add, Prod.fst_neg] using
    (add_lt_add_left (add_lt_add_right w _) _).trans_le r

lemma like (h : HomLowerBound i x y) {x' y' : S}
    (a : S.Isomorphic x x') (b : S.Isomorphic y y') :
    HomLowerBound i x' y' :=
  h.change a.some.change b.some.change (by simp)

end HomLowerBound

variable {i : ℤ} {h : S.cohomology y x}

lemma ExtensionBy.in_lowerBound (t : ExtensionBy h z) {w : S}
    (a : HomLowerBound i w x) (b : HomLowerBound i w y) : HomLowerBound i w z := by
  obtain ⟨_, _, v⟩ := t
  intro d u g k
  obtain ⟨_, j, rfl⟩ := (v.post w).fg.graded_zero g (b (v.gr₂.mul g) (by rwa [zero_add]))
  rw [a j k, map_zero]

lemma ExtensionBy.out_lowerBound (t : ExtensionBy h z) {w : S}
    (a : HomLowerBound i x w) (b : HomLowerBound i y w) : HomLowerBound i z w := by
  obtain ⟨_, _, v⟩ := t
  intro d u g k
  obtain ⟨_, j, rfl⟩ := (v.pre w).hf.graded_zero g (a (g.mul v.gr₁) (by rwa [add_zero]))
  rw [b j k, map_zero]
  rfl

structure ExtensionBounds (x y : S) : Prop where
  left : NonnegativeEnd x
  right : NonnegativeEnd y
  reverse_positive : HomLowerBound 1 y x

structure OrthogonalBounds (x y : S) : Prop extends ExtensionBounds x y where
  forward_zero (f : S.cohomology x y) : f = 0

lemma ExtensionBounds.like (h : ExtensionBounds x y) {x' y' : S}
    (a : S.Isomorphic x x') (b : S.Isomorphic y y') :
    ExtensionBounds x' y' :=
  ⟨h.left.like a a, h.right.like b b, h.reverse_positive.like b a⟩

namespace OrthogonalBounds

lemma like (h : OrthogonalBounds x y) {x' y' : S}
    (a : S.Isomorphic x x') (b : S.Isomorphic y y') : OrthogonalBounds x' y' :=
  ⟨h.toExtensionBounds.like a b, fun _ => by_contra fun n =>
    a.some.change.crossing_right_ne (b.some.symm.change.crossing_left_ne n) (h.forward_zero _)⟩

variable (r : OrthogonalBounds x y) (t : ExtensionBy h z)
include r

lemma up : HomLowerBound 0 x y := fun _ _ _ _ => r.forward_zero _

lemma back : HomLowerBound 0 y x := r.reverse_positive.mono (by decide)

include t
lemma in_left : HomLowerBound 0 x z := t.in_lowerBound r.left r.up

lemma in_right : HomLowerBound 0 y z := t.in_lowerBound r.back r.right

lemma out_left : HomLowerBound 0 z x := t.out_lowerBound r.left r.back

lemma out_right : HomLowerBound 0 z y := t.out_lowerBound r.up r.right

lemma nonnegativeEnd : NonnegativeEnd z := t.in_lowerBound (r.out_left t) (r.out_right t)

end OrthogonalBounds

section
variable {m : Skein.WeightedTangle.CentralPotential A} {x y z : A.interpretation.category s.forgetWeights}

lemma potential_zero_of_shift (h : m.component s x = 0) {d}
    (a : (A.interpretation.category s.forgetWeights).ShiftedIso x y d) : m.component s y = 0 :=
  by_contra fun n => a.crossing_right_ne n (by rw [m.comm, h, map_zero])

lemma potential_zero_of_extension {h : (A.interpretation.category s.forgetWeights).cohomology y x}
    (t : ExtensionBy h z) (r : OrthogonalBounds x y)
    (a : m.component s x = 0) (b : m.component s y = 0) : m.component s z = 0 := by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨u, j, e⟩ := (t.pre z).hf.graded_zero (m.grade s z)
    (by rw [m.comm, a, map_zero])
  obtain ⟨v, k⟩ := (t.pre y).gh.lift (y := g ⋄ u)
    (by rw [Morita.cohomComp_assoc, e, ← m.comm, b, map_zero]; rfl)
  rw [r.forward_zero v, map_zero] at k
  obtain ⟨_, c, rfl⟩ := (t.post y).fg.graded_zero j k.symm
  rw [← e, r.reverse_positive c (by decide), map_zero, map_zero]
  rfl

end

section
variable (v : TheoryMap B A)

def forgetfulFunctor (s : Site M) : B.interpretation.category s ⥤ₕ A.interpretation.category s :=
  v.functorLift.op s

abbrev forgetTag (x : ClosedTerm B.labels True s) : A.interpretation.category s :=
  A.interpretation.eval (v.label.apply x)

lemma forgetTag_iso (x : ClosedTerm B.labels True s) :
    (A.interpretation.category s).Isomorphic ((forgetfulFunctor v s).obj (B.interpretation.eval x))
      (forgetTag v x) :=
  ⟨v.functorLift.app x⟩

lemma ExtensionBy.transport {x y : ClosedTerm B.labels True s} {h : B.interpretation.homology y x}
    {z : B.interpretation.category s} (t : ExtensionBy h z) :
    ExtensionBy (S := A.interpretation.category s) (x := forgetTag v x) (y := forgetTag v y)
      (v.transportMap.map h) ((forgetfulFunctor v s).obj z) := by
  let c (x : ClosedTerm B.labels True s) :
      (A.interpretation.category s).Iso ((forgetfulFunctor v s).obj (B.interpretation.eval x)) (forgetTag v x) :=
    v.functorLift.app x
  rw [show v.transportMap.map h = (c x).val ⋄ (forgetfulFunctor v s).mapCohomology h ⋄ (c y).inv by
    erw [← Morita.cohomComp_assoc, ← v.functorLift.square h, Morita.cohomComp_assoc, (c y).inverse_laws.1, Morita.cohomComp_id]]
  exact (t.map (forgetfulFunctor v s)).iso (c x) (c y) (Morita.BundledCategory.Isomorphic.refl _
      _).some

end

/-- Liftability test. -/
structure Liftable (m : Skein.WeightedTangle.CentralPotential A) (s : Site M)
    (x : A.interpretation.category s.forgetWeights) :
    Prop where
  potential_zero : m.component s x = 0
  nonnegativeEnd : NonnegativeEnd x

variable {v : TheoryMap B A} {m : Skein.WeightedTangle.CentralPotential A}
  {n : Skein.WeightedTangle.CentralPotential B}

lemma choose_tag (w : WeightGrading v) (x : A.interpretation.category s) (i : ℤ) :
    ∃ X, w.weight i X ∧ (A.interpretation.category s).Isomorphic x (forgetTag v X) := by
  obtain ⟨_, e⟩ := A.labelSurjective _ x
  obtain ⟨X, t, f⟩ := w.lift _ i
  exact ⟨X, t, e.trans f⟩

lemma potential_zero_of_tag (w : WeightGrading v) (g : m.Compatible n v)
    {x : A.interpretation.category s.forgetWeights} {X : ClosedTerm B.labels True s.forgetWeights}
    {i} (wx : w.weight i X) (lx : (A.interpretation.category s.forgetWeights).Isomorphic x
        (forgetTag v X))
    (a : m.component s x = 0) :
    n.component s (B.interpretation.eval X) = 0 :=
  (w.lift_hom wx wx le_rfl).injective
    (((g s X).trans (potential_zero_of_shift a lx.some.change)).trans (map_zero _).symm)

theorem tag
    {x y z : A.interpretation.category s.forgetWeights}
      {h : (A.interpretation.category s.forgetWeights).cohomology y x}
    (t : ExtensionBy h z) (r : ExtensionBounds x y)
    (a : m.component s x = 0) (b : m.component s y = 0)
    {w : WeightGrading v} (d : WeightProjection w) (g : m.Compatible n v) :
    ∃ X Y Z : B.interpretation.category s.forgetWeights,
      Liftable n s X ∧ Liftable n s Y ∧ Liftable n s Z ∧ OrthogonalBounds X Y ∧
      (A.interpretation.category s.forgetWeights).Isomorphic x ((forgetfulFunctor v _).obj X) ∧
      (A.interpretation.category s.forgetWeights).Isomorphic y ((forgetfulFunctor v _).obj Y) ∧
      (A.interpretation.category s.forgetWeights).Isomorphic z ((forgetfulFunctor v _).obj Z) ∧
      SplitExtension X Y ((forgetfulFunctor d.toTheoryMap _).obj Z) := by
  obtain ⟨X, wx, lx⟩ := choose_tag w x 0
  obtain ⟨Y, wy, ly⟩ := choose_tag w y 1
  have mx := potential_zero_of_tag w g wx lx a
  have my := potential_zero_of_tag w g wy ly b
  have ff := w.lift_hom wy wx (by decide)
  have r' := r.like lx ly
  have ridge : OrthogonalBounds (B.interpretation.eval X) (B.interpretation.eval Y) :=
    ⟨⟨r'.left.pull (w.lift_hom wx wx le_rfl).1,
      r'.right.pull (w.lift_hom wy wy le_rfl).1,
      r'.reverse_positive.pull ff.1⟩,
      w.zero wx wy (by decide)⟩
  obtain ⟨k, e⟩ := ff.2 (lx.some.val ⋄ h ⋄ ly.some.inv)
  have t' := t.iso lx.some ly.some (Morita.BundledCategory.Isomorphic.refl _ _).some
  erw [← e] at t'
  have kg : Morita.Homogeneous step k := v.transportMap.map.reflects_degree ff.1 t'.grade
  obtain ⟨Z, u⟩ : ∃ Z, ExtensionBy k Z := (B.complete _).perfectTriangle_last kg
  refine ⟨_, _, Z, ⟨mx, ridge.left⟩, ⟨my, ridge.right⟩,
    ⟨potential_zero_of_extension u ridge mx my, ridge.nonnegativeEnd u⟩, ridge,
    lx.trans (forgetTag_iso v X).symm, ly.trans (forgetTag_iso v Y).symm,
    ExtensionBy.unique (A.complete _) t' (u.transport v), ?_⟩
  have s' := u.transport d.toTheoryMap
  erw [d.killsLowerWeights wy wx (by decide) k] at s'
  exact SplitExtension.like s' (d.preservesObjects wx).symm (d.preservesObjects wy).symm
    (Morita.BundledCategory.Isomorphic.refl _ _)

end Crossing

end

end OAI.Geometry.ExoticSphere

/-! ## Lifting above a lower bound -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.WeightedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
variable {A B : OrdinaryTheory}

attribute [local irreducible] Cochain.coh

variable {T : TwistedTheory A} {U : TwistedTheory B}

variable {S : Morita.BundledCategory}

def ShiftedSum (x y z : S) (d e : Degree) : Prop :=
  ∃ (u : ShiftedRetract S x z d) (v : ShiftedRetract S y z e),
    u.emb ⋄ u.pr + v.emb ⋄ v.pr = S.underlying.one _

variable {d e : Degree} {x y z : S}

lemma ShiftedSum.swap (h : Crossing.ShiftedSum x y z d e) : Crossing.ShiftedSum y x z e d :=
  let ⟨u, v, w⟩ := h; ⟨v, u, (add_comm ..).trans w⟩

lemma SplitExtension.sum (h : SplitExtension x y z) : Crossing.ShiftedSum x y z 0 0 := by
  obtain ⟨f, g, t⟩ := h
  obtain ⟨k, r, j⟩ := (t.post y).gh.graded_zero (Morita.IndexedCategory.one_degree ..) (by rw [map_zero]; rfl)
  have p : Morita.Homogeneous 0 (S.underlying.one z - k ⋄ g) :=
    Submodule.sub_mem _ (Morita.IndexedCategory.one_degree ..) (add_zero (0 : Degree) ▸ r.mul t.gr₂)
  obtain ⟨l, s, i⟩ := (t.post z).fg.graded_zero p
    (by rw [map_sub, Morita.cohomComp_id, ← Morita.cohomComp_assoc, j, Morita.id_cohomComp, sub_self])
  have w : l ⋄ f = S.underlying.one x := by
    have van : f ⋄ (l ⋄ f - S.underlying.one _) = 0 := by
      rw [map_sub, Morita.cohomComp_id, ← Morita.cohomComp_assoc, i, map_sub, LinearMap.sub_apply,
          Morita.cohomComp_assoc,
        t.gf, map_zero, Morita.id_cohomComp, sub_zero, sub_self]
    obtain ⟨_, a⟩ := (t.post x).hf.lift van
    rw [map_zero, LinearMap.zero_apply] at a
    exact sub_eq_zero.mp a.symm
  exact ⟨⟨f, l, t.gr₁, s, w⟩, ⟨k, g, r, t.gr₂, j⟩, eq_sub_iff_add_eq.mp i⟩

def shiftRetract (u : ShiftedRetract S y z 0) (a : S.ShiftedIso x y d) :
    ShiftedRetract S x z d :=
  ⟨u.emb ⋄ a.val, a.inv ⋄ u.pr,
    by simpa only [zero_add] using u.emb_gr.mul a.gr,
    by simpa only [neg_zero,add_zero] using a.grInv.mul u.pr_gr,
    by rw [Morita.cohomComp_assoc,← Morita.cohomComp_assoc u.pr,u.fixed,Morita.id_cohomComp,a.cancel.2]⟩

lemma shiftRetract_idempotent (u : ShiftedRetract S y z 0) (a : S.ShiftedIso x y d) :
    (shiftRetract u a).emb ⋄ (shiftRetract u a).pr = u.emb ⋄ u.pr := by
  unfold shiftRetract
  dsimp only
  rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc a.val, a.cancel.1, Morita.id_cohomComp]

lemma ShiftedSum.change {x' y' : S}
    (h : Crossing.ShiftedSum x' y' z 0 0)
    (a : S.ShiftedIso x x' d) (b : S.ShiftedIso y y' e) :
    Crossing.ShiftedSum x y z d e :=
  let ⟨u, v, w⟩ := h
  ⟨shiftRetract u a, shiftRetract v b, by rw [shiftRetract_idempotent, shiftRetract_idempotent, w]⟩

section map

variable {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
    {g : Prop} {F : TermMap X Y g} (P : InterpretationMap C E F)
variable {x y z : ClosedTerm X True s}

def mapRetract (u : ShiftedRetract (C.category s) (C.eval x) (C.eval y) d) :
    ShiftedRetract (E.category _) (E.eval (F.mapRegular x)) (E.eval (F.mapRegular y)) d :=
  ⟨P.map u.emb, P.map u.pr, P.map.map_degree u.emb_gr, P.map.map_degree u.pr_gr,
    by rw [← P.map_mul,u.fixed]; exact P.map_one _⟩

include P in
lemma ShiftedSum.map
    (h : Crossing.ShiftedSum (C.eval x) (C.eval y) (C.eval z) d e) :
    Crossing.ShiftedSum (E.eval (F.mapRegular x)) (E.eval (F.mapRegular y))
      (E.eval (F.mapRegular z)) d e := by
  obtain ⟨u, v, w⟩ := h
  refine ⟨mapRetract P u, mapRetract P v, ?_⟩
  dsimp only [mapRetract]
  rw [← P.map_mul, ← P.map_mul, ← map_add, w]
  exact P.map_one _

def mapShift (a : (C.category s).ShiftedIso (C.eval x) (C.eval y) d) :
    (E.category _).ShiftedIso (E.eval (F.mapRegular x)) (E.eval (F.mapRegular y)) d where
  val := P.map a.val
  inv := P.map a.inv
  gr := P.map.map_degree a.gr
  grInv := P.map.map_degree a.grInv
  cancel := ⟨by rw [← P.map_mul,a.cancel.1]; exact P.map_one _,
    by rw [← P.map_mul,a.cancel.2]; exact P.map_one _⟩

end map

/-! ## Lifting -/

variable {x y z : ClosedTerm T.labels True s}

lemma lift_arrow (h : HomLowerBound d.1 (T.underlyingObj x) (T.underlyingObj y))
    {f : (A.interpretation.category s.forgetWeights).cohomology (T.underlyingObj x)
        (T.underlyingObj y)}
    (g : Morita.Homogeneous d f) :
    ∃ u : T.integral.homology x y, Morita.Homogeneous d u ∧ T.reduceHom u = f := by
  refine T.liftingAxioms.lift (fun n l _ g' => h g' ?_) _ g
  change d.1 + 1 + 2*n < d.1
  omega

lemma eq_of_reduction_eq (h : HomLowerBound d.1 (T.underlyingObj x) (T.underlyingObj y))
    {u v : T.integral.homology x y} (gu : Morita.Homogeneous d u) (gv : Morita.Homogeneous d v)
    (a : T.reduceHom u = T.reduceHom v) : u = v := by
  refine sub_eq_zero.mp (T.liftingAxioms.detect (fun n l _ g => h g ?_) _
    (Submodule.sub_mem _ gu gv) (by rw [map_sub,a,sub_self]))
  change d.1 + 2*n < d.1
  omega

lemma lift_shift
    (h : NonnegativeEnd (T.underlyingObj x))
    (p : (A.interpretation.category s.forgetWeights).ShiftedIso (T.underlyingObj x)
        (T.underlyingObj y) d) :
    Nonempty ((T.laurent.category s).ShiftedIso (T.laurent.eval x) (T.laurent.eval y) d) := by
  let id := (Morita.BundledCategory.Isomorphic.refl _ (T.underlyingObj x)).some.change
  obtain ⟨u, a, c⟩ := lift_arrow (h.change id p (by simp)) p.gr
  obtain ⟨v, b, j⟩ := lift_arrow (h.change p id (by simp)) p.grInv
  refine ⟨mapShift T.localization (x := x) (y := y)
    { val := u, inv := v, gr := a, grInv := b, cancel := ⟨?_, ?_⟩ }⟩
  · apply eq_of_reduction_eq (h.change p p (by simp)) (a.mul b)
    · rw [add_neg_cancel]
      exact Morita.IndexedCategory.one_degree ..
    · change _ = T.reduceHom (T.integral.one _)
      rw [T.reduceHom_mul, T.reduceHom_one, c, j]
      exact p.cancel.1
  · apply eq_of_reduction_eq h (by simpa only [neg_add_cancel] using b.mul a)
      (Morita.IndexedCategory.one_degree ..)
    change _ = T.reduceHom (T.integral.one _)
    rw [T.reduceHom_mul, T.reduceHom_one, c, j]
    exact p.cancel.2

lemma lift_retract (p : ShiftedRetract (A.interpretation.category s.forgetWeights)
      (T.underlyingObj x) (T.underlyingObj z) 0)
    (xx : NonnegativeEnd (T.underlyingObj x)) (xz : HomLowerBound 0 (T.underlyingObj x)
        (T.underlyingObj z))
    (zx : HomLowerBound 0 (T.underlyingObj z) (T.underlyingObj x)) :
    ∃ q : ShiftedRetract (T.integral.category s) (T.integral.eval x) (T.integral.eval z) 0,
      Morita.Homogeneous 0 (q.emb ⋄ q.pr) ∧ T.reduceHom (q.emb ⋄ q.pr) = p.emb ⋄ p.pr := by
  obtain ⟨u, a, c⟩ := lift_arrow xz p.emb_gr
  obtain ⟨v, b, e⟩ := lift_arrow zx p.pr_gr
  have fixed : v ⋄ u = T.integral.one x :=
    eq_of_reduction_eq xx (b.mul a) (Morita.IndexedCategory.one_degree ..)
    (by rw [T.reduceHom_mul, T.reduceHom_one, c, e]; exact p.fixed)
  refine ⟨⟨u, v, a, b, fixed⟩, a.mul b, ?_⟩
  change T.reduceHom (u ⋄ v) = _
  rw [T.reduceHom_mul, c, e]
  rfl

lemma lift_splitExtension (r : OrthogonalBounds (T.underlyingObj x) (T.underlyingObj y))
    (t : SplitExtension (T.underlyingObj x) (T.underlyingObj y) (T.underlyingObj z)) :
    Crossing.ShiftedSum (T.laurent.eval x) (T.laurent.eval y) (T.laurent.eval z) 0 0 := by
  apply ShiftedSum.map T.localization (x := x) (y := y) (z := z)
  obtain ⟨p, q, e⟩ := t.sum
  obtain ⟨u, a, j⟩ := lift_retract p r.left (r.in_left t) (r.out_left t)
  obtain ⟨v, b, k⟩ := lift_retract q r.right (r.in_right t) (r.out_right t)
  refine ⟨u, v, eq_of_reduction_eq (r.nonnegativeEnd t) (Submodule.add_mem _ a b)
      (Morita.IndexedCategory.one_degree ..) ?_⟩
  change _ = T.reduceHom (T.integral.one _)
  rw [map_add, j, k, T.reduceHom_one]
  exact e

lemma extend_shift (h : NonnegativeEnd (T.underlyingObj x))
    {i : A.interpretation.category s.forgetWeights}
      (p : (A.interpretation.category s.forgetWeights).ShiftedIso (T.underlyingObj x) i d)
    (w : (A.interpretation.category s.forgetWeights).Isomorphic i (T.underlyingObj y)) :
    Nonempty ((T.laurent.category s).ShiftedIso (T.laurent.eval x) (T.laurent.eval y) d) :=
  lift_shift h (by simpa only [zero_add] using p.trans w.some.change)

/-! ## Resolution -/

variable {v : TheoryMap B A} {t : WeightGrading v}
  {m : Skein.WeightedTangle.CentralPotential A} {n : Skein.WeightedTangle.CentralPotential B}

lemma forgetTag_reduction {c : LaurentMap U T} (r : c.Over v)
    {x : B.interpretation.category s.forgetWeights} {z : ClosedTerm U.labels True s}
    (l : (B.interpretation.category s.forgetWeights).Isomorphic x (U.underlyingObj z)) :
    (A.interpretation.category s.forgetWeights).Isomorphic ((forgetfulFunctor v _).obj x)
      (T.underlyingObj (c.label.apply z)) := by
  rw [TwistSystem.underlyingObj, r z]
  exact (l.map (forgetfulFunctor v _)).trans (forgetTag_iso v _)

structure LiftingHypotheses (T : TwistedTheory A) (U : TwistedTheory B)
    (m : Skein.WeightedTangle.CentralPotential A) (n : Skein.WeightedTangle.CentralPotential B)
    (v : TheoryMap B A) : Prop where
  liftSource : m.LiftCriterion T.toTwistSystem
  liftTarget : n.LiftCriterion U.toTwistSystem
  respectsPotential : m.Compatible n v

lemma Liftable.get {x : A.interpretation.category s.forgetWeights}
    (h : Liftable m s x) (p : m.LiftCriterion T.toTwistSystem) :
    ∃ X, (A.interpretation.category s.forgetWeights).Isomorphic x (T.underlyingObj X) :=
  p.hit s x h.potential_zero (fun _ w _ g => h.nonnegativeEnd g w)

def TaggedSum (c : LaurentRetraction T U t) (x y z : ClosedTerm T.labels True s) (d e : Degree) :
    Prop :=
  ∃ Z, (T.laurent.category s).Isomorphic (T.laurent.eval ((c.down true).label.apply Z))
    (T.laurent.eval z) ∧
    Crossing.ShiftedSum (T.laurent.eval x) (T.laurent.eval y)
      (T.laurent.eval ((c.down false).label.apply Z)) d e

theorem taggedSum (c : LaurentRetraction T U t) (f : LiftingHypotheses T U m n v)
    {i j : A.interpretation.category s.forgetWeights}
    (p : (A.interpretation.category s.forgetWeights).ShiftedIso (T.underlyingObj x) i d)
    (q : (A.interpretation.category s.forgetWeights).ShiftedIso (T.underlyingObj y) j e)
    (delta : d.1 - e.1 = 1)
    {h : (A.interpretation.category s.forgetWeights).cohomology j i}
    (z : ClosedTerm T.labels True s)
    (sprig : ExtensionBy h (T.underlyingObj z))
    (a : NonnegativeEnd (T.underlyingObj x)) (b : NonnegativeEnd (T.underlyingObj y))
      (g : NonnegativeEnd (T.underlyingObj z))
    (u : HomLowerBound 0 (T.underlyingObj y) (T.underlyingObj x)) :
    TaggedSum c x y z d e := by
  have bank : ExtensionBounds i j :=
    ⟨a.change p p (by omega), b.change q q (by omega), u.change q p (by omega)⟩
  obtain ⟨_, _, _, sx, sy, sz, r, lx, ly, lz, w⟩ := tag sprig bank
    (potential_zero_of_shift (f.liftSource.vanishes ..) p) (potential_zero_of_shift (f.liftSource.vanishes ..) q)
    c.weightProjection f.respectsPotential
  obtain ⟨X, x1⟩ := sx.get f.liftTarget
  obtain ⟨Y, y1⟩ := sy.get f.liftTarget
  obtain ⟨Z, z1⟩ := sz.get f.liftTarget
  refine ⟨Z, ?_, ?_⟩
  · obtain ⟨l⟩ := lift_shift g (lz.trans (forgetTag_reduction c.over z1)).some.change
    exact ⟨l.iso.symm⟩
  · obtain ⟨x2⟩ := extend_shift a p (lx.trans (forgetTag_reduction c.over x1))
    obtain ⟨y2⟩ := extend_shift b q (ly.trans (forgetTag_reduction c.over y1))
    rw [c.factor]
    exact ((lift_splitExtension (r.like x1 y1) (w.like x1 y1
            (forgetTag_reduction c.overProjection z1)))
      |>.map (c.down true).map.toInterpretationMap).change x2 y2

variable {W : CollisionTransport T} {V : CollisionTransport U} (D : CollisionRetraction W V)

lemma TaggedSum.swap {c : LaurentRetraction T U t} (h : TaggedSum c x y z d e) :
    TaggedSum c y x z e d :=
  let ⟨Z, l, w⟩ := h; ⟨Z, l, w.swap⟩

lemma TaggedSum.resolves {c : LaurentRetraction T U t} (h : TaggedSum c x y z 0 d)
    (eq : ∀ b, (D.down b).label = (c.down b).label) :
    D.Resolves z x y d := by
  obtain ⟨Z, l, w⟩ := h
  refine ⟨Z, ?_⟩
  rw [eq, eq]
  exact ⟨l, w⟩

theorem resolves_crossing (c : LaurentRetraction T U t) (f : LiftingHypotheses T U m n v)
    (eq : ∀ b, (D.down b).label = (c.down b).label)
    {a b i j : ClosedTerm T.labels True s}
    (k : (A.interpretation.category s.forgetWeights).Crossing (T.underlyingObj a)
        (T.underlyingObj b) (T.underlyingObj i) (T.underlyingObj j)) :
    D.Resolves a i j smoothingShift ∧ D.Resolves b i j (-smoothingShift) := by
  let p := (Morita.BundledCategory.Isomorphic.refl _ (T.underlyingObj i)).some.change
  constructor
  · obtain ⟨_, q, h⟩ := k.minus
    exact (taggedSum c f q p rfl a ⟨_, _, h⟩
      (HomLowerBound.pure k.pureJ) (HomLowerBound.pure k.pureI) (HomLowerBound.pure k.pureA)
      (HomLowerBound.pure k.leadingHom_s)).swap.resolves D eq
  · obtain ⟨_, q, h⟩ := k.plus
    exact (taggedSum c f p q rfl b ⟨_, _, h⟩
      (HomLowerBound.pure k.pureI) (HomLowerBound.pure k.pureJ) (HomLowerBound.pure k.pureB)
      (HomLowerBound.pure k.leadingHom_t)).resolves D eq

end Crossing

end

end OAI.Geometry.ExoticSphere

/-! ## Extending symmetries -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.WeightedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
variable {A B : OrdinaryTheory}

attribute [local irreducible] Cochain.coh

open Skein.WeightedTangle.Crossing

variable {T : TwistedTheory A} {U : TwistedTheory B}

def singularTransport (G : ExtensionPrinciple) (f : CrossingTransport (T.transport true)) :
    CollisionTransport T :=
  ⟨G.extend f, G.regular f⟩

section press
variable {X Y : Labels} {C : Interpretation X} {E : Interpretation Y}
    {g : Prop} {F : TermMap X Y g} (P : InterpretationMap C E F)
variable {x y : ClosedTerm X True s}

def mapIso (i : C.iso x y) : E.iso (F.mapRegular x) (F.mapRegular y) :=
  ⟨_, P.map.map_degree i.degree, _, P.map.map_degree i.inv_degree,
   by rw [← P.map_mul,i.inverse_laws.1]; exact P.map_one ..,
   by rw [← P.map_mul,i.inverse_laws.2]; exact P.map_one ..⟩

lemma exists_mapIso (i : C.iso x y)
    {a b} (ha : F.mapRegular x = a) (hb : F.mapRegular y = b) :
    ∃ j : E.iso a b, E.arrow _ _ j.val = P.mapArrow (C.arrow _ _ i.val) := by
  subst a b
  exact ⟨mapIso P i, rfl⟩

end press

section siblings
variable {v : TheoryMap B A} {t : WeightGrading v} (r : LaurentRetraction T U t)

lemma exists_taggedPassages (f : CrossingTransport (T.transport true)) :
    ∃ j : CrossingTransport (U.transport true), ∀ k h m,
      j.line k h m = r.join.mapArrow (f.line k h m) := by
  choose i e using fun k h m =>
    exists_mapIso r.join.toInterpretationMap (f.iso k h m)
      (a := negative U.labels k m) (b := positive U.labels k m)
      (r.up.of _) (r.up.of _)
  refine ⟨⟨i, ?_⟩, e⟩
  intro P k h m w p q
  let x (X : Labels) := TermPath.reg (g := True) p q (negative_plot X k w)
  let y (X : Labels) := TermPath.reg (g := True) p q (positive_plot X k w)
  have a :
      (T.transport true).Parallel (x T.labels) (y T.labels) (f.line k h (m p)) (f.line k h (m q)) :=
    ⟨_, rfl, congrArg (T.laurent.arrow _ _) (f.moves k h w p q)⟩
  have b := a.over r.join
  erw [show (r.up.relabel True).closedPath (x T.labels) = x U.labels
        from TermPath.ext (funext fun _ => r.up.of _),
      show (r.up.relabel True).closedPath (y T.labels) = y U.labels
        from TermPath.ext (funext fun _ => r.up.of _),
      ← e k h, ← e k h] at b
  exact b.eq_move.symm

def taggedPassages (f : CrossingTransport (T.transport true)) :
    CrossingTransport (U.transport true) :=
  (exists_taggedPassages r f).choose

lemma tag_preserves (f : CrossingTransport (T.transport true)) (b : Bool) :
    PreservesCrossingTransport (i := (r.down b).label.action False)
      (taggedPassages r f) f (r.down b).map reweighting_clear := by
  intro k l m
  rw [taggedPassages, (exists_taggedPassages r f).choose_spec]
  exact heq_of_eq (r.sectioned ..)

def taggedTransport (G : ExtensionPrinciple) (f : CrossingTransport (T.transport true)) :
    CollisionRetraction (singularTransport G f) (singularTransport G (taggedPassages r f)) where
  down b := ⟨_, G.map _ _ _ _ (tag_preserves r f b)⟩
  agree := r.agree
  up := r.up
  cancel := r.cancel

end siblings

variable {z : Skein.WeightedTangle.CentralPotential A} (a : CrossingHypotheses T z)

include a in
lemma reduction_transport
    (k : Bool → ℝ) (h : Sorted k) (m : Framing)
    (u : T.integral.homology (negative T.labels k m) (positive T.labels k m))
    (g : Morita.Homogeneous 0 u)
    {s : Site Manifold.Collars.planeCylinder} (e : s = crossingSite k m)
    {x y : ClosedTerm T.labels True s}
    (hx : HEq x (negative T.labels k m)) (hy : HEq y (positive T.labels k m))
    (v : T.integral.homology x y) (j : Morita.Homogeneous 0 v)
    (w : HEq (A.interpretation.arrow _ _ (T.reduceHom v)) (A.interpretation.arrow _ _
          (T.reduceHom u))) :
    HEq (T.laurent.arrow _ _ (T.localizeHom v)) (T.laurent.arrow _ _ (T.localizeHom u)) := by
  subst s
  cases hx
  cases hy
  rw [(a.bounds_ordered h m).injective_reduction j g (A.interpretation.arrow_injective _ _
        (eq_of_heq w))]

variable {c : CrossingArrow A} {f : CrossingTransport (T.transport true)}
  {G : BareTheory} {R : DenseEmbedding G A} {H : LaurentExpansion R T}
  {l : ℝ} {p : 0 < l} (b : NormalizedPassages c f)
include a b

lemma scaling_preserves_passages (L : RegularRescaling H l p) :
    PreservesCrossingTransport (i := L.key.functorialAction False) f f L.map
      (Reweighting.scale_preservesOrder l p) := by
  intro k h m
  let s := Reweighting.scale_preservesOrder l p
  obtain ⟨u, r, e⟩ := b k h m
  obtain ⟨v, t, w⟩ := b _ (s.sort h) m
  erw [CrossingTransport.line, CrossingTransport.line, e, w, InterpretationMap.mapArrow_arrow,
      L.localizeHom]
  exact reduction_transport a _ (s.sort h) m v t.1 (s.crossingSite k m)
    (reweighting_crossingTerm s (L.key.functorialAction False) k m minus minus_neg.ne)
    (reweighting_crossingTerm s (L.key.functorialAction False) k m plus plus_pos.ne') _
    (L.integralMap.map.map_degree r.1)
    (heq_of_eq ((L.reduceHom (T.integral.arrow _ _ u)).trans (r.2.trans t.2.symm)))

lemma scaling_equivariance (openGate : ExtensionPrinciple)
    (all : ∀ (l : ℝ) (p : 0 < l), RegularRescaling H l p) :
    RescalingInvariant (singularTransport openGate f) H := by
  intro k h
  let L := all k h
  exact ⟨⟨L.key, openGate.map f f L.map _ (scaling_preserves_passages a b L), L.laurentPower⟩,
      L.rescaleCoefficients⟩

end Crossing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.WeightedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
variable {A B : OrdinaryTheory}

attribute [local irreducible] Cochain.coh

open Skein.WeightedTangle.Crossing

variable {T : TwistedTheory A} {U : TwistedTheory B}

theorem resolves_smoothings {m : Skein.WeightedTangle.CentralPotential A}
    {n : Skein.WeightedTangle.CentralPotential B} {v : TheoryMap B A} {t : WeightGrading v}
    (c : LaurentRetraction T U t) (f : LiftingHypotheses T U m n v)
    (r : m.FromModel T.toTwistSystem)
    {W : CollisionTransport T} {V : CollisionTransport U} (D : CollisionRetraction W V)
    (eq : ∀ b, (D.down b).label = (c.down b).label) :
    SplitsCrossings D := by
  intro M s a b i j k
  have u : Liftable m s j :=
    ⟨potential_vanishes k r (f.liftSource.vanishes ..), HomLowerBound.pure k.pureJ⟩
  obtain ⟨y, w⟩ := u.get f.liftSource
  exact ⟨y, w.symm, resolves_crossing D c f eq (k.iso
    (Morita.BundledCategory.Isomorphic.refl _ _).some (Morita.BundledCategory.Isomorphic.refl _ _).some
    (Morita.BundledCategory.Isomorphic.refl _ _).some w.some)⟩

open Skein.SpatialAlgebra

def crossingTransport {S : PhasePair} {ρ : S.Reflection} (o : RegularCrossingTheory ρ)
    (G : ExtensionPrinciple) (move : ConnectedFramings) (candle : CrossingArrow o.ordinary)
      (orchard : o.ordinary.CrossingTriangles) :
    CrossingTheory ρ :=
  let k : CrossingHypotheses o.twists o.potential :=
    ⟨move, o.fromModel, o.nonzeroAtCrossing, orchard⟩
  let f := (exists_normalizedPassages k candle).choose
  { toReflectedTheories := o.toReflectedTheories
    collisions := singularTransport G f
    gradedCollisions := singularTransport G (taggedPassages o.laurentRetraction f)
    retraction := taggedTransport o.laurentRetraction G f
    rescalingInvariant := scaling_equivariance k (exists_normalizedPassages k candle).choose_spec G
      o.regularRescaling
    crossingPoleOrders := k.passage_poles
    reflectionScalar := reflection_ratio k _ _
    splitsCrossings := resolves_smoothings o.laurentRetraction ⟨o.liftCriterion, o.gradedLiftCriterion, o.compatible⟩ o.fromModel _ (fun _ => rfl) }

end Crossing

end

end OAI.Geometry.ExoticSphere
