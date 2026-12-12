import OAI.CategoryTheory.BigradedDG.CommonDenominators
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction

/-!
Localizing at a positive idempotent extracts its image on left and right modules.
-/

namespace OAI.CategoryTheory.BigradedDG.PositivePart

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {A B : Morita.DGAlgebra} (s : Morita.CentralInvolution A)

lemma plus_u : s.projector * s.val = s.projector := by
  rw [Morita.CentralInvolution.projector, smul_mul_assoc, add_mul, one_mul, s.square_eq_one,
      add_comm s.val]

lemma half_smul_add_self {X : Type} [AddCommGroup X] [Module ℂ X] (x : X) :
    (1/2 : ℂ) • (x+x) = x := by
  rw [smul_add, ← add_smul]
  norm_num

lemma plus_sq : s.projector * s.projector = s.projector := by
  nth_rw 2 [Morita.CentralInvolution.projector]
  rw [mul_smul_comm, mul_add, mul_one, plus_u, half_smul_add_self]

lemma double_plus : s.projector + s.projector = 1 + s.val := by
  rw [Morita.CentralInvolution.projector, ← smul_add, half_smul_add_self]

lemma plus_comm (x : Morita.AlgebraCohomology A) : Commute s.projector x :=
  ((Commute.one_left x).add_left (s.central x)).smul_left _

lemma plus_gr : Morita.Homogeneous 0 s.projector.val :=
  ((A.one_degree ()).add s.degree).smul _

def flip : Morita.CentralInvolution A where
  val := -s.val
  degree := by
    change Morita.Homogeneous _ (-s.val.val)
    rw [← zero_sub]
    exact Morita.Homogeneous.zero.sub s.degree
  central x := (s.central x).neg_left
  square_eq_one := by rw [neg_mul_neg,s.square_eq_one]

lemma plus_flip : s.projector + (flip s).projector = 1 := by
  rw [Morita.CentralInvolution.projector, Morita.CentralInvolution.projector, ← smul_add]
  dsimp only [flip]
  rw [add_add_add_comm, add_neg_cancel, add_zero, half_smul_add_self]

lemma mem_closure_imp (x : Morita.AlgebraCohomology A) (h : x ∈ Submonoid.closure {s.projector}) :
    x = 1 ∨ x = s.projector := by
  induction h using Submonoid.closure_induction with
  | mem _ e => exact Or.inr e
  | one => exact Or.inl rfl
  | mul _ _ _ _ ih jk =>
    rcases ih with rfl|rfl
    · rwa [one_mul]
    · right
      rcases jk with rfl|rfl
      · exact mul_one _
      · exact plus_sq _

lemma denominator_eq (d : Morita.EndFamily A) (h : d ∈ Morita.generatedFamilies {s.projector}) :
    d () = 1 ∨ d () = s.projector :=
  mem_closure_imp s _ h

lemma ore : Morita.OreSystem (Morita.generatedFamilies {s.projector}) := by
  have cent (d) (h : d ∈ Morita.generatedFamilies {s.projector}) (x : Morita.AlgebraCohomology A) :
      Commute (d ()) x := by
    rcases denominator_eq s d h with z | z
    · rw [z]
      exact .one_left _
    · rw [z]
      exact plus_comm ..
  refine ⟨one_mem (Submonoid.closure _), fun a b => (Submonoid.closure _).mul_mem a b, ?_, ?_, ?_⟩
  · intro a b h _
    funext ⟨⟩
    exact cent a h (b ())
  · intro d h
    refine ⟨0, ?_⟩
    rintro ⟨⟩
    rw [mul_zero, neg_zero]
    rcases denominator_eq s d h with z | z
    · rw [z]
      exact A.one_degree ()
    · rw [z]
      exact plus_gr s
  · rintro d h ⟨⟩ ⟨⟩ x
    exact ⟨1, sub_eq_zero.mpr (cent d h (Morita.toEnd x)).eq⟩

variable {T : Morita.AlgebraMorphism A B}

lemma map_plus_eq_one (h : Morita.IsLocalization (Morita.generatedFamilies {s.projector}) T) :
    T.ring s.projector = 1 := by
  have u : IsUnit (T.ring s.projector) :=
    h.inverts (fun | () => s.projector) (Submonoid.subset_closure (Set.mem_singleton _)) ()
  exact u.mul_right_inj.mp (by rw [mul_one, ← map_mul, plus_sq])

lemma map_plus_class (h : Morita.IsLocalization (Morita.generatedFamilies {s.projector}) T) :
    T.mapCohomology s.projector.val = B.one () :=
  map_plus_eq_one s h

lemma map_involution_eq_one (h : Morita.IsLocalization (Morita.generatedFamilies {s.projector}) T) :
    T.ring s.val = 1 := by
  calc
    _ = T.ring s.projector * T.ring s.val := by rw [map_plus_eq_one s h,one_mul]
    _ = _ := by rw [← map_mul,plus_u,map_plus_eq_one s h]

lemma den_one (h : Morita.IsLocalization (Morita.generatedFamilies {s.projector}) T) (d)
    (m : d ∈ Morita.generatedFamilies {s.projector}) :
    T.mapCohomology (d ()).val = B.one (id ()) := by
  rcases denominator_eq s d m with z | z
  · rw [z]
    exact T.mapCohomology_one ()
  · rw [z]
    exact map_plus_class s h

def ofLocalization (h : Morita.IsLocalization (Morita.generatedFamilies {s.projector}) T) :
    Morita.PositiveFactor s where
  target := B
  map := T
  isLocalization := h
  image_eq_one := map_involution_eq_one s h
  surjective y := by
    obtain ⟨d, m, x, e⟩ := (h.post () ()).clearsDenominators y.val
    rw [den_one s h d m, Morita.id_cohomComp] at e
    exact ⟨Morita.toEnd x, e.symm⟩
  ker x z := by
    obtain ⟨d, m, e⟩ := ((moduleLocalization.bimoduleFractions h).pre () ()).kernel_torsion x.val z
    change x * d () = 0 at e

    rcases denominator_eq s d m with a | a
    · rw [a, mul_one] at e
      rw [e, zero_mul]
    · rw [a] at e
      rw [← double_plus, mul_add, e, add_zero]

def localizedPart : Morita.PositiveFactor s :=
  ofLocalization s (moduleLocalization.localize _ (ore s)).isLocalization

variable {s} {t : Morita.CentralInvolution B} {F : Morita.AlgebraMorphism A B}

lemma map_plus (h : F.ring s.val = t.val) : F.ring s.projector = t.projector := by
  rw [Morita.CentralInvolution.projector, map_smul, map_add, map_one, h,
      Morita.CentralInvolution.projector]

lemma invert_comp (h : F.ring s.val = t.val) (v : Morita.PositiveFactor t) :
    Morita.InvertsAll (Morita.generatedFamilies {s.projector}) (F.compose v.map) := by
  rintro d m ⟨⟩
  rcases denominator_eq s d m with a | a
  · rw [a, map_one]
    exact isUnit_one
  · have plus : F.mapCohomology s.projector.val = t.projector.val := map_plus h
    have eq : (F.compose v.map).onEnd () s.projector = 1 :=
      (F.compose_h v.map s.projector.val).trans ((congrArg v.map.mapCohomology plus).trans (map_plus_class t v.isLocalization))
    rw [a, eq]
    exact isUnit_one

def inducedMap (h : F.ring s.val = t.val) (p : Morita.PositiveFactor s)
    (v : Morita.PositiveFactor t) :
    Morita.LocalizationLift p.map (F.compose v.map) :=
  moduleLocalization.extendAlong p.isLocalization _ (invert_comp h v)

lemma base_change (h : F.ring s.val = t.val) (p : Morita.PositiveFactor s)
    (v : Morita.PositiveFactor t) :
    Morita.BaseChangeSquare F p.map v.map (inducedMap h p v).lift := by
  apply base_change_of_common_denominators F {s.projector} p.map v.map _ p.isLocalization
  · rw [Set.image_singleton, map_plus h]
    exact v.isLocalization
  · exact ⟨(inducedMap h p v).commutes.symm⟩

end

end OAI.CategoryTheory.BigradedDG.PositivePart

/-! On either side module localization is quotient by the kernel of the positive projector. Thus
simultaneous localization in both signs splits the module. -/

namespace OAI.CategoryTheory.BigradedDG.PositivePart

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Morita.Saturation Function

section Test

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

structure RealizesProjection (f : X → Y) (p : X → X) : Prop where
  add : ∀ x y, f (x+y) = f x + f y
  surjective : Surjective f
  map_projection : ∀ x, f (p x) = f x
  ker_le : ∀ x, f x = 0 → p x = 0

variable {f : X → Y} {p : X → X} {g : X → Z} {q : X → X}

lemma RealizesProjection.sub (a : RealizesProjection f p) (x y) : f (x-y) = f x - f y :=
  eq_sub_iff_add_eq.mpr (by rw [← a.add, sub_add_cancel])

lemma RealizesProjection.complement_eq_zero (a : RealizesProjection f p)
    (sum : ∀ x, p x + q x = x) (x) : f (q x) = 0 :=
  add_left_cancel (show f (p x) + f (q x) = f (p x) +
      0 by rw [← a.add, sum, a.map_projection, add_zero])

lemma RealizesProjection.bijective_pair (a : RealizesProjection f p) (b : RealizesProjection g q)
    (sum : ∀ x, p x + q x = x) :
    Bijective (fun x => (f x, g x)) := by

  constructor
  · intro x y e
    apply sub_eq_zero.mp
    have ef : f x = f y := congrArg Prod.fst e
    have eg : g x = g y := congrArg Prod.snd e
    rw [← sum (x-y), a.ker_le _ (by rw [a.sub, ef, sub_self]),
        b.ker_le _ (by rw [b.sub,eg,sub_self]),zero_add]
  · rintro ⟨y, z⟩
    obtain ⟨x, rfl⟩ := a.surjective y
    obtain ⟨w, rfl⟩ := b.surjective z
    exact ⟨p x + q w,by dsimp only; rw [a.add,b.add,a.complement_eq_zero sum,
      b.complement_eq_zero (q:=p) (fun x => by rw [add_comm,sum]),a.map_projection,b.map_projection,zero_add,add_zero]⟩

lemma RealizesProjection.transport (a : RealizesProjection f p) (h : Y → Z)
    (add : ∀ x y, h (x+y) = h x + h y)
    (iso : Bijective h)
    {g : X → Z} (e : ∀ x, g x = h (f x)) : RealizesProjection g p := by
  have zero : h 0 = 0 := by simpa using add 0 0
  exact ⟨by intros; rw [e,e,e,a.add,add], by rw [funext e]; exact iso.surjective.comp a.surjective,
    by intros; rw [e,e,a.map_projection], fun x z => a.ker_le x (iso.injective (by rw [zero,← e,z]))⟩

end Test

variable {A B : Morita.DGAlgebra} {s : Morita.CentralInvolution A} (p : Morita.PositiveFactor s)

lemma projects_left (r : Morita.RightAdjoint p.map) (X : Morita.Bimodule A B) :
    RealizesProjection (fun x : X.cohomology () () => r.generator () ⋈ x)
      (fun x => s.projector.val ▷ x) := by
  have w := (moduleLocalization.bimoduleFractions p.isLocalization).left X r () ()
  refine ⟨map_add _, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨d, m, x, e⟩ := w.clearsDenominators y
    rw [den_one s p.isLocalization d m, Morita.one_leftAction] at e
    exact ⟨x, e.symm⟩
  · intro x
    have e : p.map.mapCohomology s.projector.val = p.target.one (id ()) :=
      map_plus_class s p.isLocalization
    rw [← Morita.barPairing_balance, ← r.generator_turn, e, Morita.one_leftAction]
  · intro x z
    obtain ⟨d, m, e⟩ := w.kernel_torsion x z
    rcases denominator_eq s d m with a|a
    · rw [a] at e
      rw [show x = 0 from (Morita.one_leftAction x).symm.trans e, map_zero]
    · rwa [a] at e

lemma projects_right (X : Morita.Bimodule B A) :
    RealizesProjection (fun x : X.cohomology () () => x ⋈ p.map.mark ())
      (fun x => x ◁ s.projector.val) := by
  have w := (moduleLocalization.bimoduleFractions p.isLocalization).right X () ()
  refine ⟨by intros; rw [map_add, LinearMap.add_apply], ?_, ?_, ?_⟩
  · intro y
    obtain ⟨d, m, x, e⟩ := w.clearsDenominators y
    rw [den_one s p.isLocalization d m, Morita.rightAction_one] at e
    exact ⟨x, e.symm⟩
  · intro x
    have e : p.map.mapCohomology s.projector.val = p.target.one (id ()) :=
      map_plus_class s p.isLocalization
    rw [Morita.barPairing_balance, ← p.map.lift_mark, e, Morita.rightAction_one]
  · intro x z
    obtain ⟨d, m, e⟩ := w.kernel_torsion x z
    rcases denominator_eq s d m with a|a
    · rw [a] at e
      rw [show x = 0 from (Morita.rightAction_one x).symm.trans e, map_zero, LinearMap.zero_apply]
    · rwa [a] at e

lemma unit_projects_left (r : Morita.RightAdjoint p.map) (X : Morita.Bimodule A B) :
    RealizesProjection (fun x : X.cohomology () () => (r.insertUnitLeft X).cohomMap x)
      (fun x => s.projector.val ▷ x) :=
  (projects_left p r X).transport _ (map_add _) (p.map.barPairing_bij (r.bimodule ⊚ X) () ())
    r.insertUnitLeft_h

lemma complementary_left (s : Morita.CentralInvolution A) (X : Morita.Bimodule A B)
    (x : X.cohomology () ()) :
    s.projector.val ▷ x + (flip s).projector.val ▷ x = x := by
  rw [← LinearMap.add_apply, ← map_add]
  rw [show s.projector.val + (flip s).projector.val = A.one () from plus_flip s,
      Morita.one_leftAction]

lemma fixed_left (X : Morita.Bimodule A B) (x : X.cohomology () ()) (h : s.val.val ▷ x = x) :
    s.projector.val ▷ x = x := by
  change ((1/2 : ℂ) • (A.one () + s.val.val)) ▷ x = x
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, Morita.one_leftAction, h,
      half_smul_add_self]

lemma fixed_right (X : Morita.Bimodule B A) (x : X.cohomology () ()) (h : x ◁ s.val.val = x) :
    x ◁ s.projector.val = x := by
  change x ◁ ((1/2 : ℂ) • (A.one () + s.val.val)) = x
  rw [map_smul, map_add, Morita.rightAction_one, h, half_smul_add_self]

variable (n : Morita.PositiveFactor (flip s)) (r : Morita.RightAdjoint p.map)
  (t : Morita.RightAdjoint n.map)

private lemma split_of_bijective {P Q X : Morita.Bimodule A B} {f : Morita.DerivedMap X P}
    {g : Morita.DerivedMap X Q}
    (h : Bijective (fun x : X.cohomology () () => (f.cohomMap x, g.cohomMap x))) :
    Binary.Projection f g := by
  rintro ⟨⟩ ⟨⟩
  exact h

lemma split_left_unit (X : Morita.Bimodule A B) :
    Binary.Projection (r.insertUnitLeft X) (t.insertUnitLeft X) := by
  apply split_of_bijective
  exact (unit_projects_left p r X).bijective_pair (unit_projects_left n t X)
    (complementary_left s X)

lemma negative_eq_zero (X : Morita.Bimodule A B) (x : X.cohomology () ()) (h : s.val.val ▷ x = x) :
    (t.insertUnitLeft X).cohomMap x = 0 := by
  have e := (unit_projects_left n t X).complement_eq_zero (q := fun x => s.projector.val ▷ x)
    (fun x => (add_comm ..).trans (complementary_left s X x)) x
  rw [← fixed_left X x h]
  exact e

private def inclusionOfPointedSplit
    (X Y : Morita.PointedLeftModule A ()) {Z : Morita.Bimodule A Morita.scalarAlgebra}
    (f : Morita.DerivedMap X.bimodule Y.bimodule) (g : Morita.DerivedMap X.bimodule Z)
    (c : Binary.Projection f g)
    (m : f.cohomMap X.point = Y.point) (z : g.cohomMap X.point = 0) :
    Morita.TensorInjection Y X where
  inc := ⟨Binary.leftProjection f g c,
    by rw [← m]; exact Binary.leftProjection_h f g c X.point z⟩
  tensor_injective M := Binary.leftProjection_inj f g c M () ()

private def inclusionOfSplit
    (X : Morita.PointedLeftModule A ()) {Y Z : Morita.Bimodule A Morita.scalarAlgebra}
    (f : Morita.DerivedMap X.bimodule Y) (g : Morita.DerivedMap X.bimodule Z)
    (c : Binary.Projection f g) {y : Y.cohomology () ()} (m : f.cohomMap X.point = y)
      (z : g.cohomMap X.point = 0) (gr : Morita.Homogeneous 0 y) :
    Morita.TensorInjection ⟨Y, y, gr⟩ X :=
  inclusionOfPointedSplit X ⟨Y, y, gr⟩ f g c m z

def positiveInclusion
    (X : Morita.PointedLeftModule A ()) (h : s.val.val ▷ X.point = X.point) :
    Morita.TensorInjection (p.map.pointedBimodule.comp ((r.atPt ()).comp X)) X := by
  dsimp only [Morita.QuasiFunctor.pointedBimodule, Morita.QuasiFunctor.pointedAt,
      Morita.RightAdjoint.atPt, Morita.PointedBimodule.comp]
  exact inclusionOfSplit X (r.insertUnitLeft X.bimodule) (t.insertUnitLeft X.bimodule)
    (split_left_unit p n r t X.bimodule) (r.insertUnitLeft_h X.point) (negative_eq_zero n t X.bimodule X.point h)
    ((p.map.degree_mark ()).barPairing_zero ((r.generator_gr ()).barPairing_zero X.point_degree))

end

end OAI.CategoryTheory.BigradedDG.PositivePart

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace PositivePart

variable {A : Morita.DGAlgebra} {s : Morita.CentralInvolution A}

lemma eq_zero_of_projects_zero (p : Morita.PositiveFactor s) (X : Morita.PointedRightModule A ())
    (h : X.point ◁ s.val.val = X.point)
    (z : (X.comp p.map.pointedBimodule).point = 0) : X.point = 0 := by
  rw [← fixed_right X.bimodule X.point h]
  exact (projects_right p X.bimodule).ker_le X.point z

def pointedInclusion (p : Morita.PositiveFactor s) (d : Morita.RightAdjoints)
    (X : Morita.PointedLeftModule A ()) (h : s.val.val ▷ X.point = X.point) :
    Morita.TensorInjection (p.map.pointedBimodule.comp (d.ext p.map X)) X :=
  positiveInclusion p (localizedPart (flip s)) (d.chooseAdjoint p.map) (d.chooseAdjoint _) X h

def ofLocalizations (ups : ∀ {A : Morita.DGAlgebra}, (s : Morita.CentralInvolution A) →
      Morita.PositiveFactor s) :
    Morita.PositiveFactors where
  factor := ups
  baseChange _F h := ⟨_, base_change h (ups _) (ups _)⟩
  reflects_zero h := eq_zero_of_projects_zero (ups _) _ h
  inclusion d {_ s X} h := ⟨pointedInclusion (ups s) d X h⟩

end PositivePart

def positiveProjection : Morita.PositiveFactors := PositivePart.ofLocalizations PositivePart.localizedPart

end

end OAI.CategoryTheory.BigradedDG
