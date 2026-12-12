import OAI.Algebra.Graded.KoszulDuality.DiagonalResolution
import OAI.Geometry.ExoticSphere.JetBounds.Corner

/-!
Based modules give differential graded modules. Changes of homogeneous basis transport the
corresponding models of homology.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X Y Z : BasedComplex}

def basedComplexPair (f : X → Y → Coefficients Z)
    (wt : ∀ x y, Z.IsHomogeneous (X.degree x + Y.degree y) (f x y))
    (diff : ∀ x y, extend (f x y) Z.d = (⨍ₘ u ← X.d x, f u y) + X.sign x • extend (Y.d y) (f x)) :
    Pairing X.chain Y.chain Z.chain where
  e := extend₂ f
  deg := fun _ _ _ _ hx hy => BasedComplex.mem_grade.mpr <|
    BasedComplex.IsHomogeneous.extend fun x h => BasedComplex.IsHomogeneous.extend fun y k =>
      BasedComplex.mem_grade.mp hx x h ▸ BasedComplex.mem_grade.mp hy y k ▸ wt x y
  diff := fun i a ha b => by
    change extend (extend₂ f a b) Z.d = extend₂ f (extend a X.d) b +
      KoszulDuality.sign i.1 • extend₂ f a (extend b Y.d)
    set_option backward.isDefEq.respectTransparency false in simp only [extend₂_apply, extend_extend, diff, extend_fadd, extend_fsmul, X.move_sign (BasedComplex.mem_grade.mp ha)]
    simp_rw [swap b (X.d _)]

theorem seq {X Y Z K T : Type} (p : X → Y → Coefficients Z) (q : Z → K → Coefficients T)
    (a : Coefficients X) (b : Coefficients Y) (c : Coefficients K) :
    extend₂ q (extend₂ p a b) c =
      ⨍ₘ x ← a, ⨍ₘ y ← b, ⨍ₘ z ← c, ⨍ₘ w ← p x y, q w z := by
  simp only [extend₂_apply, extend_extend]; simp_rw [swap (p _ _) c]

variable {I : Type} {C : PositiveCategory I}

def rightModulePair (M : KoszulDuality.RightModule C) (i j : I) :=
  basedComplexPair (Y := C.hom i j) M.act M.degree (fun x a => by
    change _ = _ + _ • extend 0 _
    rw [extend_zero, smul_zero, add_zero, M.d])

def leftModulePair (N : KoszulDuality.LeftModule C) (i j : I) :=
  basedComplexPair (X := C.hom i j) N.act N.degree (fun a x => by
    change _ = extend 0 _ + KoszulDuality.sign 0 • _
    rw [extend_zero, KoszulDuality.sign_zero, one_smul, zero_add, N.d])

set_option backward.isDefEq.respectTransparency false in
def PositiveCategory.dg (C : PositiveCategory I) : Morita.IndexedCategory I where
  homComplex i j := (C.hom j i).chain
  compPair i j k := rightModulePair (C.delta.rightModule k) j i
  assoc x y z := by
    change extend₂ C.comp x (extend₂ C.comp y z) = extend₂ C.comp (extend₂ C.comp x y) z
    erw [seq]
    simp only [extend₂_apply, extend_extend, C.assoc]
  id i := ⌜C.one i⌝
  id_degree i := BasedComplex.mem_grade.mpr (.basisVec (by change intShift (C.q _) = 0; rw [C.qone]; rfl))
  id_closed _ := by change extend _ (fun _ => 0 : _ → Coefficients _) = _; apply extend_const_zero
  id_comp i j x := by change extend₂ C.comp _ x = _; simp [extend₂_apply,funext (@C.left j i)]
  comp_id i j x := by change extend₂ C.comp x _ = _; simp [extend₂_apply]

open OAI.CategoryTheory.DGCat.TensorUnit

def scalarRight (G : Cochain) : Pairing G scalarComplex G where
  e := (scalarAction G).e.flip
  deg := fun _ _ _ _ h k => by rw [add_comm]; exact (scalarAction G).deg k h
  diff := fun _ x _ a => by
    change G.d ((show ℂ from a) • x) = (show ℂ from a) • G.d x + _ • (0 : ℂ) • x
    simp

set_option backward.isDefEq.respectTransparency false in
def RightModule.dgModule (M : KoszulDuality.RightModule C) : Morita.RightModule C.dg where
  underlying :=
    { C := fun i _ => (M.G i).chain
      rightAct := fun i j _ => rightModulePair M j i
      leftAct := fun _ _ _ => scalarAction _
      assocLeft := @fun _ _ _ _ a b x => (mul_smul (show ℂ from a) (show ℂ from b) x).symm
      assocRight := fun _ x y z => by
        change extend₂ M.act x (extend₂ C.comp y z) = extend₂ M.act (extend₂ M.act x y) z
        erw [seq]
        simp only [extend₂_apply, extend_extend, M.assoc]
      assoc' := fun a x y => by
        change extend₂ M.act ((show ℂ from a) • x) y = (show ℂ from a) • extend₂ M.act x y
        erw [map_smul, LinearMap.smul_apply] }
  unital :=
    ⟨fun _ _ x => by
      change extend₂ M.act x ⌜C.one _⌝ = _
      simp [extend₂_apply],
     fun _ _ x => one_smul ℂ x⟩

set_option backward.isDefEq.respectTransparency false in
def LeftModule.dgModule (N : KoszulDuality.LeftModule C) : Morita.LeftModule C.dg where
  underlying :=
    { C := fun _ i => (N.G i).chain
      leftAct := fun _ i j => leftModulePair N j i
      rightAct := fun _ _ _ => scalarRight _
      assocLeft := @fun _ _ _ _ x y z => by
        change extend₂ N.act x (extend₂ N.act y z) = extend₂ N.act (extend₂ C.comp x y) z
        erw [seq]
        simp only [extend₂_apply, extend_extend, N.assoc]
      assocRight := fun _ x a b => by
        change ((show ℂ from a) * (show ℂ from b)) • x = (show ℂ from b) • (show ℂ from a) • x
        rw [mul_comm, mul_smul]
      assoc' := fun x y a => (map_smul (extend₂ N.act x) (show ℂ from a) y).symm }
  unital :=
    ⟨fun _ _ x => one_smul ℂ x,
     fun _ i x => by
      change extend₂ N.act ⌜C.one _⌝ x = _
      simp [extend₂_apply, funext (@N.one i)]⟩

variable {M M' : KoszulDuality.RightModule C}

def RightModule.Map.dgModule (f : M.Map M') : Morita.BimoduleMap M.dgModule M'.dgModule where
  underlying :=
    { f := fun i _ => (f.g i).toHom
      right_natural := fun _ _ _ x a => by
        change extend (extend₂ M.act x a) _ = extend₂ M'.act (extend x _) a
        set_option backward.isDefEq.respectTransparency false in simp only [extend₂_apply, extend_extend, f.act]
        simp_rw [swap a ((f.g _).m _)]
      left_natural := fun i _ _ a x => extend_smul (c := (show ℂ from a)) x (f.g i).m }

theorem RightModule.Map.quasi (f : M.Map M') (q : ∀ i, (f.g i).Quasi) : f.dgModule.QuasiIso := by
  intro _ i
  rw [quasi_iff_total]
  exact q i

def IsDegreeZero (G : BasedComplex) : Prop := ∀ x, (G.degree x).1 = 0

theorem PositiveCategory.isDegreeZero (C : PositiveCategory I) (i j : I) :
    IsDegreeZero (C.hom i j) := fun _ => rfl

namespace IsDegreeZero

theorem diff (h : IsDegreeZero X) (x : X) : X.d x = 0 := by
  apply SupportedOn.empty
  intro y hy
  have e := congrArg Prod.fst (X.degreeD x y hy)
  simp [h x, h y, homShift] at e

theorem closed (h : IsDegreeZero X) (a : Coefficients X) : extend a X.d = 0 :=
  extend_vanish fun x _ => h.diff x

def write (h : IsDegreeZero X) : Coefficients X →ₗ[ℂ] X.H where
  toFun a := X.cls a (h.closed a)
  map_add' _ _ := X.cls_add ..
  map_smul' _ _ := X.cls_smul ..

theorem bij (h : IsDegreeZero X) : Function.Bijective h.write := by
  constructor
  · intro a b e
    obtain ⟨c, p⟩ := BasedComplex.cls_eq.mp e
    rw [h.closed] at p
    exact sub_eq_zero.mp p.symm
  · intro z
    obtain ⟨a, _, rfl⟩ := BasedComplex.cls_surj z
    exact ⟨a, rfl⟩

theorem gr_write (h : IsDegreeZero X) (a : Coefficients X) (g) :
    Morita.Homogeneous g (h.write a) ↔ X.IsHomogeneous g a := by
  refine ⟨fun e => ?_, BasedComplex.gr_cls⟩
  obtain ⟨b, _, hb, p⟩ := BasedComplex.cls_surj_at e
  exact h.bij.injective (show h.write b = h.write a from p) ▸ hb

end IsDegreeZero

/-- Based comparison with a cohomology group. -/
structure HomologyBasis (X : BasedComplex) (V : Cochain) where
  coordinates : Coefficients X →ₗ[ℂ] Morita.Cohomology V
  bij : Function.Bijective coordinates
  gr (a : Coefficients X) (g) : Morita.Homogeneous g (coordinates a) ↔ X.IsHomogeneous g a

def IsDegreeZero.homologyBasis (h : IsDegreeZero X) : HomologyBasis X X.chain :=
  ⟨h.write, h.bij, h.gr_write⟩

namespace HomologyBasis

variable {V W : Cochain}

def inv (r : HomologyBasis X V) : Morita.Cohomology V →ₗ[ℂ] Coefficients X :=
  (LinearEquiv.ofBijective r.coordinates r.bij).symm

@[scoped simp] theorem coordinates_inv (r : HomologyBasis X V) (x : Morita.Cohomology V) :
    r.coordinates (r.inv x) = x := (LinearEquiv.ofBijective r.coordinates r.bij).apply_symm_apply x

@[scoped simp] theorem inv_coordinates (r : HomologyBasis X V) (a : Coefficients X) :
    r.inv (r.coordinates a) = a := (LinearEquiv.ofBijective r.coordinates r.bij).symm_apply_apply a

def transport (r : HomologyBasis X V) (f : Morita.CohomologyMap V W) (b : Function.Bijective f) :
    HomologyBasis X W where
  coordinates := f.toLinearMap.comp r.coordinates
  bij := b.comp r.bij
  gr a g := by
    change Morita.Homogeneous _ (f _) ↔ _
    rw [← r.gr]
    refine ⟨fun e => ?_, fun e => f.map_degree e⟩
    simpa only [Morita.CohomologyMap.inv_apply] using (f.inv b).map_degree e

def changeTo (r : HomologyBasis X V) (s : HomologyBasis X W) : Morita.CohomologyMap V W where
  toLinearMap := s.coordinates.comp r.inv
  graded := fun g x h => (s.gr _ g).mpr ((r.gr _ g).mp (by simpa))

theorem bij_change (r : HomologyBasis X V) (s : HomologyBasis X W) :
    Function.Bijective (r.changeTo s) :=
  s.bij.comp (LinearEquiv.ofBijective _ r.bij).symm.bijective

theorem change_coordinates (r : HomologyBasis X V) (s : HomologyBasis X W) (a : Coefficients X) :
    r.changeTo s (r.coordinates a) = s.coordinates a := congrArg s.coordinates (r.inv_coordinates a)

end HomologyBasis

open scoped OAI.CategoryTheory.BigradedDG.Morita

/-- Based comparison of categories. -/
structure HomologyModel (C : PositiveCategory I) (A : Morita.IndexedCategory I) where
  r (i j : I) : HomologyBasis (C.hom i j) (A.homComplex j i)
  mul {i j k} (a : Coefficients (C.A i j)) (b : Coefficients (C.A j k)) :
    (r i k).coordinates (extend₂ C.comp a b) = (r i j).coordinates a ⋄ (r j k).coordinates b
  one (i) : (r i i).coordinates ⌜C.one i⌝ = A.one i

def PositiveCategory.homologyModel (C : PositiveCategory I) : HomologyModel C C.dg where
  r i j := (C.isDegreeZero i j).homologyBasis
  mul _ _ := rfl
  one _ := rfl

end

end OAI.Algebra.Graded.KoszulDuality
