import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors

/-!
A product on graded cohomology carries unit and associativity isomorphisms natural in every degree.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

/-! ## Slot stacking at cohomology level -/

namespace OAI.CategoryTheory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG BigradedDG.Morita.BundledCategory

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

/-- Two endomorphisms agree up to conjugation. -/
def BigradedDG.Morita.IsConjugate {I : Type} {A : Morita.IndexedCategory I} {x y : I}
    (a : A.cohomHom x x) (b : A.cohomHom y y) :=
  ∃ p : Morita.CohomologyIso A x y, p.Square p a b

namespace BigradedDG.Morita.IsConjugate
variable {I : Type} {A : IndexedCategory I} {x y z : I}
variable {a : A.cohomHom x x} {b : A.cohomHom y y} {c : A.cohomHom z z}

lemma refl (a : A.cohomHom x x) : IsConjugate a a := ⟨_, .refl a⟩

lemma symm (h : IsConjugate a b) : IsConjugate b a := by
  obtain ⟨_, q⟩ := h
  exact ⟨_, q.symm⟩

lemma trans (h : IsConjugate a b) (k : IsConjugate b c) : IsConjugate a c := by
  obtain ⟨_, p⟩ := h
  obtain ⟨_, q⟩ := k
  exact ⟨_, p.trans q⟩

lemma arrow (h : IsConjugate a b) {J : Type} {B : IndexedCategory J} {f}
    (F : Morita.QuasiFunctor A B f) :
    IsConjugate (F.mapCohomology a) (F.mapCohomology b) := by
  obtain ⟨_, q⟩ := h
  exact ⟨_, q.map F⟩

end BigradedDG.Morita.IsConjugate

variable {S T V : Morita.BundledCategory}

lemma BigradedDG.Morita.IsConjugate.map {x y : S} {a : S.cohomology x x} {b : S.cohomology y y}
    (h : Morita.IsConjugate a b) (F : S ⥤ₕ T) : Morita.IsConjugate (F.mapCohomology a)
      (F.mapCohomology b) :=
  h.arrow F.underlying

lemma BigradedDG.Morita.IsConjugate.eq {z : S.Center} {x y : S} {a : S.cohomology x x}
    (h : Morita.IsConjugate a (z.cls y)) : a = z.cls x := by
  obtain ⟨p, e⟩ := h
  exact z.contra p e

namespace BigradedDG.Morita.BundledCategory.CohomologyNatIso

lemma conjugateMaps {F G : S ⥤ₕ T} (p : CohomologyNatIso F G) {x} (a : S.cohomology x x) :
    IsConjugate (F.mapCohomology a) (G.mapCohomology a) := ⟨_, p.naturality _⟩

/-- A unit-identity induces a map into the center. -/
def focus {F : S ⥤ₕ S} (p : CohomologyNatIso F S.identity)
    {R : Type} [Ring R] [_root_.Algebra ℂ R]
    (g : ∀ x : S, R →ₐ[ℂ] DegreeZeroEnd S.underlying (F.obj x))
    (natural : ∀ r {x y} (a : S.cohomology x y),
      (g y r).cls ⋄ F.mapCohomology a = F.mapCohomology a ⋄ (g x r).cls) : R →ₐ[ℂ] S.Center :=
  Center.lift (fun x => (p.app x).conjugateEnd.comp (g x)) (by
    intro r x y a
    have sq : CohomologyIso.Square (p.app x) (p.app y) (F.mapCohomology a) a := by
      have v := p.naturality a
      rw [identity_h] at v
      exact v
    have h := ((p.app y).conjugateEnd_square (g y r)).mul sq
    rw [natural] at h
    exact h.unique (sq.mul ((p.app x).conjugateEnd_square (g x r))))

end BigradedDG.Morita.BundledCategory.CohomologyNatIso

namespace BigradedDG.Morita.BundledCategory.QuasiFunctor
section R
variable (m : Bifunctor V S V) {u : S} (ρ : CohomologyNatIso (m.left u) V.identity)

/-- Right-end insertion, from any right unitor. -/
def injectR : DegreeZeroEnd S.underlying u →ₐ[ℂ] V.Center :=
  ρ.focus (fun x => (m.right x).mapEnd u)
    (fun b {_ _} a => m.commute a _ (.inr b.gr))

lemma injectR_square (a : DegreeZeroEnd S.underlying u) (x) :
    CohomologyIso.Square (ρ.app x) (ρ.app x) ((m.right x).mapCohomology a.cls)
      ((m.injectR ρ a).cls x) :=
  (ρ.app x).conjugateEnd_square ((m.right x).mapEnd _ a)

end R

section L
variable (m : Bifunctor S V V) {u : S} (l : CohomologyNatIso (m.right u) V.identity)

def injectL : DegreeZeroEnd S.underlying u →ₐ[ℂ] V.Center :=
  l.focus (fun x => (m.left x).mapEnd u)
    (fun b {_ _} a => (m.commute _ a (.inl b.gr)).symm)

lemma injectL_square (a : DegreeZeroEnd S.underlying u) (x) :
    CohomologyIso.Square (l.app x) (l.app x) ((m.left x).mapCohomology a.cls)
      ((m.injectL l a).cls x) :=
  (l.app x).conjugateEnd_square ((m.left x).mapEnd _ a)

end L

variable (m : Bifunctor S S S) {u : S} (l : CohomologyNatIso (m.right u) S.identity)
  (ρ : CohomologyNatIso (m.left u) S.identity)

include l in
lemma injectR_vac (a : DegreeZeroEnd S.underlying u) : (m.injectR ρ a).at u = a := by
  apply DegreeZeroEnd.unique
  have w := l.conjugateMaps a.cls
  rw [identity_h] at w
  exact (w.symm.trans ⟨_, m.injectR_square ρ a u⟩).eq.symm

include ρ in
lemma injectL_vac (a : DegreeZeroEnd S.underlying u) : (m.injectL l a).at u = a := by
  apply DegreeZeroEnd.unique
  have w := ρ.conjugateMaps a.cls
  rw [identity_h] at w
  exact (w.symm.trans ⟨_, m.injectL_square l a u⟩).eq.symm

end BigradedDG.Morita.BundledCategory.QuasiFunctor

set_option genInjectivity false

/-- Associativity of an action relative to a product. -/
structure GradedTensor.Associator (m : Bifunctor V S V) (p : Bifunctor S S S) where
  app (x y z) : V.Iso (m.obj₂ (m.obj₂ x y) z) (m.obj₂ x (p.obj₂ y z))
  naturality {x y z x' y' z'} (a : V.cohomology x x') (b : S.cohomology y y') (c : S.cohomology z z') :
    Morita.CohomologyIso.Square (app x y z) (app x' y' z')
      (m.mapCohomology₂ (m.mapCohomology₂ a b) c) (m.mapCohomology₂ a (p.mapCohomology₂ b c))

/-- Stacking with associativity and units on cohomology. -/
structure GradedTensor (S : Morita.BundledCategory) where
  unit : S
  tensor : Bifunctor S S S
  rightUnitor : CohomologyNatIso (tensor.left unit) S.identity
  leftUnitor : CohomologyNatIso (tensor.right unit) S.identity
  associator : GradedTensor.Associator tensor tensor

namespace GradedTensor
variable (W : GradedTensor S)

/-- Action on V, from right. -/
structure RightAction (V : Morita.BundledCategory) where
  act : Bifunctor V S V
  rightUnitor : CohomologyNatIso (act.left W.unit) V.identity
  associator : Associator act W.tensor

abbrev selfRightAction : W.RightAction S := ⟨W.tensor, W.rightUnitor, W.associator⟩

abbrev UnitEnd := Morita.DegreeZeroEnd S.underlying W.unit

abbrev RightAction.centralAction {W : GradedTensor S} (M : W.RightAction V) :
    W.UnitEnd →ₐ[ℂ] V.Center :=
  M.act.injectR M.rightUnitor

abbrev rightActionOfUnitEnd : W.UnitEnd →ₐ[ℂ] S.Center := W.tensor.injectR W.rightUnitor

abbrev leftActionOfUnitEnd : W.UnitEnd →ₐ[ℂ] S.Center := W.tensor.injectL W.leftUnitor

def BalancedAt (a : W.UnitEnd) (x : S) : Prop :=
  (W.leftActionOfUnitEnd a).at x = (W.rightActionOfUnitEnd a).at x

lemma rightActionOfUnitEnd_unit (a : W.UnitEnd) : (W.rightActionOfUnitEnd a).at W.unit = a :=
  W.tensor.injectR_vac W.leftUnitor W.rightUnitor a

lemma leftActionOfUnitEnd_unit (a : W.UnitEnd) : (W.leftActionOfUnitEnd a).at W.unit = a :=
  W.tensor.injectL_vac W.leftUnitor W.rightUnitor a

lemma unit_balancedAt (a : W.UnitEnd) : W.BalancedAt a W.unit :=
  (W.leftActionOfUnitEnd_unit a).trans (W.rightActionOfUnitEnd_unit a).symm

lemma RightAction.centralAction_eq_up_to_iso {W : GradedTensor S} (M : W.RightAction V)
    (a : W.UnitEnd) (x) :
    Morita.IsConjugate ((M.act.right x).mapCohomology a.cls) ((M.centralAction a).cls x) :=
  ⟨_, M.act.injectR_square M.rightUnitor a x⟩

lemma rightAction_eq_up_to_iso (a : W.UnitEnd) (x) :
    Morita.IsConjugate ((W.tensor.right x).mapCohomology a.cls)
      ((W.rightActionOfUnitEnd a).cls x) :=
  W.selfRightAction.centralAction_eq_up_to_iso a x

lemma leftAction_eq_up_to_iso (a : W.UnitEnd) (x) :
    Morita.IsConjugate ((W.tensor.left x).mapCohomology a.cls) ((W.leftActionOfUnitEnd a).cls x) :=
  ⟨_, W.tensor.injectL_square W.leftUnitor a x⟩

namespace Associator
variable {m : Bifunctor V S V} {p : Bifunctor S S S} (t : Associator m p)

lemma first_naturality {x x'} (a : V.cohomology x x') (y z) :
    Morita.CohomologyIso.Square (t.app x y z) (t.app x' y z)
      ((m.left z).mapCohomology ((m.left y).mapCohomology a))
        ((m.left (p.obj₂ y z)).mapCohomology a) := by
  have h := t.naturality a (S.one y) (S.one z)
  rw [p.mapCohomology₂_one] at h
  rw [QuasiFunctor.left_h, QuasiFunctor.left_h, QuasiFunctor.left_h]; exact h

lemma mid_naturality (x) {y y'} (b : S.cohomology y y') (z) :
    Morita.CohomologyIso.Square (t.app x y z) (t.app x y' z)
      ((m.left z).mapCohomology ((m.right x).mapCohomology b)) ((m.right x).mapCohomology
          ((p.left z).mapCohomology b)) := by
  rw [QuasiFunctor.left_h, QuasiFunctor.right_h, QuasiFunctor.right_h, QuasiFunctor.left_h]
  exact t.naturality (V.one x) b (S.one z)

lemma last_naturality (x y) {z z'} (c : S.cohomology z z') :
    Morita.CohomologyIso.Square (t.app x y z) (t.app x y z')
      ((m.right (m.obj₂ x y)).mapCohomology c) ((m.right x).mapCohomology
          ((p.right y).mapCohomology c)) := by
  have h := t.naturality (V.one x) (S.one y) c
  rw [m.mapCohomology₂_one] at h
  rw [QuasiFunctor.right_h, QuasiFunctor.right_h, QuasiFunctor.right_h]; exact h

end Associator

lemma BalancedAt.cls {W : GradedTensor S} {a : W.UnitEnd} {x} (h : W.BalancedAt a x) :
    (W.leftActionOfUnitEnd a).cls x = (W.rightActionOfUnitEnd a).cls x :=
  congrArg Morita.DegreeZeroEnd.cls h

namespace RightAction
variable {W} (M : W.RightAction V)

lemma right_centralAction (a : W.UnitEnd) (x y) :
    (M.act.right x).mapEnd y ((W.rightActionOfUnitEnd a).at y) = (M.centralAction a).at
      (M.act.obj₂ x y) := by
  apply Morita.DegreeZeroEnd.unique
  have h := (M.associator.last_naturality x y a.cls).symm
  exact ((((W.rightAction_eq_up_to_iso a y).symm.map (M.act.right x)).trans ⟨_, h⟩).trans
      (M.centralAction_eq_up_to_iso a _)).eq

lemma balanced_action (a : W.UnitEnd) (x y) :
    Morita.IsConjugate ((M.act.left y).mapCohomology ((M.centralAction a).cls x))
      ((M.act.right x).mapCohomology ((W.leftActionOfUnitEnd a).cls y)) :=
  ((M.centralAction_eq_up_to_iso a x).symm.map (M.act.left y)).trans
    (Morita.IsConjugate.trans ⟨_, M.associator.mid_naturality x a.cls y⟩
        ((W.leftAction_eq_up_to_iso a y).map (M.act.right x)))

lemma left_centralAction {a : W.UnitEnd} (x) {y} (s : W.BalancedAt a y) :
    (M.act.left y).mapEnd x ((M.centralAction a).at x) = (M.centralAction a).at
      (M.act.obj₂ x y) := by
  apply Morita.DegreeZeroEnd.unique
  have e :
      (M.act.right x).mapCohomology ((W.rightActionOfUnitEnd a).cls y) = (M.centralAction a).cls
        (M.act.obj₂ x y) :=
    congrArg Morita.DegreeZeroEnd.cls (M.right_centralAction a x y)
  have h := M.balanced_action a x y
  rw [s.cls, e] at h
  exact h.eq

end RightAction

lemma right_rightActionOfUnitEnd (a : W.UnitEnd) (x y) :
    (W.tensor.right x).mapEnd y ((W.rightActionOfUnitEnd a).at y) = (W.rightActionOfUnitEnd a).at
      (W.tensor.obj₂ x y) :=
  W.selfRightAction.right_centralAction ..

lemma left_rightActionOfUnitEnd {a : W.UnitEnd} (x) {y} (s : W.BalancedAt a y) :
    (W.tensor.left y).mapEnd x ((W.rightActionOfUnitEnd a).at x) = (W.rightActionOfUnitEnd a).at
      (W.tensor.obj₂ x y) :=
  W.selfRightAction.left_centralAction x s

lemma left_leftActionOfUnitEnd (a : W.UnitEnd) (x y) :
    (W.tensor.left y).mapEnd x ((W.leftActionOfUnitEnd a).at x) = (W.leftActionOfUnitEnd a).at
      (W.tensor.obj₂ x y) := by
  apply Morita.DegreeZeroEnd.unique
  have h := W.associator.first_naturality a.cls x y
  exact ((((W.leftAction_eq_up_to_iso a x).symm.map (W.tensor.left y)).trans ⟨_, h⟩).trans
      (W.leftAction_eq_up_to_iso a _)).eq

namespace BalancedAt
variable {W} {a : W.UnitEnd} {x y : S}

lemma tensor (h : W.BalancedAt a x) (k : W.BalancedAt a y) :
    W.BalancedAt a (W.tensor.obj₂ x y) :=
  (W.left_leftActionOfUnitEnd a x y).symm.trans
    ((congrArg ((W.tensor.left y).mapEnd x) h).trans (W.left_rightActionOfUnitEnd x k))

lemma of_split_mono (h : W.BalancedAt a y) (i : S.cohomology x y) (r : S.cohomology y x)
    (e : r ⋄ i = S.one x) :
    W.BalancedAt a x := by
  apply Morita.DegreeZeroEnd.unique
  change (W.leftActionOfUnitEnd a).cls x = (W.rightActionOfUnitEnd a).cls x
  rw [← (W.leftActionOfUnitEnd a).at_retract _ _ e, h.cls, (W.rightActionOfUnitEnd a).at_retract _ _
      e]

lemma change (h : W.BalancedAt a x) {g} (p : S.ShiftedIso x y g) :
    W.BalancedAt a y := h.of_split_mono _ _ p.cancel.1

end BalancedAt

namespace RightAction
variable {W}
variable (M N : W.RightAction V)

/-- Commutation comparison, natural in all degrees separately. -/
structure CommutesWith where
  app (x y z) : V.Iso (N.act.obj₂ (M.act.obj₂ x y) z) (M.act.obj₂ (N.act.obj₂ x z) y)
  naturality {x y z x' y' z'} (a : V.cohomology x x') (b : S.cohomology y y') (c : S.cohomology z z')
    (gr : Morita.Homogeneous 0 b ∨ Morita.Homogeneous 0 c) :
    Morita.CohomologyIso.Square (app x y z) (app x' y' z')
      (N.act.mapCohomology₂ (M.act.mapCohomology₂ a b) c) (M.act.mapCohomology₂ (N.act.mapCohomology₂ a c) b)

variable {M N}

lemma CommutesWith.mid_naturality (p : M.CommutesWith N) (x) {y y'} (b : S.cohomology y y') (z) :
    Morita.CohomologyIso.Square (p.app x y z) (p.app x y' z)
      ((N.act.left z).mapCohomology ((M.act.right x).mapCohomology b))
      ((M.act.right (N.act.obj₂ x z)).mapCohomology b) := by
  have h := p.naturality (V.one x) b (S.one z) (.inr (S.underlying.one_degree z))
  rw [N.act.mapCohomology₂_one] at h
  rw [QuasiFunctor.left_h, QuasiFunctor.right_h, QuasiFunctor.right_h]
  exact h

lemma CommutesWith.centralAction (p : M.CommutesWith N) (a : W.UnitEnd) (x z) :
    (N.act.left z).mapEnd x ((M.centralAction a).at x) = (M.centralAction a).at
      (N.act.obj₂ x z) := by
  apply Morita.DegreeZeroEnd.unique
  have h := p.mid_naturality x a.cls z
  exact ((((M.centralAction_eq_up_to_iso a x).symm.map (N.act.left z)).trans ⟨_, h⟩).trans
      (M.centralAction_eq_up_to_iso a _)).eq

end RightAction

variable {V' : Morita.BundledCategory} (W' : GradedTensor T)

def MapsUnitEnd (F : S ⥤ₕ T) (a : W.UnitEnd) (b : W'.UnitEnd) : Prop :=
  Morita.IsConjugate (F.mapCohomology a.cls) b.cls

/-- Compatible with an acting `GradedTensor` functor F. -/
structure RightAction.Equivariance {W : GradedTensor S} {W' : GradedTensor T}
    (M : W.RightAction V) (N : W'.RightAction V') (F : S ⥤ₕ T) (G : V ⥤ₕ V') where
  app (x y) : V'.Iso (G.obj (M.act.obj₂ x y)) (N.act.obj₂ (G.obj x) (F.obj y))
  naturality {x y x' y'} (a : V.cohomology x x') (b : S.cohomology y y') :
    Morita.CohomologyIso.Square (app x y) (app x' y') (G.mapCohomology (M.act.mapCohomology₂ a b)) (N.act.mapCohomology₂ (G.mapCohomology a) (F.mapCohomology b))

/-- Compatible with stacking (no unitor data or assumptions). -/
abbrev PreservesTensor (F : S ⥤ₕ T) : Type :=
  W.selfRightAction.Equivariance W'.selfRightAction F F

/-- Compatible up to reversal (again no unitors). -/
structure ReversesTensor (F : S ⥤ₕ T) where
  app (x y) : T.Iso (F.obj (W.tensor.obj₂ x y)) (W'.tensor.obj₂ (F.obj y) (F.obj x))
  naturality {x y x' y'} (a : S.cohomology x x') (b : S.cohomology y y') (gr : Morita.Homogeneous 0 a ∨ Morita.Homogeneous 0 b) :
    Morita.CohomologyIso.Square (app x y) (app x' y') (F.mapCohomology (W.tensor.mapCohomology₂ a b)) (W'.tensor.mapCohomology₂ (F.mapCohomology b) (F.mapCohomology a))

variable {W W'} {F : S ⥤ₕ T} {a : W.UnitEnd} {b : W'.UnitEnd}

namespace RightAction.Equivariance
variable {M : W.RightAction V} {N : W'.RightAction V'} {G : V ⥤ₕ V'}

def ofNatIso
    (p : CohomologyNatIso (G.after M.act) (N.act.after (G.tensor F))) :
    M.Equivariance N F G where
  app x y := p.app (x, y)
  naturality a b := by
    have h := p.square₂ a b
    rw [QuasiFunctor.plug_mapCohomology₂, QuasiFunctor.after_mapCohomology₂] at h
    exact h

variable (p : M.Equivariance N F G)

def left (y) :
    CohomologyNatIso (G.after (M.act.left y)) ((N.act.left (F.obj y)).after G) where
  app x := p.app x y
  naturality c := by
    have h := p.naturality c (S.one y)
    rw [F.h_one] at h
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ G, QuasiFunctor.left_h, QuasiFunctor.left_h]
    exact h

def right (x) :
    CohomologyNatIso (G.after (M.act.right x)) ((N.act.right (G.obj x)).after F) where
  app y := p.app x y
  naturality c := by
    have h := p.naturality (V.one x) c
    rw [G.h_one] at h
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ F, QuasiFunctor.right_h, QuasiFunctor.right_h]
    exact h

include p in
lemma centralAction (h : W.MapsUnitEnd W' F a b) (x) :
    G.mapEnd x ((M.centralAction a).at x) = (N.centralAction b).at (G.obj x) := by
  have t := (p.right x).conjugateMaps a.cls
  rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ F] at t
  apply Morita.DegreeZeroEnd.unique
  exact (((((M.centralAction_eq_up_to_iso a x).symm.map G).trans t).trans
    (Morita.IsConjugate.map h (N.act.right (G.obj x)))).trans (N.centralAction_eq_up_to_iso b _)).eq

end RightAction.Equivariance

namespace PreservesTensor
variable (p : W.PreservesTensor W' F)
include p

lemma rightActionOfUnitEnd (h : W.MapsUnitEnd W' F a b) (x) :
    F.mapEnd x ((W.rightActionOfUnitEnd a).at x) = (W'.rightActionOfUnitEnd b).at (F.obj x) :=
  p.centralAction h x

lemma leftActionOfUnitEnd (h : W.MapsUnitEnd W' F a b) (x) :
    F.mapEnd x ((W.leftActionOfUnitEnd a).at x) = (W'.leftActionOfUnitEnd b).at (F.obj x) := by
  have t := (p.left x).conjugateMaps a.cls
  rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ F] at t
  apply Morita.DegreeZeroEnd.unique
  exact (((((W.leftAction_eq_up_to_iso a x).symm.map F).trans t).trans
    (Morita.IsConjugate.map h (W'.tensor.left (F.obj x)))).trans (W'.leftAction_eq_up_to_iso b _)).eq

lemma balancedAt (h : W.MapsUnitEnd W' F a b) {x} (s : W.BalancedAt a x) :
    W'.BalancedAt b (F.obj x) :=
  (p.leftActionOfUnitEnd h x).symm.trans ((congrArg (F.mapEnd x) s).trans
      (p.rightActionOfUnitEnd h x))

lemma reflects_balance (h : W.MapsUnitEnd W' F a b) {x}
    (inj : Function.Injective (F.mapCohomology (x := x) (y := x)))
    (s : W'.BalancedAt b (F.obj x)) : W.BalancedAt a x :=
  Morita.DegreeZeroEnd.unique <| inj <| congrArg Morita.DegreeZeroEnd.cls ((p.leftActionOfUnitEnd h x).trans <|
    Eq.trans s (p.rightActionOfUnitEnd h x).symm)

end PreservesTensor

namespace ReversesTensor
variable (p : W.ReversesTensor W' F)

def left (y) :
    CohomologyNatIso (F.after (W.tensor.left y)) ((W'.tensor.right (F.obj y)).after F) where
  app x := p.app x y
  naturality c := by
    have h := p.naturality c (S.one y) (.inr (S.underlying.one_degree _))
    rw [F.h_one] at h
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ F, QuasiFunctor.left_h, QuasiFunctor.right_h]
    exact h

def right (x) :
    CohomologyNatIso (F.after (W.tensor.right x)) ((W'.tensor.left (F.obj x)).after F) where
  app y := p.app x y
  naturality c := by
    have h := p.naturality (S.one x) c (.inl (S.underlying.one_degree _))
    rw [F.h_one] at h
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ F, QuasiFunctor.right_h, QuasiFunctor.left_h]
    exact h

include p

lemma rightActionOfUnitEnd (h : W.MapsUnitEnd W' F a b) (x) :
    F.mapEnd x ((W.rightActionOfUnitEnd a).at x) = (W'.leftActionOfUnitEnd b).at (F.obj x) := by
  have t := (p.right x).conjugateMaps a.cls
  rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ F] at t
  apply Morita.DegreeZeroEnd.unique
  exact (((((W.rightAction_eq_up_to_iso a x).symm.map F).trans t).trans
    (Morita.IsConjugate.map h (W'.tensor.left (F.obj x)))).trans (W'.leftAction_eq_up_to_iso b _)).eq

lemma leftActionOfUnitEnd (h : W.MapsUnitEnd W' F a b) (x) :
    F.mapEnd x ((W.leftActionOfUnitEnd a).at x) = (W'.rightActionOfUnitEnd b).at (F.obj x) := by
  have t := (p.left x).conjugateMaps a.cls
  rw [QuasiFunctor.after_h, QuasiFunctor.after_h _ F] at t
  apply Morita.DegreeZeroEnd.unique
  exact (((((W.leftAction_eq_up_to_iso a x).symm.map F).trans t).trans
    (Morita.IsConjugate.map h (W'.tensor.right (F.obj x)))).trans (W'.rightAction_eq_up_to_iso b _)).eq

lemma balancedAt (h : W.MapsUnitEnd W' F a b) {x} (s : W.BalancedAt a x) :
    W'.BalancedAt b (F.obj x) :=
  ((p.leftActionOfUnitEnd h x).symm.trans ((congrArg (F.mapEnd x) s).trans
        (p.rightActionOfUnitEnd h x))).symm

end ReversesTensor

namespace MapsUnitEnd

lemma unit (h : W.MapsUnitEnd W' F a b) : T.Isomorphic (F.obj W.unit) W'.unit := by
  obtain ⟨p, _⟩ := h
  exact ⟨p⟩

lemma unique {b' : W'.UnitEnd} (h : W.MapsUnitEnd W' F a b)
    (k : W.MapsUnitEnd W' F a b') : b = b' := by
  have d := Morita.IsConjugate.trans (Morita.IsConjugate.symm h) k
  rw [← W'.rightActionOfUnitEnd_unit b']
  rw [← W'.rightActionOfUnitEnd_unit b'] at d
  exact Morita.DegreeZeroEnd.unique d.eq

lemma of_iso (p : T.Iso (F.obj W.unit) W'.unit) (a : W.UnitEnd) :
    W.MapsUnitEnd W' F a (p.conjugateEnd (F.mapEnd _ a)) :=
  ⟨_, p.conjugateEnd_square (F.mapEnd _ a)⟩

lemma conjugate (h : W.MapsUnitEnd W' F a b)
    (p : T.Iso (F.obj W.unit) W'.unit) :
    p.conjugateEnd (F.mapEnd _ a) = b :=
  (of_iso p a).unique h

lemma along {G : S ⥤ₕ T} (h : W.MapsUnitEnd W' F a b) (p : CohomologyNatIso F G) :
    W.MapsUnitEnd W' G a b :=
  (p.symm.conjugateMaps a.cls).trans h

lemma id (a : W.UnitEnd) : W.MapsUnitEnd W S.identity a a := by
  rw [MapsUnitEnd, identity_h]
  exact .refl _

lemma trans {W'' : GradedTensor V} {G : T ⥤ₕ V} {c}
    (h : W.MapsUnitEnd W' F a b) (k : W'.MapsUnitEnd W'' G b c) :
    W.MapsUnitEnd W'' (G.after F) a c := by
  rw [MapsUnitEnd, G.after_h]
  exact (Morita.IsConjugate.map h G).trans k

end MapsUnitEnd

end GradedTensor

end

end OAI.CategoryTheory
