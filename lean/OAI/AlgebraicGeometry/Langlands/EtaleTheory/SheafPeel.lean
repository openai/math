module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Fiber

/-! # Peeling off the degree zero part (Postnikov tower) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

namespace Cx

variable (A : Cx) {B C : Cx}

@[instance_reducible]
def peelTerm : ℕ → Ab
  | 0 => .of (A.X 1 ⧸ (A.d 0).range)
  | i+1 => A.X (i+2)

def peelπ : (i : ℕ) → A.X (i+1) →+ A.peelTerm i
  | 0 => QuotientAddGroup.mk' _
  | _+1 => AddMonoidHom.id _

lemma surjective_peelπ (i) : Surjective (A.peelπ i) := by
  cases i
  · exact QuotientAddGroup.mk'_surjective _
  · exact surjective_id

lemma peelπ_zero (x) : A.peelπ 0 x = 0 ↔ ∃ y, A.d 0 y = x :=
  QuotientAddGroup.eq_zero_iff x

def peelD : (i : ℕ) → A.peelTerm i →+ A.peelTerm (i+1)
  | 0 => QuotientAddGroup.lift _ (-(A.d 1)) (by
      rintro _ ⟨x,rfl⟩
      exact neg_eq_zero.mpr (A.d_d ..))
  | i+1 => -(A.d (i+2))

lemma peelD_peelπ (i x) : A.peelD i (A.peelπ i x) = -A.peelπ (i+1) (A.d _ x) := by
  cases i <;> rfl

@[instance_reducible]
def peel : Cx where
  X := A.peelTerm
  d := A.peelD
  d_d i x := by
    obtain ⟨x,rfl⟩ := A.surjective_peelπ i x
    simp [peelD_peelπ]

def toPeel : A.Hom A.peel.shift where
  f
    | 0 => 0
    | i+1 => A.peelπ i
  comm i x := by
    cases i with
    | zero =>
      exact ((A.peelπ_zero _).mpr ⟨x,rfl⟩).symm
    | succ i =>
      change -(A.peelD _ _) = _
      rw [peelD_peelπ, neg_neg]

lemma surjective_toPeel (i) : Surjective (A.toPeel.f i) := by
  cases i with
  | zero => exact fun _ => ⟨0,rfl⟩
  | succ i => exact A.surjective_peelπ i

lemma injective_toPeel (i) : Injective (A.toPeel.f (i+2)) :=
  injective_id

lemma bijective_toPeel (i) : Bijective (A.toPeel.H (i+1)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro c
    induction c using Cx.induction with
    | cls x hx =>
      intro h
      obtain ⟨y, hy⟩ := A.peel.shift.exact_of_cls h
      cases i with
      | zero =>
        obtain ⟨z,rfl⟩ := (A.peelπ_zero _).mp hy.symm
        exact A.cls_d _
      | succ i =>
        obtain ⟨y,rfl⟩ := A.surjective_toPeel _ y
        obtain rfl := A.injective_toPeel i ((A.toPeel.comm _ y).symm.trans hy)
        exact A.cls_d _
  · intro c
    induction c using Cx.induction with
    | cls x hx =>
      obtain ⟨x,rfl⟩ := A.surjective_toPeel _ x
      have : A.d _ x = 0 := A.injective_toPeel i (by rw [← A.toPeel.comm, map_zero, hx])
      exact ⟨A.cls x this,rfl⟩

/-- The fiber of the projection contains the degree zero part. -/
def headMap : (one (A.H 0)).Hom A.toPeel.fiber :=
  augment (A.H0.prod 0) (by
    intro x
    exact Prod.ext ((A.H0_range _).mp ⟨x,rfl⟩) rfl)

lemma qi_headMap : A.headMap.QI := by
  apply qi_augment
  · intro x y h
    exact A.H0_inj (congrArg Prod.fst h)
  · intro x hx
    exact ⟨A.cls x.1 (congrArg Prod.fst hx),rfl⟩
  · intro i x hx
    apply A.toPeel.fiber.exact_of_cls (hx := hx)
    have gap : A.toPeel.Gap (i+1) := by
      refine ⟨(A.bijective_toPeel _).1,?_⟩
      rintro j e
      cases j with
      | zero => exact fun _ => ⟨0,Subsingleton.elim _ _⟩
      | succ j => exact (A.bijective_toPeel _).2
    exact ((A.toPeel.gap_fiber _).mp gap).allEq _ _

namespace Hom

variable {A} (f : A.Hom B)

def peelTerm : (i : ℕ) → A.peelTerm i →+ B.peelTerm i
  | 0 => QuotientAddGroup.lift _ ((B.peelπ 0).comp (f.f 1)) (by
      rintro _ ⟨x,rfl⟩
      exact (B.peelπ_zero _).mpr ⟨_,f.comm _ x⟩)
  | i+1 => f.f (i+2)

lemma peelTerm_peelπ (i x) :
    f.peelTerm i (A.peelπ i x) = B.peelπ i (f.f _ x) := by cases i <;> rfl

def peel : A.peel.Hom B.peel where
  f := f.peelTerm
  comm i x := by
    obtain ⟨x,rfl⟩ := A.surjective_peelπ i x
    change B.peelD _ _ = f.peelTerm _ (A.peelD _ _)
    rw [peelTerm_peelπ, peelD_peelπ, peelD_peelπ, map_neg, peelTerm_peelπ, f.comm]

lemma peel_peelπ (i x) :
    f.peel.f i (A.peelπ i x) = B.peelπ i (f.f _ x) :=
  f.peelTerm_peelπ i x

lemma toPeel (i x) :
    B.toPeel.f i (f.f i x) = f.peel.shift.f i (A.toPeel.f i x) := by
  cases i
  · rfl
  · exact (f.peel_peelπ ..).symm

lemma headMap (i x) :
    (A.toPeel.mapFiber _ f f.peel.shift f.toPeel).f i (A.headMap.f i x) =
    B.headMap.f i ((oneMap (f.H 0)).f i x) := by
  cases i with
  | zero => exact Prod.ext (f.H0 _).symm rfl
  | succ i => exact map_zero ((A.toPeel.mapFiber _ _ _ f.toPeel).f (i+1))

end Hom

def peelH (i : ℕ) : A.H (i+1) →+ A.peel.H i :=
  (A.peel.unshiftH i).comp (A.toPeel.H (i+1))

lemma bijective_peelH (i) : Bijective (A.peelH i) :=
  (A.peel.unshiftH_bijective i).comp (A.bijective_toPeel i)

variable {A}

lemma Hom.peelH (f : A.Hom B) (i x) :
    f.peel.H i (A.peelH i x) = B.peelH i (f.H _ x) := by
  unfold Cx.peelH
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← unshiftH_shift,
    comm_H f.toPeel]

end Cx

namespace Coeff

variable {X : Spc} (A : Coeff X) {B : Coeff X}

@[instance_reducible]
def peel : Coeff X where
  val u := (A.val u).peel
  r u f := (A.r u f).peel
  laws.r_id u i x := by
    obtain ⟨x,rfl⟩ := (A.val u).surjective_peelπ i x
    rw [Cx.Hom.peel_peelπ, A.r_id]
    rfl
  laws.r_r u f g i x := by
    obtain ⟨x,rfl⟩ := (A.val u).surjective_peelπ i x
    rw [Cx.Hom.peel_peelπ, Cx.Hom.peel_peelπ, Cx.Hom.peel_peelπ, A.r_r]
    rfl

def toPeel : A.Hom A.peel.shift where
  app u := (A.val u).toPeel
  natural u f i x := ((A.r u f).toPeel i x).symm

def headMap : (A.H 0).one.Hom A.toPeel.fiber where
  app u := (A.val u).headMap
  natural u f := (A.r u f).headMap

def peelH (i : ℕ) : (A.H (i+1)).Hom (A.peel.H i) where
  app u := (A.val u).peelH i
  natural u f := (A.r u f).peelH i

variable {A}

namespace Hom

variable (a : A.Hom B)

def peel : A.peel.Hom B.peel where
  app u := (a.app u).peel
  natural u f i x := by
    obtain ⟨x,rfl⟩ := (A.val u).surjective_peelπ i x
    change (B.r u f).peel.f _ _ = (a.app _).peel.f _ ((A.r u f).peel.f _ _)
    rw [Cx.Hom.peel_peelπ, Cx.Hom.peel_peelπ, Cx.Hom.peel_peelπ, Cx.Hom.peel_peelπ, a.natural]

lemma toPeel :
    B.toPeel.comp a = a.peel.shift.comp A.toPeel := by
  ext _ u i x
  exact (a.app u).toPeel i x

lemma headMap :
    (A.toPeel.mapFiber _ a a.peel.shift a.toPeel).comp A.headMap =
    B.headMap.comp (a.H 0).one := by
  ext _ u i x
  exact (a.app u).headMap i x

lemma peelH (i) :
    (a.peel.H i).comp (A.peelH i) = (B.peelH i).comp (a.H (i+1)) := by
  ext _ u x
  exact (a.app u).peelH i x

end Hom
end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
