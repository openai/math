import OAI.CategoryTheory.Graded.GradedCenter

/-!
Bilinear functors act on graded morphisms and central elements. We describe their interaction with
splittings of idempotents.
-/

namespace OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
set_option genInjectivity false

variable {S T U : GradedCategory}

structure BilinearFunctor (S T U : GradedCategory) where
  obj : S → T → U
  h {x x' y y'} : S.h x x' →ₗ[ℂ] T.h y y' →ₗ[ℂ] U.h (obj x y) (obj x' y')
  iden (x y) : h (S.one x) (T.one y) = U.one (obj x y)
  comp {x x' x'' y y' y''} (a : S.h x' x'') (b : T.h y' y'') (c : S.h x x') (d : T.h y y') :
    T.IsHomogeneous 0 b ∨ S.IsHomogeneous 0 c → h (a ▪ c) (b ▪ d) = h a b ▪ h c d
  grade {x x' y y' d e} {a : S.h x x'} {b : T.h y y'} :
    S.IsHomogeneous d a → T.IsHomogeneous e b → U.IsHomogeneous (d+e) (h a b)

namespace BilinearFunctor

variable (m : S.BilinearFunctor T U)
variable {x x' : S} {y y' : T}

lemma add_h (a b : S.h x x') (c : T.h y y') :
    m.h (a+b) c = m.h a c + m.h b c := map_add (m.h.flip c) ..

lemma h_add (a : S.h x x') (b c : T.h y y') :
    m.h a (b+c) = m.h a b + m.h a c := map_add ..

lemma smul_h (t : ℂ) (a : S.h x x') (b : T.h y y') :
    m.h (t • a) b = t • m.h a b := map_smul (m.h.flip b) ..

lemma h_smul (a : S.h x x') (t : ℂ) (b : T.h y y') :
    m.h a (t • b) = t • m.h a b := map_smul ..

abbrev left (y : T) : S.GradedFunctor U where
  obj x := m.obj x y
  h := m.h.flip (T.one y)
  iden x := m.iden x y
  grade g := by simpa using m.grade g (T.one_g y)
  comp a b := by
    have k := m.comp a (T.one y) b (T.one y) (.inl (T.one_g _))
    rwa [T.one_mul] at k

abbrev right (x : S) : T.GradedFunctor U where
  obj y := m.obj x y
  h := m.h (S.one x)
  iden y := m.iden x y
  grade g := by simpa using m.grade (S.one_g x) g
  comp a b := by
    have k := m.comp (S.one x) a (S.one x) b (.inr (S.one_g _))
    rwa [S.one_mul] at k

lemma left_h (y) (a : S.h x x') :
    (m.left y).h a = m.h a (T.one y) := rfl

lemma right_h (x) (b : T.h y y') :
    (m.right x).h b = m.h (S.one x) b := rfl

lemma lr (a : S.h x x') (b : T.h y y') :
    m.h a b = (m.left y').h a ▪ (m.right x).h b := by
  rw [left_h, right_h, ← m.comp _ _ _ _ (.inl (T.one_g _)), S.mul_one, T.one_mul]

lemma rl (a : S.h x x') (b : T.h y y') (g : S.IsHomogeneous 0 a ∨ T.IsHomogeneous 0 b) :
    m.h a b = (m.right x').h b ▪ (m.left y).h a := by
  rw [left_h, right_h, ← m.comp _ _ _ _ g.symm, S.one_mul, T.mul_one]

lemma swap (a : S.h x x') (b : T.h y y') (g : S.IsHomogeneous 0 a ∨ T.IsHomogeneous 0 b) :
    (m.left y').h a ▪ (m.right x).h b = (m.right x').h b ▪ (m.left y).h a := by
  rw [← m.lr, m.rl _ _ g]

def SendsL (s : S.Center) (u : U.Center) := ∀ y, (m.left y).Sends s u

def SendsR (t : T.Center) (u : U.Center) := ∀ x, (m.right x).Sends t u

lemma SendsL.act {m : S.BilinearFunctor T U} {s u} (g : m.SendsL s u) (a : S.h x x')
    (b : T.h y y') :
    m.h (s.act a) b = u.act (m.h a b) := by
  rw [m.lr, (g y').act, u.act_outer, ← m.lr]

lemma SendsR.act {m : S.BilinearFunctor T U} {t u} (g : m.SendsR t u) (a : S.h x x')
    (b : T.h y y') :
    m.h a (t.act b) = u.act (m.h a b) := by
  rw [m.lr, (g x).act, u.act_inner, ← m.lr]

/-- Left view tensor identity. -/
def leftEndZero (y : T) {x : S} : S.EndZero x →ₐ[ℂ] U.EndZero (m.obj x y) :=
  (m.left y).endZero x

/-- Identity tensor right view. -/
def rightEndZero (x : S) {y : T} : T.EndZero y →ₐ[ℂ] U.EndZero (m.obj x y) :=
  (m.right x).endZero y

lemma endZero_comm (a : S.EndZero x) (b : T.EndZero y) :
    Commute (m.leftEndZero y a) (m.rightEndZero x b) :=
  EndZero.ext (m.swap _ _ (.inl a.grade))

def mapEnd (a : S.EndZero x) (b : T.EndZero y) : U.EndZero (m.obj x y) :=
  EndZero.mk (m.h a.cls b.cls) (by simpa using m.grade a.grade b.grade)

lemma mapEnd_lr (a : S.EndZero x) (b : T.EndZero y) :
    m.mapEnd a b = m.leftEndZero y a * m.rightEndZero x b :=
  EndZero.ext (m.lr ..)

lemma mapEnd_cls (a : S.EndZero x) (b : T.EndZero y) :
    (m.mapEnd a b).cls = m.h a.cls b.cls := rfl

lemma mapEnd_mul (a c : S.EndZero x) (b d : T.EndZero y) :
    m.mapEnd a b * m.mapEnd c d = m.mapEnd (a*c) (b*d) := by
  apply EndZero.ext
  rw [EndZero.mul_cls, mapEnd_cls, mapEnd_cls, mapEnd_cls, EndZero.mul_cls, EndZero.mul_cls]
  exact (m.comp _ _ _ _ (.inl b.grade)).symm

lemma mapEnd_one (x y) : m.mapEnd (1 : S.EndZero x) (1 : T.EndZero y) = 1 := by
  rw [mapEnd_lr, map_one, map_one, _root_.mul_one]

def PreservesCenterProduct (s : S.Center) (t : T.Center) (u : U.Center) : Prop :=
  ∀ x y, component (m.obj x y) u = m.mapEnd (component x s) (component y t)

lemma PreservesCenterProduct.cls {m : S.BilinearFunctor T U} {s t u}
    (g : m.PreservesCenterProduct s t u) (x y) :
    (component (m.obj x y) u).cls = m.h (component x s).cls (component y t).cls := by
  rw [g x y, mapEnd_cls]

lemma PreservesCenterProduct.of_cls {m : S.BilinearFunctor T U} {s t u}
    (g : ∀ x y, (component (m.obj x y) u).cls = m.h (component x s).cls (component y t).cls) :
    m.PreservesCenterProduct s t u := by
  intro x y; apply EndZero.ext; rw [mapEnd_cls]; exact g x y

lemma PreservesCenterProduct.mul {m : S.BilinearFunctor T U} {s t u s' t' u'}
    (g : m.PreservesCenterProduct s t u) (k : m.PreservesCenterProduct s' t' u') :
    m.PreservesCenterProduct (s*s') (t*t') (u*u') := by
  intro x y; rw [map_mul, g x y, k x y, mapEnd_mul, map_mul, map_mul]

lemma PreservesCenterProduct.spectrum {m : S.BilinearFunctor T U} {s t u}
    (g : m.PreservesCenterProduct s t u) {a b c d}
    (l : m.SendsL a c) (r : m.SendsR b d)
    (e : component x s = component x a) (f : component y t = component y b) :
    component (m.obj x y) u = component (m.obj x y) (c*d) := by
  rw [g x y, e, f, map_mul, mapEnd_lr]
  exact congrArg₂ (· * ·) (l y x) (r x y)

variable {d e : Degree}

lemma generatedByOneL (h : S.GeneratedByOne x x' d) (y) :
    U.GeneratedByOne (m.obj x y) (m.obj x' y) d := h.map (m.left y)

lemma generatedByOneR (x) (h : T.GeneratedByOne y y' d) :
    U.GeneratedByOne (m.obj x y) (m.obj x y') d := h.map (m.right x)

lemma generatedByOne₀ (g : S.GeneratedByOne x x' 0) (h : T.GeneratedByOne y y' 0) :
    U.GeneratedByOne (m.obj x y) (m.obj x' y') 0 :=
  (m.generatedByOneL g y).transL (m.generatedByOneR x' h)

lemma equivalentShiftL (h : S.EquivalentShift x x' d) (y) :
    U.EquivalentShift (m.obj x y) (m.obj x' y) d := h.map (m.left y)

lemma equivalentShiftR (x) (h : T.EquivalentShift y y' d) :
    U.EquivalentShift (m.obj x y) (m.obj x y') d := h.map (m.right x)

lemma equivalentShift (g : S.EquivalentShift x x' d) (h : T.EquivalentShift y y' e) :
    U.EquivalentShift (m.obj x y) (m.obj x' y') (d+e) :=
  (m.equivalentShiftL g y).trans (m.equivalentShiftR x' h)

lemma totalZeroSpanL (h : S.TotalZeroSpan x x') (y) :
    U.TotalZeroSpan (m.obj x y) (m.obj x' y) := h.map (m.left y)

lemma totalZeroSpanR (x) (h : T.TotalZeroSpan y y') :
    U.TotalZeroSpan (m.obj x y) (m.obj x y') := h.map (m.right x)

lemma totalZeroSpan (g : S.TotalZeroSpan x x') (h : T.TotalZeroSpan y y') :
    U.TotalZeroSpan (m.obj x y) (m.obj x' y') :=
  (m.totalZeroSpanL g y).trans (m.totalZeroSpanR x' h)

lemma map_generation {P Q R} (g : S.GeneratedBy x P) (h : T.GeneratedBy y Q)
    (k : ∀ x d, P x d → ∀ y e, Q y e → R (m.obj x y) (d+e)) :
    U.GeneratedBy (m.obj x y) R := by
  apply (g.map (m.left y)).trans
  rintro _ d ⟨x, z, rfl⟩
  exact h.map_to (m.right x) (k x d z)

lemma mapGeneration_next {P Q R} (g : S.GeneratedBy x P) (h : T.GeneratedBy y Q)
    (k : ∀ x d, P x d → ∀ y e, Q y e → U.GeneratedBy (m.obj x y) (fun z f => R z (d+e+f))) :
    U.GeneratedBy (m.obj x y) R := by
  apply (g.map (m.left y)).trans
  rintro _ d ⟨x, z, rfl⟩
  apply (h.map (m.right x)).trans
  rintro _ e ⟨y, w, rfl⟩
  simp only [← add_assoc]
  exact k x d z y e w

lemma generatedTotalZero_next {p q r} (g : S.GeneratedInTotalZero x p)
    (h : T.GeneratedInTotalZero y q)
    (k : ∀ x y, p x → q y → U.GeneratedInTotalZero (m.obj x y) r) :
    U.GeneratedInTotalZero (m.obj x y) r := by
  apply (g.map (m.left y)).trans
  rintro _ ⟨x, z, rfl⟩
  apply (h.map (m.right x)).trans
  rintro _ ⟨y, w, rfl⟩
  exact k x y z w

lemma generatedTotalZero {p q r} (g : S.GeneratedInTotalZero x p) (h : T.GeneratedInTotalZero y q)
    (k : ∀ x y, p x → q y → r (m.obj x y)) :
    U.GeneratedInTotalZero (m.obj x y) r :=
  m.generatedTotalZero_next g h (fun x y z w => .of (k x y z w))

lemma nil_left (a : S.h x x') (g : T.GeneratedByOne y y' 0)
    (h : (m.left y').h a = 0) : (m.left y).h a = 0 := by

  have r := g.map_generation
  rw [left_h]
  refine r.test (fun b => m.h a b = 0) (map_zero _) ?_ ?_
  · intro b c u v; rw [m.h_add, u, v, add_zero]
  · rintro _ _ i p ⟨rfl, rfl⟩ _ gp
    rw [m.lr, (m.right x).comp, ← U.assoc, m.swap a p (.inr gp), h, U.mul_zero, U.zero_mul]

end BilinearFunctor

/-- Coherences used for products and actions. -/
structure IsoToId (F : S.GradedFunctor S) where
  app (x) : S.Iso (F.obj x) x
  square {x x'} (a : S.h x x') : (app x).Square (app x') (F.h a) a

structure Associator (m : S.BilinearFunctor T S) (p : T.BilinearFunctor T T) where
  app (x y z) : S.Iso (m.obj (m.obj x y) z) (m.obj x (p.obj y z))
  square {x x' y y' z z'} (a : S.h x x') (b : T.h y y') (c : T.h z z') :
    (app x y z).Square (app x' y' z') (m.h (m.h a b) c) (m.h a (p.h b c))

structure Interchange (m n : S.BilinearFunctor T S) where
  app (x y z) : S.Iso (n.obj (m.obj x y) z) (m.obj (n.obj x z) y)
  square {x x' y y' z z'} (a : S.h x x') (b : T.h y y') (c : T.h z z') :
    T.IsHomogeneous 0 b →
    (app x y z).Square (app x' y' z') (n.h (m.h a b) c) (m.h (n.h a c) b)

structure CommutesLeft (F : S.GradedFunctor S) (m : S.BilinearFunctor S S) where
  app (x y) : S.Iso (F.obj (m.obj x y)) (m.obj (F.obj x) (F.obj y))
  square {x x' y y'} (a : S.h x x') (b : S.h y y') :
    (app x y).Square (app x' y') (F.h (m.h a b)) (m.h (F.h a) (F.h b))

lemma IsoToId.equivalentShift {F : S.GradedFunctor S} (c : IsoToId F) (x) :
    S.EquivalentShift (F.obj x) x 0 := (c.app x).equivalentShift

lemma Associator.equivalentShift {m : S.BilinearFunctor T S} {p : T.BilinearFunctor T T}
    (c : Associator m p) (x y z) :
    S.EquivalentShift (m.obj (m.obj x y) z) (m.obj x (p.obj y z)) 0 :=
  (c.app x y z).equivalentShift

lemma Interchange.equivalentShift {m n : S.BilinearFunctor T S} (c : Interchange m n) (x y z) :
    S.EquivalentShift (n.obj (m.obj x y) z) (m.obj (n.obj x z) y) 0 :=
  (c.app x y z).equivalentShift

lemma CommutesLeft.equivalentShift {F : S.GradedFunctor S} {m} (c : CommutesLeft F m) (x y) :
    S.EquivalentShift (F.obj (m.obj x y)) (m.obj (F.obj x) (F.obj y)) 0 :=
  (c.app x y).equivalentShift

def GradedFunctor.Reflects (F : S.GradedFunctor T) :=
  ∀ {x y} (a : S.h x y), F.h a = 0 → a = 0

namespace GradedFunctor.Reflects
variable {F : S.GradedFunctor T} {x y : S}

lemma hasDegree (h : F.Reflects) {d} (s : S.HasDegree x y d) :
    T.HasDegree (F.obj x) (F.obj y) d := by
  obtain ⟨a, g, n⟩ := s
  exact ⟨_, F.grade g, fun e => n (h a e)⟩

lemma orthogonal (h : F.Reflects) (s : T.Orthogonal (F.obj x) (F.obj y)) :
    S.Orthogonal x y :=
  ⟨subsingleton_iff.mpr (fun _ m => subsingleton_iff.mp s.1 _ (h.hasDegree m)),
   subsingleton_iff.mpr (fun _ m => subsingleton_iff.mp s.2 _ (h.hasDegree m))⟩

end GradedFunctor.Reflects

lemma Associator.reflects {m : S.BilinearFunctor T S} {p : T.BilinearFunctor T T} {u}
    (c : Associator m p) (i : IsoToId (m.left u)) {y z}
    (h : T.GeneratedByOne u (p.obj y z) 0) :
    (m.left y).Reflects := by
  intro x x' a e
  apply (i.square a).zero_iff.mp
  apply m.nil_left a h
  have q := (c.square a (T.one y) (T.one z)).zero_iff
  rw [p.iden] at q
  apply q.mp
  change (m.left z).h ((m.left y).h a) = 0
  rw [e, map_zero]

end

end OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

namespace OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
set_option genInjectivity false

variable {S T U : GradedCategory}

structure Idempotent (S : GradedCategory) where
  base : S
  projector : S.EndZero base
  idem : projector * projector = projector

namespace Idempotent
variable (x y : Idempotent S)

def underlyingIdempotent : S.h x.base x.base := x.projector.cls

lemma grade : S.IsHomogeneous 0 x.underlyingIdempotent := x.projector.grade

lemma sq : x.underlyingIdempotent ▪ x.underlyingIdempotent = x.underlyingIdempotent :=
  congrArg EndZero.cls x.idem

lemma eq {b : S} {p q : S.EndZero b} (g : p = q) {hp hq} :
    (⟨b,p,hp⟩ : Idempotent S) = ⟨b,q,hq⟩ := by cases g; rfl

def cornerHom : Submodule ℂ (S.h x.base y.base) where
  carrier := {a | y.underlyingIdempotent ▪ a = a ∧ a ▪ x.underlyingIdempotent = a}
  add_mem' p q := ⟨by rw [mul_add, p.1, q.1], by rw [add_mul, p.2, q.2]⟩
  zero_mem' := ⟨S.mul_zero _, S.zero_mul _⟩
  smul_mem' _ _ p := ⟨by rw [mul_smul, p.1], by rw [smul_mul, p.2]⟩

def cut : S.h x.base y.base →ₗ[ℂ] x.cornerHom y where
  toFun a := ⟨y.underlyingIdempotent ▪ a ▪ x.underlyingIdempotent,
    by rw [← S.assoc,y.sq],
    by rw [S.assoc,S.assoc,x.sq]⟩
  map_add' _ _ := Subtype.ext (by dsimp; rw [add_mul, mul_add])
  map_smul' _ _ := Subtype.ext (by dsimp; rw [smul_mul, mul_smul])

def cornerComp {x y z : Idempotent S} :
    y.cornerHom z →ₗ[ℂ] x.cornerHom y →ₗ[ℂ] x.cornerHom z :=
  LinearMap.mk₂ ℂ
    (fun a b => ⟨a.1 ▪ b.1,
      by rw [← S.assoc,a.2.1],
      by rw [S.assoc,b.2.2]⟩)
    (fun _ _ _ => Subtype.ext (add_mul ..))
    (fun _ _ _ => Subtype.ext (smul_mul ..))
    (fun _ _ _ => Subtype.ext (mul_add ..))
    (fun _ _ _ => Subtype.ext (mul_smul ..))

end Idempotent

def Karoubi (S : GradedCategory) : GradedCategory where
  Obj := Idempotent S
  h x y := x.cornerHom y
  homogeneousPart x y d := (S.homogeneousPart _ _ d).comap (x.cornerHom y).subtype

  span {x y} p h add a := by
    have k : x.cut y a.1 = a :=
      Subtype.ext (show y.underlyingIdempotent ▪ a.1 ▪ x.underlyingIdempotent = a.1 by
      rw [a.2.2, a.2.1])
    rw [← k]
    generalize a.1 = f
    induction f using S.homogeneousPartInd with
    | band d f g => exact h d _ (y.grade.mulL (g.mulR x.grade))
    | add _ _ u v => rw [map_add]; exact add _ _ u v
  mul := Idempotent.cornerComp
  one x := ⟨x.underlyingIdempotent, x.sq, x.sq⟩
  assoc a b c := Subtype.ext (S.assoc a.1 b.1 c.1)
  mul_one a := Subtype.ext a.2.2
  one_mul a := Subtype.ext a.2.1
  one_mem x := x.grade
  mul_mem ga gb := S.mul_mem ga gb

namespace Karoubi
variable {x y z : S.Karoubi}

def forgetHom : S.Karoubi.h x y →ₗ[ℂ] S.h x.base y.base :=
  (x.cornerHom y).subtype

lemma ext {a b : S.Karoubi.h x y} (h : forgetHom a = forgetHom b) : a = b := Subtype.ext h

lemma left (a : S.Karoubi.h x y) : y.underlyingIdempotent ▪ forgetHom a = forgetHom a := a.2.1

lemma right (a : S.Karoubi.h x y) : forgetHom a ▪ x.underlyingIdempotent = forgetHom a := a.2.2

lemma grade {a : S.Karoubi.h x y} {d} :
    S.Karoubi.IsHomogeneous d a ↔ S.IsHomogeneous d (forgetHom a) := .rfl

def make (x y : S.Karoubi) (a : S.h x.base y.base) (l : y.underlyingIdempotent ▪ a = a)
    (r : a ▪ x.underlyingIdempotent = a) :
    S.Karoubi.h x y := ⟨a, l, r⟩

end Karoubi

def ofIdentityObj (x : S) : S.Karoubi := (⟨x, 1, _root_.one_mul _⟩ : Idempotent S)

def toKaroubi (S : GradedCategory) : S.GradedFunctor S.Karoubi where
  obj := ofIdentityObj
  h := {
    toFun := fun a => Karoubi.make _ _ a (S.one_mul _) (S.mul_one _)
    map_add' := fun _ _ => Karoubi.ext rfl
    map_smul' := fun _ _ => Karoubi.ext rfl }

  grade g := g
  comp _ _ := Karoubi.ext rfl
  iden _ := Karoubi.ext rfl

namespace Karoubi

lemma toKaroubi_forgetHom {x y : S} (a : S.Karoubi.h (S.toKaroubi.obj x) (S.toKaroubi.obj y)) :
    S.toKaroubi.h (x := x) (y := y) (forgetHom a) = a :=
  ext rfl

lemma toKaroubi_injective (x y : S) : Function.Injective (S.toKaroubi.h (x := x) (y := y)) :=
  fun _ _ h => congrArg forgetHom h

lemma toKaroubi_reflects : S.toKaroubi.Reflects :=
  fun _ h => toKaroubi_injective _ _ (h.trans (map_zero _).symm)

lemma map_generation {x : S} {P}
    (h : S.Karoubi.GeneratedBy (S.toKaroubi.obj x) (fun z d => ∃ y, P y d ∧ z =
          S.toKaroubi.obj y)) :
    S.GeneratedBy x P :=
  GeneratedBy.pull S.toKaroubi (fun _ _ _ a g => ⟨forgetHom a, g, toKaroubi_forgetHom a⟩)
    (toKaroubi_injective ..) h

def inc (x : S.Karoubi) : S.Karoubi.h x (S.toKaroubi.obj x.base) :=
  make _ _ x.underlyingIdempotent (S.one_mul _) x.sq

def proj (x : S.Karoubi) : S.Karoubi.h (S.toKaroubi.obj x.base) x :=
  make _ _ x.underlyingIdempotent x.sq (S.mul_one _)

lemma inc_grade (x : S.Karoubi) : S.Karoubi.IsHomogeneous 0 (inc x) := x.grade

lemma proj_grade (x : S.Karoubi) : S.Karoubi.IsHomogeneous 0 (proj x) := x.grade

lemma proj_inc (x : S.Karoubi) : proj x ▪ inc x = S.Karoubi.one x := ext x.sq

lemma inc_proj (x : S.Karoubi) : inc x ▪ proj x = S.toKaroubi.h x.underlyingIdempotent := ext x.sq

lemma generatedTotalZero (x : S.Karoubi) : S.Karoubi.GeneratedByOne x (S.toKaroubi.obj x.base) 0 :=
  .single (by rw [neg_zero]; exact inc_grade x) (proj_grade x) (proj_inc x)

def slice {x : S} (e : S.EndZero x) (i : e*e = e) : S.Karoubi :=
  (⟨x, e, i⟩ : Idempotent S)

lemma pair {x : S} (e f : S.EndZero x) (i : e*e = e) (j : f*f = f)
    (s : e + f = 1) {P}
    (a : P (slice e i) 0) (b : P (slice f j) 0) :
    S.Karoubi.GeneratedBy (S.toKaroubi.obj x) P := by
  have r {g : S.EndZero x} {k} (m : P (slice g k) 0) :
      S.Karoubi.GeneratedByList P (S.toKaroubi.h g.cls) := by
    have h := GeneratedByList.factor (P := P) m
      (by rw [neg_zero]; exact proj_grade (slice g k)) (inc_grade _)
    rw [inc_proj] at h
    exact h
  have v : e.cls + f.cls = S.one x := congrArg EndZero.cls s
  apply GeneratedByList.map_generation
  rw [← S.toKaroubi.iden, ← v, map_add]
  exact .add (r a) (r b)

section
variable {x y : S.Karoubi}

def across (p : S.Iso x.base y.base) (g : p.Square p x.underlyingIdempotent
      y.underlyingIdempotent) :
    S.Karoubi.Iso x y where
  hom := make _ _ (p.hom ▪ x.underlyingIdempotent)
    (by rw [g, ← S.assoc, y.sq]) (by rw [S.assoc, x.sq])
  inv := make _ _ (p.inv ▪ y.underlyingIdempotent)
    (by rw [g.inv, ← S.assoc, x.sq]) (by rw [S.assoc, y.sq])
  hom_degree := p.hom_degree.mulL x.grade
  inv_degree := p.inv_degree.mulL y.grade
  inv_hom := by
    apply ext
    change (p.inv ▪ y.underlyingIdempotent) ▪ p.hom ▪ x.underlyingIdempotent =
      x.underlyingIdempotent
    rw [g.inv, S.assoc, ← S.assoc p.inv, p.inv_hom, S.one_mul, x.sq]
  hom_inv := by
    apply ext
    change (p.hom ▪ x.underlyingIdempotent) ▪ p.inv ▪ y.underlyingIdempotent =
      y.underlyingIdempotent
    rw [g, S.assoc, ← S.assoc p.hom, p.hom_inv, S.one_mul, y.sq]

lemma across_square {x' y' : S.Karoubi} {p : S.Iso x.base y.base} {q : S.Iso x'.base y'.base}
    {a : S.Karoubi.h x x'} {b : S.Karoubi.h y y'} {g k}
    (h : p.Square q (forgetHom a) (forgetHom b)) :
    (across (x := x) (y := y) p g).Square (across (x := x') (y := y') q k) a b := by
  apply ext
  change (q.hom ▪ x'.underlyingIdempotent) ▪ forgetHom a =
    forgetHom b ▪ p.hom ▪ x.underlyingIdempotent
  rw [S.assoc, left a, g, ← S.assoc, right b]
  exact h

end

def liftCenterObj (x : S.Karoubi) : S.Center →ₐ[ℂ] S.Karoubi.EndZero x where
  toFun z := EndZero.mk
    (make x x (z.act x.underlyingIdempotent)
      (by rw [z.act_inner,x.sq]) (by rw [z.act_outer,x.sq]))
    (z.act_grade x.grade)
  map_zero' := by
    apply EndZero.ext; apply ext
    exact S.zero_mul _
  map_one' := EndZero.ext (ext (Center.one_act x.underlyingIdempotent))
  map_add' a b := EndZero.ext (ext (add_mul (component x.base a).cls (component x.base b).cls x.underlyingIdempotent))
  map_mul' a b := by
    apply EndZero.ext; apply ext
    change (a*b).act x.underlyingIdempotent = a.act x.underlyingIdempotent ▪ b.act
      x.underlyingIdempotent
    rw [a.act_outer, b.act_inner, x.sq, a.mul_act]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply EndZero.ext; apply ext
    change (z • S.one _) ▪ x.underlyingIdempotent = z • x.underlyingIdempotent
    rw [smul_mul, S.one_mul]

def liftCenter (S : GradedCategory) : S.Center →ₐ[ℂ] S.Karoubi.Center :=
  Center.lift liftCenterObj (by
    intro z x y a
    apply ext
    change z.act y.underlyingIdempotent ▪ forgetHom a = forgetHom a ▪ z.act x.underlyingIdempotent
    rw [z.act_outer, z.act_inner, left, right])

lemma liftCenter_eq {z w : S.Center} {x : S.Karoubi}
    (h : component x.base z * x.projector = component x.base w * x.projector) :
    component x (liftCenter S z) = component x (liftCenter S w) :=
  EndZero.ext (ext (congrArg EndZero.cls h))

lemma sends_liftCenter (z : S.Center) : S.toKaroubi.Sends z (liftCenter S z) :=
  .of_cls (fun x => ext (z.act_id x).symm)

end Karoubi

open Karoubi

namespace GradedFunctor
variable (F : S.GradedFunctor T)

def idempotent (x : S.Karoubi) : T.Karoubi :=
  (⟨F.obj x.base, F.endZero x.base x.projector, by rw [← map_mul, x.idem]⟩ : Idempotent T)

def karoubi : S.Karoubi.GradedFunctor T.Karoubi where
  obj := F.idempotent
  h {x y} := {
    toFun a := make (F.idempotent x) (F.idempotent y) (F.h (forgetHom a)) (by
      change F.h y.underlyingIdempotent ▪ F.h (forgetHom a) = _
      rw [← F.comp,left]) (by
      change F.h (forgetHom a) ▪ F.h x.underlyingIdempotent = _
      rw [← F.comp, right])
    map_add' := fun a b => ext (map_add F.h (forgetHom a) (forgetHom b))
    map_smul' := fun t a => ext (map_smul F.h t (forgetHom a)) }
  grade g := F.grade (Karoubi.grade.mp g)
  iden _ := ext rfl
  comp a b := ext (F.comp (forgetHom a) (forgetHom b))

lemma karoubi_toKaroubi (x) : F.karoubi.obj (S.toKaroubi.obj x) = T.toKaroubi.obj (F.obj x) :=
  Idempotent.eq (map_one (F.endZero x))

lemma Sends.karoubi {F : S.GradedFunctor T} {z w} (h : F.Sends z w) :
    F.karoubi.Sends (liftCenter S z) (liftCenter T w) :=
  .of_cls (fun x => ext (h.act x.underlyingIdempotent))

end GradedFunctor

def IsoToId.karoubi {F : S.GradedFunctor S} (c : IsoToId F) : IsoToId F.karoubi where
  app x := across (c.app x.base) (c.square x.underlyingIdempotent)
  square a := across_square (c.square (forgetHom a))

namespace BilinearFunctor
variable (m : S.BilinearFunctor T U)

def idempotent (x : S.Karoubi) (y : T.Karoubi) : U.Karoubi :=
  (⟨m.obj x.base y.base, m.mapEnd x.projector y.projector, by rw [mapEnd_mul, x.idem, y.idem]⟩ :
      Idempotent U)

def karoubi : S.Karoubi.BilinearFunctor T.Karoubi U.Karoubi where
  obj := m.idempotent
  h {x x' y y'} := LinearMap.mk₂ ℂ
    (fun a b => make (m.idempotent x y) (m.idempotent x' y') (m.h (forgetHom a) (forgetHom b)) (by
      change m.h x'.underlyingIdempotent y'.underlyingIdempotent ▪ m.h (forgetHom a) (forgetHom b) =
        _
      rw [← m.comp _ _ _ _ (.inl y'.grade),Karoubi.left,Karoubi.left]) (by
      change m.h (forgetHom a) (forgetHom b) ▪ m.h x.underlyingIdempotent y.underlyingIdempotent = _
      rw [← m.comp _ _ _ _ (.inr x.grade), Karoubi.right, Karoubi.right]))
    (fun a b c => ext (m.add_h (forgetHom a) (forgetHom b) (forgetHom c)))
    (fun t a b => ext (m.smul_h t (forgetHom a) (forgetHom b)))
    (fun a b c => ext (m.h_add (forgetHom a) (forgetHom b) (forgetHom c)))
    (fun t a b => ext (m.h_smul (forgetHom a) t (forgetHom b)))
  iden _ _ := ext rfl
  comp a b c d g := ext (m.comp (forgetHom a) (forgetHom b) (forgetHom c) (forgetHom d) g)
  grade g k := m.grade (Karoubi.grade.mp g) (Karoubi.grade.mp k)

lemma karoubi_toKaroubi (x y) :
    m.karoubi.obj (S.toKaroubi.obj x) (T.toKaroubi.obj y) = U.toKaroubi.obj (m.obj x y) :=
  Idempotent.eq (m.mapEnd_one x y)

lemma SendsL.karoubi {m : S.BilinearFunctor T U} {s u} (g : m.SendsL s u) :
    m.karoubi.SendsL (liftCenter S s) (liftCenter U u) :=
  fun y => .of_cls (fun x => ext (g.act x.underlyingIdempotent y.underlyingIdempotent))

lemma SendsR.karoubi {m : S.BilinearFunctor T U} {t u} (g : m.SendsR t u) :
    m.karoubi.SendsR (liftCenter T t) (liftCenter U u) :=
  fun x => .of_cls (fun y => ext (g.act x.underlyingIdempotent y.underlyingIdempotent))

lemma PreservesCenterProduct.karoubi {m : S.BilinearFunctor T U} {s t u}
    (g : m.PreservesCenterProduct s t u) :
    m.karoubi.PreservesCenterProduct (liftCenter S s) (liftCenter T t) (liftCenter U u) := by
  apply PreservesCenterProduct.of_cls
  intro x y
  apply ext
  change u.act (m.h x.underlyingIdempotent y.underlyingIdempotent) =
    m.h (s.act x.underlyingIdempotent) (t.act y.underlyingIdempotent)
  rw [Center.act_left, Center.act_left, Center.act_left, g.cls]
  exact (m.comp _ _ _ _ (.inr x.grade)).symm

end BilinearFunctor

def Associator.karoubi {m : S.BilinearFunctor T S} {p} (c : Associator m p) :
    Associator m.karoubi p.karoubi where
  app x y z := across (c.app x.base y.base z.base) (c.square x.underlyingIdempotent y.underlyingIdempotent z.underlyingIdempotent)
  square a b d := across_square (c.square (forgetHom a) (forgetHom b) (forgetHom d))

def Interchange.karoubi {m n : S.BilinearFunctor T S} (c : Interchange m n) :
    Interchange m.karoubi n.karoubi where
  app x y z := across (c.app x.base y.base z.base) (c.square x.underlyingIdempotent y.underlyingIdempotent z.underlyingIdempotent y.grade)
  square a b d g := across_square (c.square (forgetHom a) (forgetHom b) (forgetHom d) g)

def CommutesLeft.karoubi {F : S.GradedFunctor S} {m} (c : CommutesLeft F m) :
    CommutesLeft F.karoubi m.karoubi where
  app x y := across (c.app x.base y.base) (c.square x.underlyingIdempotent y.underlyingIdempotent)
  square a b := across_square (c.square (forgetHom a) (forgetHom b))

end

end OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory
