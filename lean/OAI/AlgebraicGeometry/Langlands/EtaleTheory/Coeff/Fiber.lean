module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Fiber

/-! # Shift and mapping fiber for coefficients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory Function

variable {X U V : Spc}

@[instance_reducible]
def shift (A : Coeff X) : Coeff X where
  val u := (A.val u).shift
  r u f := (A.r u f).shift
  laws.r_id u i x := by cases i; rfl; exact A.r_id ..
  laws.r_r u f g i x := by cases i; rfl; exact A.r_r ..

lemma shift_res (A : Coeff X) {u : U ⟶ X} {v : V ⟶ X}
    (f : V ⟶ U) (e : f ≫ u = v) :
    A.shift.res f e = (A.res f e).shift := by subst v; rfl

variable {A B C A' B' : Coeff X}

def Hom.shift (f : A.Hom B) : A.shift.Hom B.shift where
  app u := (f.app u).shift
  natural u g i x := by cases i; rfl; exact f.natural ..

/-- Sectionwise short exact sequence. -/
def SES (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ ⦃U : Spc⦄ (u : U ⟶ X), Cx.SES (f.app u) (g.app u)

namespace Hom

variable (f : A.Hom B)

@[instance_reducible]
def fiber : Coeff X where
  val u := (f.app u).fiber
  r u g := (f.app u).mapFiber _ (A.r u g) (B.r u g)
    (fun i x => (f.natural u g i x).symm)
  laws.r_id _ _ x := Prod.ext (A.r_id _ _ x.1) (B.shift.r_id _ _ x.2)
  laws.r_r _ _ _ _ x := Prod.ext (A.r_r _ _ _ _ x.1) (B.shift.r_r _ _ _ _ x.2)

lemma fiber_res {u : U ⟶ X} {v : V ⟶ X}
    (g : V ⟶ U) (e : g ≫ u = v) :
    f.fiber.res g e = (f.app u).mapFiber _ (A.res g e) (B.res g e)
      (fun i x => (f.res g e i x).symm) := by subst v; rfl

def inFiber : B.shift.Hom f.fiber where
  app u := (f.app u).inFiber
  natural u g i _ := Prod.ext (map_zero ((A.r u g).f i)) rfl

def outFiber : f.fiber.Hom A where
  app u := (f.app u).outFiber
  natural _ _ _ _ := rfl

lemma fiberSES : SES f.inFiber f.outFiber :=
  fun _ u => (f.app u).fiberSES

def mapFiber (f' : A'.Hom B') (g : A.Hom A') (h : B.Hom B')
    (e : f'.comp g = h.comp f) : f.fiber.Hom f'.fiber where
  app u := (f.app u).mapFiber _ (g.app u) (h.app u)
    (fun i x => congrArg (fun k => (k.app u).f i x) e)
  natural _ _ _ x := Prod.ext (g.natural _ _ _ x.1) (h.shift.natural _ _ _ x.2)

def loop (i : ℕ) : (B.H i).Hom (f.fiber.H (i+1)) where
  app u := (f.app u).loop i
  natural u v := (f.app u).map_loop _ (A.r u v) (B.r u v)
    (fun i x => (f.natural u v i x).symm) i

end Hom

namespace SES

variable {f : A.Hom B} {g : B.Hom C} {P : Family X}
variable (s : SES f g)
include s

lemma pull (u : U ⟶ X) : SES (f.pull u) (g.pull u) :=
  fun _ v => s (v ≫ u)

lemma cech (P : Family X) : Cx.SES (f.cech P).total (g.cech P).total :=
  Bix.total_ses (fun _ => Cx.Pi.ses (fun w => s (P.base w)))

lemma desc_left (b : B.Desc P) (c : C.Desc P) : A.Desc P :=
  (s _).qi_left (s.cech P) (f.cech_aug P) (g.cech_aug P) b c

lemma desc_middle (a : A.Desc P) (c : C.Desc P) : B.Desc P :=
  (s _).qi_middle (s.cech P) (f.cech_aug P) (g.cech_aug P) a c

lemma desc_right (a : A.Desc P) (b : B.Desc P) : C.Desc P :=
  (s _).qi_right (s.cech P) (f.cech_aug P) (g.cech_aug P) a b

end SES

lemma cech_acyclic (A : Coeff X) (P : Family X)
    (h : ∀ n (w : P.Word (n+1)), (A.val (P.base w)).Acyclic) :
    (A.cech P).total.Acyclic := by
  intro k
  apply Bix.vanish
  intro n i _
  exact ⟨fun _ _ => (Cx.Pi.H_bijective i).1 <| funext fun w => (h n w i).allEq _ _⟩

lemma desc_of_acyclic (A : Coeff X)
    (h : ∀ ⦃U : Spc⦄ (u : U ⟶ X), (A.val u).Acyclic)
    (P : Family X) : A.Desc P :=
  Cx.Hom.qi_of_acyclic _ (h _) (A.cech_acyclic P (fun _ _ => h _))

variable {P : Family X} {S : Site}

lemma desc_id_fiber (A : Coeff X) (P : Family X) : A.id.fiber.Desc P :=
  desc_of_acyclic _ (fun _ _ => (Cx.Hom.qi_fiber _).mp Cx.Hom.id_qi) P

lemma desc_shift_iff : A.shift.Desc P ↔ A.Desc P :=
  ⟨fun h => A.id.fiberSES.desc_right h (desc_id_fiber A P),
    A.id.fiberSES.desc_left (desc_id_fiber A P)⟩

lemma desc_fiber (f : A.Hom B) (a : A.Desc P) (b : B.Desc P) : f.fiber.Desc P :=
  f.fiberSES.desc_middle (desc_shift_iff.mpr b) a

lemma Descent.shift (a : A.Descent S) : A.shift.Descent S :=
  fun _ u _ c => (desc_shift_iff (A := A.pull u)).mpr (a u c)

lemma descent_fiber (f : A.Hom B) (a : A.Descent S) (b : B.Descent S) :
    f.fiber.Descent S :=
  fun _ u _ c => desc_fiber (f.pull u) (a u c) (b u c)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
