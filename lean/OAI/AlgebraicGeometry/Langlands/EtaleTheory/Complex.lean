module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Iso

/-! # Adic complexes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG.Space Function

variable {X Y Z : Spc} {m ℓ : ℕ} {S : Site}

/-! ## Torsion hypotheses -/

def Psh.Killed (A : Psh X) (m : ℕ) :=
  ∀ ⦃U⦄ (u : U ⟶ X) (x : A.val u), m • x = 0

def Coeff.Killed (A : Coeff X) (m : ℕ) :=
  ∀ ⦃U⦄ (u : U ⟶ X) i (x : (A.val u).X i), m • x = 0

lemma Sh.Killed.psh {A : Sh S X} (h : A.Killed m) : A.psh.Killed m :=
  fun _ u => (h.pull u).gamma

namespace Psh.Killed

variable {A : Psh X} (h : A.Killed m)
include h

lemma pull (u : Y ⟶ X) : (A.pull u).Killed m := fun _ v => h (v ≫ u)

lemma one : A.one.Killed m := by
  intro _ u i x
  cases i
  · exact h u x
  · rfl

lemma cart (S : Site) : (A.cart S).Killed m := by
  intro _ u x
  obtain ⟨N,y,rfl⟩ := A.exists_germ (x := u) x
  exact (map_nsmul (A.germ N) m y).symm.trans (by rw [h, map_zero])

lemma sh (S : Site) : (A.sh S).Killed m := fun p => h.cart S p.x

end Psh.Killed

namespace Coeff

variable {A B C : Coeff X}

lemma Hom.nsmul_app_f (a : A.Hom B) (n : ℕ) (u : Y ⟶ X) (i x) :
    ((n • a).app u).f i x = n • (a.app u).f i x :=
  map_nsmul (.mk' (fun k : A.Hom B => (k.app u).f i x) (fun _ _ => rfl) : A.Hom B →+ _) n a

lemma killed_iff : A.Killed m ↔ m • A.id = 0 := by
  constructor
  · intro h; ext
    rw [Hom.nsmul_app_f, h]
    rfl
  · intro h _ u i x
    exact (A.id.nsmul_app_f m u i x).symm.trans (by rw [h]; rfl)

lemma id_derived (S : Site) : A.id.derived S = (A.derived S).id :=
  Hom.ext (funext fun _ => funext fun _ => id_R S)

lemma Hom.add_derived (S : Site) (a b : A.Hom B) :
    (a + b).derived S = a.derived S + b.derived S :=
  Hom.ext (funext fun _ => funext fun u => (a.pull u).add_R S (b.pull u))

lemma Hom.comp_derived (S : Site) (b : B.Hom C) (a : A.Hom B) :
    (b.comp a).derived S = (b.derived S).comp (a.derived S) :=
  Hom.ext (funext fun _ => funext fun u => (b.pull u).comp_R S (a.pull u))

namespace Killed

variable (h : A.Killed m)
include h

lemma pull (u : Y ⟶ X) : (A.pull u).Killed m := fun _ v => h (v ≫ u)

lemma term (i) : (A.term i).Killed m := fun _ u => h u i

lemma H (i) : (A.H i).Killed m := by
  intro _ u x
  induction x using Cx.induction with
  | cls x hx =>
    let z : (A.val u).cycles i := ⟨x,hx⟩
    have hz : m • z = 0 := Subtype.ext (by simpa using h u i z.1)
    exact (map_nsmul ((A.val u).π i) m z).symm.trans (by rw [hz,map_zero])

lemma coh (S : Site) (i) : (A.coh S i).Killed m :=
  (h.H i).sh S

lemma shift : A.shift.Killed m := by
  intro _ u i x
  cases i
  · rfl
  · exact h u _ x

lemma fiber (k : B.Killed m) (a : A.Hom B) : a.fiber.Killed m :=
  fun _ u i x => Prod.ext (h u i x.1) (k.shift u i x.2)

lemma push (u : X ⟶ Y) : (A.push u).Killed m := fun _ v => h (pb.fst u v)

lemma derived (S : Site) : (A.derived S).Killed m := by
  let d : A.Hom A →+ (A.derived S).Hom (A.derived S) :=
    .mk' (fun a => a.derived S) (Hom.add_derived S)
  rw [killed_iff, ← id_derived]
  exact (map_nsmul d m A.id).symm.trans (by rw [killed_iff.mp h, map_zero])

end Killed
end Coeff

/-! ## Adic complexes -/

structure ProCoeff (ℓ : ℕ) (X : Spc) where
  obj : ℕ → Coeff X
  step (n) : (obj (n+1)).Hom (obj n)
  killed (n) : (obj n).Killed (ℓ ^ (n+1))

namespace ProCoeff

variable {A B C : ProCoeff ℓ X}

variable (A B) in
@[ext]
structure Hom where
  app (n) : (A.obj n).Hom (B.obj n)
  comm (n) : (B.step n).comp (app _) = (app n).comp (A.step n)

@[simps]
def id (A : ProCoeff ℓ X) : A.Hom A where
  app _ := Coeff.id _
  comm _ := rfl

lemma Hom.comm_app (a : A.Hom B) (n) (u : Y ⟶ X) (i x) :
    ((B.step n).app u).f i (((a.app _).app u).f i x) =
    ((a.app n).app u).f i (((A.step n).app u).f i x) :=
  congrArg (fun b => (b.app u).f i x) (a.comm n)

@[simps]
def Hom.comp (b : B.Hom C) (a : A.Hom B) : A.Hom C where
  app n := (b.app n).comp (a.app n)
  comm n := by ext; simp [comm_app]

@[instance_reducible]
def coh (A : ProCoeff ℓ X) (S : Site) (i : ℕ) : Adic ℓ S X where
  obj n := (A.obj n).coh S i
  step n := (A.step n).coh S i
  killed n := (A.killed n).coh S i

def Hom.coh (a : A.Hom B) (S : Site) (i) : (A.coh S i).Hom (B.coh S i) where
  app n := (a.app n).coh S i
  comm n := by
    have e := congrArg (fun b => b.coh S i) (a.comm n)
    rw [Coeff.Hom.comp_coh,Coeff.Hom.comp_coh] at e
    exact e

def Hom.Local (a : A.Hom B) (S : Site) : Prop :=
  ∀ n, (a.app n).Local S

lemma Hom.Local.coh {a : A.Hom B} (h : a.Local S) (i) : (a.coh S i).Bijective :=
  fun n => (h n).coh i

def SES (a : A.Hom B) (b : B.Hom C) : Prop :=
  ∀ n, Coeff.SES (a.app n) (b.app n)

namespace SES

variable {a : A.Hom B} {b : B.Hom C} (s : SES a b) (S)
include s

def δ (i) : (C.coh S i).Hom (A.coh S (i+1)) where
  app n := (s n).δ S i
  comm n := ((s _).naturality S (s n) _ _ _ (a.comm n).symm (b.comm n).symm i).symm

lemma injective : (a.coh S 0).Injective :=
  fun n => (s n).injective S

lemma exact_middle (i) : Adic.Exact (a.coh S i) (b.coh S i) :=
  fun n => (s n).exact_middle S i

lemma exact_right (i) : Adic.Exact (b.coh S i) (s.δ S i) :=
  fun n => (s n).exact_right S i

lemma exact_left (i) : Adic.Exact (s.δ S i) (a.coh S _) :=
  fun n => (s n).exact_left S i

end SES

@[instance_reducible]
def shift (A : ProCoeff ℓ X) : ProCoeff ℓ X where
  obj n := (A.obj n).shift
  step n := (A.step n).shift
  killed n := (A.killed n).shift

namespace Hom

variable (a : A.Hom B)

@[instance_reducible]
def fiber : ProCoeff ℓ X where
  obj n := (a.app n).fiber
  step n := (a.app (n+1)).mapFiber _ _ _ (a.comm n).symm
  killed n := (A.killed n).fiber (B.killed n) _

def inFiber : B.shift.Hom a.fiber where
  app n := (a.app n).inFiber
  comm n := by
    ext _ u i x
    exact Prod.ext (map_zero (((A.step n).app u).f i)) rfl

def outFiber : a.fiber.Hom A where
  app n := (a.app n).outFiber
  comm n := by ext; rfl

lemma fiberSES : SES a.inFiber a.outFiber :=
  fun n => (a.app n).fiberSES

end Hom

/-! ## Derived resolution -/

variable (S)

@[instance_reducible]
def derived (A : ProCoeff ℓ X) : ProCoeff ℓ X where
  obj n := (A.obj n).derived S
  step n := (A.step n).derived S
  killed n := (A.killed n).derived S

def Hom.derived (a : A.Hom B) : (A.derived S).Hom (B.derived S) where
  app n := (a.app n).derived S
  comm n := by
    have e := congrArg (fun b => b.derived S) (a.comm n)
    rw [Coeff.Hom.comp_derived,Coeff.Hom.comp_derived] at e
    exact e

def unit (A : ProCoeff ℓ X) : A.Hom (A.derived S) where
  app n := (A.obj n).unit S
  comm n := (A.step n).derived_unit S

lemma local_unit (A : ProCoeff ℓ X) : (A.unit S).Local S :=
  fun n => (A.obj n).local_unit S

def Descent (A : ProCoeff ℓ X) : Prop :=
  ∀ n, (A.obj n).Descent S

lemma descent_derived (A : ProCoeff ℓ X) : (A.derived S).Descent S :=
  fun n => (A.obj n).descent_derived S

lemma SES.derived {a : A.Hom B} {b : B.Hom C} (s : SES a b) :
    SES (a.derived S) (b.derived S) := by
  intro n _ u
  have h : Coeff.LocalSES S ((a.app n).pull u) ((b.app n).pull u) :=
    Coeff.localSES_of (fun _ v _ => s n (v ≫ u))
  exact h.R

variable {S}

lemma descent_fiber (a : A.Hom B) (h : A.Descent S) (k : B.Descent S) :
    a.fiber.Descent S :=
  fun n => Coeff.descent_fiber (a.app n) (h n) (k n)

lemma Descent.shift (h : A.Descent S) : A.shift.Descent S :=
  fun n => (h n).shift

end ProCoeff

namespace Adic

@[instance_reducible]
def one (A : Adic ℓ S X) : ProCoeff ℓ X where
  obj n := (A.obj n).psh.one
  step n := (A.step n).psh.one
  killed n := (A.killed n).psh.one

@[instance_reducible]
def resolved (A : Adic ℓ S X) : ProCoeff ℓ X where
  obj n := (A.obj n).resolved
  step n := (A.step n).resolved
  killed n := (A.one.derived S).killed n

lemma descent_resolved (A : Adic ℓ S X) : A.resolved.Descent S :=
  fun n => (A.obj n).descent_resolved

end Adic
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
