module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Push
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafPeel

/-! # Postnikov tower of an adic complex -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {ℓ : ℕ} {X Y : Spc} {S : Site}

/-! ## Comparing an ordinary presheaf to its sheafification -/

namespace Psh

variable {A B : Psh X} (f : A.Hom B) (S)

lemma local_ε (A : Psh X) : (A.ε S).Local S :=
  fun p => (A.ε S).stalk_bijective S p.x fun M => A.cart_ε_chart S M.chart

lemma local_ι (A : Psh X) : (A.ι S).Local S :=
  fun p => A.bijective_ι p

lemma Hom.comp_ε :
    f.comp (A.ε S) = (B.ε S).comp (f.cart S) := by
  ext; exact (f.cart_ε ..).symm

lemma Hom.comp_ι :
    (f.sh S).psh.comp (A.ι S) = (B.ι S).comp (f.cart S) := by
  ext _ u x
  exact Subtype.ext (funext fun p => ((f.cart S).natural u p.x x).symm)

lemma Hom.one_square {C D : Psh X} {f : A.Hom B}
    {g : A.Hom C} {h : B.Hom D} {k : C.Hom D}
    (e : h.comp f = k.comp g) :
    h.one.comp f.one = k.one.comp g.one := by
  rw [← Hom.comp_one, ← Hom.comp_one, e]

end Psh

namespace ProCoeff

variable (A : ProCoeff ℓ X)

/-- Concentrate a cohomology presheaf in degree zero. -/
@[instance_reducible]
def oneH (i : ℕ) : ProCoeff ℓ X where
  obj n := ((A.obj n).H i).one
  step n := ((A.step n).H i).one
  killed n := ((A.killed n).H i).one

variable (S)

@[instance_reducible]
def cartH (i : ℕ) : ProCoeff ℓ X where
  obj n := (((A.obj n).H i).cart S).one
  step n := (((A.step n).H i).cart S).one
  killed n := (((A.killed n).H i).cart S).one

def εH (i) : (A.cartH S i).Hom (A.oneH i) where
  app n := (((A.obj n).H i).ε S).one
  comm n := Psh.Hom.one_square (((A.step n).H i).comp_ε S)

def ιH (i) : (A.cartH S i).Hom (A.coh S i).one where
  app n := (((A.obj n).H i).ι S).one
  comm n := Psh.Hom.one_square (((A.step n).H i).comp_ι S)

lemma local_εH (i) : (A.εH S i).Local S :=
  fun n => (((A.obj n).H i).local_ε S).one

lemma local_ιH (i) : (A.ιH S i).Local S :=
  fun n => (((A.obj n).H i).local_ι S).one

lemma image_oneH (f : X ⟶ Y) (i j) :
    ((A.coh S i).image f j).Iso ((A.oneH i).image S f j) := by
  rw [← Adic.image_one]
  exact Adic.Iso.trans
    (Adic.Iso.symm ⟨_,(A.local_ιH S i).image f j⟩)
    ⟨_,(A.local_εH S i).image f j⟩

/-! ## Peeling -/

@[instance_reducible]
def peel : ProCoeff ℓ X where
  obj n := (A.obj n).peel
  step n := (A.step n).peel
  killed n := by
    intro _ u i x
    let C := (A.obj n).val u
    obtain ⟨x,rfl⟩ := C.surjective_peelπ i x
    exact (map_nsmul _ _ _).symm.trans
      ((congrArg (C.peelπ i) (A.killed n u _ x)).trans (map_zero _))

def toPeel : A.Hom A.peel.shift where
  app n := (A.obj n).toPeel
  comm n := ((A.step n).toPeel).symm

def headMap : (A.oneH 0).Hom A.toPeel.fiber where
  app n := (A.obj n).headMap
  comm n := (A.step n).headMap

lemma local_headMap : A.headMap.Local S :=
  fun n => Coeff.Hom.local_of (fun _ u _ => ((A.obj n).val u).qi_headMap)

lemma image_head (f : X ⟶ Y) (j) :
    ((A.coh S 0).image f j).Iso (A.toPeel.fiber.image S f j) :=
  (A.image_oneH S f 0 j).trans ⟨_,(A.local_headMap S).image f j⟩

def peelH (i) : (A.coh S (i+1)).Hom (A.peel.coh S i) where
  app n := ((A.obj n).peelH i).sh S
  comm n := by
    have h := congrArg (fun k => k.sh S) ((A.step n).peelH i)
    rw [Psh.Hom.comp_sh,Psh.Hom.comp_sh] at h
    exact h

lemma coh_peel (i) : (A.coh S (i+1)).Iso (A.peel.coh S i) :=
  ⟨A.peelH S i,fun n p => ((A.obj n).peelH i).stalk_bijective S p.x
    (fun M => ((A.obj n).val M.u).bijective_peelH i)⟩

/-- The tail starting in degree i (shifted down i times). -/
def tail : ℕ → ProCoeff ℓ X
  | 0 => A
  | i+1 => (tail i).peel

lemma coh_tail (i j) :
    (A.coh S (i+j)).Iso ((A.tail i).coh S j) := by
  induction i generalizing j with
  | zero => rw [zero_add,tail]
  | succ i ih =>
    rw [show i+1+j=i+(j+1) by omega, tail]
    exact (ih _).trans ((A.tail i).coh_peel S j)

end ProCoeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
