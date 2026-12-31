module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.GoodPush
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit

/-! # Proper maps preserve goodness (interface) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Function

class ProperAdic : Prop where
  push {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} {ℓ : ℕ} [Fact ℓ.Prime]
    (hf : Proper f) (inv : InvertibleOn Y ℓ) : Adic.GoodPush ℓ etale f

variable {X Y : Spc} {S : Site} {ℓ : ℕ} {f : X ⟶ Y}

lemma Sh.edge_split_point (A : Sh S X) (f : X ⟶ Y) (i) (p : S.Pt Y) (h : p.Split) :
    Bijective (fun x => (A.edge f i x).1 p) :=
  ((A.preImage f i).split_η p h).comp (A.toPre_bijective f i)

namespace Adic

def edgeAt (A : Adic ℓ S X) (f : X ⟶ Y) (p : S.Pt Y) (i) :
    (A.H i).Hom ((A.image f i).pt p) :=
  ((A.image f i).gammaPt p).comp (A.edge f i)

lemma edgeAt_split (A : Adic ℓ S X) (f : X ⟶ Y) (p : S.Pt Y) (h : p.Split) (i) :
    (A.edgeAt f p i).Bijective :=
  fun n => (A.obj n).edge_split_point f i p h

lemma Hom.edgeAt {A B : Adic ℓ S X} (g : A.Hom B) (f : X ⟶ Y) (p : S.Pt Y) (i) :
    ((g.image f i).pt p).comp (A.edgeAt f p i) = (B.edgeAt f p i).comp (g.H i) := by
  ext n x
  exact congrArg (fun w => w.1 p) ((g.app n).edge f i x)

variable [Fact ℓ.Prime]

namespace GoodPush

variable (t : GoodPush ℓ S f) (p : S.Pt Y) (h : p.Split) {A B : Adic ℓ S X}
include t h

lemma finite_H (a : A.Good) (i) : (A.H i).FiniteLevels := by
  intro n
  have := (t.good a i).finite p n
  exact Finite.of_injective _ (A.edgeAt_split f p h i n).1

lemma fg_H (a : A.Good) (i) : (A.H i).FG :=
  Tower.Hom.Injective.fg (fun n => (A.edgeAt_split f p h i n).1) ((t.good a i).fg p)

lemma zero_H (a : A.Good) (z : A.QZero) (i) : Subsingleton (A.H i).Q := by
  constructor
  intro x y
  apply (A.edgeAt_split f p h i).Q.1
  exact (t.zero a z i p).allEq _ _

lemma iso_H (a : A.Good) (b : B.Good) {g : A.Hom B} (e : g.QIso) (i) :
    Bijective (g.H i).Q := by
  apply ((B.edgeAt_split f p h i).Q.of_comp_iff' _).mp
  change Bijective ((B.edgeAt f p i).Q.comp (g.H i).Q)
  rw [← Tower.Hom.comp_Q, ← g.edgeAt, Tower.Hom.comp_Q]
  exact (t.iso a b e i p).comp (A.edgeAt_split f p h i).Q

end GoodPush

variable [ProperAdic] {A B : Adic ℓ etale X}

lemma Good.image [IsScheme Y] (a : A.Good) (hf : Proper f) (inv : InvertibleOn Y ℓ) (i) :
    (A.image f i).Good :=
  (ProperAdic.push hf inv).good a i

lemma QZero.image [IsScheme Y] (z : A.QZero) (hf : Proper f) (inv : InvertibleOn Y ℓ)
    (a : A.Good) (i) :
    (A.image f i).QZero :=
  (ProperAdic.push hf inv).zero a z i

lemma Hom.QIso.image [IsScheme Y] {g : A.Hom B} (e : g.QIso)
    (hf : Proper f) (inv : InvertibleOn Y ℓ) (a : A.Good) (b : B.Good) (i) :
    (g.image f i).QIso :=
  (ProperAdic.push hf inv).iso a b e i

variable {K : Type} [Field K] [IsAlgClosed K] {f : X ⟶ spec K}

private def point (K : Type) [Field K] [IsAlgClosed K] : etale.Pt (spec K) :=
  ⟨GeoFld.of K,𝟙 _⟩

omit [ProperAdic] in
include K in
private lemma split : (point K).Split :=
  fun N => ⟨N.t,rfl,N.w⟩

lemma Good.finite_H (a : A.Good) (hf : Proper f) (inv : InvertibleOn (spec K) ℓ) (i) :
    (A.H i).FiniteLevels :=
  (ProperAdic.push hf inv).finite_H _ split a i

lemma Good.fg_H (a : A.Good) (hf : Proper f) (inv : InvertibleOn (spec K) ℓ) (i) :
    (A.H i).FG :=
  (ProperAdic.push hf inv).fg_H _ split a i

lemma QZero.H (z : A.QZero) (hf : Proper f) (inv : InvertibleOn (spec K) ℓ)
    (a : A.Good) (i) : Subsingleton (A.H i).Q :=
  (ProperAdic.push hf inv).zero_H _ split a z i

lemma Hom.QIso.H {g : A.Hom B} (e : g.QIso)
    (hf : Proper f) (inv : InvertibleOn (spec K) ℓ)
    (a : A.Good) (b : B.Good) (i) :
    Function.Bijective (g.H i).Q :=
  (ProperAdic.push hf inv).iso_H _ split a b e i

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
