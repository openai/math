module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafUnit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafChange
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sum

/-!
# TB and ModSh: products and sums
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
namespace TB
variable {X : Scheme.{0}}

section Sum
variable {i j : Type} {M N : X.Mod}

def Coord.sum (c : Coord i M) (d : Coord j N) : Coord (i ⊕ j) (M.prod N) where
  stalk p :=
    (LinearEquiv.sumArrowLequivProdArrow i j p.O p.O).symm.toLinearMap.comp
      { toFun := fun s ↦ (c.stalk p s.1, d.stalk p s.2)
        map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ ↦ Prod.ext (LinearMap.map_smulₛₗ ..) (LinearMap.map_smulₛₗ ..) }

lemma Coord.raw_sum (c : Coord i M) (d : Coord j N) (s) :
    (c.sum d).raw s = Sum.elim (c.raw (fun x ↦ (s x).1)) (d.raw (fun x ↦ (s x).2)) := by
  funext a; cases a <;> rfl

lemma Coord.IsBC.sum {c : Coord i M} {d : Coord j N} (hc : c.IsBC) (hd : d.IsBC) :
    (c.sum d).IsBC := fun p ↦
  (OAI.NumberTheory.Transcendence.IsBC.of_linearEquiv
    (LinearEquiv.sumArrowLequivProdArrow i j p.O p.O).symm).comp ((hc p).prod (hd p))

variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  {A : X.TB i} {B : X.TB j}

lemma Rep.sum {c : Coord i M} {d : Coord j N}
    (ha : A.Rep c) (hb : B.Rep d) : (A.sum B).Rep (c.sum d) := by
  refine ⟨ha.vb.prod hb.vb,ha.bc.sum hb.bc,?_⟩
  intro U s hs
  rw [pull_sum,reg_sum]
  exact ⟨ha.reg ((M.fst N).regOn hs), hb.reg ((M.snd N).regOn hs)⟩

def Neutral.sumSheaf (ha : A.Neutral) (hb : B.Neutral) :
    (A.sheaf.prod B.sheaf).Equiv (A.sum B).sheaf :=
  (ha.rep.sum hb.rep).equiv

lemma Neutral.coord_sumSheaf (ha : A.Neutral) (hb : B.Neutral) (s) :
    (A.sum B).coord ((ha.sumSheaf hb).toHom.rawMap s) =
      Sum.elim (A.coord (fun x ↦ (s x).1)) (B.coord (fun x ↦ (s x).2)) :=
  ((ha.rep.sum hb.rep).coord_equiv _).trans (Coord.raw_sum ..)

end Sum

section Dsum
variable {ι : Type} [Fintype ι] {i : ι → Type} {M : ι → X.Mod}

def Coord.dsum (c : ∀ a, Coord (i a) (M a)) : Coord (Sigma i) (ModSh.pi M) where
  stalk p :=
    { toFun := fun s z ↦ (c z.1).stalk p (s z.1) z.2
      map_add' := fun s t ↦ funext fun z ↦
        congrFun (map_add ((c z.1).stalk p) (s z.1) (t z.1)) z.2
      map_smul' := fun r s ↦ funext fun z ↦
        congrFun (((c z.1).stalk p).map_smulₛₗ r (s z.1)) z.2 }

lemma Coord.raw_dsum (c : ∀ a, Coord (i a) (M a)) (s) :
    (Coord.dsum c).raw s = fun z ↦ (c z.1).raw (fun x ↦ s x z.1) z.2 := rfl

lemma Coord.IsBC.dsum {c : ∀ a, Coord (i a) (M a)} (h : ∀ a, (c a).IsBC) :
    (Coord.dsum c).IsBC := fun p ↦
  (OAI.NumberTheory.Transcendence.IsBC.of_linearEquiv
    (LinearEquiv.piCurry p.O (fun a (_ : i a) ↦ p.O)).symm).comp
      (OAI.NumberTheory.Transcendence.IsBC.pi (fun a ↦ h a p))

variable [DecidableEq ι] [∀ a, Fintype (i a)] [∀ a, DecidableEq (i a)]
  {A : ∀ a, X.TB (i a)}

lemma Rep.dsum {c : ∀ a, Coord (i a) (M a)} (h : ∀ a, (A a).Rep (c a)) :
    (dsum A).Rep (Coord.dsum c) := by
  refine ⟨ModSh.VB.pi (fun a ↦ (h a).vb), Coord.IsBC.dsum (fun a ↦ (h a).bc),?_⟩
  intro U s hs
  rw [pull_dsum,reg_dsum]
  exact fun a ↦ (h a).reg ((ModSh.proj M a).regOn hs)

def dsumSheaf (h : ∀ a, (A a).Neutral) :
    (ModSh.pi (fun a ↦ (A a).sheaf)).Equiv (dsum A).sheaf :=
  (Rep.dsum (fun a ↦ (h a).rep)).equiv

lemma coord_dsumSheaf (h : ∀ a, (A a).Neutral) (s) :
    (dsum A).coord ((dsumSheaf h).toHom.rawMap s) =
      fun z ↦ (A z.1).coord (fun x ↦ s x z.1) z.2 :=
  (Rep.dsum (fun a ↦ (h a).rep)).coord_equiv s

end Dsum

section Copies

def Coord.copies {i : Type} {M : X.Mod} (c : Coord i M) (ι : Type) [Fintype ι] :
    Coord (ι × i) (ModSh.pi (fun _ : ι ↦ M)) :=
  (Coord.dsum (fun _ ↦ c)).reindex (Equiv.sigmaEquivProd ι i)

lemma Coord.raw_copies {i : Type} {M : X.Mod} (c : Coord i M) (ι : Type) [Fintype ι] (s) :
    (c.copies ι).raw s = fun z ↦ c.raw (fun x ↦ s x z.1) z.2 := rfl

variable {i : Type} [Fintype i] [DecidableEq i] {M : X.Mod} {A : X.TB i}

lemma Rep.copies {c : Coord i M} (ha : A.Rep c) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (A.copies ι).Rep (c.copies ι) := by
  rw [copies_eq]
  exact (Rep.dsum (fun _ ↦ ha)).reindex _

def Neutral.copiesSheaf (ha : A.Neutral) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ModSh.pi (fun _ : ι ↦ A.sheaf)).Equiv (A.copies ι).sheaf :=
  (ha.rep.copies ι).equiv

lemma Neutral.coord_copiesSheaf (ha : A.Neutral) (ι : Type) [Fintype ι] [DecidableEq ι] (s) :
    (A.copies ι).coord ((ha.copiesSheaf ι).toHom.rawMap s) =
      fun z ↦ A.coord (fun x ↦ s x z.1) z.2 :=
  (ha.rep.copies ι).coord_equiv _

end Copies

variable (X) (i : Type) [Fintype i]

def coordOne : Coord i (ModSh.pi (fun _ : i ↦ X.𝒪.self)) :=
  ((coordUnit X).copies i).reindex (Equiv.prodPUnit i)

lemma raw_coordOne (s) :
    (coordOne X i).raw s = fun a ↦ X.rawR0 (fun x ↦ s x a) :=
  funext (fun a ↦ congrFun (raw_coordUnit (fun x ↦ s x a)) ())

variable [DecidableEq i]

lemma rep_one : (1 : X.TB i).Rep (coordOne X i) := by
  have h := ((rep_unit X).copies i).reindex (Equiv.prodPUnit i)
  rw [copies,tensor_one_one,reindex_one] at h
  exact h

def oneSheaf : (ModSh.pi (fun _ : i ↦ X.𝒪.self)).Equiv (1 : X.TB i).sheaf :=
  (rep_one X i).equiv

lemma coord_oneSheaf (s) :
    (1 : X.TB i).coord ((oneSheaf X i).toHom.rawMap s) =
      fun a ↦ X.rawR0 (fun x ↦ s x a) :=
  ((rep_one X i).coord_equiv s).trans (raw_coordOne X i s)

end TB
end AlgebraicGeometry.Scheme
