module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.FocusData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetImpl

/-!
# Jet coordinates on pools

The packed columns and rows, on finite towers.
Depends on the corresponding simple bead jets.

-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory

variable {C : Context} (P : Pool C)

noncomputable def jets (p : Nat.Primes) : Jets P p := by
  exact (JetImpl.payload C p).val P

@[expose] section

variable (V : Primary) (p : Nat.Primes)

def jetD :
    Columns ℚ_[p] (V.dR p)
      ((Raw.unit C.R.A).finite p) ((P.D V).finite p) :=
  (P.jets p).cD V

def jetF :
    Columns ℚ_[p] (V.fil p)
      ((Raw.unit C.R.A).finite p) ((P.F V).finite p) :=
  (P.jets p).cF V

def jetJ :
    Columns ℚ_[p] (V.tangent p)
      ((Raw.unit C.R.A).finite p) ((P.J V).finite p) :=
  (P.jets p).cJ V

def jetN :
    Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p))
      ((Raw.unit C.R.A).finite p) ((P.N V).finite p) :=
  (P.jets p).cN V

@[reassoc] theorem jetF_incF (x : V.fil p) :
    (P.jetF V p).col x ≫ (P.incF V).finite p = (P.jetD V p).col x :=
  (P.jets p).inc ..

@[reassoc] theorem jetD_projJ (x : V.dR p) :
    (P.jetD V p).col x ≫ (P.projJ V).finite p = (P.jetJ V p).col (V.tan p x) :=
  (P.jets p).quot ..

variable {V} {W : Primary}

@[reassoc] theorem jetD_mapD (f : V ⟶ W) (x : V.dR p) :
    (P.jetD V p).col x ≫ (P.mapD f).finite p =
      (P.jetD W p).col (Primary.dRMap p f x) :=
  (P.jets p).natural ..

private theorem fin_comp {R : P2.Realization} {X Y Z : Raw R.A}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).finite p = f.finite p ≫ g.finite p :=
  (Raw.baseChange R.W.aAQ ⋙ Raw.baseChange (R.af p)).map_comp f g

@[reassoc] theorem jetF_mapF (f : V ⟶ W) (x : V.fil p) :
    (P.jetF V p).col x ≫ (P.mapF f).finite p =
      (P.jetF W p).col (Primary.filMap p f x) := by
  have h : ((P.incF W).finite p ≫ (P.projF W).finite p) = 𝟙 _ := by
    rw [← fin_comp,incF_projF]
    exact (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).map_id _
  have : Mono ((P.incF W).finite p) := mono_of_mono_fac h
  rw [← cancel_mono ((P.incF W).finite p), Category.assoc, ← fin_comp, mapF_incF, fin_comp,
      jetF_incF_assoc, jetD_mapD, jetF_incF]
  rfl

@[reassoc] theorem jetJ_mapJ (f : V ⟶ W) (x : V.tangent p) :
    (P.jetJ V p).col x ≫ (P.mapJ f).finite p =
      (P.jetJ W p).col (Primary.tangentMap p f x) := by
  obtain ⟨v,rfl⟩ := V.tan_surjective p x
  rw [← jetD_projJ, Category.assoc, ← fin_comp, projJ_mapJ, fin_comp, jetD_mapD_assoc,
    jetD_projJ, Primary.tangentMap_tan]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
