module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Gesso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Bushel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dual step on pools

Mirror of `Gesso.lean` and the jet coordinates on J.
JN uses the projecting matrix itself along the negative wires.
The price bounds (shown terms) are again uniform over pools.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log Module

variable {C : Context} (P : Pool C) (V : Primary) (j : ℕ)

theorem anointed (C : Context) (V : Primary) (j : ℕ) :
    ∃ e : ∀ P : Pool C, P.N V ⟶ P.N V,
      Shows C e ∧ ∀ (P : Pool C) (p : Nat.Primes),
        (P.jetN V p).Crop (V.flag p j).dualAnnihilator ((e P).finite p) := by
  exact peelAll C V j

/-- At weight `-j-1`. -/
def rind : P.N V ⟶ P.N V := (anointed C V j).choose P

theorem rind_crop (p : Nat.Primes) :
    (P.jetN V p).Crop (V.flag p j).dualAnnihilator ((P.rind V j).finite p) :=
  (anointed C V j).choose_spec.2 P p

theorem shows_rind (C : Context) (V : Primary) (j : ℕ) :
    Shows C (fun P => P.rind V j) :=
  (anointed C V j).choose_spec.1

theorem rind_idem : P.rind V j ≫ P.rind V j = P.rind V j :=
  dip_inj fun p => ((dip C p).map_comp ..).trans (P.rind_crop V j p).idem

@[instance_reducible] def JN : Raw C.R.A := Raw.slice (P.rind_idem V 0)
def incJN : P.JN V ⟶ P.N V := Raw.sliceInc _
def projJN : P.N V ⟶ P.JN V := Raw.sliceOut _

@[reassoc] theorem incJN_projJN : P.incJN V ≫ P.projJN V = 𝟙 _ :=
  Raw.sliceInc_out _

theorem projJN_incJN : P.projJN V ≫ P.incJN V = P.rind V 0 :=
  Raw.sliceOut_inc _

theorem showsJN (C : Context) (V : Primary) :
    ShowsObj C (fun P => P.JN V) where
  over := (shows_rind C V 0).over
  good := (shows_rind C V 0).good

theorem shows_incJN (C : Context) (V : Primary) :
    Shows C (fun P => P.incJN V) where
  over := (shows_rind C V 0).over
  good := (shows_rind C V 0).good

theorem shows_projJN (C : Context) (V : Primary) :
    Shows C (fun P => P.projJN V) where
  over := (shows_rind C V 0).over
  good := (shows_rind C V 0).good

variable (p : Nat.Primes)

lemma dualMap_tan_injective : Function.Injective (V.tan p).dualMap :=
  (V.tan p).dualMap_injective_of_surjective (V.tan_surjective p)

lemma incJN_projJN_finite :
    (P.incJN V).finite p ≫ (P.projJN V).finite p = 𝟙 _ := by
  change (dip C p).map _ ≫ (dip C p).map _ = _
  rw [← Functor.map_comp, incJN_projJN, (dip C p).map_id]

theorem exists_jetJN :
    ∃ c : Columns ℚ_[p] (Dual ℚ_[p] (V.tangent p))
        ((Raw.unit C.R.A).finite p) ((P.JN V).finite p),
      ∀ u, c.col u ≫ (P.incJN V).finite p = (P.jetN V p).col ((V.tan p).dualMap u) := by
  have : Module.Finite ℚ_[p] (V.tangent p) := by
    obtain ⟨_,_,b,_⟩ := (P.jetJ V p).span; exact .of_basis b
  refine Columns.Crop.exists_columns ?_ (P.incJN_projJN_finite V p) (dualMap_tan_injective V p)
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Primary.ker_tan]
  rw [show (P.projJN V).finite p ≫ _ = _ from ((dip C p).map_comp ..).symm, projJN_incJN]
  exact P.rind_crop V 0 p

def jetJN :
    Columns ℚ_[p] (Dual ℚ_[p] (V.tangent p))
      ((Raw.unit C.R.A).finite p) ((P.JN V).finite p) :=
  (P.exists_jetJN V p).choose

@[reassoc] theorem jetJN_inc (u) :
    (P.jetJN V p).col u ≫ (P.incJN V).finite p =
      (P.jetN V p).col ((V.tan p).dualMap u) :=
  (P.exists_jetJN V p).choose_spec u

theorem shows_jetJN (C : Context) (V : Primary) (p : Nat.Primes) :
    (C.R.plotF p).ShowsColumns (.basic 0) (fun P => (C.R.paletteFPlus p).live P.supp)
      (fun P : Pool C => P.jetJN V p) :=
  let g := Glass.towerPlus C.R p
  (shows_jetN C V p).summand
    ((shows_incJN C V).map g.map (fun _ => g.mem_live _))
    ((shows_projJN C V).map g.map (fun _ => g.mem_live _))
    (fun P => P.incJN_projJN_finite V p)
    _ (dualMap_tan_injective V p) (fun P => P.jetJN_inc V p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
