module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Forward
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI

/-!
# Sensor availability for operation macros
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WW

open _root_.CategoryTheory CategoryTheory
open scoped Kronecker

variable {L : Type} (x : WW L)

def evCoeff : (x.dual * x).coeff ⟶ (1 : WW L).coeff where
  matrix := Matrix.evalMat ℤ x.ι
  isEquivariant p g := by
    rw [show (x.dual * x).coeff.act p g =
      x.dual.coeff.act p g ⊗ₖ x.coeff.act p g from rfl]
    rw [coeff_act_dual, ← Coeff.dual_act]
    exact x.coeff.ev.act p g

def coevCoeff : (1 : WW L).coeff ⟶ (x * x.dual).coeff where
  matrix := Matrix.coevalMat ℤ x.ι
  isEquivariant p g := by
    rw [show (x * x.dual).coeff.act p g =
      x.coeff.act p g ⊗ₖ x.dual.coeff.act p g from rfl]
    rw [coeff_act_dual, ← Coeff.dual_act]
    exact x.coeff.coev.act p g

end BSD.P4.WW

namespace BSD.P4.WOp
open P2 SharedCat

variable {I : Type} {x y : Wrd I}

lemma weave_avail (w : WW.Weave x y) : (weave w).Avail :=
  uniform_avail w.uniform

lemma ev_ins_avail (a : Letter) (i : I) (c : ℝ) :
    (ev (.ins a i c)).Avail :=
  let x := WW.atom a ()
  geo_avail (x.dual * x) 1 i c x.evCoeff.geo

lemma coev_ins_avail (a : Letter) (i : I) (c : ℝ) :
    (coev (.ins a i c)).Avail :=
  let x := WW.atom a ()
  geo_avail 1 (x * x.dual) i c x.coevCoeff.geo

lemma Avail.mate {f : WOp x y} (hf : f.Avail)
    (hc : (coev x).Avail) (he : (ev y).Avail) : f.mate.Avail :=
  (weave_avail _).comp <| (hc.left _).comp <| (weave_avail _).comp <|
    ((hf.left _).right _).comp <| (he.right _).comp (weave_avail _)

lemma tranSign_avail {a : Letter} {i j : I} {ci cj : ℝ} {e : Cut Seam} {w : Bool} {P : Pole}
    (h : i ≠ j) (hf : a.Forward e ci cj) (hp : Pays a.prim e w P) :
    (tranSign a i j ci cj e w P).Avail := by
  rcases a with ⟨A,_|_⟩
  · exact tran_avail h hf hp
  · rw [show (⟨A,true⟩ : Letter) = .minus A from rfl, tranSign_minus]
    refine Avail.mate ?_ (coev_ins_avail _ _ _) (ev_ins_avail _ _ _)
    exact tran_avail h.symm hf hp.transpose

end BSD.P4.WOp

end OAI.NumberTheory.BirchSwinnertonDyer
