module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Raw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.TwoBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Charges

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] {W : C.Ob}
  {I Λ : Type} [Fintype I] [DecidableEq I]

namespace Grid
variable (g : Grid W I Λ) (A : Atlas I Λ)

/-- Section degree centered (for unit letter rank). -/
def centered : Deg W.Lat ((1 : Beta).Form I) :=
  (g.dLat A).charge (indic ⊤) (-(g.dLat A).deg ⊤)

/-- Lane costs centered. -/
def centeredCost (i : Λ) : (1 : Beta).Form I :=
  A.cost i - (g.dLat A).deg ⊤

def centeredEuler [Fintype Λ] : (1 : Beta).Euler I :=
  ∑ i, len (g.lane.cut {i}) • (g.centeredCost A i).Q (g.centeredCost A i)

lemma centered_deg (x) :
    (g.centered A).deg x = (g.dLat A).deg x - len x • (g.dLat A).deg ⊤ := by
  simp [centered, Deg.deg_charge, pair_indic, sub_eq_add_neg]

lemma centered_adm (x) : (g.centered A).Adm x ↔ (g.dLat A).Adm x := by
  rw [centered, Deg.adm_charge]

lemma centered_fd {x} (hx : (g.dLat A).Adm x) :
    (g.centered A).fd x = (g.dLat A).fd x - pair x (indic ⊤) • (g.dLat A).deg ⊤ := by
  rw [centered, hx.fd_charge, smul_neg, pair_comm, sub_eq_add_neg]

end Grid

variable [C.Tensor] {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Raw
variable (w : Raw W σ) (β : Beta) (g : Grid W I Λ) (A : Atlas I Λ)

/-- Left block degree (`realLetter`, one column). -/
abbrev primary := (w.realLetter β).single

/-- Joint degree on intersection domain. -/
def joint : Deg W.Lat (Form (Two.dims β (σ × Fin 4) I)) :=
  Two.degree (w.primary β) (g.centered A)

lemma joint_reg (x) :
    (w.joint β g A).Reg x ↔ (w.primary β).Reg x ∧ (g.dLat A).Reg x :=
  .rfl

lemma joint_finReg (x) :
    (w.joint β g A).FinReg x ↔ (w.primary β).FinReg x ∧ (g.dLat A).FinReg x :=
  Two.finReg (g := g.centered A)

lemma joint_chainReg (c) :
    (w.joint β g A).ChainReg c ↔
      (w.primary β).ChainReg c ∧ (g.dLat A).ChainReg c := by
  rw [joint, Two.chainReg]
  exact and_congr_right' ⟨fun h => ⟨h.lo,h.hi⟩, fun h => ⟨h.lo,h.hi⟩⟩

lemma joint_deg (x) :
    (w.joint β g A).deg x = Two.both ((w.primary β).deg x)
      ((g.dLat A).deg x - len x • (g.dLat A).deg ⊤) := by
  rw [joint, Two.deg_degree, Grid.centered_deg]

lemma joint_adm (x) :
    (w.joint β g A).Adm x ↔ (w.primary β).Adm x ∧ (g.dLat A).Adm x := by
  rw [joint, Two.adm, Grid.centered_adm]

lemma joint_fd {x} (hx : (w.joint β g A).Adm x) :
    (w.joint β g A).fd x = Two.both ((w.primary β).fd x)
      ((g.dLat A).fd x - pair x (indic ⊤) • (g.dLat A).deg ⊤) := by
  rw [← Grid.centered_fd _ _ ((w.joint_adm ..).mp hx).2]
  exact Two.fd hx

variable [Fintype Λ]

def jointMix : Two.Mix β (σ × Fin 4) I :=
  ∑ i, Two.Mix.simple ((w.realLetter β).row.deg (g.lane.cut {i}))
    (g.centeredCost A i)

def jointEuler : Euler (Two.dims β (σ × Fin 4) I) :=
  Two.euler (β.qe w.e) (g.centeredEuler A) (w.jointMix β g A)

omit [C.Complete] in
lemma jointMix_apply (X Y) :
    w.jointMix β g A X Y =
      ∑ i, X.dot ((w.realLetter β).row.deg (g.lane.cut {i})) *
        Y.dot (g.centeredCost A i) := by
  simp only [jointMix, sum_apply, Two.Mix.simple_apply]

structure JointGood : Prop where
  good : (w.joint β g A).EIGood (w.jointEuler β g A)
  energy_left {c} : (w.joint β g A).ChainReg c → ∀ X, 0 ≤ X →
    (((w.joint β g A).grade c).test (Two.inl I X)).energy =
      (((w.primary β).grade c).test X).energy
  energy_right {c} : (w.joint β g A).ChainReg c → ∀ Y, 0 ≤ Y →
    (((w.joint β g A).grade c).test (Two.inr β _ Y)).energy =
      (((g.centered A).grade c).test Y).energy
  energy_right_zero {c} : (w.joint β g A).ChainReg c →
    ∀ Y : (1 : Beta).Form I, 0 ≤ Y → Y.dot ((g.dLat A).deg ⊤) = 0 →
    (((w.joint β g A).grade c).test (Two.inr β _ Y)).energy =
      (((g.dLat A).grade c).test Y).energy

end Raw

class JointEI : Prop where
  theorem_all
    {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {W : C.Ob} {σ I Λ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ]
    {w : Raw W σ} {β : Beta} {g : Grid W I Λ} :
    w.Valid β → (∀ x, g.Integral (w.words.letter x)) →
    ∀ A, w.JointGood β g A

end OAI.NumberTheory.BSD.RADCOM.C11
