module

public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.EI
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Eval
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.GradeSig
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Center
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Forward
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Subdegree
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy.Two

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

universe u
variable {β : Beta} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  {L : Type u} [RankLat L]
  {d : Deg L (β.Form R)} {g : Deg L ((1 : Beta).Form S)}

local notation "L₁" => β.Form R
local notation "L₂" => Beta.Form 1 S

open Deg
variable [CompareGrade.{u}] {e : β.Euler R} {r : (1 : Beta).Euler S} {m : Mix β R S}
    (h : Forward d g m) (hd : d.EIGood e) (hg : g.EIGood r)
    {c : FChain L} (hc : (degree d g).ChainReg c)
include h hd hg hc

lemma Forward.energy_left {X : L₁} (hx : 0 ≤ X) :
    (((degree d g).grade c).test (inl S X)).energy = ((d.grade c).test X).energy := by
  have hj := h.ei hd hg
  have hk : 0 ≤ inl S X := by simp [nonneg_iff, hx]
  rw [grade_test, grade_test]
  refine (sub_test_inl d g X).grade_energy_eq (hj.toEBase.test hk)
    (hd.toEBase.test hx) ?_ (hc.test _)
  intro f hf
  rw [charge_eq_charges, charge_eq_charges]
  exact (h.opt_left hd hg (w := fun _ : Unit => f)
    (fun _ => hj.adm hf) hx (a := 1) zero_le_one).2.2

lemma Forward.energy_right {Y : L₂} (hy : 0 ≤ Y) :
    (((degree d g).grade c).test (inr β R Y)).energy = ((g.grade c).test Y).energy := by
  have hj := h.ei hd hg
  have hk : 0 ≤ inr β R Y := by simp [nonneg_iff, hy]
  rw [grade_test, grade_test]
  refine (sub_test_inr d g Y).grade_energy_eq (hj.toEBase.test hk)
    (hg.toEBase.test hy) ?_ (hc.test _)
  intro f hf
  rw [charge_eq_charges, charge_eq_charges]
  exact (h.opt_right hd hg (w := fun _ : Unit => f)
    (fun _ => hj.adm hf) hy (a := 1) zero_le_one).2.2

end OAI.NumberTheory.BSD.RADCOM.Energy.Two

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB] {W : C.Ob}
  {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  {g : Grid W I Λ} (A : Atlas I Λ)
variable [C.Tensor] [C.Rectangle] {σ : Type} [Fintype σ] [DecidableEq σ]
  {w : Raw W σ} {β : Beta}
variable [Deg.CompareGrade.{1}] [SectionBasic] [SectionEI] [SectionEval]

theorem Raw.Valid.joint (hw : w.Valid β) (hg : ∀ x, g.Integral (w.words.letter x)) :
    w.JointGood β g A := by
  have hd := hw.ei_letter_single
  have hc := g.centered_good A hw.rk
  have h : Two.Forward (w.primary β) (g.centered A) _ := hw.forward A hg
  refine ⟨h.ei hd hc, fun hk _ => h.energy_left hd hc hk,
    fun hk _ => h.energy_right hd hc hk, ?_⟩
  intro c hk Y hy h0
  refine (h.energy_right hd hc hk hy).trans ?_
  have e : (g.centered A).test Y = (g.dLat A).test Y := by
    refine Deg.ext (fun _ => .rfl) fun x => ?_
    rw [Deg.deg_test, Deg.deg_test, Grid.centered_deg, map_sub, map_smul, h0, smul_zero, sub_zero]
  rw [Deg.grade_test, Deg.grade_test, e]

public theorem jointEI_proof : JointEI where
  theorem_all hw hg A := hw.joint A hg

end OAI.NumberTheory.BSD.RADCOM.C11
