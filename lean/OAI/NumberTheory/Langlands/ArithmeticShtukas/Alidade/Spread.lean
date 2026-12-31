module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSunray
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Aim.Star
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Visit.OK.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Banquet

/-!
# Spanning the chamber panel widths
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open FieldSetup Wall

variable {p : AbsPlan g K} {x : Palette g.clock mainU}
    {n : ℕ} {i : R.Pad mainU} {X : Col → g.clock.Color}
    {l f : Fold g.d.Leg}

private lemma spans {Leg : Type} (c : ClockData Leg) :
    Function.Surjective (c.span (R := ℝ)) := by
  intro z
  refine ⟨fun j => match j with
    | ⟨.inl k, _⟩ => z (.inl k) / 2
    | ⟨.inr k, i⟩ => if i = (0 : Fin 2) then 0 else z (.inr k)
  , ?_⟩
  ext (k|k)
  · rw [ClockData.span_inl]
    exact add_halves _
  · rw [ClockData.span_inr]
    exact sub_zero _

namespace Aim
variable (o : g.setup.Scope d.p)

lemma span_surj (a : Aim d l f X p R n x i) :
    Function.Surjective (fun u => g.clock.span (g.clock.bleed
      ((g.bankRipple o l f X).sched.paint x.shape u))) := by
  intro z
  obtain ⟨y, rfl⟩ := spans g.clock z
  obtain ⟨u, e⟩ := a.star (fun j => y j * (d.p : ℝ) ^ g.clock.extend l.turn j.1)
  refine ⟨u, congrArg _ ?_⟩
  rw [Schedule.paint, ClockData.bleed_tint]
  ext j
  exact (g.clock.polar_fold l (fun a : x.shape => X a) d.p.prop.pos u j).trans (by
    rw [e]
    have : (0 : ℝ) < d.p := by exact_mod_cast d.p.prop.pos
    exact mul_div_cancel_right₀ _ (zpow_ne_zero _ this.ne'))

lemma basis (a : Aim d l f X p R n x i)
    (h : (g.ripple o l f).SoundWave) :
    ∃ M, ((g.ripple o l f).dial h x.shape
      ((g.bankRipple o l f X).sched.paint x.shape)).Basis M := by
  choose u hu using fun j => a.span_surj o (Pi.single j 1)
  obtain ⟨M, hM⟩ := Finite.exists_le (fun ja : _ × _ => |u ja.1 ja.2|)
  exact ⟨M, Scope.Quake.dial_basis _ _ fun j =>
    ⟨u j, hu j, fun b => hM (j,b)⟩⟩

lemma fits_bank (a : Aim d l f X p R n x i) :
    (g.bankRipple o l f X).Fits x.shape :=
  a.visit.fits o rfl a.fits

lemma divided (a : Aim d l f X p R n x i) : (g.ripple o l f).Divided :=
  a.visit.divided o

lemma brackets (a : Aim d l f X p R n x i) :
    (g.ripple o l f).Brackets x.shape ((g.bankRipple o l f X).sched.paint x.shape) :=
  Scope.Quake.Table.brackets a.look.slots (a.fits_bank o).legal rfl

lemma valid (a : Aim d l l X p R n x i) (h : (g.ripple o l l).SoundWave) :
    ((g.ripple o l l).dial h x.shape
      ((g.bankRipple o l l X).sched.paint x.shape)).Valid :=
  let ⟨_, b⟩ := a.basis o h
  Scope.Quake.dial_valid _ h rfl a.look.ne (a.brackets o) b

end Aim

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
