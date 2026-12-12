module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison

/-!
# Meridian rules
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Coefficients Groups Filter _root_.Topology

variable {T H : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {a : ℂ → T.Mark}
  {M : GL n ℂ}

lemma meridian_pass {V : ArithmeticSystem 2 H n} (p : Pass T H)
    (h : Meridian (V.pull p) a M) : Meridian V (p.lift ∘ a) M where
  cont := h.cont.mono fun _ ha => p.lift.continuous.continuousAt.comp ha
  period := h.period.mono fun _ ⟨e,r⟩ => ⟨p.overlaps e,r⟩

lemma ordinary_pass {V : Coeff H n} (p : Pass T H)
    (good : V.Good) (h : Meridian (V.pull p).toArithmeticSystem a M)
    {x} (hx : Tendsto (fun z => p.pt (T.loc (a z))) high (𝓝 x)) :
    M = 1 ∧ Polylog (fun z => (V.pull p).P (a z)) := by
  have hx' : Tendsto (fun z => H.loc ((p.lift ∘ a) z)) high (𝓝 x) := by
    simpa only [Function.comp_apply,p.loc_lift] using hx
  have h' : Meridian V.toArithmeticSystem _ M := meridian_pass p h
  obtain ⟨t,_,ht⟩ := high_tendsto h'.cont hx'
  exact ⟨h'.eq_one hx',Polylog.of_tendsto
    ((good.cont.tendsto t).comp (ht.mono_left imray_le_high))⟩

variable {V : ArithmeticSystem 2 T n} {W : ArithmeticSystem 2 T m}

lemma meridian_split {N : GL (n × m) ℂ}
    (h : Meridian (V.tensor W) a N) :
    ∃ P Q, Meridian V a P ∧ Meridian W a Q ∧ N = glTens (P,Q) := by
  obtain ⟨P,p⟩ := exists_meridian V h.cont h.loc
  obtain ⟨Q,r⟩ := exists_meridian W h.cont h.loc
  refine ⟨_,_,p,r,?_⟩
  obtain ⟨z,⟨_,h₁⟩,⟨_,h₂⟩,_,h₃⟩ := (h.period.and (p.period.and r.period)).exists
  rw [← h₁,← h₂,← h₃,V.tensor_shift,map_glTens]

lemma meridian_rational (h : Meridian V a M) :
    ∃ Q, GeneralLinearGroup.map (algebraMap ℚ ℂ) Q = M := by
  obtain ⟨_,_,e⟩ := h.period.exists; exact ⟨_,e⟩

lemma polylog_tensor {P : ℂ → GL n ℂ} {Q : ℂ → GL m ℂ}
    (h : Polylog P) (k : Polylog Q) : Polylog (fun z => glTens (P z, Q z)) :=
  ⟨PurePeriod.Soft.matrix (fun _ _ => (h.1.entry _ _).mul (k.1.entry _ _)),
    PurePeriod.Soft.matrix (fun _ _ => (h.2.entry _ _).mul (k.2.entry _ _))⟩
