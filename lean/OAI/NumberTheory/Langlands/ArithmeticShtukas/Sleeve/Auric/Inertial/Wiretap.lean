module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Tapped
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar.Checklist
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Reservoir.ReservoirDerived

/-! Sending reports from the effective station through a common metal. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

namespace Auric.Inertial

open DG UpperHalfPlane
variable {x : Auric K S A U} [U.CI]

open Sweep Probe

variable [PricingAPI] {X : x.Inertial} {d : ℕ} {w : Width}

structure Conducts (T : ℚ → Tap x) (s : Sonar d (x.dial w)) : Prop where
  truePrice : s.TruePrice
  replay (u : ℚ) : ∃ F : (D U (line A) w).Obj ⥤ s.C.Obj,
    (dPrice U (line A) w).Display s.base.P F ∧
    Nonempty ((s.hear u).h ≅ T u w ⋙ F)

abbrev Receiver (X : x.Inertial) (T : ℚ → Tap x) (w) :=
  ∀ u, X.Screen (T u) w

variable {T : ℚ → Tap x} {s : Sonar d (x.dial w)}

abbrev reading (r : X.Receiver T w) : (X.davit w).Reading :=
  fun u => (r u).probe.h

omit [U.CI] in
lemma Conducts.bounded [FundingAPI] (c : Conducts T s) (u : ℚ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ v,
      (dPrice U (line A) w).mass ((T u w).obj v) ≤ b * ((x.dial w).price I).mass v := by
  obtain ⟨e, k⟩ := Sonar.toll d I u
  obtain ⟨F, dF, ⟨i⟩⟩ := c.replay u
  refine ⟨Real.exp e, (Real.exp_pos _).le, fun v => ?_⟩
  calc
    _ = _ := (dF.mass _).symm
    _ = _ := (s.base.P.mass_iso (i.app v)).symm
    _ ≤ _ := (k c.truePrice).mass v

lemma Conducts.reporting (c : Conducts T s) (r : X.Receiver T w) :
    ((X.davit w).inn (reading r)).Reporting s where
  prices := (X.davit w).view
  exact u := (r u).probe.exact
  hears := by
    intro u
    obtain ⟨F, dF, ⟨i⟩⟩ := c.replay u
    refine ⟨_, (DMap.shows_one.mp (cmp_shows U (line A) w)).trans dF, ⟨?_⟩⟩
    exact Functor.isoWhiskerLeft _ i ≪≫
      Functor.isoWhiskerRight (r u).compare.symm _
  truePrice := c.truePrice
