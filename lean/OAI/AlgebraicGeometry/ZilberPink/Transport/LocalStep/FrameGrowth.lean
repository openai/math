module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.DeckAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Square
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverPoints
import all OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-!
# Frame growth off holes
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

namespace EndpointData

open Jet Metric Curves

def Mild (c : PuncturedLineData ℂ) (t : ℝ) (z : ℂ) : Prop :=
  ‖z‖ ≤ exp t ∧ ∀ i ∈ c.holes, exp (-t) ≤ dist z i

variable {c : PuncturedLineData ℂ} {T : MarkedSystems.Torsor c.B G}

lemma Mild.whirl {t : ℝ} {x y : ℂ} (ht : 1 ≤ t) (m : Mild c t x)
    (d : dist y x ≤ exp (-(2*t))) : Mild c (2*t) y := by
  have a : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have b : exp (-(2*t)) ≤ exp t := exp_le_exp.mpr (by linarith)
  constructor
  · rw [two_mul,exp_add]
    have tri := dist_triangle y x 0
    simp only [dist_zero_right] at tri
    nlinarith [m.1]
  · intro i h
    have e : exp (-t) = exp t * exp (-(2*t)) := by rw [← exp_add]; congr 1; ring
    nlinarith [exp_pos (-(2*t)),m.2 i h,dist_triangle x y i,dist_comm x y]

abbrev Dot (T : MarkedSystems.Torsor c.B G) := (opus' c T).Pt (.id ℂ)

abbrev posn (p : Dot T) := p (coord c T)

abbrev fee (p : Dot T) := price qbar.subtype p

lemma fee_growth (l : List (qbar × T)) :
    ∃ B : ℕ, ∀ᶠ t in atTop, ∀ p : Dot T, Mild c t (posn p) → ‖fee p l‖ ≤ exp (B*t) := by
  let σ := (origin c T).comp qbar.subtype
  let x := price σ id l
  obtain ⟨B,hB⟩ := (opus' c T).exists_growth (.id ℂ) x
  refine ⟨B,?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hB] with t h p m
  have e : p.toRingHom.comp σ = qbar.subtype := RingHom.ext fun _ => p.commutes _
  erw [fee,← e,exp_nat_mul,show ⇑p = p.toRingHom ∘ id from rfl,← price_map]
  apply h _ m.1
  intro i hi
  rw [one_div,← exp_neg]
  apply m.2
  by_contra n
  exact (mem_base c i).mpr (by rintro j hj rfl; exact n hj) hi

lemma fee_total [Fintype G] {I : Type} [Fintype I] (l : I → G → List (qbar × T)) :
    ∃ B : ℕ, ∀ᶠ t in atTop, ∀ p : Dot T, Mild c t (posn p) →
      (∑ i, ∑ g, ‖fee p (l i g)‖) ≤ exp (B*t) := by
  choose m hm using fun ig : I × G => fee_growth (l ig.1 ig.2)
  obtain ⟨M,hM⟩ := Finite.exists_le m
  refine ⟨M+1,?_⟩
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (Fintype.card (I × G) : ℝ),
    eventually_all.mpr hm] with t pos big h p mp
  calc
    _ ≤ ∑ _i : I, ∑ _g : G, exp (M*t) := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun g _ => (h (i,g) p mp).trans (by gcongr; exact hM _)
    _ = (Fintype.card (I × G) : ℝ) * exp (M*t) := by simp [mul_assoc]
    _ ≤ exp t * exp (M*t) := by gcongr; linarith [add_one_le_exp t]
    _ = _ := by rw [← exp_add]; congr 1; push_cast; ring

def Rates [Fintype G] (fr : Kit c T) (u H : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Perm I) (p : Dot T),
    Mild c u (posn p) →
    ‖fr.row ρ (fee p)‖ ≤ exp H ∧ ‖fr.col ρ (fee p)‖ ≤ exp H

lemma rates [Fintype G] (fr : Kit c T) :
    ∃ B : ℕ, ∀ᶠ u in atTop, Rates fr u (B*u) := by
  obtain ⟨a,ha⟩ := fee_total fr.F
  obtain ⟨b,hb⟩ := fee_total fr.F'
  refine ⟨max a b,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 0] with u r s pos
  intro I _ _ ρ p m
  obtain ⟨r₀,s₀⟩ := meter.blocks fr ρ (fee p)
  exact ⟨(r₀.trans (r p m)).trans (by gcongr; exact le_max_left ..),
    (s₀.trans (s p m)).trans (by gcongr; exact le_max_right ..)⟩

end EndpointData

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
