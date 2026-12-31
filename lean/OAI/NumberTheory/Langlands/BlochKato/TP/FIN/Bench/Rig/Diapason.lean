module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Hearing

/-! Pitching a ringing bench. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP Octave
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {Q : Bench A p I} {ok : Holes → Holes → Prop}

open scoped NNReal

namespace Bench


open Filter
namespace Rig
variable (g : Q.Rig ok)
include g

lemma fee :
    ∃ h, ∀ᶠ D in atTop, ok (Q.vary D).day ((Q.vary D).twice.hot h) := by
  obtain ⟨yes,go,big,endly⟩ := g.tickets
  obtain ⟨h,ha⟩ := ((falling 0).eventually (endly arch g.infinity 0)).exists
  have bulk : ∀ᶠ (D : ℝ≥0) in atTop, ∀ v ∈ Q.S, yes v D (↑(2*D : ℝ≥0)) := by
    rw [eventually_all_finset]
    intro v hv
    filter_upwards [duration_top.eventually (big v hv)] with D hd
    apply hd
    push_cast
    have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    exact mul_le_mul_of_nonneg_right (by linarith) D.2
  use h
  filter_upwards [bulk] with D yesD
  let R := Q.vary D
  have forever (W : Bench A p I) (wa : arch ∈ W.S) : Here W.S W.day :=
    Route.here_cut W.cold_here wa _
  have zero (W : Bench A p I) (wa : arch ∈ W.S) : W.day arch = 0 := by
    simp [Route.day,W.cold_eq wa]
  apply go R.day (R.twice.hot h) (forever R g.infinity)
    (Route.here_cut (forever R.twice g.infinity) g.infinity _)
  intro v hv
  rcases eq_or_ne v arch with rfl | ne
  · rwa [zero R g.infinity, Route.hot, Finsupp.sub_apply,
         zero R.twice g.infinity,Finsupp.single_eq_same]
  rw [R.day_ne ne,R.twice.hot_ne ne,R.cold_eq hv,R.twice.cold_eq hv]
  exact yesD v hv


variable [Fabric.ForestTheorem]

lemma color_fee (h) :
    ∀ᶠ D in atTop, (Q.vary D).Color ((Q.vary D).hot h) 1 := by
  let P := fun d (N : Node K A.E.R) (_ : Finset ℕ) => N.Focus ((Q.vary d).hot h) 1
  suffices ∀ᶠ D in atTop, Q.All (P D) from this.mono (fun D hd => hd.vary D)
  apply often_all P
  apply g.held.imp
  intro N T u
  obtain ⟨C,c,_⟩ := u.extremes
  filter_upwards [duration_top.eventually (eventually_ge_atTop (C+h))] with D hd
  apply c
  simp only [Route.hot, Route.day, Route.cold]
  change C ≤ charge (blanket Q.S D - Finsupp.single arch (D:ℝ) - Finsupp.single arch (h:ℝ))
  simp [charge_blanket]
  have a : 2 ≤ (Q.S.card : ℝ) := by exact_mod_cast g.cardS
  linarith [mul_le_mul_of_nonneg_right a (NNReal.coe_nonneg D)]

lemma pitches :
    ∀ᶠ D in atTop, ((Q.vary D).Cool ok → ∀ v, (Q.vary D).Ringing v) →
      ∃ h, (Q.vary D).IntervalPitch ok h := by
  have dbl : Tendsto (fun D : ℝ≥0 => 2*D) atTop atTop :=
    tendsto_atTop_mono (fun d => show d ≤ 2*d from by rw [two_mul]; exact le_self_add)
      tendsto_id
  obtain ⟨h,fee⟩ := g.fee
  filter_upwards [fee, g.cool, dbl.eventually g.cool, g.color_fee h,
      dbl.eventually (g.color_fee h)] with D pay c t a b
  exact fun ringing => ⟨h,c,t,ringing c,pay,a,b⟩


end Rig
end Bench


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
