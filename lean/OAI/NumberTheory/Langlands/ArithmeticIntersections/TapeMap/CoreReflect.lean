module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.GermLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.EvalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
# Core reflection through strong maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith Filter TimeGroup

variable {R S : Arith} {m : Map R S} [Ambient R] [Ambient S]

private theorem cheap_iff_reg (A : R.Bundle) (h : A.Neutral) (X : ℝ → A.Cut) :
    A.Cheap X ↔ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, -ε < A.degree.reg 1 (X n) := by
  constructor
  · intro k ε hε
    filter_upwards [k (ε/3) (by positivity)] with n hn
    obtain ⟨Z,hz,e⟩ := hn
    have l := EReal.coe_le_coe_iff.mp
      (e.trans (A.degree.le_reg_add zero_le_one (X n) Z))
    change 0 - ε/3 ≤ A.degree.reg 1 (X n) + 1 * dist Z (X n) at l
    rw [dist_comm] at hz
    linarith
  · intro k ε hε
    filter_upwards [k ε hε] with n hn
    rw [← not_le, A.degree.reg_le_iff zero_le_one, not_forall] at hn
    obtain ⟨Z,l⟩ := hn
    have e : (↑(-ε + 1 * dist Z (X n)) : EReal) ≤ A.d Z := le_of_not_ge l
    have l' := EReal.coe_le_coe_iff.mp (e.trans (show A.d Z ≤ ↑(0 : ℝ) by
      rw [EReal.coe_zero]; exact h.nonpos Z))
    refine ⟨Z, by rw [dist_comm]; linarith, le_trans ?_ e⟩
    exact EReal.coe_le_coe_iff.mpr (by linarith [dist_nonneg (x := Z) (y := X n)])

theorem cheap_iff (hm : m.Strong) (A : R.Bundle) (h : A.Neutral) (X : ℝ → A.Cut) :
    (m.bundle A).Cheap (fun z => m.g.sub (X z)) ↔ A.Cheap X := by
  rw [cheap_iff_reg A h, cheap_iff_reg _ ((hm.neutral_iff A).mpr h)]
  simp_rw [hm.reg A _ zero_le_one]

variable [EvalMPAPI]
variable {P : PrimePlaces R} {Q : PrimePlaces S} {G : Type} {s : Sample P G}

omit [Ambient R] [Ambient S] in
private theorem lift_selected (hm : m.Matches P Q s.uses) {δ : ReturnGerm P}
    (k : δ.Selected s) :
    ∃ γ : ReturnGerm Q, γ.Selected (s.extend m Q) ∧ δ.time = γ.time ∧
      δ.filter = map (indexMap (placesEval m P Q)) γ.filter := by
  obtain ⟨γ,ht,hf⟩ := exists_germ_lift (placesEval m P Q) (D := s.uses)
    (fun p hp => law_le_preimage (X := (Q.place p).Eval) (Y := (P.place p).Eval)
      (μ := (Q.place p).law) (ν := (P.place p).law) (m.continuous_eval ..).isClosedMap
      (m.eval_mp (hm.eq hp))) δ
    k.eventually_uses
  rw [ReturnGerm.Selected, hf] at k
  exact ⟨γ,k,ht,hf⟩

variable [Group G] [TopologicalSpace G]

theorem matching_reflect (hm : m.Matches P Q s.uses)
    (A : R.Bundle) {X : TimeGroup G → A.Cut}
    (hx : ∀ z, A.Visible (X z))
    (h : (s.extend m Q).Matching (m.bundle A) (fun z => m.g.sub (X z))) :
    s.Matching A X := by
  intro ε hε
  obtain ⟨c, hc, h⟩ := h ε hε
  refine ⟨c,hc,?_⟩
  intro z δ sel b hb hb'
  obtain ⟨γ,k,ht,hf⟩ := lift_selected hm sel
  have e : δ.theta s = γ.theta (s.extend m Q) := by
    unfold ReturnGerm.theta ReturnGerm.lim limUnder
    rw [ht, hf, map_map]
    rfl
  have d := directed_sub evalAssumption hm γ δ
    (k.eventually_uses.mono fun _ h => uses_subset s m Q h)
    hf A b
  let Y := fun n => X (z * (δ.theta s)⁻¹ * tauBack n)
  have l := h z γ k hb hb'
  rw [← e, ReturnGerm.distance,
    d (fun _ => X z) Y (fun _ => hx _) (fun _ => hx _),
    d Y (fun _ => X z) (fun _ => hx _) (fun _ => hx _)] at l
  exact l

theorem core_reflect (hm : m.Matches P Q s.uses)
    {A : R.Bundle} {X : TimeGroup G → A.Cut}
    (h : (s.extend m Q).IsCoreFamily (m.bundle A) (fun z => m.g.sub (X z))) :
    s.IsCoreFamily A X := by
  have hn := (hm.strong.neutral_iff A).mp h.neutral
  have hv z := (hm.strong.visible_iff A _).mp (h.visible z)
  exact
    { neutral := hn
      visible := hv
      continuous := m.isometry_g_sub.isEmbedding.continuous_iff.mpr h.continuous
      cheap := fun z => (cheap_iff hm.strong A hn _).mp (h.cheap z)
      matching := matching_reflect hm A hv h.matching }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
