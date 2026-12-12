module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.PackingBounds
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.ResidueBounds
import all OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticReduction

/-!
# Mass of a minute meal

Adapts OAI.NumberTheory.Transcendence Tail.PaddedSeed.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds ResidueBound ResidueTerms OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena Nonstandard
open scoped Alphabet

namespace Packing

lemma stir (v : ResidueForm) {J : ℝ} (hJ : 0 ≤ J) (n : ℕ) :
    mass (Porridge.stir v J n) ≤ (mass v + 28 + 2*J) * (n+1 : ℝ) := by
  induction n with
  | zero => rw [Porridge.stir]; push_cast; linarith
  | succ n ih =>
    rw [Porridge.stir]
    simp only [mass, max_eq_left hJ]
    push_cast
    linarith

lemma porridge (t : unitInterval) {T a J : ℝ} (hT : 0 ≤ T) (ha : T ≤ a)
    (hJ : a ≤ J) (n : ℕ) :
    mass (Porridge.form t a T J n) ≤ (128 + 16*J) * (n+1 : ℝ) := by
  have ha' := hT.trans ha
  have hj := ha'.trans hJ
  refine (stir _ hj n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simp only [mass, max_eq_left hj, max_eq_left (add_nonneg ha' hj),
    max_eq_left (show 0 ≤ T + J - a by linarith)]
  linarith

def sampleBound (ε D T J : ℝ) :=
  (129 + 16*J) * (repetitions ε D T + 1 : ℝ)

@[fun_prop] lemma sampleBound_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℝ =>
      sampleBound x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold sampleBound
  fun_prop (disch := positivity)

theorem sample_bound [Digit] [Claims] [Arena.Facts]
    {ε T : ℝ} (he : 0 < ε) (ht : 0 ≤ T) (D : ℝ) (N : ℕ)
    {J : ℝ} (hj : depth ε D T ≤ J) :
    ∃ f : PaddingForm, 0 < f.coef ∧ f.coef ≤ sampleBound ε D T J ∧
      mass f.raw ≤ sampleBound ε D T J ∧ f.side = .tile J ∧
      Formed ε T J D N f (start ε D T J N) (ε/24) := by
  obtain ⟨a, t, ea, ha, prep⟩ := ResidueBound.available he D ⟨T, ht⟩
  have hJ : (a:ℝ) ≤ J := le_trans ea.le hj
  specialize prep J hJ N
  let n := repetitions ε D T
  let g := Porridge.form t a T J n
  have price : mass g + (n + 1 : ℝ) ≤ sampleBound ε D T J := by
    unfold sampleBound
    change mass g + _ ≤ _ * (n + 1 : ℝ)
    have h : mass g ≤ _ := porridge t ht ha hJ n
    linarith
  refine ⟨⟨g, .tile J, (n+1 : ℝ) + g.leaves⟩, by dsimp; positivity,
    by dsimp; linarith [leaves_le_mass g],
    (le_add_of_nonneg_right (by positivity)).trans price, rfl, ?_⟩
  intro X Y U _ _ _ _ _ p u hx
  have hL := (CyclicCoordinates.rank_quot p.good_left).trans hx
  have hY := p.rank_le.trans hx
  obtain ⟨dL, bL⟩ := CyclicCoordinates.exists_opt p.L
  obtain ⟨dY, bY⟩ := CyclicCoordinates.exists_opt Y
  obtain ⟨e, he⟩ := Claims.refit p.good_left dL N (bL.trans_le hL)
  obtain ⟨d, hd⟩ := Claims.refit p.good_right dY N (bY.trans_le hY)
  let R := Tray.slots (p.L × p.R) n
  let b := Porridge.pot e d t a T J n
  have form : b.form = g := Porridge.pot_form ..
  obtain ⟨V, _, v, c, layout, vw, vf, cf, eq⟩ := laid b u
  let assoc : (Y × R) × V ⇝ Y × R × V := assocG
  obtain ⟨thin',takes'⟩ := thin t a T J n
  refine ⟨⟨R × V, .tensor (.tile R J) v, .perm assoc c⟩,
    ⟨thin', takes', R, V, inferInstance, inferInstance, b, v, c, form, layout, eq, rfl⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [PaddingForm.anc, vf, form]
  · simp [PaddingForm.form, cf, form]
  · dsimp [R]
    rw [width_prod, vw, form, add_mul, width_prod X]
    apply add_le_add
    · apply (le_add_of_nonneg_left (width_nonneg Y)).trans
      rw [← width_prod]
      apply (Porridge.width_output e d n).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (width_nonneg U)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (width_nonneg X)) (by positivity)
  · intro A G x hc r hr hw hδ
    have main := prep A G p.good_left p.good_right he hd hc hr hw hδ
    simp only [Pot.eval, eq, SeedExpr.eval, max_eq_left (a.coe_nonneg.trans hJ)]
    have sem : b.eval G (thaw G J x) = _ :=
      Porridge.pot_eval e d t G ht ha hJ n (thaw G J x)
    erw [← run_assoc (thaw G J (p.eval x)) (G.tile R J), dist_run, dist_pack_right, sem]
    exact main

end Packing
end OAI.AlgebraicGeometry.ZilberPink.Lengths
