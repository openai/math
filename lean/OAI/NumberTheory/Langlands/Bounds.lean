module

public import OAI.NumberTheory.Langlands.BUPReflect
import OAI.NumberTheory.Langlands.UltraFunctional

/-! # Bounds via density -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open DG CategoryTheory Filter Topology

namespace Price

variable {C : TriCat.{0}} {P : Price C} {ε : ℝ} {x y : C} {s t : C → Prop}

theorem Pervades.mono (h : P.Pervades s) (f : ∀ a, s a → t a) : P.Pervades t := by
  intro x ε e
  obtain ⟨y,o,b⟩ := h x ε e
  exact ⟨y,f y o,b⟩

theorem Pervades.seq (h : P.Pervades s) (x) :
    ∃ (y : ℕ → C) (ε : ℕ → ℝ), (∀ i : ℕ, s (y i)) ∧ (∀ i, P.Bridge (ε i) x (y i)) ∧
      Tendsto ε atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨ε,_,e,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y o b using fun i => h x (ε i) (e i)
  exact ⟨y,ε,o,b,t⟩

def LipCost (P : Price C) {E : Type*} [PseudoMetricSpace E] (w : C → E) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ ∀ ⦃x y⦄ (f : x ⟶ y), dist (w x) (w y) ≤ k * P.cost f

theorem lipCost_mass (P : Price C) : P.LipCost P.mass := by
  refine ⟨1,zero_le_one,fun x y f => ?_⟩
  rw [dist_comm, Real.dist_eq, one_mul]
  exact P.abs_mass_sub_le_cost f


theorem LipCost.tendsto {E : Type*} [PseudoMetricSpace E] {w : C → E}
    (h : P.LipCost w) {y : ℕ → _} {ε : ℕ → ℝ}
    (b : ∀ i, P.Bridge (ε i) x (y i)) (t : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => w (y i)) atTop (𝓝 (w x)) := by
  obtain ⟨k,k0,h⟩ := h
  have l := t.const_mul k
  rw [mul_zero] at l
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (by intro; exact dist_nonneg) _ l
  intro i
  obtain ⟨z,f,g,d⟩ := b i
  rw [dist_comm]
  apply (dist_triangle _ (w z) _).trans
  rw [dist_comm (w x)]
  exact (add_le_add (h f) (h g)).trans (by rw [← mul_add]; gcongr)

theorem Pervades.ext {E : Type*} [MetricSpace E] {v w : C → E}
    (h : P.Pervades s) (hv : P.LipCost v) (hw : P.LipCost w)
    (e : ∀ a, s a → v a = w a) : v = w := by
  funext x
  obtain ⟨y,ε,o,b,t⟩ := h.seq x
  exact tendsto_nhds_unique ((hv.tendsto b t).congr (fun i => e _ (o i))) (hw.tendsto b t)


end Price

theorem IsCharge.lipCost {C : TriCat.{0}} {P : Price C}
    {E : Type*} [NormedAddCommGroup E] {w : C → E}
    (hw : IsCharge w) {k : ℝ} (b : ∀ x, ‖w x‖ ≤ k * P.mass x) :
    P.LipCost w := by
  refine ⟨|k|,abs_nonneg _,fun x y f => ?_⟩
  rw [hw (C.coneObj_ext f), dist_comm, dist_self_add_left]
  exact (b _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (P.cost_nonneg f))

namespace BUP.Mirror

variable {I : Type} {U : UFrame I} [U.CI] [Law]
  {C D : DGCat.{0}} [Stable C] [Stable D]
  {K : BUP U (fun _ => C)} {P : Price C.triCat} {Q : Price D.triCat}

theorem extension (m : K.Mirror P) {f : C ⟶ D} {R : D ⟶ K.cat}
    (h : R.Shows Q m.fare 1) (e : f ≫ R = K.diagonal)
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {w : C.triCat → E} (hw : IsCharge w) {k : ℝ} (b : ∀ x, ‖w x‖ ≤ k * P.mass x) :
    ∃ v : D.triCat → E, IsCharge v ∧ (∀ y, ‖v y‖ ≤ k * Q.mass y) ∧
      ∀ x, v (f.obj x) = w x := by
  have d := m.descends (W := fun _ => w) (Eventually.of_forall fun _ => hw)
    (Eventually.of_forall fun _ => b)
  refine ⟨fun y => K.functional (fun _ => w) (R.obj y),?_,?_,?_⟩
  · rintro _ _ _ ⟨_,_,t⟩
    exact d.isCharge ⟨_,_,R.exact t⟩
  · intro y
    apply (d.bound m (Eventually.of_forall fun _ => b) (R.obj y)).trans
    rw [h.mass, one_mul]
  · intro x
    have i : Nonempty (K.ob (m.flat x) ≅ (f ≫ R).obj x) := by
      rw [e]
      exact ⟨(m.flat_iso x).some.symm⟩
    exact tendsto_nhds_unique (d.tendsto_of_iso (i.some ≪≫ (f.hComp R).app x)) tendsto_const_nhds

end BUP.Mirror
end OAI.NumberTheory.Langlands
