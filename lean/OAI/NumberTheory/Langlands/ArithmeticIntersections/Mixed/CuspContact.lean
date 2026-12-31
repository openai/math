module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowContact

/-!
# Transfer of contact via convergence of gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter Topology

private theorem shrink {b t : ℝ} (h : ∀ ε : ℝ, 0 < ε → b ≤ t * ε) :
    b ≤ t * 0 := by
  apply ge_of_tendsto (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi (0:ℝ)) tendsto_id))
  exact eventually_mem_nhdsWithin.mono h

variable {p : ℕ} [Fact p.Prime] {F : GField}
  {J : Type*} {G : Filter J} [G.NeBot]
  {X : J → Type*} [∀ j, Lattice (X j)] [∀ j, Ranked (X j)]
  {X' : Type*} [Lattice X'] [Ranked X']
  {r : Request F} {ι : F →+* Cp p} {a : Scope}
  {c : ∀ j, Schedule F (X j)} {c' : Schedule F X'}
  {Y : ∀ j, AinfC p → ℝ → X j} {Y' : AinfC p → ℝ → X'}

theorem Contact.transfer (R : (∀ j, X j) → X' → Prop)
    (gaps : ∀ ⦃x y x' y'⦄, R x x' → R y y' →
      Tendsto (fun j => gap (x j) (y j)) G (𝓝 (gap x' y')))
    (base : ∃ x x', R x x' ∧ Tendsto (fun j => rk (x j)) G (𝓝 (rk x')))
    (mass : Tendsto (fun j => (c j).mass) G (𝓝 c'.mass))
    (strips : ∀ k h s t, 0 ≤ t →
      R (fun j => (c j).strip k h s t) (c'.strip k h s t))

    (data : ∀ y t, 0 ≤ t → R (fun j => Y j y t) (Y' y t))
    (hc : ∀ ε, 0 < ε → ∀ᶠ j in G, Contact r ι a ε (c j) (Y j)) :
    Contact r ι a 0 c' Y' where
  close {y z _ t} hy hz h ht le := by
    have u := data y t ht.1
    have v := data z t ht.1
    have e : ∀ᶠ j in G, Y j y t = Y j z t :=
      (hc 1 zero_lt_one).mono fun _ hj => hj.close hy hz h ht le
    exact le_antisymm
      (gap_nonpos.mp (le_of_tendsto (gaps u v) (e.mono fun _ h => gap_nonpos.mpr h.le)))
      (gap_nonpos.mp (le_of_tendsto (gaps v u) (e.mono fun _ h => gap_nonpos.mpr h.ge)))
  rank_err {y t} hy ht := by
    have d : Tendsto (fun j => rk (Y j y t)) G (𝓝 (rk (Y' y t))) := by
      obtain ⟨x,x',hr,h⟩ := base
      have u := data y t ht.1
      simpa only [gap_eq, sup_comm, sub_sub_sub_cancel_left, add_sub_cancel]
        using h.add ((gaps u hr).sub (gaps hr u))
    exact shrink fun ε he => le_of_tendsto ((d.sub (tendsto_const_nhds.mul mass)).abs)
      ((hc ε he).mono fun _ hj => hj.rank_err hy ht)
  gap_le hy hk hit ht le s hs :=
    shrink fun ε he =>
      le_of_tendsto (gaps (strips _ _ _ _ (mul_nonneg hs.1.le ht.1)) (data _ _ ht.1))
        ((hc ε he).mono fun _ hj => hj.gap_le hy hk hit ht le s hs)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
