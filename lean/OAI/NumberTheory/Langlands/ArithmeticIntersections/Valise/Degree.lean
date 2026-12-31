module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-!
# Price through the loop
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

variable {U : UFrame ℕ} {R S : Arith} {p : Passage U (fun _ => R) S} {m : Map R S}
variable (δ : Diagonal p m) {κ} (b : ReturnFilter m κ)

variable {A : R.Bundle} {X : ℕ → A.Cut}

private theorem Affordable.rep (seq : U.f ≤ atTop) {ε c} (h : Affordable A X ε c) :
    ∃ Y : ℕ → A.Cut, ∀ᶠ n in U.f, (c : EReal) ≤ A.d (Y n) ∧ dist (X n) (Y n) < ε := by
  obtain ⟨t, mem, all⟩ := eventually_iff_exists_mem.mp h
  choose! Y hy using all
  exact ⟨Y, (eventually_mem_set.mpr (seq mem)).mono fun n hn => (hy n hn).symm⟩

theorem load (seq : U.f ≤ atTop) (h : Fits A X) : ∃ x, Link δ b A X x := by
  have t : Tight U (fun _ => A) X := (tight_iff X).mpr fun ε he =>
    (h ε he).imp fun _ f => f.rep seq
  obtain ⟨Y, hy⟩ := (δ.bridge A).exists_Cut_of_tight t
  exact ⟨fun r => r.backCut A Y, Y, hy, Eventually.of_forall fun _ => rfl⟩


variable {δ b}

theorem Link.degree [R.Coherent] [S.Coherent] (seq : U.f ≤ atTop)
    {x} (h : Link δ b A X x) {c} (pr : Priced A X c) :
    ∀ᶠ r in b.l, (c : EReal) ≤ A.d (x r) := by
  obtain ⟨Y, hy, e⟩ := h
  suffices (c : EReal) ≤ (m.bundle A).d Y by
    filter_upwards [e, b.backCut_d A] with r e g
    rwa [← e, g]
  by_contra! bad
  obtain ⟨c', lo, hi⟩ := EReal.exists_between_coe_real bad
  obtain ⟨ε, he, he'⟩ := Metric.eventually_nhds_iff.mp (Coherent.usc _ Y _ lo)
  let η := min (ε/2) (c-c')
  have hp := lt_min (half_pos he) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hi))
  obtain ⟨Z, g⟩ := (pr η hp).rep seq
  have t : Tight U (fun _ => A) Z := tight_of_bdd _ (c-η) (g.mono fun _ h => h.1)
  obtain ⟨Y', hy'⟩ := (δ.bridge A).exists_Cut_of_tight t
  have d : dist Y Y' ≤ η := le_of_tendsto (hy.tendsto_dist hy') (g.mono fun _ h => h.2.le)
  have l := he' ((dist_comm Y' Y).trans_le d |>.trans_lt
    (lt_of_le_of_lt (min_le_left ..) (half_lt_self he)))
  apply l.not_ge
  refine (EReal.coe_le_coe ?_).trans (hy'.le_d (g.mono fun _ h => h.1))
  exact le_sub_comm.mpr (min_le_right ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
