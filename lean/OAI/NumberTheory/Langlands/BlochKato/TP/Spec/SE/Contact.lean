module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Sky
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.Operator

/-!
# Contact principle

Combine pressure (`Tap.NoArbitrage`, input) and saturation of funded scenes.
Part of spectral extension in P9 TP after Synthetic I §48.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

open Tap Contact Contact.World MeasureTheory

variable {ι A Row : Type} [Ring A] [Algebra ℚ A]

/-- Charge phase. -/
private lemma charge {P : Plan ι A Row} {V : World ι A Row} {G}
    (f : Funded P G 0 V.scene) {τ : Type} [Fintype τ] (job : τ → V.sky.Charge P.a) :
    ∃ (Z : World ι A Row) (l : V.scene ⊆ Z.scene),
      (∀ j, go l (job j).x ∈ Z.sky.v 1 (job j).high) ∧
      Funded P G (∑ j, (job j).plot.fee P.μ P.a ((job j).high - (job j).low)) Z.scene := by
  choose u e base m using fun j => V.lift_charge (job j)
  obtain ⟨Z, l, n, z⟩ := f.batch
    (fun j => ((u j).val, .mark 1, (job j).high))
    (fun j => (job j).plot.fee P.μ P.a ((job j).high - (job j).low))
    (fun j _ _ s v => v.pay ⟨_, base j, _, _⟩ rfl _ (job j).increase (job j).capped
      ((m j).trans s))
  rw [zero_add] at z
  refine ⟨Z, l, fun j => ?_, z⟩
  rw [← e j]
  exact Z.v_of_tap (u := inc l (u j)) (n j)

public theorem contact [Fintype ι] {μ : Measure (Mom ι)}
    (h : Tap.NoArbitrage μ A) : Contact μ A := by
  intro a ha σ _ plots cap c le
  choose B bound using cap
  let base i := -(2 * B i)
  have low i ξ (m : ξ ∈ (plots i).region a) : base i ≤ -(2 * rad ξ) :=
    neg_le_neg (mul_le_mul_of_nonneg_left (bound i ξ m) (by norm_num))

  -- Set up the initial funded scene.
  obtain ⟨Row, enc⟩ := supply ι A σ
  obtain ⟨enc⟩ := enc
  let row : σ → Row := enc ∘ Sum.inl
  have row_inj : Function.Injective row := enc.injective.comp Sum.inl_injective
  let P : Plan ι A Row :=
    ⟨μ, a, ha, start plots base row,
      ⟨enc ∘ Sum.inr, enc.injective.comp Sum.inr_injective⟩⟩
  have f : Funded P Set.univ 0 P.start :=
    start_funded plots base row (fun _ _ e => by cases enc.injective e) rfl
  obtain ⟨W, ini, f⟩ := f.saturate
  have data i := taps_iff.mp ((Set.subset_iUnion
    (fun j => (Bundle.mk (plots j) (base j) 2 0).taps (X (row j))) i).trans ini)
  have based i : W.Based (X (row i)) := ⟨_, (data i).1⟩
  let u i := (based i).raw
  refine ⟨W.sky, W.Q ∘ u,
    fun i => W.has_of_tap (u := u i) (data i).2.2,
    fun i => W.v_of_tap (u := u i) (data i).2.1, ?_⟩

  -- Operator insertion, then charges.
  intro t ht aw bt Atom _ g x comm pay
  obtain ⟨V, l, G, lift, f, m, v⟩ := operator f t ht aw bt g x comm pay
  refine ⟨V.sky, go l, lift, moves l, m, v, ?_⟩
  intro τ _ job lt
  obtain ⟨Z, k, mark, f⟩ := charge f job
  refine ⟨Z.sky, go k, moves k, mark, ?_⟩

  -- Strictly good final seed orders would contradict pressure.
  by_contra! good
  let goal (i) : Entry ι A Row := (X (row i), .mark c, 0)
  have done : Set.range goal ⊆ Z.scene :=
    Set.range_subset_iff.mpr fun i =>
      Z.tap_of_better (u := inc k (inc l (u i))) (apex_X _) (good i)
  obtain ⟨T, d, -, run⟩ := f.run done (Set.finite_range goal)
  exact lt.not_ge (h a ha σ plots base (fun i => ⟨_, bound i⟩) low Row row row_inj c le T _ run
    (fun i => d (Set.mem_range_self i)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
