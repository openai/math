module

public import OAI.NumberTheory.EffectiveVojta.Transfer.LoebIntegral
public import OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric


/-!
# Constructing a limiting globally valued field

Variant of `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction` using the `Costs`
and Loeb-measure construction. From a suitable cost-valued log on
a countable field we get a density and globally valued field on its spots. All
elements with infinitesimal L¹ log norm are trivial everywhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

open MeasureTheory

variable {E : Type} [Field E]

private lemma make_abs (f : E → ℝ) (h0 : f 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → f (x + y) ≤ f x ⊔ f y) :
    ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = f x := by
  classical
  let g (x : E) := if x = 0 then 0 else Real.exp (f x)
  have g0 : g 0 = 0 := ite_eq_left rfl
  have mul (x y : E) : g (x * y) = g x * g y := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g0]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [g0]
    simp [g, hx, hy, hm hx hy, Real.exp_add]
  have hn (x : E) : 0 ≤ g x := by unfold g; split <;> positivity
  have na : IsNonarchimedean g := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_add]; exact le_sup_right
    rcases eq_or_ne y 0 with rfl | hy
    · rw [add_zero]; exact le_sup_left
    rcases eq_or_ne (x + y) 0 with h | h
    · rw [h, g0]; exact (hn x).trans le_sup_left
    simpa [g, hx, hy, h, Real.exp_monotone.map_sup] using Real.exp_monotone (ha hx hy h)
  let a : AbsoluteValue E ℝ :=
    ⟨⟨g, mul⟩, hn, fun x => by simp [g], fun _ _ => na.add_le hn⟩
  refine ⟨a, na, fun x => ?_⟩
  change Real.log (g x) = _
  by_cases hx : x = 0 <;> simp [g, hx, h0]

variable {R A : Type*} {P : Type}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]

theorem Costs.exists_globallyValuedField (L : Costs R A P) [Countable E]
    {δ : R} (hδ : 0 < δ) (ht : Tiny δ)
    (c : E → A) (h0 : c 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → c (x * y) = c x + c y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → ∀ p, L.eval p (c (x + y)) ≤
      (L.eval p (c x) ⊔ L.eval p (c y)) + (L.eval p (c 2) ⊔ 0))
    (prod : ∀ x, L.mean (c x) = 0)
    (bound : ∀ x, Limited (L.mean |c x|))
    (two : Tiny (L.mean |c 2|)) :
    ∃ (D : Density L) (G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot), G.μ = D.μ ∧
      (∀ x, Controlled D.d (c x)) ∧
      (∀ v x, Real.log (G.abs v x) = D.read (c x) v) ∧
      (∀ x, Tiny (L.mean |c x|) → ∀ v, G.abs v x ≤ 1) := by
  obtain ⟨D, hD⟩ := L.exists_density c bound hδ ht
  have small (x : E) (hx : Tiny (L.mean |c x|)) (v : D.Spot) : D.read (c x) v = 0 :=
    ((hD x).2 hx v.place v.pos).st_eq_zero
  have local_abs (v : D.Spot) :
      ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = D.read (c x) v := by
    let l x := D.ratio (c x) v
    have hl (x) : Limited (l x) := D.limited_ratio (hD x).1 v
    have l0 : l 0 = 0 := by simp [l, Density.ratio, h0]
    have l2 : st (l 2) = 0 := small 2 two v
    refine make_abs (fun x => st (l x)) (by simp [l0]) ?_ ?_
    · intro x y hx hy
      rw [← (hl x).st_add (hl y)]
      simp [l, Density.ratio, hm hx hy, add_div]
    · intro x y hx hy h
      have hle : l (x + y) ≤ (l x ⊔ l y) + (l 2 ⊔ l 0) := by
        dsimp only [l, Density.ratio]
        rw [max_div_div_right v.pos.le, max_div_div_right v.pos.le, ← add_div, h0, map_zero]
        exact div_le_div_of_nonneg_right (ha hx hy h v.place) v.pos.le
      have hb := (hl x).max (hl y)
      have hc := (hl 2).max (hl 0)
      have hh := (hl _).st_le (hb.add hc) hle
      rwa [hb.st_add hc, (hl x).st_max (hl y), (hl 2).st_max (hl 0),
        l0, st_zero, l2, sup_idem, add_zero] at hh
  choose a hna he using local_abs
  let G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot :=
    { μ := D.μ
      abs := a
      nonarch := hna
      integrable x := by simp_rw [he]; exact D.integrable (hD x).1
      prod_eq x := by simp_rw [he]; rw [D.integral (hD x).1, prod x, st_zero]
      small := .inl inferInstance }
  refine ⟨D, G, rfl, fun x => (hD x).1, he, fun x hx v => le_of_not_gt fun h => ?_⟩
  exact (Real.log_pos h).ne' ((he v x).trans (small x hx v))

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
