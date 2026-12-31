module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell

/-!
Axioms for cell decompositions of signals: finitely additive commuting projectors
and the frequency support rule on multiplication.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Cell projections with product rule: products project to zero on cells disjoint from
the Minkowski sum of the input supports. Includes empty products. -/
structure CellCuts (A : Type*) [CommRing A] where
  proj : Cell E → A →+ A
  proj_top (x : A) : proj ⊤ x = x
  proj_bot (x : A) : proj ⊥ x = 0
  proj_proj (c d) (x : A) : proj c (proj d x) = proj (c ⊓ d) x
  sum_proj {ι : Type} {s : Finset ι} {f : ι → Cell E} {c : Cell E}
    (h : Cell.Subdivision s f c) (x : A) : ∑ i ∈ s, proj (f i) x = proj c x
  prod_disjoint {ι : Type} (s : Finset ι) {c : ι → Cell E} {d : Cell E} {x : ι → A}
    (hx : ∀ i ∈ s, proj (c i) (x i) = x i)
    (h : ∀ z : ι → E, (∀ i ∈ s, z i ∈ c i) → (∑ i ∈ s, z i) ∉ d) :
    proj d (∏ i ∈ s, x i) = 0

namespace CellCuts

variable {E} {A : Type*} [CommRing A] (P : CellCuts E A) {c d : Cell E} {x y : A}

attribute [simp] proj_top proj_bot

/-- Supported in a cell. -/
def On (c : Cell E) (x : A) := P.proj c x = x

theorem proj_comm (c d) (x : A) :
    P.proj c (P.proj d x) = P.proj d (P.proj c x) := by
  rw [P.proj_proj, P.proj_proj, inf_comm]

@[simp] theorem on_proj (c) (x : A) : P.On c (P.proj c x) := by
  rw [On, P.proj_proj, inf_idem]

theorem on_top (x : A) : P.On ⊤ x := P.proj_top x

@[simp] theorem on_zero (c) : P.On c 0 := map_zero _

theorem proj_one (h : ¬c.IsCentral) : P.proj c 1 = 0 := by
  simpa only [Finset.prod_empty] using
    (P.prod_disjoint (x := fun _ : Unit => 0) ∅ (c := fun _ => ⊥) (d := c)
      (fun _ _ => map_zero _) (fun _ _ => by rw [Finset.sum_empty]; exact h))

variable {P}

theorem On.proj_eq (hx : P.On c x) : P.proj c x = x := hx

theorem On.mono (hx : P.On c x) (h : c ≤ d) : P.On d x := by
  rw [← hx.proj_eq, On, P.proj_proj, inf_eq_right.mpr h]

theorem On.proj (hx : P.On c x) (d : Cell E) : P.On c (P.proj d x) := by
  rw [On, P.proj_comm, hx.proj_eq]

theorem On.inf (hc : P.On c x) (hd : P.On d x) : P.On (c ⊓ d) x := by
  rw [On, ← P.proj_proj, hd.proj_eq, hc.proj_eq]

theorem On.disjoint (hc : P.On c x) (h : Disjoint c d) : P.proj d x = 0 := by
  rw [← hc.proj_eq, P.proj_proj, disjoint_iff.mp h.symm, P.proj_bot]

theorem On.add (hx : P.On c x) (hy : P.On c y) : P.On c (x+y) := by
  rw [On, map_add, hx.proj_eq, hy.proj_eq]

theorem On.neg (hx : P.On c x) : P.On c (-x) := by rw [On, map_neg, hx.proj_eq]

theorem On.sub (hx : P.On c x) (hy : P.On c y) : P.On c (x-y) := by
  rw [On, map_sub, hx.proj_eq, hy.proj_eq]

theorem on_sum {ι : Type*} {s : Finset ι} {f : ι → A} (hx : ∀ i ∈ s, P.On c (f i)) :
    P.On c (∑ i ∈ s, f i) := by
  rw [On, map_sum]
  exact Finset.sum_congr rfl hx

end CellCuts
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
