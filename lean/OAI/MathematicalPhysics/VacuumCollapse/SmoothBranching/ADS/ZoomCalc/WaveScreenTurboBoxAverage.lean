module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Box averages

A tool for interchanging solution operators with time integrals in the
zoom field `K`: we can detect box averages intrinsically by a cocycle law
and liftability. So they are respected by many linear operators on
sections.

E.g., suppose we want to pass an integral `∫ᶻ t, f t ∂boxZ a b` through a
solution operator `S`. Here `f` is valued in a space of sections; take
integrals pointwise. For pairs `x y : K`, let `F x y` be the average over
the same integral from `x` to `y` (`boxAvg`, again pointwise). This may be a
regular family in `x, y`, and then regularity may be proved for `S (F x y)`
as well. `boxAvg_integral` applied to that output can give the desired
commutation. The cocycle law usually comes by linearity of `S`; the
liftability hypothesis also matters: we do not need a passage from
linearity to commutation by finite Riemann sums.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

def boxAvg (f : K → A) (a b : K) : A :=
  ∫ᶻ t, f (a + (b - a) * t) ∂unitZ

omit [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem boxAvg_self (f : K → A) (x : K) : boxAvg f x x = f x := by
  simp only [boxAvg, sub_self, zero_mul, add_zero]
  rw [integralZ_const, unitZ_mass, one_smul]

variable [IntegrationTheory]

theorem smul_boxAvg {f : K → A} {x y : K} (h : LiftsOn f (uIcc x y)) :
    (y - x) • boxAvg f x y = integralZ (boxZ x y) f := by
  rw [boxZ_eq_unitZ (by rwa [boxZ_set_k]), Cart.content_k]
  rfl

theorem boxAvg_add {f : K → A} {x y z : K} (h : LiftsOn f (uIcc x y ∪ uIcc y z)) :
    (y - x) • boxAvg f x y + (z - y) • boxAvg f y z = (z - x) • boxAvg f x z := by
  rw [smul_boxAvg (h.mono subset_union_left), smul_boxAvg (h.mono subset_union_right),
    boxZ_add_k h, smul_boxAvg (h.mono (uIcc_subset_uIcc_union_uIcc ..))]

variable [GenericTheory]

omit [IntegrationTheory] [GenericTheory] in
private theorem add_price {a b x : K} (hx : x ∈ uIoo a b) :
    ∃ r, ∀ t : K, Price r t → x + t ∈ uIcc a b := by
  obtain ⟨p, hp⟩ := exists_low (sub_pos.mpr hx.1).ne'
  obtain ⟨q, hq⟩ := exists_low (sub_pos.mpr hx.2).ne'
  obtain ⟨r, hr, hr'⟩ : ∃ r, p < r ∧ q < r :=
    (exists_gt (max p q)).imp fun _ h => max_lt_iff.mp h
  refine ⟨r, fun t ht => ⟨?_, ?_⟩⟩
  · have h := (ht.high hr).abs_lt hp
    rw [abs_of_pos (sub_pos.mpr hx.1), abs_lt] at h
    linarith [h.1]
  · have h := (ht.high hr').abs_lt hq
    rw [abs_of_pos (sub_pos.mpr hx.2), abs_lt] at h
    linarith [h.2]

/-- Computing an integral via a family of proposed averages. -/
theorem boxAvg_integral {a b : K} (m : K → K → A)
    (hm : LiftsOn (Function.uncurry m) (uIcc a b ×ˢ uIcc a b))
    (hc : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, ∀ z ∈ uIcc a b,
      (y - x) • m x y + (z - y) • m y z = (z - x) • m x z) :
    integralZ (boxZ a b) (fun x => m x x) = (b - a) • m a b := by
  have row (x) (hx : x ∈ uIcc a b) : LiftsOn (m x) (uIcc a b) :=
    hm.comp ((LiftsOn.const x).pair .id) (fun _ hy => ⟨hx, hy⟩)
  let F (x : K) := (x - a) • m a x
  have hf : LiftsOn F (uIcc a b) :=
    (.smul (.sub .id (.const _)) (row _ left_mem_uIcc))
  rw [integralZ_eq_sub (g := fun x => m x x) hf (hm.comp (.pair .id .id) (fun _ hx => ⟨hx, hx⟩))]
  · simp [F]
  intro x hx p
  have hx' := uIoo_subset_uIcc_self hx
  have comp : CompactZ (uIcc a b) := (boxZ_set_k ..) ▸ MeasureZ.compact_set (boxZ a b)
  obtain ⟨q, hq⟩ := comp.uniform (row x hx') p
  obtain ⟨r, hr⟩ := add_price hx
  refine ⟨max q r, fun t ht hne => ?_⟩
  have ht' := hr t (ht.mono (le_max_right ..))
  rw [smul_eq_mul, mul_one, show F (x + t) - F x = t • m x (x + t) by
    dsimp only [F]
    rw [← hc a left_mem_uIcc x hx' (x + t) ht', add_sub_cancel_left, add_sub_cancel_left],
    inv_smul_smul₀ hne]
  exact hq _ ht' _ hx' (by rw [add_sub_cancel_left]; exact ht.mono (le_max_left ..))

omit [GenericTheory] [IntegrationTheory] in
private theorem unit_lerp (a b : K) :
    MapsTo (fun t => a + (b - a) * t) unitZ.set (uIcc a b) :=
  boxZ_set_k a b ▸ Cart.mapsTo_boxMap a b

theorem LiftsOn.boxAvg {X S : Type} [Reps X S] {U : Set X} {a b : X → K}
    (ha : LiftsOn a U) (hb : LiftsOn b U) {f : X → K → A}
    (hf : LiftsOn (Function.uncurry f) {x | x.1 ∈ U ∧ x.2 ∈ uIcc (a x.1) (b x.1)}) :
    LiftsOn (fun x => boxAvg (f x) (a x) (b x)) U := by
  have lift {g : X → K} (h : LiftsOn g U) : LiftsOn (fun x => g x.1)
      (U ×ˢ (unitZ : MeasureZ K).set) :=
    h.comp (.fst .id) (fun _ hx => hx.1)
  exact .integralZ_finite (hf.comp (.pair (.fst .id)
    ((lift ha).add (((lift hb).sub (lift ha)).mul (.snd .id))))
    (fun _ hx => ⟨hx.1, unit_lerp _ _ hx.2⟩))

theorem price_boxAvg {a b : K} {f : K → A} (hf : LiftsOn f (uIcc a b))
    {p : ℝ} (hp : ∀ x ∈ uIcc a b, Price p (f x)) : Price p (boxAvg f a b) := by
  rw [← zero_add p]
  exact price_integralZ_finite ((unitZ_mass (A := K)).symm ▸ Price.one)
    (hf.comp (.add (.const _) (.mul (.const _) .id)) (unit_lerp ..))
    (fun _ hx => hp _ (unit_lerp _ _ hx))

theorem boxAvg_eq {a b : K} {m : K → K → A}
    (hm : LiftsOn (Function.uncurry m) (uIcc a b ×ˢ uIcc a b))
    (hc : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, ∀ z ∈ uIcc a b,
      (y - x) • m x y + (z - y) • m y z = (z - x) • m x z)
    {f : K → A} (hf : ∀ x ∈ uIcc a b, f x = m x x) :
    boxAvg f a b = m a b := by
  have hd : LiftsOn (fun x => m x x) (uIcc a b) :=
    hm.comp (.pair .id .id) (fun _ hx => ⟨hx, hx⟩)
  rw [show boxAvg f a b = boxAvg (fun x => m x x) a b from
    integralZ_congr (fun _ hx => hf _ (unit_lerp _ _ hx))]
  by_cases h : b = a
  · rw [h, boxAvg_self]
  · exact smul_right_injective _ (sub_ne_zero.mpr h)
      ((smul_boxAvg hd).trans (boxAvg_integral _ hm hc))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
