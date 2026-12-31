module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferRender

/-!
# Filtering, storage and smooth realization

API. Three layers:

* Real filter estimates. In particular the cost of the filter at order
  `n`, at its kernel scales, is at most a constant times
  `(RawFilter.slack T)^n` (a log-power cost).
* Two uses of filtering in transfer:
  - An output admits priced derivative bounds (`BoxRateZ`) if the
    widths have corresponding **lower** bounds, the parameter `T`
    is moderate, and the continuous input has a value bound locally.
    Such estimates justify persistent use of fields saved as filter
    outputs.
  - On a box where the input models an analytic symbol, the output models
    the **same** symbol if the widths are higher in price than the box
    costs, and `T` is unlimited. This allows not only restoring the
    symbol but then upgrading derivative bounds via `TransferTheory`.
* Automatic realization (`realizeRaw`): smooth reconstruction from
  arbitrary representatives. A single small scale parameter, to work at
  any zoom where the symbol is analytic on discs wider than that scale,
  which must have an exact strictly positive price. Works disc by disc
  (and works for families, by application pointwise in parameters).
  Thus given just liftability of values on the domain we can realize the
  symbol and read all derivatives accurately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra
open scoped ContDiff

-- Shorthand for recurring telescopes of instances in the API.

local macro "∀space " R:ident ", " e:term : term =>
  `(∀ {$R : Type} [NormedAddCommGroup $R] [NormedSpace ℝ $R], $e)
local macro "∀shape " A:ident R:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A],
       ∀space $R, ∀ [Reps $A $R] [RepsCart $A $R], $e)
local macro "∀coords " i:ident ", " e:term : term =>
  `(∀ {$i : Type} [Fintype $i], $e)
local macro "∀fd " R:ident ", " e:term : term =>
  `(∀space $R, ∀ [FiniteDimensional ℝ $R], $e)

class FilterTheory : Prop where
  -- Real filter

  filterRaw_contDiff :
    ∀coords ι, ∀fd S,
      ∀ (T : ℝ) {σ : ι → ℝ} {g : (ι → ℝ) → S}, (∀ i, 0 < σ i) → Continuous g →
      ContDiff ℝ ∞ (filterRaw T σ g)

  /-- The local estimate. The directions `v` are arbitrary; the factor
  for each is the sup norm after division by the scales. -/
  filterRaw_bound :
    ∀coords ι, ∀fd S, ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) {σ : ι → ℝ} {g : (ι → ℝ) → S} {x : ι → ℝ} {M : ℝ},
      (∀ i, 0 < σ i) → Continuous g → (∀ u : ι → ℝ, ‖u‖ ≤ 1 → ‖g (x + σ * u)‖ ≤ M) →
      ∀ v : Fin n → ι → ℝ,
      ‖iteratedFDeriv ℝ n (filterRaw T σ g) x v‖ ≤
        C * M * (RawFilter.slack T)^n * ∏ j, ‖v j / σ‖

  filterRaw_local :
    ∀coords ι, ∀space S,
      ∀ (T : ℝ) {σ : ι → ℝ} {g h : (ι → ℝ) → S} {x : ι → ℝ},
      (∀ u : ι → ℝ, ‖u‖ ≤ 1 → g (x + σ * u) = h (x + σ * u)) →
      filterRaw T σ g x = filterRaw T σ h x

  filterRaw_compact :
    ∀coords ι, ∀fd S,
      ∀ (T : ℝ) (σ : ι → ℝ) {g : (ι → ℝ) → S}, HasCompactSupport g →
      HasCompactSupport (filterRaw T σ g)

  filterRaw_add :
    ∀coords ι, ∀fd S,
      ∀ (T : ℝ) (σ : ι → ℝ) {g h : (ι → ℝ) → S}, Continuous g → Continuous h →
      filterRaw T σ (fun x => g x + h x) = fun x => filterRaw T σ g x + filterRaw T σ h x

  filterRaw_affine :
    ∀coords ι, ∀fd S,
      ∀ (T : ℝ) (σ : ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] S) (y : S),
      filterRaw T σ (fun x => y + L x) = fun x => y + L x

  /-- Covariance. In coordinates scaled by the filter widths the kernel
  has radial symmetry. -/
  filterRaw_covariant :
    ∀coords ι, ∀fd R, ∀fd S,
      ∀ (T : ℝ) (Q : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (L : R →ₗ[ℝ] S)
        {σ τ : ι → ℝ} {g : (ι → ℝ) → R} {h : (ι → ℝ) → S} {x y : ι → ℝ},
      (∀ u : ι → ℝ, ∑ i, Q u i ^ 2 = ∑ i, u i ^ 2) →
      Continuous g → Continuous h →
      (∀ u : ι → ℝ, ∑ i, u i ^ 2 ≤ 1 → h (y + τ * Q u) = L (g (x + σ * u))) →
      filterRaw T τ h y = L (filterRaw T σ g x)

  -- Filter at a zoom

  /-- If the input has a price bound on neighborhoods of points reading
  the domain, we get derivative bounds. No box or analytic hypothesis.
  Here it is only a lower bound on widths that matters. -/
  filterRaw_boxRate :
    ∀ [Zoom], ∀coords ι, ∀fd S,
      ∀ {T : Hy ℝ} {σ : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)}
        {U : Set (ι → K)} {r : ι → ℝ} {p : ℝ},
      Moderate T → Ev (∀ i, 0 < σ i) → Ev (Continuous g) →
      (∀ i, stepR (r i) ≲[thin] σ i) →
      (∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy (ι → ℝ)⦄, Reads a x →
        ∀ u : Hy (ι → ℝ), Ev (‖u‖ ≤ 1) → ‖g (x + σ * u)‖ ≲[thin] stepR p) →
      BoxRateZ (filterRaw T σ g) U p r

  /-- For tameness, no price bound needed beyond pointwise moderateness. -/
  filterRaw_tame :
    ∀ [Zoom], ∀coords ι, ∀fd S,
      ∀ {T : Hy ℝ} {σ : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)} {U : Set (ι → K)},
      Moderate T → Ev (∀ i, 0 < σ i) → Ev (Continuous g) →
      (∀ i, ¬Flat (σ i)) →
      (∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy (ι → ℝ)⦄, Reads a x →
        ∀ u : Hy (ι → ℝ), Ev (‖u‖ ≤ 1) → Moderate ‖g (x + σ * u)‖) →
      TameZ (filterRaw T σ g) U

  /-- Consistency. Needs an upper bound on widths. No need for price control here. -/
  filtered :
    ∀ [Zoom], ∀coords ι, ∀shape B S,
      ∀ {T : Hy ℝ} {σ : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)} {f : (ι → K) → B}
        {r : ι → ℝ} {a : ι → K},
      ModelsOn f g (box r a) → Hol f (box r a) → Ev (Continuous g) →
      (∀ c : ℝ, Ev (c < T)) → (∀ i, σ i ≺[thin] stepR (r i)) →
      ModelsOn f (filterRaw T σ g) (box r a)

  /-- Companion to consistency: tameness under lower width and parameter bounds. -/
  tame_filtered :
    ∀ [Zoom], ∀coords ι, ∀shape B S,
      ∀ {T : Hy ℝ} {σ : Hy (ι → ℝ)} {g : Hy ((ι → ℝ) → S)} {f : (ι → K) → B}
        {r : ι → ℝ} {a : ι → K},
      ModelsOn f g (box r a) → Ev (Continuous g) →
      Moderate T → (∀ i, σ i ≺[thin] stepR (r i)) →
      Ev (∀ i, 0 < σ i) → (∀ i, ¬Flat (σ i)) →
      TameZ (filterRaw T σ g) (box r a)

  -- Realization

  continuousizeRaw_spec :
    ∀fd R, ∀fd S, ∀ {η : ℝ}, 0 < η → ∀ g : R → S,
      Continuous (continuousizeRaw η g) ∧ HasCompactSupport (continuousizeRaw η g)

  continuousizeRaw_local :
    ∀fd R, ∀fd S, ∀ {η : ℝ} {g h : R → S} {x : R}, 0 < η →
      Set.EqOn g h (Metric.closedBall x η) →
      continuousizeRaw η g x = continuousizeRaw η h x

  continuousized :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {η : Hy ℝ} {g : Hy (R → S)} {f : A → B} {U : Set A},
      ModelsOn f g U → Ev (0 < η) → Flat η →
      ModelsOn f (continuousizeRaw η g) U

  /-- To go from a width of positive exact price to a suitable flat scale. -/
  tiny_spec :
    ∀ [Zoom], ∀ {s : Hy ℝ} {t : ℝ}, 0 < t → Ev (0 < s) → (s ≐[thin] stepR t) →
      Ev (0 < RawRender.tiny s) ∧ Flat (RawRender.tiny s)

  realizeRaw_spec :
    ∀fd R, ∀fd S, ∀ (s : ℝ) (g : R → S),
      ContDiff ℝ ∞ (realizeRaw s g) ∧ HasCompactSupport (realizeRaw s g)

  realizeRaw_local :
    ∀fd R, ∀fd S, ∀ {s : ℝ} {g h : R → S} {x : R},
      Set.EqOn g h (Metric.closedBall x s) → realizeRaw s g x = realizeRaw s h x

  realizeRaw_map :
    ∀fd R, ∀fd S, ∀fd W, ∀ (s : ℝ) (g : R → S) (L : S →ₗ[ℝ] W),
      realizeRaw s (fun x => L (g x)) = fun x => L (realizeRaw s g x)

  /-- Smooth realization. Used with `TransferTheory`, gives derivative readings. -/
  realized :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {s : Hy ℝ} {g : Hy (R → S)} {f : A → B} {r t : ℝ} {a : A},
      ModelsOn f g (disc r a) → Hol f (disc r a) →
      max r 0 < t → Ev (0 < s) → (s ≐[thin] stepR t) →
      ModelsOn f (realizeRaw s g) (disc r a) ∧ TameZ (realizeRaw s g) (disc r a)

export FilterTheory (filterRaw_contDiff filterRaw_bound filterRaw_local filterRaw_compact
  filterRaw_add filterRaw_affine filterRaw_covariant filterRaw_boxRate filterRaw_tame
  continuousizeRaw_spec continuousizeRaw_local realizeRaw_spec realizeRaw_local realizeRaw_map)

namespace RawRender
export FilterTheory (tiny_spec)
end RawRender

namespace ModelsOn
export FilterTheory (filtered tame_filtered continuousized realized)
end ModelsOn

/-! ## Convenience consequences -/

variable [FilterTheory]

section Real

variable {R S ι : Type} [Fintype ι]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem filterRaw_const (T : ℝ) (σ : ι → ℝ) (y : S) :
    filterRaw T σ (fun _ => y) = fun _ => y := by
  simpa only [LinearMap.zero_apply,add_zero] using filterRaw_affine T σ 0 y

theorem filterRaw_map (T : ℝ) (σ : ι → ℝ) (L : R →ₗ[ℝ] S)
    {g : (ι → ℝ) → R} (hg : Continuous g) :
    filterRaw T σ (fun x => L (g x)) = fun x => L (filterRaw T σ g x) :=
  funext fun _ =>
    filterRaw_covariant T (.refl ..) L (fun _ => rfl) hg
      (L.continuous_of_finiteDimensional.comp hg) (fun _ _ => rfl)

theorem realizeRaw_zero (s : ℝ) : realizeRaw s (0 : R → S) = 0 :=
  realizeRaw_map s (0 : R → S) (0 : S →ₗ[ℝ] S)

theorem realizeRaw_add (s : ℝ) (g h : R → S) :
    realizeRaw s (fun x => g x + h x) = fun x => realizeRaw s g x + realizeRaw s h x := by
  let p := fun x => (g x, h x)
  let L := LinearMap.fst ℝ S S
  let M := LinearMap.snd ℝ S S
  funext x
  exact (congrFun (realizeRaw_map s p (L + M)) x).trans
    (congrArg₂ (· + ·) (congrFun (realizeRaw_map s p L) x).symm
      (congrFun (realizeRaw_map s p M) x).symm)

end Real

variable [Zoom]

variable {A R : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
variable {B S : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

variable {g : Hy (R → S)} {f : A → B} {U : Set A} {r t : ℝ}

theorem LiftsOn.exists_continuous (h : LiftsOn f U) :
    ∃ g : Hy (R → S), ModelsOn f g U ∧ Ev (Continuous g ∧ HasCompactSupport g) := by
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  obtain ⟨g,h⟩ := h
  obtain ⟨hp,hη⟩ := RawRender.tiny_spec zero_lt_one
    (.of_forall (stepR_pos 1)) ⟨.rfl,.rfl⟩
  exact ⟨_,h.continuousized hp hη,hp.mono fun hp => continuousizeRaw_spec hp _⟩

theorem ModelsOn.realizedOn (h : ModelsOn f g U)
    (hu : ∀ a ∈ U, disc r a ⊆ U ∧ Hol f (disc r a))
    {s : Hy ℝ} (ht : max r 0 < t) (hp : Ev (0 < s)) (hs : s ≐[thin] stepR t) :
    ModelsOn f (realizeRaw s g) U ∧ TameZ (realizeRaw s g) U := by
  have H (a : A) (ha : a ∈ U) :=
    ModelsOn.realized (g:=g) (fun _ hz => h ((hu a ha).1 hz)) (hu a ha).2 ht hp hs
  exact ⟨fun a ha => (H a ha).1 mem_disc_self, fun a ha => (H a ha).2 mem_disc_self⟩

/-- From liftability and analytic regularity of a uniform width, one can
find models that are smooth and tame. The set may be unbounded, and
there's no price hypothesis. -/
theorem LiftsOn.exists_smooth (h : LiftsOn f U)
    (hu : ∀ a ∈ U, disc r a ⊆ U ∧ Hol f (disc r a)) :
    ∃ g : Hy (R → S), ModelsOn f g U ∧ TameZ g U ∧
      ∀ [UIdx], ContDiff ℝ ∞ g ∧ HasCompactSupport g := by
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  obtain ⟨g,h⟩ := h
  obtain ⟨hm,ht⟩ := h.realizedOn hu (lt_add_one _)
    (.of_forall (stepR_pos (max r 0 + 1))) ⟨.rfl,.rfl⟩
  exact ⟨_,hm,ht,fun [_] => realizeRaw_spec _ _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
