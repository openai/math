module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs

/-!
# Real and symbolic calculus

API for transfer of derivatives and analytic bounds.
Everything here works locally, hence can be used with domains/fields also
depending on parameters. Key points:

* `ModelsOn` contains no regularity hypothesis; `TameZ` gives both raw
  smoothness and `ModelsOn` (of the shadow).
* The derivative readings agree under mere tameness, even if derivative
  costs grow arbitrarily fast with order.
* On a disc, assuming tameness, raw bounds at disc rate are equivalent
  to analyticity of the symbol and an amplitude bound there. Thus a sharp
  raw derivative bound follows from improving just a symbolic value bound,
  if analyticity persists.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra

-- Shorthand for recurring telescopes of instances in the API.

local macro "∀space " R:ident ", " e:term : term =>
  `(∀ {$R : Type} [NormedAddCommGroup $R] [NormedSpace ℝ $R], $e)
local macro "∀shape " A:ident R:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A],
       ∀space $R, ∀ [Reps $A $R] [RepsCart $A $R], $e)
local macro "∀coords " i:ident ", " e:term : term =>
  `(∀ {$i : Type} [Fintype $i], $e)

class TransferTheory : Prop where
  /-- A first-order test for modeling a symbol. -/
  models_shadowZ_of_first :
    ∀ [Zoom], ∀shape A R, ∀shape B S, ∀ {g : Hy (R → S)} {U : Set A},
      (∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x →
        Moderate ‖g x‖ ∧ Ev (DifferentiableAt ℝ g x) ∧ Moderate ‖fderiv ℝ g x‖) →
      ModelsOn (shadowZ A B g) g U

  /-- To transfer a directional derivative at a single interior point, it
  suffices for the derivative in one raw direction over that direction to
  have a specified reading on *all* representatives of that point. -/
  hasDifZ_of_first :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {g : Hy (R → S)} {f : A → B} {U : Set A} {a v : A} {w : Hy R} {b : B},
      ModelsOn f g U → NearZ a U → Reads v w →
      (∀ ⦃x : Hy R⦄, Reads a x → Ev (DifferentiableAt ℝ g x) ∧ Reads b (fderiv ℝ g x w)) →
      HasDifZ f a v b

  /-- Derivatives of the model read as derivatives of the symbol.
  `v` is an arbitrary array of vectors and `w` an array of representatives. -/
  reads_iterZ :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {g : Hy (R → S)} {f : A → B} {U : Set A} {a : A} {x : Hy R}
        {n : ℕ} {v : Fin n → A} {w : Hy (Fin n → R)},
      ModelsOn f g U → TameZ g U → NearZ a U → Reads a x → Reads v w →
      Reads (iterZ n f a v) (iteratedFDeriv ℝ n g x w)

  /-- The price bound for a raw derivative in operator norm is
  equivalent to the symbolic one tested with vector arguments of price zero
  or better. -/
  price_iter_iff :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {g : Hy (R → S)} {f : A → B} {U : Set A} {a : A} {x : Hy R}
        {n : ℕ} {p : ℝ},
      ModelsOn f g U → TameZ g U → NearZ a U → Reads a x →
      (‖iteratedFDeriv ℝ n g x‖ ≲[thin] stepR p ↔
       ∀ v, Price 0 v → Price p (iterZ n f a v))

  /-- And the same for the difference of two derivative values. -/
  price_iter_sub_iff :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {g g' : Hy (R → S)} {f f' : A → B} {U U' : Set A} {a a' : A} {x x' : Hy R}
        {n : ℕ} {p : ℝ},
      ModelsOn f g U → TameZ g U → NearZ a U → Reads a x →
      ModelsOn f' g' U' → TameZ g' U' → NearZ a' U' → Reads a' x' →
      (‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g' x'‖ ≲[thin] stepR p ↔
       ∀ v, Price 0 v → Price p (iterZ n f a v - iterZ n f' a' v))

  /-- Compare box and isotropic hypotheses when costs match. -/
  boxRateZ_const_iff :
    ∀ [Zoom], ∀coords ι, ∀space S,
      ∀ {g : Hy ((ι → ℝ) → S)} {U : Set (ι → K)} {p r : ℝ},
      BoxRateZ g U p (fun _ => r) ↔ RateZ g U p r

  /-- Real Taylor to arc test. Only the derivatives on a line are tested. -/
  arc_of_rate_line :
    ∀ [Zoom], ∀space R, ∀shape B S,
      ∀ (g : Hy (R → S)) (x w : Hy R) (p : ℝ) {f : K → B},
      (∀ ⦃t⦄, t ∈ delta → ∀ ⦃s : Hy ℝ⦄, Reads t s →
        Reads (f t) (g (x + s • w)) ∧
        ∀ n : ℕ, Ev (ContDiffAt ℝ n g (x + s • w)) ∧
          ‖iteratedFDeriv ℝ n g (x + s • w) (fun _ => w)‖ ≲[thin] stepR p) →
      Arc f

  arc_of_rate :
    ∀ [Zoom], ∀shape B S,
      ∀ {g : Hy (ℝ → S)} {f : K → B} {p : ℝ},
      ModelsOn f g delta → RateZ g delta p 0 → Arc f

  /-- Smooth estimates imply analytic regularity on the disc.
  The width can be isotropic (`disc`) or anisotropic (`box`). -/
  hol_of_rate :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {g : Hy (R → S)} {f : A → B} {a : A} {p r : ℝ},
      ModelsOn f g (disc r a) → RateZ g (disc r a) p r → Hol f (disc r a)

  hol_of_boxRate :
    ∀ [Zoom], ∀coords ι, ∀shape B S,
      ∀ {g : Hy ((ι → ℝ) → S)} {f : (ι → K) → B} {a : ι → K} {p : ℝ} {r : ι → ℝ},
      ModelsOn f g (box r a) → BoxRateZ g (box r a) p r → Hol f (box r a)

  /-- Conversely, analyticity and a value bound price the raw derivatives. -/
  rate_of_hol :
    ∀ [Zoom], ∀shape A R, ∀shape B S,
      ∀ {g : Hy (R → S)} {f : A → B} {a : A} {p r : ℝ},
      ModelsOn f g (disc r a) → TameZ g (disc r a) →
      Hol f (disc r a) → (∀ z ∈ disc r a, Price p (f z)) → RateZ g (disc r a) p r

  boxRate_of_hol :
    ∀ [Zoom], ∀coords ι, ∀shape B S,
      ∀ {g : Hy ((ι → ℝ) → S)} {f : (ι → K) → B} {a : ι → K} {p : ℝ} {r : ι → ℝ},
      ModelsOn f g (box r a) → TameZ g (box r a) →
      Hol f (box r a) → (∀ z ∈ box r a, Price p (f z)) → BoxRateZ g (box r a) p r

export TransferTheory (models_shadowZ_of_first boxRateZ_const_iff arc_of_rate_line)

namespace ModelsOn
export TransferTheory (hasDifZ_of_first reads_iterZ price_iter_iff price_iter_sub_iff arc_of_rate
  hol_of_rate hol_of_boxRate rate_of_hol boxRate_of_hol)
end ModelsOn

/-! ## Convenience consequences -/

variable [Zoom] [TransferTheory]

section

variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [NormedSpace ℝ S]
  {g : Hy ((ι → ℝ) → S)} {U : Set (ι → K)} {p q : ℝ} {r : ι → ℝ}

theorem BoxRateZ.rate (h : BoxRateZ g U p r) (le : ∀ i, r i ≤ q) : RateZ g U p q :=
  boxRateZ_const_iff.mp (h.weaken le_rfl le)

theorem RateZ.boxRate (h : RateZ g U p q) (le : ∀ i, q ≤ r i) : BoxRateZ g U p r :=
  (boxRateZ_const_iff.mpr h).weaken le_rfl le

theorem BoxRateZ.tame (h : BoxRateZ g U p r) : TameZ g U :=
  let ⟨_,hr⟩ := (Set.finite_range r).bddAbove
  (h.rate (fun i => hr ⟨i,rfl⟩)).tame

end

variable {A R : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
variable {B S : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

section
variable {g : Hy (R → S)} {f : A → B} {U : Set A} {a : A} {x : Hy R}

/-- A tame raw function models its shadow. -/
theorem TameZ.models_shadowZ (h : TameZ g U) : ModelsOn (shadowZ A B g) g U :=
  models_shadowZ_of_first fun _ ha _ hx => ⟨h.value ha hx,h.differentiable ha hx,h.first ha hx⟩

theorem ModelsOn.reads_difZ {v : A} {w : Hy R} (h : ModelsOn f g U) (t : TameZ g U)
    (ha : NearZ a U) (hx : Reads a x) (hw : Reads v w) :
    Reads (difZ f a v) (fderiv ℝ g x w) := by
  have hv : Reads (fun _ : Fin 1 => v) (fun _ => w) := fun _ => hw
  simpa only [iterZ_succ, iterZ_zero, iteratedFDeriv_one_apply] using h.reads_iterZ t ha hx hv

theorem ModelsOn.hasDifZ_of_tame (h : ModelsOn f g U) (t : TameZ g U)
    (ha : NearZ a U) (v : A) : HasDifZ f a v (difZ f a v) :=
  h.hasDifZ_of_first ha (.rep v) fun _ hx =>
    ⟨t.differentiable ha.mem hx,h.reads_difZ t ha hx (.rep v)⟩

/-- If two tame profiles read the same, their derivatives are flatly close.
One can take the same profile twice to compare at different representatives. -/
theorem ModelsOn.flat_iter_sub {g' : Hy (R → S)} {U' : Set A} {x' : Hy R}
    (h : ModelsOn f g U) (t : TameZ g U) (ha : NearZ a U) (hx : Reads a x)
    (h' : ModelsOn f g' U') (t' : TameZ g' U') (ha' : NearZ a U') (hx' : Reads a x') (n : ℕ) :
    Flat ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g' x'‖ := by
  apply flat_iff.mpr
  intro p
  refine thin_lt ?_ (lt_add_one p)
  exact (h.price_iter_sub_iff t ha hx h' t' ha' hx').mpr fun _ _ => by
    rw [sub_self]
    exact .zero

variable {p r : ℝ}

theorem TameZ.lifts_shadowZ (h : TameZ g U) : LiftsOn (shadowZ A B g) U :=
  ⟨_,h.models_shadowZ⟩

theorem RateZ.hol_shadowZ (h : RateZ g (disc r a) p r) :
    Hol (shadowZ A B g) (disc r a) :=
  h.tame.models_shadowZ.hol_of_rate h

theorem RateZ.price_shadowZ (h : RateZ g U p r) (ha : a ∈ U) :
    Price p (shadowZ A B g a) :=
  (h.tame.models_shadowZ ha (.rep a)).price_norm_iff.mpr (h.value ha (.rep a))

end

variable {ι : Type} [Fintype ι]
  {g : Hy ((ι → ℝ) → S)} {a : ι → K} {p : ℝ} {r : ι → ℝ}

theorem BoxRateZ.hol_shadowZ (h : BoxRateZ g (box r a) p r) :
    Hol (shadowZ (ι → K) B g) (box r a) :=
  h.tame.models_shadowZ.hol_of_boxRate h

theorem BoxRateZ.price_shadowZ {U : Set (ι → K)}
    (h : BoxRateZ g U p r) (ha : a ∈ U) :
    Price p (shadowZ (ι → K) B g a) :=
  (h.tame.models_shadowZ ha (.rep a)).price_norm_iff.mpr (h.value ha (.rep a))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
