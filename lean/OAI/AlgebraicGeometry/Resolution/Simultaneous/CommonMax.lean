module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.PiecewiseLinear


open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {X ι : Type*}

/-- Joint tropical bounds (on `s`), over parameters `P` and entry pairs `(m i, g i)`. -/
inductive TropicalBounds (s : Set X) (P : Set (X → ValueField)) (m g : ι → X → ValueField) :
    (X → ValueField) → (X → ValueField) → Prop
  | zero : TropicalBounds s P m g (fun _ => 0) (fun _ => 0)
  | param {p} : p ∈ P → TropicalBounds s P m g p p
  | entry (i : ι) : TropicalBounds s P m g (m i) (g i)
  | add {f f' h h'} : TropicalBounds s P m g f f' → TropicalBounds s P m g h h' →
      TropicalBounds s P m g (fun x => f x + h x) (fun x => f' x + h' x)
  | max {f f' h h'} : TropicalBounds s P m g f f' → TropicalBounds s P m g h h' →
      TropicalBounds s P m g (fun x => max (f x) (h x)) (fun x => max (f' x) (h' x))
  | smul_of_nonneg {f f'} {q : ℚ} : TropicalBounds s P m g f f' → 0 ≤ q →
      TropicalBounds s P m g (fun x => q • f x) (fun x => q • f' x)
  | neg {f} : TropicalBounds s P m g f f → TropicalBounds s P m g (fun x => -f x) (fun x => -f x)
  | weaken {f f' h h'} : TropicalBounds s P m g f f' → (∀ x ∈ s, h x ≤ f x) → (∀ x ∈ s, f' x ≤ h' x) →
      TropicalBounds s P m g h h'

/-- A common-maxima formula, expressed as a `TropicalBounds` with coincident bounds.
Methods in namespace `TropicalBounds`; can use dot notation as for `TropicalBounds`. -/
abbrev CommonMax (s : Set X) (P : Set (X → ValueField)) (m g : ι → X → ValueField)
    (f : X → ValueField) : Prop :=
  TropicalBounds s P m g f f

variable {s : Set X} {P P' : Set (X → ValueField)} {m g : ι → X → ValueField} {f f' h h' : X → ValueField}
variable {κ : Type*}

namespace TropicalBounds

theorem weaken_left (hf : TropicalBounds s P m g f f') (le : ∀ x ∈ s, h x ≤ f x) :
    TropicalBounds s P m g h f' :=
  hf.weaken le (fun _ _ => le_rfl)

theorem weaken_right (hf : TropicalBounds s P m g f f') (le : ∀ x ∈ s, f' x ≤ h' x) :
    TropicalBounds s P m g f h' :=
  hf.weaken (fun _ _ => le_rfl) le

theorem congr (hf : TropicalBounds s P m g f f') (eq : Set.EqOn f h s) (eq' : Set.EqOn f' h' s) :
    TropicalBounds s P m g h h' :=
  hf.weaken (fun _ hx => (eq hx).ge) (fun _ hx => (eq' hx).le)

theorem congr_commonMax (hf : CommonMax s P m g f) (eq : Set.EqOn f h s) : CommonMax s P m g h :=
  hf.congr eq eq

theorem empty : TropicalBounds ∅ P m g f f' :=
  zero.weaken (fun _ hx => hx.elim) (fun _ hx => hx.elim)

theorem sub (hf : TropicalBounds s P m g f f') (hh : CommonMax s P m g h) :
    TropicalBounds s P m g (fun x => f x - h x) (fun x => f' x - h x) := by
  simpa only [sub_eq_add_neg] using hf.add hh.neg

theorem min (hf : CommonMax s P m g f) (hh : CommonMax s P m g h) :
    CommonMax s P m g (fun x => min (f x) (h x)) := by
  simpa only [neg_sup, neg_neg] using (hf.neg.max hh.neg).neg

theorem smul (hf : CommonMax s P m g f) (q : ℚ) : CommonMax s P m g (fun x => q • f x) := by
  rcases le_total 0 q with hq | hq
  · exact hf.smul_of_nonneg hq
  · simpa only [Rat.smul_def, Rat.cast_neg, neg_mul, neg_neg] using
      (hf.smul_of_nonneg (neg_nonneg.mpr hq)).neg

theorem ratCast_mul_of_nonneg (hf : TropicalBounds s P m g f f') {q : ℚ} (hq : 0 ≤ q) :
    TropicalBounds s P m g (fun x => (q : ValueField) * f x) (fun x => (q : ValueField) * f' x) := by
  simpa only [Rat.smul_def] using hf.smul_of_nonneg hq

theorem ratCast_mul (hf : CommonMax s P m g f) (q : ℚ) :
    CommonMax s P m g (fun x => (q : ValueField) * f x) := by
  simpa only [Rat.smul_def] using hf.smul q

theorem natCast_mul (hf : TropicalBounds s P m g f f') (n : ℕ) :
    TropicalBounds s P m g (fun x => (n : ValueField) * f x) (fun x => (n : ValueField) * f' x) := by
  simpa only [Rat.cast_natCast] using hf.ratCast_mul_of_nonneg (Nat.cast_nonneg n)

theorem nsmul (hf : TropicalBounds s P m g f f') (n : ℕ) :
    TropicalBounds s P m g (fun x => n • f x) (fun x => n • f' x) := by
  simpa only [nsmul_eq_mul] using hf.natCast_mul n

theorem div_natCast (hf : TropicalBounds s P m g f f') (n : ℕ) :
    TropicalBounds s P m g (fun x => f x / n) (fun x => f' x / n) := by
  simpa only [Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul] using
    hf.ratCast_mul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))

section Finite

variable {a : Finset κ} {F F' : κ → X → ValueField}

theorem sum (b : ∀ i ∈ a, TropicalBounds s P m g (F i) (F' i)) :
    TropicalBounds s P m g (fun x => ∑ i ∈ a, F i x) (fun x => ∑ i ∈ a, F' i x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (b i (Finset.mem_insert_self ..)).add
      (ih fun j hj => b j (Finset.mem_insert_of_mem hj))

theorem sup' (ha : a.Nonempty) (b : ∀ i ∈ a, TropicalBounds s P m g (F i) (F' i)) :
    TropicalBounds s P m g (fun x => a.sup' ha fun i => F i x) (fun x => a.sup' ha fun i => F' i x) := by
  classical
  induction ha using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using b i (Finset.mem_singleton_self i)
  | cons i a hi ha ih =>
    simp only [Finset.sup'_cons ha]
    exact (b i (Finset.mem_cons_self ..)).max
      (ih fun j hj => b j (Finset.mem_cons.mpr (.inr hj)))

/-- To bound `(f,f')`, it suffices to bound a finite collection of pairs `(F i,f')` whose
left components cover `f` from above. In particular this proves CommonMax statements (`f'=f`)
directly from finite attainment witnesses. -/
theorem of_cover_finset (b : ∀ i ∈ a, TropicalBounds s P m g (F i) f')
    (att : ∀ x ∈ s, ∃ i ∈ a, f x ≤ F i x) : TropicalBounds s P m g f f' := by
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
  · exact empty
  have ha : a.Nonempty := by
    obtain ⟨i, hi, _⟩ := att x₀ hx₀
    exact ⟨i, hi⟩
  refine (sup' (F' := fun _ => f') ha b).weaken ?_ ?_
  · intro x hx
    obtain ⟨i, hi, le⟩ := att x hx
    exact le.trans (a.le_sup' (fun j => F j x) hi)
  · intro x _
    exact Finset.sup'_le _ _ fun _ _ => le_rfl

theorem of_cover_mem {t : Set κ} (ht : t.Finite) (b : ∀ i ∈ t, TropicalBounds s P m g (F i) f')
    (att : ∀ x ∈ s, ∃ i ∈ t, f x ≤ F i x) : TropicalBounds s P m g f f' := by
  apply of_cover_finset (a := ht.toFinset) (F := F)
  · simpa only [Set.Finite.mem_toFinset] using b
  · simpa only [Set.Finite.mem_toFinset] using att

theorem of_cover [Finite κ] (b : ∀ i, TropicalBounds s P m g (F i) f')
    (att : ∀ x ∈ s, ∃ i, f x ≤ F i x) : TropicalBounds s P m g f f' :=
  of_cover_mem Set.finite_univ (fun i _ => b i) fun x hx =>
    (att x hx).imp fun _ h => ⟨Set.mem_univ _, h⟩

end Finite

/-! ### Substitution and rebasing -/

/-- Simultaneously pull back, replace parameters by common-maxima formulas, and replace
entry pairs by tropical bounds. -/
theorem pullback {Y : Type*} {t : Set Y} {P' : Set (Y → ValueField)} {m' g' : κ → Y → ValueField}
    (hf : TropicalBounds s P m g f f') {r : Y → X} (hr : Set.MapsTo r t s)
    (hp : ∀ p ∈ P, CommonMax t P' m' g' (fun y => p (r y)))
    (he : ∀ i, TropicalBounds t P' m' g' (fun y => m i (r y)) (fun y => g i (r y))) :
    TropicalBounds t P' m' g' (fun y => f (r y)) (fun y => f' (r y)) := by
  induction hf with
  | zero => exact zero
  | param h => exact hp _ h
  | entry i => exact he i
  | add _ _ a b => exact a.add b
  | max _ _ a b => exact a.max b
  | smul_of_nonneg _ h a => exact a.smul_of_nonneg h
  | neg _ a => exact a.neg
  | weaken _ h h' a =>
    exact a.weaken (fun _ hy => h _ (hr hy)) (fun _ hy => h' _ (hr hy))

theorem rebase {m' g' : κ → X → ValueField} (hf : TropicalBounds s P m g f f')
    (hp : ∀ p ∈ P, CommonMax s P' m' g' p) (he : ∀ i, TropicalBounds s P' m' g' (m i) (g i)) :
    TropicalBounds s P' m' g' f f' :=
  hf.pullback (r := id) (fun _ hx => hx) hp he

theorem mono {t : Set X} (hf : TropicalBounds s P m g f f') (ht : t ⊆ s) :
    TropicalBounds t P m g f f' :=
  hf.pullback (r := id) (fun _ hx => ht hx) (fun _ hp => param hp) entry

theorem mono_params (hf : TropicalBounds s P m g f f') (hp : P ⊆ P') :
    TropicalBounds s P' m g f f' :=
  hf.rebase (fun _ h => param (hp h)) entry

/-- Shrinking every entry interval preserves tropical bounds. -/
theorem narrow {m' g' : ι → X → ValueField} (hf : TropicalBounds s P m g f f')
    (hl : ∀ i x, x ∈ s → m i x ≤ m' i x) (hu : ∀ i x, x ∈ s → g' i x ≤ g i x) :
    TropicalBounds s P m' g' f f' :=
  hf.rebase (fun _ h => param h) (fun i => (entry i).weaken (hl i) (hu i))

end TropicalBounds

/-- A piecewise linear expression in CommonMax expressions is CommonMax. -/
theorem PiecewiseLinear.pullback_commonMax {Y : Type*} {t : Set Y} {P' : Set (Y → ValueField)}
    {m g : ι → Y → ValueField}
    (hf : PiecewiseLinear s P f) {r : Y → X} (hr : Set.MapsTo r t s)
    (hp : ∀ p ∈ P, CommonMax t P' m g (fun y => p (r y))) :
    CommonMax t P' m g (fun y => f (r y)) := by
  induction hf with
  | zero => exact .zero
  | param h => exact hp _ h
  | add _ _ a b => exact a.add b
  | max _ _ a b => exact a.max b
  | smul _ q a => exact a.smul q
  | congr _ h a => exact a.congr_commonMax (fun _ hy => h (hr hy))

theorem PiecewiseLinear.rebase_commonMax (hf : PiecewiseLinear s P f)
    (hp : ∀ p ∈ P, CommonMax s P' m g p) :
    CommonMax s P' m g f :=
  hf.pullback_commonMax (r := id) (fun _ hx => hx) hp

theorem PiecewiseLinear.commonMax (hf : PiecewiseLinear s P f) : CommonMax s P m g f :=
  hf.rebase_commonMax fun _ h => .param h

end OAI.AlgebraicGeometry.Resolution.Simultaneous
