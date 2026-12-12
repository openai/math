module

public import OAI.Analysis.UltrafilterScale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Maps with negligible additive defect

A family of maps is thin when its images are eventually finite and their
logarithmic sizes vanish at the given scale. A family is quasi-additive if
its additivity defect is thin. Such families are closed under composition.
-/

@[expose] public noncomputable section

namespace OAI.Analysis

open Filter
open scoped Topology

namespace Scale

variable {ι : Type*} {s : Scale ι}
variable {W : ι → Type*} {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*}
variable {f g : ∀ i, X i → Y i}

/-- The range occupies asymptotically no bits. -/
structure Thin (s : Scale ι) (f : ∀ i, X i → Y i) : Prop where
  finite : ∀ᶠ i in s.U, (Set.range (f i)).Finite
  eval : s.eval (fun i ↦ Real.log (Set.range (f i)).ncard) = 0

theorem Thin.congr_eventually (hf : s.Thin f) (h : ∀ᶠ i in s.U, ∀ x, f i x = g i x) : s.Thin g where
  finite := by
    filter_upwards [hf.finite, h] with i hi he
    rwa [← funext he]
  eval := by
    rw [← hf.eval]
    apply eval_congr
    filter_upwards [h] with i hi
    rw [funext hi]

theorem Thin.congr (hf : s.Thin f) (h : ∀ i x, f i x = g i x) : s.Thin g :=
  hf.congr_eventually (.of_forall h)

private theorem log_nat_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)

private theorem log_mul_le (a b : ℕ) :
    Real.log (↑(a * b)) ≤ Real.log a + Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Real.log_natCast_nonneg a
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem Thin.of_encard_bound (b : ι → ℕ) (hb : s.eval (fun i ↦ Real.log (b i)) ≤ 0)
    (hle : ∀ᶠ i in s.U, (Set.range (f i)).encard ≤ b i) : s.Thin f where
  finite := hle.mono fun _ h ↦ (Set.encard_le_coe_iff_finite_ncard_le.mp h).1
  eval := le_antisymm
    ((s.eval_mono <| hle.mono fun _ h ↦
      log_nat_mono (Set.encard_le_coe_iff_finite_ncard_le.mp h).2).trans hb)
    (s.eval_nonneg (.of_forall fun _ ↦ Real.log_natCast_nonneg _))

theorem Thin.of_encard_le {a : ∀ i, W i → Z i} (ha : s.Thin a)
    (hle : ∀ᶠ i in s.U, (Set.range (f i)).encard ≤ (Set.range (a i)).encard) : s.Thin f :=
  .of_encard_bound _ ha.eval.le <| by
    filter_upwards [ha.finite, hle] with i hi h
    rwa [hi.cast_ncard_eq]

theorem Thin.const (c : ∀ i, Y i) : s.Thin (fun i (_ : X i) ↦ c i) :=
  .of_encard_bound (fun _ ↦ 1) (by simp) <| .of_forall <| by
    intro i
    have h : Set.range (fun _ : X i ↦ c i) ⊆ {c i} := by rintro _ ⟨_, rfl⟩; rfl
    simpa using Set.encard_le_encard h

theorem Thin.zero [∀ i, Zero (Y i)] : s.Thin (fun i (_ : X i) ↦ (0 : Y i)) :=
  .const _

theorem Thin.comp_left (hf : s.Thin f) (g : ∀ i, Y i → Z i) : s.Thin (fun i x ↦ g i (f i x)) :=
  hf.of_encard_le <| .of_forall <| by
    intro i
    change (Set.range (g i ∘ f i)).encard ≤ _
    rw [Set.range_comp]
    exact Set.encard_image_le _ _

theorem Thin.comp_right (hf : s.Thin f) (g : ∀ i, W i → X i) : s.Thin (fun i w ↦ f i (g i w)) :=
  hf.of_encard_le <| .of_forall fun _ ↦ Set.encard_le_encard (Set.range_comp_subset_range _ _)

theorem Thin.pair (hf : s.Thin f) {g : ∀ i, X i → Z i} (hg : s.Thin g) :
    s.Thin (fun i x ↦ (f i x, g i x)) := by
  apply Thin.of_encard_bound (fun i ↦ (Set.range (f i)).ncard * (Set.range (g i)).ncard)
  · rw [← add_zero 0]
    exact (s.eval_mono (.of_forall fun _ ↦ log_mul_le _ _)).trans (by
      rw [eval_add, hf.eval, hg.eval])
  · filter_upwards [hf.finite, hg.finite] with i hf' hg'
    rw [Nat.cast_mul, hf'.cast_ncard_eq, hg'.cast_ncard_eq, ← Set.encard_prod]
    apply Set.encard_le_encard
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, x, rfl⟩

theorem Thin.neg [∀ i, Neg (Y i)] (hf : s.Thin f) : s.Thin (fun i x ↦ -f i x) :=
  hf.comp_left fun _ ↦ Neg.neg

theorem Thin.add [∀ i, Add (Y i)] (hf : s.Thin f) (hg : s.Thin g) :
    s.Thin (fun i x ↦ f i x + g i x) :=
  (hf.pair hg).comp_left fun _ p ↦ p.1 + p.2

theorem Thin.sub [∀ i, Sub (Y i)] (hf : s.Thin f) (hg : s.Thin g) :
    s.Thin (fun i x ↦ f i x - g i x) :=
  (hf.pair hg).comp_left fun _ p ↦ p.1 - p.2

variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]

/-- Equal up to a thin map. -/
def Near (s : Scale ι) (f g : ∀ i, X i → Y i) : Prop :=
  s.Thin (fun i x ↦ f i x - g i x)

theorem Near.thin_sub (h : s.Near f g) : s.Thin (fun i x ↦ f i x - g i x) := h

theorem Near.of_eventually (h : ∀ᶠ i in s.U, ∀ x, f i x = g i x) : s.Near f g :=
  Thin.zero.congr_eventually <| h.mono fun _ he x ↦ (sub_eq_zero.mpr (he x)).symm

theorem Near.of_forall (h : ∀ i x, f i x = g i x) : s.Near f g :=
  of_eventually (.of_forall h)

theorem Near.refl (f : ∀ i, X i → Y i) : s.Near f f :=
  of_forall fun _ _ ↦ rfl

theorem Near.symm (h : s.Near f g) : s.Near g f :=
  h.thin_sub.neg.congr fun _ _ ↦ neg_sub _ _

theorem Near.trans {k : ∀ i, X i → Y i} (h : s.Near f g) (h' : s.Near g k) : s.Near f k :=
  (h.thin_sub.add h'.thin_sub).congr fun _ _ ↦ sub_add_sub_cancel _ _ _

theorem Near.congr_right {k : ∀ i, X i → Y i} (h : s.Near f g) (h' : ∀ i x, g i x = k i x) :
    s.Near f k :=
  h.trans (.of_forall h')

theorem Near.neg (h : s.Near f g) : s.Near (fun i x ↦ -f i x) (fun i x ↦ -g i x) :=
  h.thin_sub.neg.congr fun _ _ ↦ (neg_sub _ _).trans (neg_sub_neg _ _).symm

theorem Near.add {k l : ∀ i, X i → Y i} (h : s.Near f g) (h' : s.Near k l) :
    s.Near (fun i x ↦ f i x + k i x) (fun i x ↦ g i x + l i x) :=
  (h.thin_sub.add h'.thin_sub).congr fun _ _ ↦ sub_add_sub_comm _ _ _ _

theorem Near.sub {k l : ∀ i, X i → Y i} (h : s.Near f g) (h' : s.Near k l) :
    s.Near (fun i x ↦ f i x - k i x) (fun i x ↦ g i x - l i x) :=
  (h.thin_sub.sub h'.thin_sub).congr fun _ _ ↦ sub_sub_sub_comm _ _ _ _

theorem Near.pair {k l : ∀ i, X i → Z i} (h : s.Near f g) (h' : s.Near k l) :
    s.Near (fun i x ↦ (f i x, k i x)) (fun i x ↦ (g i x, l i x)) :=
  h.thin_sub.pair h'.thin_sub

theorem Near.comp_right (h : s.Near f g) (k : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (k i w)) (fun i w ↦ g i (k i w)) :=
  h.thin_sub.comp_right k

theorem Thin.near (hf : s.Thin f) (hg : s.Thin g) : s.Near f g :=
  hf.sub hg

theorem Near.thin (h : s.Near f g) (hf : s.Thin f) : s.Thin g :=
  (hf.sub h.thin_sub).congr fun _ _ ↦ sub_sub_cancel _ _

variable [∀ i, AddCommGroup (X i)]

/-- A family of maps whose two-input additivity defect is thin. -/
def QuasiAdditive (s : Scale ι) (f : ∀ i, X i → Y i) : Prop :=
  s.Near (fun i (p : X i × X i) ↦ f i (p.1 + p.2)) (fun i p ↦ f i p.1 + f i p.2)

theorem QuasiAdditive.thin (hf : s.QuasiAdditive f) :
    s.Thin (fun i (p : X i × X i) ↦ f i (p.1 + p.2) - (f i p.1 + f i p.2)) := hf

theorem QuasiAdditive.map_add (hf : s.QuasiAdditive f) (a b : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (a i w + b i w)) (fun i w ↦ f i (a i w) + f i (b i w)) :=
  Near.comp_right hf fun i w ↦ (a i w, b i w)

theorem QuasiAdditive.map_sub (hf : s.QuasiAdditive f) (a b : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (a i w - b i w)) (fun i w ↦ f i (a i w) - f i (b i w)) :=
  (hf.map_add (fun i w ↦ a i w - b i w) b).symm.thin_sub.congr fun _ _ ↦ by
    rw [sub_add_cancel]; exact (sub_sub_eq_add_sub _ _ _).symm

theorem QuasiAdditive.map_neg (hf : s.QuasiAdditive f) (a : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (-a i w)) (fun i w ↦ -f i (a i w)) :=
  ((hf.map_sub (fun _ _ ↦ 0) a).thin_sub.add
    (.const fun i ↦ f i 0)).congr fun _ _ ↦ by
      rw [zero_sub, sub_sub_eq_add_sub, sub_add_cancel, sub_neg_eq_add]

theorem QuasiAdditive.map_near (hf : s.QuasiAdditive f) {a b : ∀ i, W i → X i} (h : s.Near a b) :
    s.Near (fun i w ↦ f i (a i w)) (fun i w ↦ f i (b i w)) :=
  (hf.map_sub a b).thin (h.thin_sub.comp_left f)

theorem QuasiAdditive.of_additive (h : ∀ i x x', f i (x + x') = f i x + f i x') : s.QuasiAdditive f :=
  Near.of_forall fun i p ↦ h i p.1 p.2

theorem QuasiAdditive.id : s.QuasiAdditive (fun i (x : X i) ↦ x) :=
  of_additive fun _ _ _ ↦ rfl

theorem QuasiAdditive.zero : s.QuasiAdditive (fun i (_ : X i) ↦ (0 : Y i)) :=
  of_additive fun _ _ _ ↦ (add_zero _).symm

theorem Near.quasi (h : s.Near f g) (hf : s.QuasiAdditive f) : s.QuasiAdditive g :=
  ((h.symm.comp_right fun i (p : X i × X i) ↦ p.1 + p.2).trans hf).trans
    ((h.comp_right (fun i (p : X i × X i) ↦ p.1)).add (h.comp_right (fun i (p : X i × X i) ↦ p.2)))

theorem Thin.quasi (hf : s.Thin f) : s.QuasiAdditive f :=
  (Thin.zero.near hf).quasi .zero

theorem QuasiAdditive.congr_eventually (hf : s.QuasiAdditive f) (h : ∀ᶠ i in s.U, ∀ x, f i x = g i x) : s.QuasiAdditive g :=
  (Near.of_eventually h).quasi hf

theorem QuasiAdditive.congr (hf : s.QuasiAdditive f) (h : ∀ i x, f i x = g i x) : s.QuasiAdditive g :=
  (Near.of_forall h).quasi hf

theorem QuasiAdditive.comp {a : ∀ i, Z i → X i} (hf : s.QuasiAdditive f) (ha : s.QuasiAdditive a) :
    s.QuasiAdditive (fun i z ↦ f i (a i z)) :=
  (hf.map_near ha).trans
    (hf.map_add (fun i (p : Z i × Z i) ↦ a i p.1) (fun i (p : Z i × Z i) ↦ a i p.2))

theorem QuasiAdditive.neg (hf : s.QuasiAdditive f) : s.QuasiAdditive (fun i x ↦ -f i x) :=
  (Near.neg hf).congr_right fun _ _ ↦ neg_add _ _

theorem QuasiAdditive.add (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) : s.QuasiAdditive (fun i x ↦ f i x + g i x) :=
  (Near.add hf hg).congr_right fun _ _ ↦ add_add_add_comm _ _ _ _

theorem QuasiAdditive.sub (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) : s.QuasiAdditive (fun i x ↦ f i x - g i x) :=
  (Near.sub hf hg).congr_right fun _ _ ↦ add_sub_add_comm _ _ _ _

theorem QuasiAdditive.pair (hf : s.QuasiAdditive f) {k : ∀ i, X i → Z i} (hk : s.QuasiAdditive k) :
    s.QuasiAdditive (fun i x ↦ (f i x, k i x)) :=
  Near.pair hf hk

theorem QuasiAdditive.near_of_map {k : ∀ i, Y i → X i}
    (hf : s.QuasiAdditive f) (hl : s.Near (fun i x ↦ k i (f i x)) (fun _ x ↦ x))
    {a b : ∀ i, W i → X i}
    (hab : s.Near (fun i w ↦ f i (a i w)) (fun i w ↦ f i (b i w))) :
    s.Near a b := by
  have := (hf.map_sub a b).symm.thin hab.thin_sub
  exact (hl.comp_right fun i w ↦ a i w - b i w).thin (this.comp_left k)

theorem QuasiAdditive.inv {k : ∀ i, Y i → X i}
    (hf : s.QuasiAdditive f) (hl : s.Near (fun i x ↦ k i (f i x)) (fun _ x ↦ x))
    (hr : s.Near (fun i y ↦ f i (k i y)) (fun _ y ↦ y)) :
    s.QuasiAdditive k := by
  apply hf.near_of_map hl
  exact ((hr.comp_right (fun i (p : Y i × Y i) ↦ p.1 + p.2)).trans
    ((hr.comp_right (fun i (p : Y i × Y i) ↦ p.1)).add
      (hr.comp_right (fun i (p : Y i × Y i) ↦ p.2))).symm).trans
      (hf.map_add (fun i (p : Y i × Y i) ↦ k i p.1) (fun i (p : Y i × Y i) ↦ k i p.2)).symm

theorem QuasiAdditive.symm {e : ∀ i, X i ≃ Y i} (he : s.QuasiAdditive (fun i x ↦ e i x)) :
    s.QuasiAdditive (fun i y ↦ (e i).symm y) :=
  he.inv (.of_forall fun i ↦ (e i).symm_apply_apply) (.of_forall fun i ↦ (e i).apply_symm_apply)

end Scale

end OAI.Analysis
