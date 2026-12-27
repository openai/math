module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dim.Dim
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The outer and full macro scales. `scale` measures a family in units of `r`
along the outer ultrafilter. `dense` measures it on the full index set, which
includes the inner radius limit. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology

namespace BSD.Ad

/-- Measurement scale, in nats. -/
@[expose] def World.r (S : World) : ℝ := max 1 (Real.log S.k)

lemma World.one_le_r (S : World) : 1 ≤ S.r := le_max_left _ _
lemma World.r_pos (S : World) : 0 < S.r := lt_of_lt_of_le zero_lt_one S.one_le_r

/-- Indexing a macro comparison. -/
structure Macro (I : Type) where
  u : Ultrafilter I
  s : I → World
  large : Tendsto (fun i => (s i).k) u atTop

namespace Macro

variable {I : Type} (e : Macro I)
/-- Alias for `e.u.toFilter`; use in `∀ᶠ`, `Tendsto` for better elaboration. -/
abbrev filter : Filter I := e.u

variable {f g : I → ℝ}

lemma tendsto_r : Tendsto (fun i => (e.s i).r) e.filter atTop :=
  tendsto_atTop_mono (fun _ => le_max_right ..)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp e.large))

@[expose] def scale (f : I → ℝ) : Dim e.u :=
  Dim.mk e.u (fun i => f i / (e.s i).r)

lemma scale_eq_ofReal {t : ℝ} :
    e.scale f = (t : Dim e.u) ↔ Tendsto (fun i => f i / (e.s i).r) e.filter (𝓝 t) :=
  Dim.mk_eq_ofReal

lemma scale_eq_zero :
    e.scale f = 0 ↔ Tendsto (fun i => f i / (e.s i).r) e.filter (𝓝 0) :=
  Dim.mk_eq_zero

@[simp] lemma scale_const (c : ℝ) : e.scale (fun _ => c) = 0 :=
  e.scale_eq_zero.mpr (tendsto_const_nhds.div_atTop e.tendsto_r)

lemma scale_congr (h : ∀ᶠ i in e.filter, f i = g i) : e.scale f = e.scale g :=
  Dim.mk_congr (h.mono fun _ hi => congrArg (· / _) hi)

lemma scale_mono (h : ∀ᶠ i in e.filter, f i ≤ g i) : e.scale f ≤ e.scale g :=
  Dim.mk_mono (h.mono fun i hi => (div_le_div_iff_of_pos_right (e.s i).r_pos).mpr hi)

lemma scale_nonneg (h : ∀ᶠ i in e.filter, 0 ≤ f i) : 0 ≤ e.scale f := by
  rw [← e.scale_const 0]; exact e.scale_mono h

@[simp] lemma scale_r : e.scale (fun i => (e.s i).r) = 1 := by
  simp [scale, div_self (World.r_pos _).ne']

lemma scale_r_mul (f : I → ℝ) :
    e.scale (fun i => (e.s i).r * f i) = Dim.mk e.u f := by
  simp [scale, mul_div_cancel_left₀ _ (World.r_pos _).ne']

lemma scale_add (f g : I → ℝ) :
    e.scale (fun i => f i + g i) = e.scale f + e.scale g := by
  simp only [scale, add_div, Dim.mk_add]

lemma scale_sub (f g : I → ℝ) :
    e.scale (fun i => f i - g i) = e.scale f - e.scale g := by
  simp only [scale, sub_div, Dim.mk_sub]

lemma scale_neg (f : I → ℝ) :
    e.scale (fun i => -f i) = -e.scale f := by
  simp only [scale, neg_div, Dim.mk_neg]

lemma scale_smul (c : ℝ) (f : I → ℝ) :
    e.scale (fun i => c * f i) = c • e.scale f := by
  simp only [scale, mul_div_assoc, Dim.mk_smul]

lemma scale_sum {α : Type*} (s : Finset α) (f : α → I → ℝ) :
    e.scale (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, e.scale (f j) := by
  simp only [scale, div_eq_mul_inv, Finset.sum_mul, Dim.mk_sum]

lemma scale_abs (f : I → ℝ) : e.scale (fun i => |f i|) = |e.scale f| := by
  simp only [scale, ← Dim.mk_abs, abs_div, abs_of_pos (World.r_pos _)]

lemma scale_lt :
    e.scale f < e.scale g ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in e.filter, f i + ε * (e.s i).r ≤ g i := by
  simp only [scale, Dim.mk_lt, le_div_iff₀ (World.r_pos _), add_mul,
    div_mul_cancel₀ _ (World.r_pos _).ne']

lemma scale_le :
    e.scale f ≤ e.scale g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in e.filter, f i < g i + ε * (e.s i).r := by
  simp only [scale, Dim.mk_le, div_lt_iff₀ (World.r_pos _), add_mul,
    div_mul_cancel₀ _ (World.r_pos _).ne']

/-! ## Full-band convention -/

/-- Enlarge the scale comparison with an **inner** band-radius ultralimit. -/
@[expose] def full : Macro (I × ℕ) where
  u := e.u.bind fun i => (hyperfilter ℕ).map (Prod.mk i)
  s j := e.s j.1
  large := by
    intro s hs
    change ∀ᶠ i in e.filter, ∀ᶠ _n in (hyperfilter ℕ).toFilter, (e.s i).k ∈ s
    simpa only [eventually_const] using e.large.eventually (p := fun t => t ∈ s) hs

@[simp] lemma full_s (j : I × ℕ) : e.full.s j = e.s j.1 := rfl

lemma eventually_full_iff {P : I × ℕ → Prop} :
    (∀ᶠ j in e.full.filter, P j) ↔ ∀ᶠ i in e.filter, ∀ᶠ n in hyperfilter ℕ, P (i,n) := Iff.rfl

lemma eventually_full {P : I × ℕ → Prop}
    (h : ∀ᶠ i in e.filter, ∀ᶠ n in atTop, P (i,n)) : ∀ᶠ j in e.full.filter, P j :=
  e.eventually_full_iff.mpr (h.mono fun _ hi => hi.filter_mono Nat.hyperfilter_le_atTop)

lemma eventually_fst {P : I → Prop} :
    (∀ᶠ j in e.full.filter, P j.1) ↔ ∀ᶠ i in e.filter, P i := by
  simp [e.eventually_full_iff]

lemma tendsto_fst {α : Type*} (f : I → α) (l : Filter α) :
    Tendsto (fun j => f j.1) e.full.filter l ↔ Tendsto f e.filter l :=
  ⟨fun h s hs => (e.eventually_fst (P := (f · ∈ s))).mp (h hs),
   fun h s hs => (e.eventually_fst (P := (f · ∈ s))).mpr (h hs)⟩

/-- Compare growth on the outer index set; valued on the enlarged scale. -/
@[expose] def dense (f : I → ℝ) : Dim e.full.u :=
  e.full.scale fun j => f j.1

lemma dense_eq_ofReal {t : ℝ} :
    e.dense f = ↑t ↔ Tendsto (fun i => f i / (e.s i).r) e.filter (𝓝 t) :=
  e.full.scale_eq_ofReal.trans (e.tendsto_fst (fun i => f i / (e.s i).r) _)

lemma dense_eq_zero :
    e.dense f = 0 ↔ Tendsto (fun i => f i / (e.s i).r) e.filter (𝓝 0) := by
  rw [← e.dense_eq_ofReal, Dim.ofReal_zero]

@[simp] lemma dense_const (c : ℝ) : e.dense (fun _ => c) = 0 := e.full.scale_const c

lemma dense_congr (h : ∀ᶠ i in e.filter, f i = g i) : e.dense f = e.dense g :=
  e.full.scale_congr (e.eventually_fst.mpr h)

lemma dense_mono (h : ∀ᶠ i in e.filter, f i ≤ g i) : e.dense f ≤ e.dense g :=
  e.full.scale_mono (e.eventually_fst.mpr h)

lemma dense_nonneg (h : ∀ᶠ i in e.filter, 0 ≤ f i) : 0 ≤ e.dense f := by
  rw [← e.dense_const 0]; exact e.dense_mono h

@[simp] lemma dense_r : e.dense (fun i => (e.s i).r) = 1 := e.full.scale_r

lemma dense_add (f g : I → ℝ) :
    e.dense (fun i => f i + g i) = e.dense f + e.dense g :=
  e.full.scale_add (f ∘ Prod.fst) (g ∘ Prod.fst)

lemma dense_sub (f g : I → ℝ) :
    e.dense (fun i => f i - g i) = e.dense f - e.dense g :=
  e.full.scale_sub (f ∘ Prod.fst) (g ∘ Prod.fst)

lemma dense_neg (f : I → ℝ) :
    e.dense (fun i => -f i) = -e.dense f :=
  e.full.scale_neg (f ∘ Prod.fst)

lemma dense_smul (c : ℝ) (f : I → ℝ) :
    e.dense (fun i => c * f i) = c • e.dense f :=
  e.full.scale_smul c (f ∘ Prod.fst)

lemma dense_sum {α : Type*} (s : Finset α) (f : α → I → ℝ) :
    e.dense (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, e.dense (f j) :=
  e.full.scale_sum s (fun j => f j ∘ Prod.fst)

lemma dense_abs (f : I → ℝ) : e.dense (fun i => |f i|) = |e.dense f| :=
  e.full.scale_abs (f ∘ Prod.fst)

lemma dense_lt :
    e.dense f < e.dense g ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in e.filter, f i + ε * (e.s i).r ≤ g i := by
  simp only [dense, scale_lt, eventually_full_iff, full_s, eventually_const]

lemma dense_le :
    e.dense f ≤ e.dense g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in e.filter, f i < g i + ε * (e.s i).r := by
  simp only [dense, scale_le, eventually_full_iff, full_s, eventually_const]

lemma full_scale_congr {f g : I × ℕ → ℝ}
    (h : ∀ᶠ i in e.filter, Tendsto (fun n => f (i,n) - g (i,n)) atTop (𝓝 0)) :
    e.full.scale f = e.full.scale g := by
  rw [← sub_eq_zero, ← scale_sub, scale_eq_zero]
  intro s hs
  apply e.eventually_full (P := fun j => (f j - g j) / (e.full.s j).r ∈ s)
  filter_upwards [h] with i hi
  have ht := hi.div_const (e.s i).r
  rw [zero_div] at ht
  exact ht hs

lemma full_scale_eq_dense {f : I × ℕ → ℝ}
    (h : ∀ᶠ i in e.filter, Tendsto (fun n => f (i,n)) atTop (𝓝 (g i))) :
    e.full.scale f = e.dense g :=
  e.full_scale_congr (h.mono fun _ hi => tendsto_sub_nhds_zero_iff.mpr hi)

namespace DScale

/-- Used with `p=id` for scale and `p=Prod.fst` for dense. -/
class Expand {J : Type} (p : I → J) (x : Dim e.u) (f : outParam (J → ℝ)) : Prop where
  eq : x = e.scale (fun i => f (p i))

instance : Expand e id (e.scale f) f := ⟨rfl⟩

instance : Expand e.full id (e.dense f) (fun j => f j.1) := ⟨rfl⟩

instance : Expand e.full Prod.fst (e.dense f) f := ⟨rfl⟩

instance : Expand e id 1 (fun i => (e.s i).r) := ⟨e.scale_r.symm⟩

instance : Expand e.full Prod.fst 1 (fun i => (e.s i).r) := ⟨e.full.scale_r.symm⟩

section
variable {e} {J : Type} {p : I → J} {x y : Dim e.u} {f g : J → ℝ}
variable [X : Expand e p x f] [Y : Expand e p y g]

instance : Expand e p 0 (fun _ => 0) := ⟨(e.scale_const 0).symm⟩

instance : Expand e p (x + y) (fun j => f j + g j) :=
  ⟨by rw [X.eq, Y.eq, scale_add]⟩

instance : Expand e p (x - y) (fun j => f j - g j) :=
  ⟨by rw [X.eq, Y.eq, scale_sub]⟩

instance : Expand e p (-x) (fun j => -f j) :=
  ⟨by rw [X.eq, scale_neg]⟩

instance : Expand e p |x| (fun j => |f j|) :=
  ⟨by rw [X.eq, scale_abs]⟩

instance (s : ℝ) : Expand e p (s • x) (fun j => s * f j) :=
  ⟨by rw [X.eq, scale_smul]⟩

instance (n : ℕ) : Expand e p (n • x) (fun j => n * f j) :=
  ⟨by rw [X.eq, scale_smul, Nat.cast_smul_eq_nsmul]⟩

instance (n : ℕ) [n.AtLeastTwo] : Expand e p (ofNat(n) • x) (fun j => ofNat(n) * f j) :=
  ⟨by rw [X.eq, scale_smul, ← Nat.cast_ofNat (R := ℝ), Nat.cast_smul_eq_nsmul]⟩

end

section
variable {e} {J : Type} {p : I → J} {r : J → ℝ}
variable [R : Expand e p 1 r]

instance (priority := low) (s : ℝ) : Expand e p (Dim.ofReal e.u s) (fun j => s * r j) :=
  ⟨by rw [scale_smul, ← R.eq, ← Dim.ofReal_one, ← Dim.ofReal_mul, mul_one]⟩

instance (n : ℕ) [n.AtLeastTwo] :
    Expand e p ofNat(n) (fun j => ofNat(n) * r j) :=
  ⟨by rw [scale_smul, ← R.eq, ← Dim.ofReal_one, ← Dim.ofReal_mul, mul_one, Dim.ofReal_ofNat]⟩

end

section
variable {e} {x y : Dim e.u} [X : Expand e id x f] [Y : Expand e id y g]

lemma scale_le (h : ∀ᶠ i in e.filter, f i ≤ g i) : x ≤ y :=
  (X.eq.trans_le (e.scale_mono h)).trans_eq Y.eq.symm

lemma scale_eq (h : ∀ᶠ i in e.filter, f i = g i) : x = y :=
  X.eq.trans ((e.scale_congr h).trans Y.eq.symm)

end

section
variable {e} {x y : Dim e.full.u}
variable [X : Expand e.full Prod.fst x f] [Y : Expand e.full Prod.fst y g]

lemma dense_le (h : ∀ᶠ i in e.filter, f i ≤ g i) : x ≤ y :=
  (X.eq.trans_le (e.dense_mono h)).trans_eq Y.eq.symm

lemma dense_eq (h : ∀ᶠ i in e.filter, f i = g i) : x = y :=
  X.eq.trans ((e.dense_congr h).trans Y.eq.symm)

end
end DScale

/-- Reduce a comparison of `e.scale` expressions to an eventual comparison. -/
macro &"dscale" : tactic =>
  `(tactic| first | refine DScale.scale_le ?_ | refine DScale.scale_eq ?_)

/-- Reduce a comparison of `e.dense` expressions to an eventual comparison. -/
macro &"ddense" : tactic =>
  `(tactic| first | refine DScale.dense_le ?_ | refine DScale.dense_eq ?_)

example (h : ∀ᶠ i in e.filter, f i ≤ g i) :
    2 • e.dense f - 1 ≤ e.dense g + e.dense f - 1 := by
  ddense
  filter_upwards [h] with i hi
  linarith

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
