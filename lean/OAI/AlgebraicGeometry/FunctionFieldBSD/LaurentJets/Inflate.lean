module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Resize
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Dilating both exponents

This will model pullback by a *k-linear* power of Frobenius preserving
the chosen parameters and marks.

* `boost q`: full precision (d and any band width multiplied by q).
* `inflate q h`: on jets, any `h : d' ≤ q*d`.
* `bandInflate q hd hb`: similarly on bands (`hb : b' ≤ q*b`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}


/-- Precision multiplier on the optional width (kept reducible). -/
abbrev grow (q : ℕ) (w : Option ℕ) :=
  match w with
  | none => none
  | some b => some (q*b)

variable (q : ℕ) [NeZero q]

private lemma qpos : 0 < (q : ℤ) := by have := NeZero.ne q; omega

lemma box_boost : Box (q*d) (grow q w) ((q : ℤ)*i) ((q : ℤ)*j) ↔ Box d w i j := by
  have hq : 0 < (q : ℤ) := qpos q
  cases w <;>
    simp [grow, ← mul_add, mul_lt_mul_iff_right₀ hq, mul_nonneg_iff_of_pos_left hq]

private def boostL : Jet k S d w →ₗ[k] Jet k S (q*d) (grow q w) :=
  assemble (fun i j ↦ if (q : ℤ) ∣ i ∧ (q : ℤ) ∣ j then cf (i/q) (j/q) else 0) fun z ↦ by
    obtain ⟨m,hm⟩ := z.bdd_cf
    refine ⟨q*m, fun i j _ h ↦ ?_⟩
    dsimp only at h
    split_ifs at h with he
    · simpa only [Int.mul_ediv_cancel' he.2] using
        mul_le_mul_of_nonneg_left (hm _ _ h) (qpos q).le
    · exact (h rfl).elim

private lemma cf_boostL_scaled (z : Jet k S d w) :
    cf (q*i) (q*j) (boostL q z) = cf i j z := by
  by_cases h : Box d w i j
  · rw [boostL, cf_assemble _ _ ((box_boost q).mpr h),
      ite_eq_left ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩]
    rw [Int.mul_ediv_cancel_left _ (qpos q).ne', Int.mul_ediv_cancel_left _ (qpos q).ne']
  · rw [cf_zero_of_not_box (mt (box_boost q).mp h), cf_zero_of_not_box h]

private lemma scaled_of_cf (h : cf i j (boostL q z) ≠ 0) :
    ∃ a b : ℤ, i = q*a ∧ j = q*b := by
  have hp := cf_box h
  rw [boostL, cf_assemble _ _ hp] at h
  split_ifs at h with he
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := he
    exact ⟨a,b,rfl,rfl⟩
  · exact (h rfl).elim

private lemma boostL_single (c : S → k) :
    boostL q (single i j c : Jet k S d w) = single (q*i) (q*j) c := by
  refine ext fun a b ↦ ?_
  by_cases hx : ∃ u v : ℤ, a = q*u ∧ b = q*v
  · obtain ⟨u,v,rfl,rfl⟩ := hx
    simp only [cf_boostL_scaled, cf_single, box_boost, mul_right_inj' (qpos q).ne']
  · rw [cf_single, ite_eq_right (fun he ↦ hx ⟨_,_,he.2⟩)]
    exact by_contra fun h ↦ hx (scaled_of_cf q h)

private lemma finsum_inj {A B R : Type*} [AddCommMonoid R]
    {f : A → R} {g : B → R} (u : A → B) (hu : Function.Injective u)
    (h : ∀ a, f a = g (u a)) (hr : Function.support g ⊆ Set.range u) :
    ∑ᶠ a, f a = ∑ᶠ b, g b := by
  rw [finsum_congr h, ← finsum_mem_range hu, ← finsum_mem_inter_support,
    Set.inter_eq_self_of_subset_right hr, finsum_mem_support]

private lemma boostL_mul :
    boostL q (z*z') = boostL q z * boostL q z' := by
  refine ext_box fun i j hp ↦ ?_
  by_cases h : ∃ a b : ℤ, i = q*a ∧ j = q*b
  · obtain ⟨a,b,rfl,rfl⟩ := h
    rw [cf_mul hp, cf_boostL_scaled, cf_mul ((box_boost q).mp hp)]
    refine finsum_inj (fun p ↦ (q*p.1, q*p.2)) ?_ ?_ ?_
    · rintro ⟨u,v⟩ ⟨u',v'⟩
      simp [mul_right_inj' (qpos q).ne']
    · intro p
      dsimp only
      rw [← mul_sub, ← mul_sub, cf_boostL_scaled, cf_boostL_scaled]
    · rintro ⟨u,v⟩ hu
      obtain ⟨a',b',ha,hb⟩ := scaled_of_cf q (left_ne_zero_of_mul hu)
      exact ⟨(a',b'), Prod.ext ha.symm hb.symm⟩
  have hh : cf i j (boostL q (z*z')) = 0 := by_contra fun he ↦ h (scaled_of_cf q he)
  rw [hh]
  symm
  by_contra hn
  obtain ⟨u,v,hu,hv⟩ := supp_mul hn
  obtain ⟨a,b,rfl,rfl⟩ := scaled_of_cf q hu
  obtain ⟨a',b',ha,hb⟩ := scaled_of_cf q hv
  exact h ⟨a+a', b+b', by rw [mul_add]; omega, by rw [mul_add]; omega⟩

/-- Multiply exponents by q (full precision). -/
@[no_expose] def boost : Jet k S d w →ₐ[k] Jet k S (q*d) (grow q w) :=
  AlgHom.ofLinearMap (boostL q)
    (by rw [← mono_zero (d := d), mono, boostL_single, mul_zero]; exact mono_zero)
    fun _ _ ↦ boostL_mul q

lemma cf_boost_scaled (z : Jet k S d w) :
    cf (q*i) (q*j) (boost q z) = cf i j z :=
  cf_boostL_scaled q z

lemma scaled_of_cf_boost (h : cf i j (boost q z) ≠ 0) :
    ∃ a b : ℤ, i = q*a ∧ j = q*b :=
  scaled_of_cf q h

lemma cf_boost (z : Jet k S d w) :
    cf i j (boost q z) =
      if (q : ℤ) ∣ i ∧ (q : ℤ) ∣ j then cf (i/q) (j/q) z else 0 := by
  split_ifs with h
  · obtain ⟨⟨a,rfl⟩, ⟨b,rfl⟩⟩ := h
    rw [cf_boost_scaled, Int.mul_ediv_cancel_left _ (qpos q).ne',
      Int.mul_ediv_cancel_left _ (qpos q).ne']
  by_contra hn
  obtain ⟨a,b,rfl,rfl⟩ := scaled_of_cf_boost q hn
  exact h ⟨dvd_mul_right .., dvd_mul_right ..⟩

@[simp] lemma boost_single (c : S → k) :
    boost q (single i j c : Jet k S d w) = single (q*i) (q*j) c :=
  boostL_single q c

@[simp] lemma boost_mono :
    boost q (mono i j : Jet k S d w) = mono (q*i) (q*j) :=
  boost_single q 1

@[simp] lemma boost_cn (c : S → k) :
    boost q (cn c : Jet k S d w) = cn c := by
  change boost q (single 0 0 c : Jet k S d w) = single 0 0 c
  rw [boost_single, mul_zero]

@[simp] lemma boost_x :
    boost q (x : Jet k S d w) = x ^ q := by
  rw [x_pow, x, boost_mono, mul_one, mul_zero]

@[simp] lemma boost_e :
    boost q (e : Jet k S d w) = e ^ q := by
  rw [e_pow, e, boost_mono, mul_one, mul_neg, mul_one]

@[simp] lemma boost_t (a : ℤ) :
    boost q (t a : Jet k S d w) = t (q*a) := by
  rw [t, boost_mono, mul_zero, t]

variable {D : Dir} {m : ℤ}

lemma Bound.boost (h : z.Bound D m) : (boost q z).Bound D (q*m) := by
  intro i j he
  obtain ⟨a,b,rfl,rfl⟩ := scaled_of_cf_boost q he
  rw [cf_boost_scaled] at he
  have := mul_le_mul_of_nonneg_left (h he) (qpos q).le
  cases D
  · exact this
  · exact this
  · simpa only [Dir.wt, mul_add] using this

lemma boost_injective : Function.Injective (boost q : Jet k S d w → _) :=
  fun _ _ he ↦ ext fun _ _ ↦ by rw [← cf_boost_scaled q, he, cf_boost_scaled]

lemma boost_resize {d' : ℕ} {w' : Option ℕ} (z : Jet k S d w) :
    boost q (resize d' w' z) = resize (q*d') (grow q w') (boost q z) := by
  refine ext_box fun i j hp ↦ ?_
  rw [cf_resize hp, cf_boost, cf_boost]
  split_ifs with he
  · rw [cf_resize]
    apply (box_boost q).mp
    rwa [Int.mul_ediv_cancel' he.1, Int.mul_ediv_cancel' he.2]
  · rfl

section Inflate
variable {d' : ℕ}

/-- Multiply exponents by q and thin. -/
def inflate (h : d' ≤ q*d) : Jet k S d →ₐ[k] Jet k S d' :=
  (cut h).comp (boost q)

variable (h : d' ≤ q*d)

lemma inflate_apply (z : Jet k S d) : inflate q h z = cut h (boost q z) := rfl

lemma inflate_full (z : Jet k S d) : inflate q le_rfl z = boost q z :=
  cut_self _

lemma cf_inflate (hp : Box d' none i j) (z : Jet k S d) :
    cf i j (inflate q h z) =
      if (q : ℤ) ∣ i ∧ (q : ℤ) ∣ j then cf (i/q) (j/q) z else 0 := by
  rw [inflate_apply, cf_cut _ hp, cf_boost q z]

lemma Bound.inflate {z : Jet k S d} (hz : z.Bound D m) :
    (inflate q h z).Bound D (q*m) := (hz.boost q).cut h

lemma Bound.inflate0 {z : Jet k S d} (hz : z.Bound D 0) :
    (Jet.inflate q h z).Bound D 0 := by simpa using hz.inflate q h

@[simp] lemma cut_inflate {d'' : ℕ} (h' : d'' ≤ d') (z : Jet k S d) :
    cut h' (inflate q h z) = inflate q (h'.trans h) z := by
  rw [inflate_apply, cut_cut, inflate_apply]

@[simp] lemma inflate_cut {d₀ : ℕ} (h' : d ≤ d₀) (z : Jet k S d₀) :
    inflate q h (cut h' z) = inflate q (h.trans (Nat.mul_le_mul_left _ h')) z := by
  rw [inflate_apply, cut_apply h', boost_resize, cut_apply,
    resize_resize (fun _ _ ↦ Box.thicken h), inflate_apply, cut_apply]

@[simp] lemma inflate_single (c : S → k) :
    inflate q h (single i j c : Jet k S d) = single (q*i) (q*j) c := by
  rw [inflate_apply, boost_single, cut_single]

@[simp] lemma inflate_mono :
    inflate q h (mono i j : Jet k S d) = mono (q*i) (q*j) :=
  inflate_single q h 1

@[simp] lemma inflate_cn (c : S → k) :
    inflate q h (cn c : Jet k S d) = cn c := by
  change inflate q h (single 0 0 c : Jet k S d) = single 0 0 c
  rw [inflate_single, mul_zero]

@[simp] lemma inflate_x :
    inflate q h (x : Jet k S d) = x ^ q := by
  rw [x_pow, x, inflate_mono, mul_one, mul_zero]

@[simp] lemma inflate_e :
    inflate q h (e : Jet k S d) = e ^ q := by
  rw [e_pow, e, inflate_mono, mul_one, mul_neg, mul_one]

@[simp] lemma inflate_t (a : ℤ) :
    inflate q h (t a : Jet k S d) = t (q*a) := by
  rw [t, inflate_mono, mul_zero, t]

end Inflate

section Band
variable {d' b b' : ℕ}

/-- Multiply exponents by q and crop the band. -/
def bandInflate (hd : d' ≤ q*d) (hb : b' ≤ q*b) :
    Band k S d b →ₐ[k] Band k S d' b' :=
  (trim hb).comp ((cut hd).comp (boost q))

variable (hd : d' ≤ q*d) (hb : b' ≤ q*b)

lemma bandInflate_apply (z : Band k S d b) :
    bandInflate q hd hb z = resize d' (some b') (boost q z) :=
  resize_resize (fun _ _ ↦ Box.widen hb) _

lemma bandInflate_full (z : Band k S d b) :
    bandInflate q le_rfl le_rfl z = boost q z := by
  rw [bandInflate_apply, resize_self]

lemma Bound.bandInflate {z : Band k S d b} (hz : z.Bound D m) :
    (bandInflate q hd hb z).Bound D (q*m) := ((hz.boost q).cut hd).trim hb

lemma bandInflate_paint (z : Jet k S d) :
    bandInflate q hd hb (paint b z) = paint b' (inflate q hd z) := by
  rw [bandInflate_apply, inflate_apply, cut_apply, paint, paint, boost_resize]
  rw [resize_resize (fun _ _ hp ↦ (hp.thicken hd).widen hb),
      resize_resize (fun _ _ ↦ Box.unband)]

@[simp] lemma bandInflate_single (c : S → k) :
    bandInflate q hd hb (single i j c : Band k S d b) = single (q*i) (q*j) c := by
  rw [← paint_single, bandInflate_paint, inflate_single, paint_single]

@[simp] lemma bandInflate_mono :
    bandInflate q hd hb (mono i j : Band k S d b) = mono (q*i) (q*j) :=
  bandInflate_single q hd hb 1

@[simp] lemma bandInflate_cn (c : S → k) :
    bandInflate q hd hb (cn c : Band k S d b) = cn c := by
  change bandInflate q hd hb (single 0 0 c : Band k S d b) = single 0 0 c
  rw [bandInflate_single, mul_zero]

@[simp] lemma bandInflate_x :
    bandInflate q hd hb (x : Band k S d b) = x ^ q := by
  rw [x_pow, x, bandInflate_mono, mul_one, mul_zero]

@[simp] lemma bandInflate_e :
    bandInflate q hd hb (e : Band k S d b) = e ^ q := by
  rw [e_pow, e, bandInflate_mono, mul_one, mul_neg, mul_one]

@[simp] lemma bandInflate_t (a : ℤ) :
    bandInflate q hd hb (t a : Band k S d b) = t (q*a) := by
  rw [t, bandInflate_mono, mul_zero, t]

lemma cf_bandInflate (hp : Box d' (some b') i j) (z : Band k S d b) :
    cf i j (bandInflate q hd hb z) =
      if (q : ℤ) ∣ i ∧ (q : ℤ) ∣ j then cf (i/q) (j/q) z else 0 := by
  rw [bandInflate_apply, cf_resize hp, cf_boost q z]

@[simp] lemma cut_bandInflate {d'' : ℕ} (h : d'' ≤ d') (z : Band k S d b) :
    cut h (bandInflate q hd hb z) = bandInflate q (h.trans hd) hb z := by
  rw [bandInflate_apply, bandInflate_apply, cut_apply,
    resize_resize (fun _ _ ↦ Box.thicken h)]

@[simp] lemma bandInflate_cut {d₀ : ℕ} (h : d ≤ d₀) (z : Band k S d₀ b) :
    bandInflate q hd hb (cut h z) =
      bandInflate q (hd.trans (Nat.mul_le_mul_left _ h)) hb z := by
  rw [bandInflate_apply, bandInflate_apply, cut_apply, boost_resize,
    resize_resize (fun _ _ hp ↦ (hp.thicken hd).widen hb)]

lemma paint_boost (b : ℕ) (z : Jet k S d) :
    paint (q*b) (boost q z) = boost q (paint b z) :=
  (boost_resize q (d' := d) (w' := some b) z).symm

end Band

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
