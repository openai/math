module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Cost
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt

/-!
# API for scales
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open RealAPI

variable [M : World] {u v x y : ★ ℝ} {a : ℝ}

theorem Subpower.cost (hx : Subpower u x) : Cost u 0 x := hx

theorem Cost.subpower (hx : Cost u a x) (ha : a ≤ 0) : Subpower u x := hx.mono ha

variable [Arith M]

theorem Subpower.poly (hx : Subpower u x) : Poly u x := hx.cost.poly

theorem Limited.poly (hx : Limited x) (hu : Huge u) : Poly u x := (hx.subpower hu).poly

theorem Poly.cost (hx : Poly u x) (hu : Huge u) : ∃ a : ℝ, 0 ≤ a ∧ Cost u a x := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, Nat.cast_nonneg _, (cost_pow hu n).of_le hn⟩

theorem Subpower.lt_rat (hx : Subpower u x) (hu : Huge u) {q : ℚ} (hq : 0 < q) :
    x < u ^ (q : ★ ℝ) := hx.cost.lt_rat hu (Rat.cast_pos.mpr hq)

theorem Subpower.lt_rpow (hx : Subpower u x) (hu : Huge u) (hy : 0 < st y) :
    x < u ^ y := hx.cost.lt_rpow hu (limited_of_st_ne_zero hy.ne') hy

protected theorem Subpower.lt (hx : Subpower u x) (hu : Huge u) : x < u := by
  simpa [rpow_one] using hx.lt_rat hu (show (0:ℚ) < 1 from zero_lt_one)

protected theorem Subpower.of_le (hy : Subpower u y) (h : x ≤ y) : Subpower u x :=
  hy.cost.of_le h

protected theorem Poly.of_le (hy : Poly u y) (h : x ≤ y) : Poly u x :=
  let ⟨n,hn⟩ := hy
  ⟨n, h.trans hn⟩

protected theorem Subpower.zero (hu : Huge u) : Subpower u 0 :=
  Limited.zero.subpower hu

protected theorem Subpower.one (hu : Huge u) : Subpower u 1 :=
  Limited.one.subpower hu

protected theorem Subpower.natCast (hu : Huge u) (n : ℕ) : Subpower u n :=
  (Limited.natCast n).subpower hu

protected theorem Subpower.intCast (hu : Huge u) (n : ℤ) : Subpower u n :=
  (Limited.intCast n).subpower hu

protected theorem Subpower.ratCast (hu : Huge u) (q : ℚ) : Subpower u q :=
  (Limited.ratCast q).subpower hu

protected theorem Subpower.ofNat (hu : Huge u) (n : ℕ) [n.AtLeastTwo] : Subpower u (ofNat(n)) :=
  (Limited.ofNat n).subpower hu

protected theorem Subpower.max (hx : Subpower u x) (hy : Subpower u y) : Subpower u (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

protected theorem Subpower.add (hx : Subpower u x) (hy : Subpower u y)
    (hu : Huge u) : Subpower u (x + y) := by
  simpa [Subpower] using hx.cost.add_max hy.cost hu

protected theorem Subpower.mul (hx : Subpower u x) (hy : Subpower u y)
    (hx' : 0 ≤ x)
    (hu : Huge u) : Subpower u (x * y) := by
  simpa [Subpower] using hx.cost.mul hy.cost hx' hu

protected theorem Subpower.mul' (hx : Subpower u x) (hy : Subpower u y)
    (hy' : 0 ≤ y)
    (hu : Huge u) : Subpower u (x * y) := by
  simpa [Subpower] using hx.cost.mul' hy.cost hy' hu

protected theorem Subpower.pow (hx : Subpower u x)
    (hx' : 0 ≤ x) (n : ℕ)
    (hu : Huge u) : Subpower u (x ^ n) := by
  simpa [Subpower] using hx.cost.pow hx' n hu

protected theorem Subpower.sqrt (hx : Subpower u x)
    (hu : Huge u) : Subpower u (sSqrt x) := by
  simpa [Subpower] using hx.cost.sqrt hu

protected theorem Subpower.rpow (hx : Subpower u x)
    (hy : Limited y) (hx' : 0 ≤ x) (hy' : 0 ≤ y)
    (hu : Huge u) : Subpower u (x ^ y) := by
  simpa [Subpower] using hx.cost.rpow hy hx' hy' hu

protected theorem Subpower.sum {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Subpower u (f i)) (hu : Huge u) : Subpower u (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Subpower u) (fun _ _ hx hy => hx.add hy hu) (.zero hu) h

protected theorem Subpower.prod {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Subpower u (f i)) (h' : ∀ i ∈ s, 0 ≤ f i)
    (hu : Huge u) : Subpower u (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Subpower.one hu
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h h'
    rw [Finset.prod_insert hi]
    exact h.1.mul (ih h.2 h'.2) h'.1 hu

protected theorem Poly.zero (hu : Huge u) : Poly u 0 :=
  Limited.zero.poly hu

protected theorem Poly.one (hu : Huge u) : Poly u 1 :=
  Limited.one.poly hu

protected theorem Poly.natCast (hu : Huge u) (n : ℕ) : Poly u n :=
  (Limited.natCast n).poly hu

protected theorem Poly.intCast (hu : Huge u) (n : ℤ) : Poly u n :=
  (Limited.intCast n).poly hu

protected theorem Poly.ratCast (hu : Huge u) (q : ℚ) : Poly u q :=
  (Limited.ratCast q).poly hu

protected theorem Poly.ofNat (hu : Huge u) (n : ℕ) [n.AtLeastTwo] : Poly u (ofNat(n)) :=
  (Limited.ofNat n).poly hu

protected theorem Poly.max (hx : Poly u x) (hy : Poly u y) : Poly u (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

protected theorem Poly.add (hx : Poly u x) (hy : Poly u y)
    (hu : Huge u) : Poly u (x + y) := by
  obtain ⟨a, -, ha⟩ := hx.cost hu
  obtain ⟨b, -, hb⟩ := hy.cost hu
  exact (ha.add_max hb hu).poly

protected theorem Poly.mul (hx : Poly u x) (hy : Poly u y)
    (hx' : 0 ≤ x)
    (hu : Huge u) : Poly u (x * y) := by
  obtain ⟨a, -, ha⟩ := hx.cost hu
  obtain ⟨b, -, hb⟩ := hy.cost hu
  exact (ha.mul hb hx' hu).poly

protected theorem Poly.mul' (hx : Poly u x) (hy : Poly u y)
    (hy' : 0 ≤ y)
    (hu : Huge u) : Poly u (x * y) := by
  obtain ⟨a, -, ha⟩ := hx.cost hu
  obtain ⟨b, -, hb⟩ := hy.cost hu
  exact (ha.mul' hb hy' hu).poly

protected theorem Poly.pow (hx : Poly u x)
    (hx' : 0 ≤ x) (n : ℕ)
    (hu : Huge u) : Poly u (x ^ n) := by
  obtain ⟨a, -, ha⟩ := hx.cost hu
  exact (ha.pow hx' n hu).poly

protected theorem Poly.sqrt (hx : Poly u x)
    (hu : Huge u) : Poly u (sSqrt x) := by
  obtain ⟨a, -, ha⟩ := hx.cost hu
  exact (ha.sqrt hu).poly

protected theorem Poly.rpow (hx : Poly u x)
    (hy : Limited y) (hx' : 0 ≤ x) (hy' : 0 ≤ y)
    (hu : Huge u) : Poly u (x ^ y) := by
  obtain ⟨a, -, ha⟩ := hx.cost hu
  exact (ha.rpow hy hx' hy' hu).poly

protected theorem Poly.sum {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Poly u (f i)) (hu : Huge u) : Poly u (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Poly u) (fun _ _ hx hy => hx.add hy hu) (.zero hu) h

protected theorem Poly.prod {ι : Type*} {s : Finset ι} {f : ι → ★ ℝ}
    (h : ∀ i ∈ s, Poly u (f i)) (h' : ∀ i ∈ s, 0 ≤ f i)
    (hu : Huge u) : Poly u (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.one hu
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h h'
    rw [Finset.prod_insert hi]
    exact h.1.mul (ih h.2 h'.2) h'.1 hu

protected theorem Subpower.trans (hx : Subpower v x) (hv : Poly u v) (hv' : 0 ≤ v)
    (hu : Huge u) : Subpower u x := by
  obtain ⟨a, -, ha⟩ := hv.cost hu
  simpa [Subpower] using hx.cost.trans ha le_rfl hv' hu

protected theorem Poly.self : Poly u u :=
  ⟨1, by simp⟩

theorem Poly.trans_subpower (hx : Poly v x) (hv : Subpower u v) (hv' : 0 ≤ v)
    (hu : Huge u) : Subpower u x :=
  let ⟨n, hn⟩ := hx
  (hv.pow hv' n hu).of_le hn

protected theorem Poly.trans (hx : Poly v x) (hv : Poly u v) (hv' : 0 ≤ v)
    (hu : Huge u) : Poly u x :=
  let ⟨n, hn⟩ := hx
  (hv.pow hv' n hu).of_le hn

theorem poly_iff_not_subpower (hu : Huge u) (hv : Huge v) :
    Poly u v ↔ ¬ Subpower v u := by
  refine ⟨fun h h' => (h'.trans h hv.nonneg hu).lt hu |>.false, ?_⟩
  intro h
  unfold Subpower Cost at h
  push Not at h
  obtain ⟨q,hq,h⟩ := h
  have hq' : (0:★ ℝ) < q := Rat.cast_pos.mpr (Rat.cast_pos.mp hq)
  refine (Poly.self.rpow (Limited.ratCast q⁻¹) hu.nonneg ?_ hu).of_le ?_
  · simpa using hq'.le
  · rw [Rat.cast_inv]
    have := rpow_le_rpow (rpow_nonneg hv.nonneg _) h.le (inv_nonneg.mpr hq'.le)
    rwa [← rpow_mul hv.nonneg, mul_inv_cancel₀ hq'.ne', rpow_one] at this

theorem Poly.limited_log (hx : Poly u x) (hx' : 1 ≤ x) (hu : Huge u) :
    Limited (sLog x / sLog u) := by
  obtain ⟨n, hn⟩ := hx
  refine (Limited.natCast n).of_le (div_nonneg ?_ hu.log.nonneg) ?_
  · simpa [log_one] using log_le_log zero_lt_one hx'
  · rw [div_le_iff₀ hu.log.pos, ← log_rpow hu.pos, rpow_natCast]
    exact log_le_log (zero_lt_one.trans_le hx') hn

theorem poly_iff_log (hu : Huge u) (hx : 1 ≤ x) :
    Poly u x ↔ Limited (sLog x / sLog u) :=
  ⟨fun h => h.limited_log hx hu,
    fun l => ((cost_iff_log hu (zero_lt_one.trans_le hx) l).mpr le_rfl).poly⟩

theorem subpower_iff_log (hu : Huge u) (hx : 1 ≤ x) :
    Subpower u x ↔ Tiny (sLog x / sLog u) := by
  constructor
  · intro h
    have l := h.poly.limited_log hx hu
    rw [← l.st_zero_iff]
    exact le_antisymm ((cost_iff_log hu (zero_lt_one.trans_le hx) l).mp h.cost)
      (st_nonneg (div_nonneg (by simpa [log_one] using log_le_log zero_lt_one hx) hu.log.nonneg))
  · intro h
    exact (cost_iff_log hu (zero_lt_one.trans_le hx) h.limited).mpr h.st_zero.le

theorem Huge.subpower_log (hu : Huge u) : Subpower u (sLog u) :=
  (subpower_iff_log hu hu.log.one_le).mpr hu.log.log_div_tiny

theorem Poly.subpower_log (hx : Poly u x) (hx' : 0 < x) (hu : Huge u) : Subpower u (sLog x) := by
  obtain ⟨n, hn⟩ := hx
  refine ((Subpower.natCast hu n).mul hu.subpower_log (Nat.cast_nonneg _) hu).of_le ?_
  rw [← log_rpow hu.pos, rpow_natCast]
  exact log_le_log hx' hn

theorem subpower_iff_pow (hu : Huge u) (hx : 0 ≤ x) :
    Subpower u x ↔ ∀ n : ℕ, x ^ n ≤ u := by
  refine ⟨fun h n => ((h.pow hx n hu).lt hu).le, ?_⟩
  intro h q hq
  obtain ⟨n,hn⟩ := exists_nat_gt ((1:ℚ) / q)
  have hqn : (1:ℚ) < n * q := (div_lt_iff₀ (Rat.cast_pos.mp hq)).mp hn
  by_contra! hlt
  have he := (pow_le_pow_left₀ (rpow_nonneg hu.nonneg _) hlt.le n).trans (h n)
  rw [← rpow_natCast, ← rpow_mul hu.nonneg, mul_comm] at he
  have hqn' : (1:★ ℝ) < (n:★ ℝ) * (q:★ ℝ) := by exact_mod_cast hqn
  exact he.not_gt (by simpa [rpow_one] using rpow_lt_rpow_of_exponent_lt hu.one_lt hqn')

theorem Cost.exists_exponent (hx : Cost u (st y) x) (hy : Limited y) (hu : Huge u) :
    ∃ z, Limited z ∧ st z = st y ∧ x ≤ u ^ z := by
  rcases le_total x (u ^ y) with h | h
  · exact ⟨y, hy, rfl, h⟩
  let z := sLog x / sLog u
  have hx' : 0 < x := (rpow_pos_of_pos hu.pos y).trans_le h
  have hyz : y ≤ z := by
    unfold z
    rw [ le_div_iff₀ hu.log.pos, ← log_rpow hu.pos]
    exact log_le_log (rpow_pos_of_pos hu.pos y) h
  have hz : Limited z := by
    obtain ⟨q,hq⟩ := exists_rat_gt (st y)
    refine hy.between (Limited.ratCast q) hyz ((div_le_iff₀ hu.log.pos).mpr ?_)
    rw [← log_rpow hu.pos]
    exact log_le_log hx' (hx _ hq)
  refine ⟨z, hz,
    le_antisymm ((cost_iff_log hu hx' hz).mp hx) (hy.st_mono hz hyz), ?_⟩
  unfold z
  rw [rpow_def_of_pos hu.pos, mul_div_cancel₀ _ hu.log.ne_zero, exp_log hx']

theorem Tiny.subpower_rpow (hx : Tiny x) (hu : Huge u) : Subpower u (u ^ x) := by
  simpa [Subpower, hx.st_zero] using hx.limited.cost_rpow hu

theorem subpower_iff_tiny (hu : Huge u) : Subpower u x ↔ ∃ y, Tiny y ∧ x ≤ u ^ y := by
  constructor
  · intro h
    have h' : Cost u (st 0) x := by rwa [st_zero]
    obtain ⟨z,hz,hz',hle⟩ := h'.exists_exponent .zero hu
    exact ⟨z,hz.st_zero_iff.mp (hz'.trans st_zero),hle⟩
  · rintro ⟨y,hy,hle⟩
    exact (hy.subpower_rpow hu).of_le hle

theorem Subpower.tiny_div (hx : Subpower u x) (hx' : 0 ≤ x) (hu : Huge u) : Tiny (x / u) := by
  have e : u⁻¹ = u ^ (-(1:★ ℝ)) := by rw [rpow_neg hu.nonneg, rpow_one]
  rw [div_eq_mul_inv, e]
  exact (hx.cost.mul (Limited.one.neg.cost_rpow hu) hx' hu).tiny
    (by simp) (mul_nonneg hx' (rpow_nonneg hu.nonneg _)) hu

theorem cost_iff_exponent (hu : Huge u) :
    Cost u a x ↔ ∃ z, Limited z ∧ st z = a ∧ x ≤ u ^ z := by
  constructor
  · obtain ⟨y,hy,rfl⟩ := exists_st a
    exact fun h => h.exists_exponent hy hu
  · rintro ⟨z,hz,rfl,h⟩
    exact (hz.cost_rpow hu).of_le h

/--
Given two countable families of magnitudes where each one on the left is
subpower wrt each scale on the right, interpolate another scale.
Either family can be empty. The left magnitudes needn't themselves be huge.
-/
theorem interpolate_subpower {ι κ : Type*} [Countable ι] [Countable κ]
    {l : ι → ★ ℝ} {r : κ → ★ ℝ}
    (h : ∀ i j, Subpower (r j) (l i)) (hr : ∀ j, Huge (r j)) :
    ∃ w, Huge w ∧ (∀ i, Subpower w (l i)) ∧ (∀ j, Subpower (r j) w) := by
  let f (i : ι) := max (l i) 0
  let p : ℕ ⊕ (ι × ℕ) → ★ ℝ := Sum.elim (fun n => n) (fun (i,n) => f i ^ n)
  let s : κ × {q : ℚ // 0 < q} → ★ ℝ := fun (j,q) => r j ^ (q.val : ★ ℝ)
  have hf (i : ι) : 0 ≤ f i := le_max_right ..

  have hps (a b) : p a < s b := by
    rcases b with ⟨j,q⟩
    have hj := hr j
    suffices hh : Subpower (r j) (p a) from hh.lt_rat hj q.property
    rcases a with n | ⟨i,n⟩
    · exact .natCast hj n
    · exact ((h i j).max (.zero hj)).pow (hf i) n hj
  obtain ⟨w,hp,hs⟩ := interpolate_countable hps
  have hw : Huge w := fun n => hp (.inl n)
  refine ⟨w, hw, ?_, fun j q hq => (hs (j, ⟨q,Rat.cast_pos.mp hq⟩)).le⟩
  intro i
  have hi := (subpower_iff_pow hw (hf i)).mpr (fun n => (hp (.inr (i,n))).le)
  exact hi.of_le (le_max_left ..)

theorem Subpower.interpolate (hx : Subpower u x) (hu : Huge u) :
    ∃ v, Huge v ∧ Subpower v x ∧ Subpower u v :=
  let ⟨v,hv,h,g⟩ := interpolate_subpower (l := fun _ : Unit => x) (r := fun _ : Unit => u)
    (fun _ _ => hx) (fun _ => hu)
  ⟨v,hv,h (),g ()⟩

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
