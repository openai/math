module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity

/-!
FP approximation at any given precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

/-- Unit of absolute error at precision `n` (in bits). -/
def ulp (n : ℕ) : ℝ := (2 ^ n)⁻¹

lemma ulp_pos (n : ℕ) : 0 < ulp n := by unfold ulp; positivity

@[simp] lemma ulp_zero : ulp 0 = 1 := by simp [ulp]

lemma antitone_ulp : Antitone ulp := by
  intro a b hab
  unfold ulp
  gcongr
  norm_num

lemma ulp_le_one (n : ℕ) : ulp n ≤ 1 :=
  (antitone_ulp (Nat.zero_le n)).trans_eq ulp_zero

lemma ulp_add (a b : ℕ) : ulp (a + b) = ulp a * ulp b := by
  simp [ulp, pow_add, mul_comm]

lemma ulp_succ (n : ℕ) : ulp (n+1) = ulp n / 2 := by
  rw [ulp_add]
  simp [ulp, div_eq_mul_inv]

lemma ulp_split (n : ℕ) : ulp (n+1) + ulp (n+1) = ulp n := by rw [ulp_succ]; ring

lemma pay_bits (a n : ℕ) : (2 : ℝ)^a * ulp (n+a) = ulp n := by
  rw [ulp_add, mul_left_comm]
  simp [ulp]

lemma exists_ulp_lt {r : ℝ} (hr : 0 < r) : ∃ n, ulp n < r := by
  simp_rw [ulp, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (by norm_num)

variable {α β K L : Type} [Code α] [Code β] [Code K] [Field K] [NormedField L]

@[fun_prop] lemma FE.errorUnit {b : α → ℕ} (hb : F b) : FR (fun x => ulp (b x)) := by
  unfold ulp
  with_reducible_and_instances fun_prop

/-- FP approximation in `L` via the coded exact field `K`. Especially:
* `AR`: real via rationals.
* `AC`: complex via Gaussian rationals.

Input encoding `Code α` as for `F`. Requested precision is additional **unary**
input; *one* FP function on the joint inputs returns approximations to absolute
error at most `2⁻ⁿ` on *all* inputs, no promise on conditioning.
-/
@[fun_prop]
def AF (ι : K →+* L) (f : α → L) : Prop :=
  ∃ g : α × ℕ → K, F g ∧ ∀ x n, ‖ι (g (x, n)) - f x‖ ≤ ulp n

scoped notation "AR" => AF (Rat.castHom ℝ)
scoped notation "AC" => AF embed

variable {ι : K →+* L} {f g : α → L}

@[fun_prop] lemma FE.af (hf : FE ι f) : AF ι f := by
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨_, hg.comp .first, fun x n => by simpa [e] using (ulp_pos n).le⟩

namespace AF

lemma congr (hf : AF ι f) (h : ∀ x, f x = g x) : AF ι g := funext h ▸ hf

@[fun_prop] lemma comp {u : β → α} (hf : AF ι f) (hu : F u) :
    AF ι (fun x => f (u x)) := by
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨_, hg.comp ((hu.comp .first).pair .second), fun x => e (u x)⟩

/-- Get a fast approximator in `FE` style instead of `F` style. -/
lemma approx (hf : AF ι f) :
    ∃ g : α × ℕ → L, FE ι g ∧ ∀ x n, ‖g (x, n) - f x‖ ≤ ulp n := by
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨_, ⟨_, hg, fun _ => rfl⟩, e⟩

lemma of_approx {g : α × ℕ → L} (hg : FE ι g)
    (h : ∀ x n, ‖g (x, n) - f x‖ ≤ ulp n) : AF ι f := by
  obtain ⟨_, hg, e⟩ := hg
  exact ⟨_, hg, fun x n => by rw [e]; exact h x n⟩

/-- To compute a function, it's enough to approximate it in this same calculus
(`AF`, not necessarily `FE`). -/
lemma limit {g : α × ℕ → L} (hg : AF ι g)
    (h : ∀ x n, ‖g (x, n) - f x‖ ≤ ulp n) : AF ι f := by
  obtain ⟨g', hg', e⟩ := hg.approx
  apply of_approx (g := fun x => g' ((x.1, x.2+1), x.2+1))
  · with_reducible_and_instances fun_prop
  · intro x n
    exact (norm_sub_le_norm_sub_add_norm_sub _ (g (x, n+1)) _).trans
      ((add_le_add (e _ _) (h _ _)).trans_eq (ulp_split n))

@[fun_prop] lemma ite {p : α → Prop} [d : DecidablePred p] (hp : F p)
    (hf : AF ι f) (hg : AF ι g) :
    AF ι (fun x => @_root_.ite _ (p x) (d x) (f x) (g x)) := by
  obtain ⟨u, hu, eu⟩ := hf.approx
  obtain ⟨v, hv, ev⟩ := hg.approx
  apply of_approx (g := fun x => if p x.1 then u x else v x)
  · with_reducible_and_instances fun_prop
  · intro x n
    split <;> [exact eu x n; exact ev x n]

end AF

/-- Effective bound on the number of bits before the radix point. -/
class Budgeted (ι : K →+* L) : Prop where
  bound : ∃ b : K → ℕ, F b ∧ ∀ x, ‖ι x‖ ≤ 2 ^ b x

lemma abs_le_two_pow_bits_num (q : ℚ) : |(q:ℝ)| ≤ 2 ^ bits q.num := by
  exact_mod_cast (lt_two_pow_bits_num q).le

instance : Budgeted (Rat.castHom ℝ) where
  bound := ⟨_, F.ident.num.bitsZ, abs_le_two_pow_bits_num⟩

instance : Budgeted embed where
  bound := by
    refine ⟨fun z => max (bits z.re.num) (bits z.im.num) + 1, ?_, fun z => ?_⟩
    · with_reducible_and_instances fun_prop
    · apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [embed_re, embed_im, pow_succ, mul_two]
      refine (add_le_add (abs_le_two_pow_bits_num _) (abs_le_two_pow_bits_num _)).trans ?_
      gcongr <;> simp

lemma FE.size [Budgeted ι] (hf : FE ι f) :
    ∃ b : α → ℕ, F b ∧ ∀ x, ‖f x‖ ≤ 2 ^ b x := by
  obtain ⟨g, hg, e⟩ := hf
  obtain ⟨b, hb, h⟩ := Budgeted.bound (ι := ι)
  exact ⟨_, hb.comp hg, fun x => by rw [← e]; exact h _⟩

lemma grow_bit {x y : L} {b n : ℕ} (hx : ‖x‖ ≤ 2 ^ b) (hy : ‖y - x‖ ≤ ulp n) :
    ‖y‖ ≤ 2 ^ (b+1) := by
  calc
    ‖y‖ ≤ ‖y-x‖ + ‖x‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + 2^b := add_le_add (hy.trans (ulp_le_one _)) hx
    _ ≤ _ := by rw [pow_succ, mul_two]; gcongr; exact one_le_pow₀ (by norm_num)

namespace AF

/-- FP approximation implies the existence of an FP-computable unary number
bounding the log₂ magnitude. -/
lemma size [Budgeted ι] (hf : AF ι f) :
    ∃ b : α → ℕ, F b ∧ ∀ x, ‖f x‖ ≤ 2 ^ b x := by
  obtain ⟨_, hu, e⟩ := hf.approx
  obtain ⟨_, hb, h⟩ := hu.size
  exact ⟨_, (hb.comp (F.ident.pair (.const 0))).succ, fun x =>
    grow_bit (h _) ((norm_sub_rev ..).trans_le (e x 0))⟩

@[fun_prop] lemma zero : AF ι (fun _ : α => 0) := FE.zero.af
@[fun_prop] lemma one : AF ι (fun _ : α => 1) := FE.one.af
@[fun_prop] lemma ofNat (n : ℕ) [n.AtLeastTwo] : AF ι (fun _ : α => ofNat(n)) :=
  (FE.ofNat n).af

@[fun_prop] lemma const_I : AC (fun _ : α => Complex.I) := FE.const_I.af

@[fun_prop] lemma natCast [Sums K] {g : α → ℕ} (hg : F g) :
    AF ι (fun x => (g x : L)) := (FE.natCast hg).af

@[fun_prop] lemma embedC {g : α → Gauss} (hg : F g) :
    AC (fun x => embed (g x)) := hg.embedC.af

@[fun_prop] lemma intCastR {g : α → ℤ} (hg : F g) :
    AR (fun x => g x) := hg.intCastR.af

@[fun_prop] lemma intCastC {g : α → ℤ} (hg : F g) :
    AC (fun x => g x) := hg.intCastC.af

@[fun_prop] lemma ratCastR {g : α → ℚ} (hg : F g) :
    AR (fun x => g x) := hg.ratCastR.af

@[fun_prop] lemma ratCastC {g : α → ℚ} (hg : F g) :
    AC (fun x => g x) := hg.ratCastC.af

@[fun_prop] lemma errorUnit {b : α → ℕ} (hb : F b) :
    AR (fun x => ulp (b x)) := (FE.errorUnit hb).af

@[fun_prop] lemma neg [Products K] (hf : AF ι f) : AF ι (fun x => -f x) := by
  obtain ⟨_, hu, e⟩ := hf.approx
  exact of_approx hu.neg (fun x n => by rw [← neg_sub', norm_neg]; exact e x n)

@[fun_prop] lemma sum_range [Sums K] {d : α → ℕ} {g : α → ℕ → L}
    (hd : F d) (hg : AF ι (fun x : α × ℕ => g x.1 x.2)) :
    AF ι (fun x => ∑ i ∈ Finset.range (d x), g x i) := by
  obtain ⟨u, hu, e⟩ := hg.approx
  apply of_approx
    (g := fun x => ∑ i ∈ Finset.range (d x.1), u ((x.1, i), x.2 + d x.1))
  · with_reducible_and_instances fun_prop
  · intro x n
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le_of_le _ fun i _ => e (x, i) (n + d x)).trans
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := d x)).le)
      (ulp_pos _).le).trans_eq (pay_bits (d x) n)

@[fun_prop] lemma add [Sums K] (hf : AF ι f) (hg : AF ι g) :
    AF ι (fun x => f x + g x) := by
  apply congr (f := fun x => ∑ i ∈ Finset.range 2, if i = 0 then f x else g x)
  · with_reducible_and_instances fun_prop
  · simp [Finset.sum_range_succ]

@[fun_prop] lemma sub [Sums K] [Products K] (hf : AF ι f) (hg : AF ι g) :
    AF ι (fun x => f x - g x) :=
  (hf.add hg.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

@[fun_prop] lemma sum_map [Sums K] {s : α → List β} {g : α → β → L}
    (hs : F s) (hg : AF ι (fun x : α × β => g x.1 x.2)) :
    AF ι (fun x => ((s x).map (g x)).sum) := by
  apply congr
    (f := fun x => ∑ i ∈ Finset.range (s x).length, g x ((s x)[i]?.getD (defaultOf β)))
  · with_reducible_and_instances fun_prop
  · intro x
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have : i < (s x).length := by simpa using hi'
      simp [this]

/-- If a local constant is to be used in a nested expression with `fun_prop`,
consider `have hc' := hc.asConst` so any input type works. -/
lemma asConst {c : L} (hc : AF ι (fun _ : α => c)) (γ : Type) [Code γ] :
    AF ι (fun _ : γ => c) := hc.comp (.const (defaultOf α))

open Finset in
/-- Bit budget for products. -/
lemma prod_error {I : Type*} (s : Finset I) {f g : I → L} {b m : ℕ}
    (hb : ∀ i ∈ s, ‖g i‖ ≤ 2 ^ b) (h : ∀ i ∈ s, ‖f i - g i‖ ≤ ulp m) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ 2 ^ ((b+2) * s.card) * ulp m := by
  classical
  have hm := (ulp_pos m).le
  induction s using Finset.induction with
  | empty => simpa
  | @insert a s ha ih =>
    simp only [forall_mem_insert] at hb h
    have hprod : ‖∏ i ∈ s, g i‖ ≤ 2 ^ ((b+2) * s.card) := by
      rw [norm_prod, pow_mul, ← prod_const]
      exact prod_le_prod₀ (by intros; positivity)
        (fun i hi => (hb.2 i hi).trans (by gcongr <;> simp))
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f a * ∏ i ∈ s, g i) _).trans
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
    apply (add_le_add
      (mul_le_mul (grow_bit hb.1 h.1) (ih hb.2 h.2) (norm_nonneg _) (by positivity))
      (mul_le_mul h.1 hprod (norm_nonneg _) hm)).trans
    calc
      _ = (2^(b+1) + 1) * (2^((b+2)*s.card) * ulp m) := by ring
      _ ≤ (2^(b+1) + 2^(b+1)) * (2^((b+2)*s.card) * ulp m) := by
        gcongr
        exact one_le_pow₀ (by norm_num)
      _ = _ := by ring

lemma sizeThrough [Budgeted ι] {g : α → ℕ → L} {d : α → ℕ}
    (hg : AF ι (fun x : α × ℕ => g x.1 x.2)) (hd : F d) :
    ∃ b : α → ℕ, F b ∧ ∀ x, ∀ i < d x, ‖g x i‖ ≤ 2 ^ b x := by
  obtain ⟨b, hb, h⟩ := hg.size
  refine ⟨fun x => ∑ i ∈ Finset.range (d x), b (x, i), ?_, fun x i hi => (h (x, i)).trans ?_⟩
  · with_reducible_and_instances fun_prop
  · exact pow_le_pow_right₀ (by norm_num)
      (Finset.single_le_sum (f := fun j => b (x, j)) (by intros; omega) (Finset.mem_range.mpr hi))

section
variable [Budgeted ι] [Products K]

@[fun_prop] lemma prod_range {d : α → ℕ} {g : α → ℕ → L}
    (hd : F d) (hg : AF ι (fun x : α × ℕ => g x.1 x.2)) :
    AF ι (fun x => ∏ i ∈ Finset.range (d x), g x i) := by
  obtain ⟨b, hb, h⟩ := hg.sizeThrough hd
  obtain ⟨u, hu, e⟩ := hg.approx
  apply of_approx (g := fun x =>
    ∏ i ∈ Finset.range (d x.1), u ((x.1, i), x.2 + (b x.1+2) * d x.1))
  · with_reducible_and_instances fun_prop
  · intro x n
    refine (prod_error _ (fun i hi => h x i (Finset.mem_range.mp hi))
      (fun i _ => e (x, i) _)).trans_eq ?_
    rw [Finset.card_range, pay_bits]

@[fun_prop] lemma mul (hf : AF ι f) (hg : AF ι g) :
    AF ι (fun x => f x * g x) := by
  apply congr (f := fun x => ∏ i ∈ Finset.range 2, if i = 0 then f x else g x)
  · with_reducible_and_instances fun_prop
  · simp [Finset.prod_range_succ]

@[fun_prop] lemma pow {n : α → ℕ} (hf : AF ι f) (hn : F n) :
    AF ι (fun x => f x ^ n x) :=
  (prod_range (g := fun x _ => f x) hn (hf.comp .first)).congr (by simp)

@[fun_prop] lemma div (hf : AF ι f) (hg : AF ι (fun x => (g x)⁻¹)) :
    AF ι (fun x => f x / g x) := (hf.mul hg).congr (by simp [div_eq_mul_inv])

end

@[fun_prop] lemma invExact [Inverses K] (hf : FE ι f) :
    AF ι (fun x => (f x)⁻¹) := hf.inv.af

/-! ## Real/complex -/

@[fun_prop] lemma ofReal {f : α → ℝ} (hf : AR f) : AC (fun x => (f x : ℂ)) := by
  obtain ⟨_, hu, e⟩ := hf.approx
  exact of_approx hu.ofReal (fun x n => by rw [← Complex.ofReal_sub, Complex.norm_real]; exact e x n)

@[fun_prop] lemma mk {f g : α → ℝ} (hf : AR f) (hg : AR g) :
    AC (fun x => ⟨f x, g x⟩) :=
  (hf.ofReal.add (hg.ofReal.mul const_I)).congr (by intro; apply Complex.ext <;> simp)

@[fun_prop] lemma smul {f : α → ℝ} {g : α → ℂ} (hf : AR f) (hg : AC g) :
    AC (fun x => f x • g x) := (hf.ofReal.mul hg).congr (by simp [Complex.real_smul])

section
variable {z : α → ℂ}

@[fun_prop] lemma re (hz : AC z) : AR (fun x => (z x).re) := by
  obtain ⟨_, hu, e⟩ := hz.approx
  exact of_approx hu.re (fun x n => (Complex.abs_re_le_norm _).trans (e x n))

@[fun_prop] lemma im (hz : AC z) : AR (fun x => (z x).im) := by
  obtain ⟨_, hu, e⟩ := hz.approx
  exact of_approx hu.im (fun x n => (Complex.abs_im_le_norm _).trans (e x n))

@[fun_prop] lemma starC (hz : AC z) : AC (fun x => star (z x)) :=
  hz.re.mk hz.im.neg

open scoped ComplexConjugate in
@[fun_prop] lemma conjC (hz : AC z) : AC (fun x => conj (z x)) := hz.starC

@[fun_prop] lemma normSq (hz : AC z) : AR (fun x => Complex.normSq (z x)) := by
  simp_rw [Complex.normSq_apply]
  with_reducible_and_instances fun_prop

end

section
variable {f g : α → ℝ}

@[fun_prop] lemma absR (hf : AR f) : AR (fun x => |f x|) := by
  obtain ⟨_, hu, e⟩ := hf.approx
  exact of_approx hu.absR (fun x n => (abs_abs_sub_abs_le_abs_sub _ _).trans (e x n))

@[fun_prop] lemma normR (hf : AR f) : AR (fun x => ‖f x‖) := hf.absR

@[fun_prop] lemma minR (hf : AR f) (hg : AR g) : AR (fun x => min (f x) (g x)) := by
  obtain ⟨_, hu, eu⟩ := hf.approx
  obtain ⟨_, hv, ev⟩ := hg.approx
  exact of_approx (hu.minR hv) (fun x n =>
    (abs_min_sub_min_le_max ..).trans (max_le (eu x n) (ev x n)))

@[fun_prop] lemma maxR (hf : AR f) (hg : AR g) : AR (fun x => max (f x) (g x)) := by
  obtain ⟨_, hu, eu⟩ := hf.approx
  obtain ⟨_, hv, ev⟩ := hg.approx
  exact of_approx (hu.maxR hv) (fun x n =>
    (abs_max_sub_max_le_max ..).trans (max_le (eu x n) (ev x n)))

end

end AF

/-- Maximum from zero through `n` inclusive. -/
def maxThrough (n : ℕ) (f : ℕ → ℝ) :=
  (Finset.range (n+1)).sup' (by exact ⟨0, by simp⟩) f

lemma le_maxThrough {i n : ℕ} (f : ℕ → ℝ) (hi : i ≤ n) : f i ≤ maxThrough n f :=
  Finset.le_sup' f (by simpa using Nat.lt_succ_iff.mpr hi)

lemma maxThrough_le {n : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ i ≤ n, f i ≤ a) : maxThrough n f ≤ a :=
  (Finset.sup'_le_iff ..).mpr (fun i hi => h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

section
variable {d : α → ℕ} {f : α → ℕ → ℝ}

@[fun_prop] lemma FE.maxThroughR (hd : F d)
    (hf : FR (fun x : α × ℕ => f x.1 x.2)) :
    FR (fun x => maxThrough (d x) (f x)) := by
  let p (x : α) (i : ℕ) := AllLt (d x+1) fun j => f x j ≤ f x i
  let k (x : α) := seek 0 (List.range (d x+1)) (p x)
  have hk : F k := by unfold k p; with_reducible_and_instances fun_prop
  apply (hf.comp (F.ident.pair hk)).congr
  intro x
  have h : ∃ i ∈ List.range (d x+1), p x i := by
    obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (d x+1))
      ⟨0, by simp⟩ (f x)
    exact ⟨i, by simpa using hi,
      fun j hj => (le_maxThrough (f x) (Nat.lt_succ_iff.mp hj)).trans_eq e⟩
  obtain ⟨hi, hp⟩ := seek_spec 0 h
  exact le_antisymm (le_maxThrough _ (Nat.lt_succ_iff.mp (List.mem_range.mp hi)))
    (maxThrough_le (fun i hi => hp i (Nat.lt_succ_iff.mpr hi)))

@[fun_prop] lemma AF.maxThroughR (hd : F d)
    (hf : AR (fun x : α × ℕ => f x.1 x.2)) :
    AR (fun x => maxThrough (d x) (f x)) := by
  obtain ⟨g, hg, e⟩ := hf.approx
  apply AF.of_approx (g := fun x => maxThrough (d x.1) fun i => g ((x.1, i), x.2))
  · with_reducible_and_instances fun_prop
  · intro x n
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (maxThrough_le fun i hi =>
      (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (e (x, i) n)).1).trans
        (add_le_add le_rfl (le_maxThrough _ hi))),
      sub_le_iff_le_add.mpr (maxThrough_le fun i hi =>
      (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (e (x, i) n)).2).trans
        (add_le_add le_rfl (le_maxThrough (fun j => g ((x, j), n)) hi)))⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
