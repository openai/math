module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp

/-!
# Recursive reals

Some proofs below are direct adaptations of the
[finite-precision approximation proofs](Basic.lean).
In addition to the error-budget route, we have a cut method convenient
here as there's no quantitative goal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

variable {α β : Type} [Code α] [Code β]

lemma RE.skolemCR {p : α → β → Prop} (hp : RE (fun x : α × β => p x.1 x.2))
    (h : ∀ x, ∃ y, p x y) :
    ∃ f, R f ∧ ∀ x, p x (f x) := by
  classical
  obtain ⟨v,hv,g⟩ := hp
  let q (x : α) (i : ℕ) :=
    v ((x,(enum (β × ℕ) i).1), (enum (β × ℕ) i).2)
  have u (x) : ∃ i, q x i := by
    obtain ⟨y,hy⟩ := h x
    obtain ⟨j,hj⟩ := (g (x,y)).mp hy
    obtain ⟨i,hi⟩ := enum_surjective _ (y,j)
    exact ⟨i,by unfold q; rw [hi]; exact hj⟩
  have r : R (fun x => Nat.find (u x)) :=
    R.find u ((show F (fun x : α × ℕ => q x.1 x.2) by unfold q; fun_prop).r)
  exact ⟨fun x => (enum (β × ℕ) (Nat.find (u x))).1, by fun_prop, fun x =>
    (g (x,_)).mpr ⟨_,Nat.find_spec (u x)⟩⟩

/-- Uniformly recursive reals. -/
@[fun_prop]
def CR (f : α → ℝ) : Prop :=
  ∃ g : α × ℕ → ℚ, R g ∧ ∀ x n, |(g (x,n) : ℝ) - f x| ≤ ulp n

namespace CR

variable {f g : α → ℝ}

lemma congr (hf : CR f) (h : ∀ x, f x = g x) : CR g := funext h ▸ hf

lemma ofAR (hf : AR f) : CR f := by
  obtain ⟨_,hg,h⟩ := hf
  exact ⟨_,hg.r,h⟩

@[fun_prop] lemma comp (hf : CR f) {u : β → α} (hu : R u) :
    CR (fun x => f (u x)) := by
  obtain ⟨g,hg,h⟩ := hf
  exact ⟨fun x => g (u x.1,x.2), by fun_prop, fun x => h (u x)⟩

@[fun_prop] lemma ite {p : α → Prop} [d : DecidablePred p] (hp : R p)
    (hf : CR f) (hg : CR g) :
    CR (fun x => @_root_.ite _ (p x) (d x) (f x) (g x)) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  refine ⟨fun x => if p x.1 then a x else b x, by fun_prop,fun x n => ?_⟩
  dsimp only
  split
  · exact h x n
  · exact k x n

@[fun_prop] lemma zero : CR (fun _ : α => 0) := ofAR AF.zero
@[fun_prop] lemma one : CR (fun _ : α => 1) := ofAR AF.one
@[fun_prop] lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    CR (fun _ : α => ofNat(n)) := ofAR (AF.ofNat n)

@[fun_prop] lemma ratCast {u : α → ℚ} (hu : R u) : CR (fun x => u x) :=
  (ofAR (AF.ratCastR .ident)).comp hu

@[fun_prop] lemma intCast {u : α → ℤ} (hu : R u) : CR (fun x => u x) :=
  (ofAR (AF.intCastR .ident)).comp hu

@[fun_prop] lemma natCast {u : α → ℕ} (hu : R u) : CR (fun x => u x) :=
  (ofAR (AF.natCast .ident)).comp hu

@[fun_prop] lemma errorUnit {u : α → ℕ} (hu : R u) : CR (fun x => ulp (u x)) :=
  (ofAR (AF.errorUnit .ident)).comp hu

@[fun_prop] lemma lt (hf : CR f) (hg : CR g) : RE (fun x => f x < g x) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  apply (show RE (fun x => ∃ n : ℕ, a (x,n) + 2 * (2^n)⁻¹ < b (x,n)) by
    exact RE.ex (R.re (by with_reducible_and_instances fun_prop))).congr
  intro x
  simp only [← Rat.cast_lt (K := ℝ),Rat.cast_add,Rat.cast_mul,Rat.cast_inv,
    Rat.cast_pow,Rat.cast_ofNat, ← ulp.eq_def]
  constructor
  · rintro ⟨n,e⟩
    linarith [(abs_le.mp (h x n)).1,(abs_le.mp (k x n)).2]
  intro e
  obtain ⟨n,hn⟩ := exists_ulp_lt (div_pos (sub_pos.mpr e) (by norm_num : (0:ℝ)<4))
  exact ⟨n,by linarith [abs_le.mp (h x n),abs_le.mp (k x n)]⟩

lemma cuts
    (l : RE (fun x : α × ℚ => x.2 < f x.1))
    (r : RE (fun x : α × ℚ => f x.1 < x.2)) :
    CR f := by
  have p := RE.skolemCR (p := fun x : α × ℕ => fun b : ℚ =>
      b < f x.1 ∧ f x.1 < ↑(b + (2^x.2)⁻¹ : ℚ))
    ((l.comp (g:=fun x : (α × ℕ) × ℚ => (x.1.1,x.2)) (by fun_prop)).and
      (r.comp (g:=fun x : (α × ℕ) × ℚ => (x.1.1,x.2+(2^x.1.2)⁻¹))
        (by with_reducible_and_instances fun_prop)))
  push_cast at p
  simp only [← ulp.eq_def] at p
  obtain ⟨a,ha,h⟩ := p (fun x => by
    obtain ⟨b,u,v⟩ := exists_rat_btwn (sub_lt_self (f x.1) (ulp_pos x.2))
    exact ⟨b,v,sub_lt_iff_lt_add.mp u⟩)
  exact ⟨a,ha,fun x n => by
    rw [abs_le]
    have := h (x,n)
    dsimp only at this ⊢
    constructor <;> linarith [ulp_pos n]⟩

@[fun_prop] lemma neg (hf : CR f) : CR (fun x => -f x) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨fun y => -a y, by with_reducible_and_instances fun_prop,fun x n => ?_⟩
  simpa only [Rat.cast_neg,← neg_sub',abs_neg] using h x n

@[fun_prop] lemma sum_range {d : α → ℕ} {g : α → ℕ → ℝ}
    (hd : R d) (hg : CR (fun x : α × ℕ => g x.1 x.2)) :
    CR (fun x => ∑ i ∈ Finset.range (d x), g x i) := by
  obtain ⟨u,hu,e⟩ := hg
  refine ⟨fun x => ∑ i ∈ Finset.range (d x.1), u ((x.1,i), x.2 + d x.1),
    by with_reducible_and_instances fun_prop, fun x n => ?_⟩
  dsimp only
  rw [Rat.cast_sum, ← Finset.sum_sub_distrib]
  simp only [← Real.norm_eq_abs] at e ⊢
  apply (norm_sum_le_of_le _ fun i _ => e (x,i) (n+d x)).trans
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := d x)).le)
    (ulp_pos _).le).trans_eq (pay_bits (d x) n)

@[fun_prop] lemma add (hf : CR f) (hg : CR g) :
    CR (fun x => f x + g x) := by
  apply congr (f := fun x => ∑ i ∈ Finset.range 2, if i = 0 then f x else g x)
  · with_reducible_and_instances fun_prop
  · simp [Finset.sum_range_succ]

@[fun_prop] lemma sub (hf : CR f) (hg : CR g) : CR (fun x => f x - g x) :=
  (hf.add hg.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

@[fun_prop] lemma absR (hf : CR f) : CR (fun x => |f x|) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨fun x => |a x|, by with_reducible_and_instances fun_prop,fun x n => ?_⟩
  dsimp only
  rw [Rat.cast_abs]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (h x n)

private lemma sizeThrough {g : α → ℕ → ℝ} {d : α → ℕ}
    (hg : CR (fun x : α × ℕ => g x.1 x.2)) (hd : R d) :
    ∃ b : α → ℕ, R b ∧ ∀ x, ∀ i < d x, ‖g x i‖ ≤ 2 ^ b x := by
  obtain ⟨b,hb,h⟩ := RE.skolemCR (p := fun x : α × ℕ => fun n : ℕ => |g x.1 x.2| < n)
    (hg.absR.comp (u:=Prod.fst) (by fun_prop) |>.lt (by fun_prop)) (fun x => exists_nat_gt _)
  refine ⟨fun x => ∑ i ∈ Finset.range (d x), b (x,i), ?_, fun x i hi => (h (x,i)).le.trans ?_⟩
  · with_reducible_and_instances fun_prop
  · exact_mod_cast (Finset.single_le_sum (f := fun j => b (x,j)) (by intros; omega)
      (Finset.mem_range.mpr hi)).trans Nat.lt_two_pow_self.le

@[fun_prop] lemma prod_range {d : α → ℕ} {g : α → ℕ → ℝ}
    (hd : R d) (hg : CR (fun x : α × ℕ => g x.1 x.2)) :
    CR (fun x => ∏ i ∈ Finset.range (d x), g x i) := by
  obtain ⟨b,hb,h⟩ := sizeThrough hg hd
  obtain ⟨u,hu,e⟩ := hg
  refine ⟨fun x => ∏ i ∈ Finset.range (d x.1), u ((x.1,i), x.2 + (b x.1+2) * d x.1),
    by with_reducible_and_instances fun_prop, fun x n => ?_⟩
  simp only [Rat.cast_prod,← Real.norm_eq_abs] at e ⊢
  refine (AF.prod_error _ (fun i hi => h x i (Finset.mem_range.mp hi))
    (fun i _ => e (x, i) _)).trans_eq ?_
  rw [Finset.card_range,pay_bits]

@[fun_prop] lemma mul (hf : CR f) (hg : CR g) :
    CR (fun x => f x * g x) := by
  apply congr (f := fun x => ∏ i ∈ Finset.range 2, if i = 0 then f x else g x)
  · with_reducible_and_instances fun_prop
  · simp [Finset.prod_range_succ]

@[fun_prop] lemma pow {n : α → ℕ} (hf : CR f) (hn : R n) :
    CR (fun x => f x ^ n x) :=
  (prod_range (g := fun x _ => f x) hn (hf.comp R.ident.fst)).congr (by simp)

@[fun_prop] lemma div (hf : CR f) (hg : CR (fun x => (g x)⁻¹)) :
    CR (fun x => f x / g x) := (hf.mul hg).congr (by simp [div_eq_mul_inv])

lemma inv (hf : CR f) (hf0 : ∀ x, f x ≠ 0) :
    CR (fun x => (f x)⁻¹) := by
  have s (x) : (f x)⁻¹ = f x / f x^2 := by field_simp [hf0 x]
  apply cuts
  · simp only [s, lt_div_iff₀ (sq_pos_of_ne_zero (hf0 _))]
    with_reducible_and_instances fun_prop
  · simp only [s, div_lt_iff₀ (sq_pos_of_ne_zero (hf0 _))]
    with_reducible_and_instances fun_prop

@[fun_prop] lemma pi : CR (fun _ : α => Real.pi) := ofAR AF.const_pi

@[fun_prop] lemma logRat {u : α → ℚ} (hu : R u) :
    CR (fun x => Real.log (u x)) :=
  (ofAR (AF.logExact (F.ident.ratCastR))).comp hu

@[fun_prop] lemma sqrt (hf : CR f) : CR (fun x => √(f x)) := by
  have lo (x y : ℝ) : x < √y ↔ x < 0 ∨ x^2 < y := by
    by_cases h : x < 0
    · simp [h,h.trans_le (Real.sqrt_nonneg y)]
    rw [Real.lt_sqrt (not_lt.mp h), or_iff_right h]
  have hi (x y : ℝ) : √x < y ↔ 0 < y ∧ x < y^2 := by
    by_cases h : 0 < y
    · by_cases k : 0 ≤ x
      · rw [Real.sqrt_lt k h.le,and_iff_right h]
      have hx := not_le.mp k
      simp [Real.sqrt_eq_zero_of_nonpos hx.le,h,hx.trans_le (sq_nonneg y)]
    simp [h,not_lt_of_ge ((not_lt.mp h).trans (Real.sqrt_nonneg x))]
  apply cuts
  · simp only [lo]
    with_reducible_and_instances fun_prop
  · simp only [hi]
    with_reducible_and_instances fun_prop

@[fun_prop] lemma exp (hf : CR f) : CR (fun x => Real.exp (f x)) := by
  have lo (x : ℚ) (y : ℝ) :
      x < Real.exp y ↔ x ≤ 0 ∨ Real.log x < y := by
    by_cases h : x ≤ 0
    · simp [h,(show (x:ℝ) ≤ 0 by exact_mod_cast h).trans_lt (Real.exp_pos y)]
    rw [or_iff_right h,Real.log_lt_iff_lt_exp (by exact_mod_cast not_le.mp h)]
  have hi (x y : ℝ) : Real.exp x < y ↔ 0 < y ∧ x < Real.log y := by
    by_cases h : 0 < y
    · rw [and_iff_right h,Real.lt_log_iff_exp_lt h]
    simp [h,not_lt_of_ge ((not_lt.mp h).trans (Real.exp_pos x).le)]
  apply cuts
  · simp only [lo]
    with_reducible_and_instances fun_prop (maxTransitionDepth := 2)
  · simp only [hi]
    with_reducible_and_instances fun_prop

lemma log (hf : CR f) (hf0 : ∀ x, f x ≠ 0) :
    CR (fun x => Real.log (f x)) := by
  apply congr (f:=fun x => Real.log |f x|) _ (fun x => Real.log_abs _)
  apply cuts
  · simp only [Real.lt_log_iff_exp_lt (abs_pos.mpr (hf0 _))]
    with_reducible_and_instances fun_prop
  · simp only [Real.log_lt_iff_lt_exp (abs_pos.mpr (hf0 _))]
    with_reducible_and_instances fun_prop

@[fun_prop] lemma invRat {u : α → ℚ} (hu : R u) :
    CR (fun x => (u x : ℝ)⁻¹) := by
  simp only [← Rat.cast_inv]
  with_reducible_and_instances fun_prop

@[fun_prop] lemma invNat {u : α → ℕ} (hu : R u) :
    CR (fun x => (u x : ℝ)⁻¹) :=
  (invRat (u:=fun x => u x) (by with_reducible_and_instances fun_prop)).congr (by simp)

@[fun_prop] lemma invNum (n : ℕ) [n.AtLeastTwo] :
    CR (fun _ : α => (ofNat(n) : ℝ)⁻¹) :=
  invNat (u:=fun _ => n) (.const n)

@[fun_prop] lemma invPow {n : α → ℕ} (hf : CR (fun x => (f x)⁻¹)) (hn : R n) :
    CR (fun x => (f x ^ n x)⁻¹) :=
  (hf.pow hn).congr (by simp [inv_pow])

@[fun_prop] lemma min (hf : CR f) (hg : CR g) :
    CR (fun x => min (f x) (g x)) := by
  apply cuts
  · simp only [lt_min_iff]
    fun_prop
  · simp only [min_lt_iff]
    fun_prop

@[fun_prop] lemma max (hf : CR f) (hg : CR g) :
    CR (fun x => max (f x) (g x)) := by
  apply cuts
  · simp only [lt_max_iff]
    fun_prop
  · simp only [max_lt_iff]
    fun_prop

@[fun_prop] lemma sum_Icc {a b : α → ℕ} {g : α → ℕ → ℝ}
    (ha : R a) (hb : R b) (hg : CR (fun x : α × ℕ => g x.1 x.2)) :
    CR (fun x => ∑ i ∈ Finset.Icc (a x) (b x), g x i) := by
  apply congr (f := fun x => ∑ i ∈ Finset.range (b x+1), if a x ≤ i then g x i else 0)
  · with_reducible_and_instances fun_prop
  intro x
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp [and_comm]

lemma limit {v : α × ℕ → ℝ} (hv : CR v)
    (h : ∀ x n, |v (x,n) - f x| ≤ ulp n) : CR f := by
  obtain ⟨u,hu,e⟩ := hv
  refine ⟨fun x => u ((x.1,x.2+1),x.2+1),by with_reducible_and_instances fun_prop,
    fun x n => (abs_sub_le _ (v (x,n+1)) _).trans
      ((add_le_add (e _ _) (h _ _)).trans_eq (ulp_split n))⟩

end CR
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
