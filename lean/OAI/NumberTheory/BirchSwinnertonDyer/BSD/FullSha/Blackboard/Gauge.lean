module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Coordinate

/-!
# Gauge of a formal series
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open Real

abbrev Tape (g : ℕ) (R : Type) := MvPowerSeries (Fin g) (PowerSeries R)

namespace Tape

variable {g : ℕ} {R : Type} [CommRing R]

def tip : Tape g R →+* R :=
  PowerSeries.constantCoeff.comp MvPowerSeries.constantCoeff

instance : IsLocalHom (tip (R := R) (g := g)) := by unfold tip; infer_instance

def ink : R →+* Tape g R :=
  MvPowerSeries.C.comp PowerSeries.C

@[simp] lemma tip_ink (x : R) : tip (ink (g := g) x) = x := by simp [tip,ink]

abbrev Key (g : ℕ) := (Fin g →₀ ℕ) × ℕ

def wt (i : Key g) : ℕ := i.1.degree + i.2

@[simp] lemma wt_zero : wt (0 : Key g) = 0 := by simp [wt]
lemma wt_add (i j : Key g) : wt (i+j) = wt i + wt j := by simp [wt]; omega
lemma wt_pos {i : Key g} (hi : i ≠ 0) : 0 < wt i := by
  contrapose! hi
  simp [wt,Finsupp.degree_eq_zero_iff] at hi
  exact Prod.ext hi.1 hi.2

def mark (i : Key g) : Tape g R →+ R :=
  (PowerSeries.coeff i.2).toAddMonoidHom.comp
    (MvPowerSeries.coeff i.1).toAddMonoidHom


lemma mark_pair (x : Tape g R) (a b) : mark (a,b) x =
    PowerSeries.coeff b (MvPowerSeries.coeff a x) := rfl

def make (f : Key g → R) : Tape g R :=
  fun a => PowerSeries.mk (fun b => f (a,b))

@[simp] lemma mark_make (f : Key g → R) (i) : mark i (make f) = f i :=
  PowerSeries.coeff_mk i.2 (fun b => f (i.1,b))

lemma ext {x y : Tape g R} (h : ∀ i, mark i x = mark i y) : x = y := by
  ext a b
  exact h (a,b)

@[simp] lemma mark_zero (x : Tape g R) : mark 0 x = tip x := by
  rw [show (0 : Key g) = (0,0) from rfl, mark_pair]; simp [tip]

lemma mark_ink_ne {i : Key g} (hi : i ≠ 0) (x : R) : mark i (ink x) = 0 := by
  rcases i with ⟨a,b⟩
  rw [mark_pair,ink,RingHom.comp_apply,MvPowerSeries.coeff_C]
  by_cases ha : a = 0
  · have : b ≠ 0 := fun e => hi (Prod.ext ha e)
    simp [ha,this, PowerSeries.coeff_C]
  · simp [ha]

def diag (i : Key g) : Finset (Key g × Key g) :=
  (Finset.antidiagonal i.1 ×ˢ Finset.antidiagonal i.2).map
    (Equiv.prodProdProdComm _ _ _ _).toEmbedding


lemma add_of_diag {i : Key g} {p : Key g × Key g} (hp : p ∈ diag i) :
    p.1 + p.2 = i := by
  obtain ⟨⟨j,k⟩,h,rfl⟩ := Finset.mem_map.mp hp
  simp at h
  exact Prod.ext h.1 h.2

lemma mark_mul (i : Key g) (x y : Tape g R) :
    mark i (x*y) = ∑ p ∈ diag i, mark p.1 x * mark p.2 y := by
  rcases i with ⟨a,b⟩
  rw [diag, Finset.sum_map, Finset.sum_product,
    mark_pair, MvPowerSeries.coeff_mul,map_sum]
  simp only [PowerSeries.coeff_mul]
  rfl


variable {K : Type} [Field K] [NumberField K] [Places K]

def cap : Place K → ℝ
  | .infinite _ => 1
  | .finite _ => 0

lemma cap_nonneg (v : Place K) : 0 ≤ cap v := by cases v <;> simp [cap]


def size (v : Place K) (r : ℝ) (x : Tape g K) (i : Key g) : ℝ :=
  v.abs (mark i x) * exp (-r * wt i)

/-- ℓ¹ at infinity and sup otherwise; radius and norm budget logarithmic. -/
def Gauge (v : Place K) (r : ℝ) (x : Tape g K) (b : ℝ) : Prop :=
  match v with
  | .infinite w => ∀ s : Finset (Key g), ∑ i ∈ s, size (.infinite w) r x i ≤ exp b
  | .finite w => ∀ i, size (.finite w) r x i ≤ exp b

lemma size_nonneg (v : Place K) (r : ℝ) (x : Tape g K) (i : Key g) :
    0 ≤ size v r x i :=
  mul_nonneg (v.abs.nonneg _) (exp_pos _).le


namespace Gauge

variable {v : Place K} {r s a b c : ℝ} {x y : Tape g K}

lemma mono (hx : Gauge v r x a) (ha : a ≤ b) : Gauge v r x b := by
  cases v <;> exact fun i => (hx i).trans (exp_le_exp.mpr ha)

lemma bound (hx : Gauge v r x a) (i : Key g) : size v r x i ≤ exp a := by
  cases v with
  | finite => exact hx i
  | infinite => simpa using hx {i}


lemma bound_mark (hx : Gauge v r x a) (i : Key g) :
    v.abs (mark i x) ≤ exp (a + r * wt i) := by
  have := hx.bound i
  rwa [size,neg_mul,exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    ← exp_add] at this

lemma bound_tip (hx : Gauge v r x a) : v.abs (tip x) ≤ exp a := by
  simpa using hx.bound_mark 0


lemma compare (hx : Gauge v r x a) (h : ∀ i, size v s y i ≤ size v r x i) :
    Gauge v s y a := by
  cases v with
  | finite => exact fun i => (h i).trans (hx i)
  | infinite => exact fun t => (Finset.sum_le_sum fun i _ => h i).trans (hx t)

lemma compare_scaled (hx : Gauge v r x a)
    (h : ∀ i, size v s y i ≤ exp (b - a) * size v r x i) :
    Gauge v s y b := by
  have h' {t : ℝ} (ht : t ≤ exp a) : exp (b-a) * t ≤ exp b := by
    refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  cases v with
  | finite => exact fun i => (h i).trans (h' (hx i))
  | infinite =>
    intro t
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    rw [← Finset.mul_sum]
    exact h' (hx t)

lemma shrink (hx : Gauge v r x a) (hr : r ≤ s) : Gauge v s x a :=
  hx.compare fun _ => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)))
    (v.abs.nonneg _)


lemma shrink_zero (hx : Gauge v r x a) (hx0 : tip x = 0)
    (hr : r ≤ s) (ha : a - b ≤ s - r) : Gauge v s x b := by
  refine hx.compare_scaled fun i => ?_
  obtain rfl | hi := eq_or_ne i 0
  · simp [size,hx0]
  rw [size,size,mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (v.abs.nonneg _)
  apply exp_le_exp.mpr
  have : (1:ℝ) ≤ wt i := by exact_mod_cast wt_pos hi
  nlinarith


lemma single (j : Key g) (hz : ∀ i ≠ j, mark i x = 0)
    (hj : size v r x j ≤ exp a) : Gauge v r x a := by
  have h i : size v r x i ≤ if i = j then exp a else 0 := by
    split
    · subst i; exact hj
    · simp [size,hz i ‹_›]
  cases v with
  | finite => exact fun i => (h i).trans (by split <;> simp [(exp_pos _).le])
  | infinite =>
    intro t
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    rw [Finset.sum_ite_eq']
    split <;> simp [(exp_pos _).le]

lemma const {z : K} (hz : v.abs z ≤ exp a) : Gauge v r (ink (g := g) z) a :=
  single 0 (fun _ hi => mark_ink_ne hi z) (by simpa [size])

lemma zero : Gauge v r (0 : Tape g K) a := by
  rw [← map_zero ink]
  exact const (by rw [map_zero]; exact (exp_pos _).le)

lemma one : Gauge v r (1 : Tape g K) 0 := by
  rw [← map_one ink]
  exact const (by simp)


lemma neg (hx : Gauge v r x a) : Gauge v r (-x) a :=
  hx.compare fun _ => by simp [size]

lemma tail (hx : Gauge v r x a) : Gauge v r (x - ink (tip x)) a := by
  refine hx.compare fun i => ?_
  obtain rfl | hi := eq_or_ne i 0
  · simp [size, v.abs.nonneg]
  · simp [size,mark_ink_ne hi]

lemma add (hx : Gauge v r x a) (hy : Gauge v r y a) :
    Gauge v r (x+y) (a + cap v) := by
  cases v with
  | finite w =>
    intro i
    rw [cap,add_zero,size,map_add]
    refine (mul_le_mul_of_nonneg_right (w.isNonarchimedean_abs _ _) (exp_pos _).le).trans ?_
    rw [max_mul_of_nonneg _ _ (exp_pos _).le]
    exact max_le (hx i) (hy i)
  | infinite w =>
    intro t
    have h (i) : size (.infinite w) r (x+y) i ≤
        size (.infinite w) r x i + size (.infinite w) r y i := by
      rw [size,size,size,map_add, ← add_mul]
      exact mul_le_mul_of_nonneg_right ((Place.infinite w).abs.add_le _ _) (exp_pos _).le
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    rw [Finset.sum_add_distrib,cap,exp_add]
    refine (add_le_add (hx t) (hy t)).trans ?_
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le


lemma tighten (hx : Gauge v r x a) (ht : v.abs (tip x) ≤ exp b)
    (hr : r ≤ s) (ha : a-b ≤ s-r) :
    Gauge v s x (b + cap v) := by
  simpa using (hx.tail.shrink_zero (by simp) hr ha).add (const ht)


lemma sum {ι : Type*} {t : Finset ι} {f : ι → Tape g K}
    (h : ∀ i ∈ t, Gauge v r (f i) a) (hc : (t.card:ℝ) ≤ exp c) :
    Gauge v r (∑ i ∈ t, f i) (a + c * cap v) := by
  classical
  cases v with
  | finite w =>
    simp only [cap,mul_zero,add_zero]
    clear hc
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      simp only [Finset.forall_mem_insert] at h
      simpa [cap] using h.1.add (ih h.2)
  | infinite w =>
    intro s
    have hs i : size (.infinite w) r (∑ j ∈ t, f j) i ≤
        ∑ j ∈ t, size (.infinite w) r (f j) i := by
      simp only [size,map_sum, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((Place.infinite w).abs.sum_le _ _) (exp_pos _).le
    refine (Finset.sum_le_sum fun i _ => hs i).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j hj => h j hj s).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, cap,mul_one,add_comm,exp_add]
    exact mul_le_mul_of_nonneg_right hc (exp_pos _).le


lemma sum' {ι : Type*} [Fintype ι] {f : ι → Tape g K}
    (h : ∀ i, Gauge v r (f i) a) :
    Gauge v r (∑ i, f i) (a + Fintype.card ι * cap v) :=
  sum (fun i _ => h i) (by rw [Finset.card_univ]; linarith [add_one_le_exp (Fintype.card ι)])


private lemma size_mul {i : Key g} {p : Key g × Key g} (hp : p ∈ diag i) :
    v.abs (mark p.1 x * mark p.2 y) * exp (-r * wt i) =
      size v r x p.1 * size v r y p.2 := by
  rw [← add_of_diag hp, map_mul, wt_add, Nat.cast_add, mul_add, exp_add, size,size]
  ring

private lemma mul_fin (w : FPlace K) (hx : Gauge (.finite w) r x a)
    (hy : Gauge (.finite w) r y b) :
    Gauge (.finite w) r (x*y) (a+b) := by
  intro i
  rw [size,mark_mul]
  obtain h | h := (diag i).eq_empty_or_nonempty
  · simpa [h] using (exp_pos (a+b)).le
  obtain ⟨p,hp,le⟩ := w.isNonarchimedean_abs.finset_image_add_of_nonempty
    (s := diag i) (fun p => mark p.1 x * mark p.2 y) h
  change (Place.finite w).abs _ ≤ (Place.finite w).abs _ at le
  refine (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans ?_
  rw [size_mul hp, exp_add]
  exact mul_le_mul (hx _) (hy _) (size_nonneg ..) (exp_pos _).le


lemma mul (hx : Gauge v r x a) (hy : Gauge v r y b) :
    Gauge v r (x*y) (a+b) := by
  have h (i) : size v r (x*y) i ≤ ∑ p ∈ diag i, size v r x p.1 * size v r y p.2 := by
    rw [size,mark_mul]
    refine (mul_le_mul_of_nonneg_right (v.abs.sum_le _ _) (exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun p hp => size_mul hp)
  cases v with
  | finite w => exact mul_fin _ hx hy
  | infinite w =>
    intro t
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    have hd : (↑t : Set (Key g)).PairwiseDisjoint diag :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hi hj =>
        hne ((add_of_diag hi).symm.trans (add_of_diag hj))
    rw [← Finset.sum_biUnion hd]
    let u := t.biUnion diag
    have sub : u ⊆ u.image Prod.fst ×ˢ u.image Prod.snd :=
      fun _ hi => Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hi⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => mul_nonneg (size_nonneg ..) (size_nonneg ..))).trans ?_
    rw [Finset.sum_product,exp_add]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (hx _) (hy _) (Finset.sum_nonneg fun _ _ => size_nonneg ..) (exp_pos _).le


lemma pow (hx : Gauge v r x a) (n : ℕ) : Gauge v r (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx


lemma prod {ι : Type*} {t : Finset ι} {f : ι → Tape g K}
    (h : ∀ i ∈ t, Gauge v r (f i) a) :
    Gauge v r (∏ i ∈ t, f i) (t.card * a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,zero_mul]; exact one
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)


lemma prod' {ι : Type*} [Fintype ι] {f : ι → Tape g K}
    (h : ∀ i, Gauge v r (f i) a) :
    Gauge v r (∏ i, f i) (Fintype.card ι * a) :=
  prod fun i _ => h i


lemma of_limit (f : ℕ → Tape g K)
    (hf : ∀ n, Gauge v r (f n) a)
    (hlim : ∀ i, ∀ᶠ n in Filter.atTop, mark i (f n) = mark i x) :
    Gauge v r x a := by
  cases v with
  | finite w =>
    intro i
    obtain ⟨n,e⟩ := (hlim i).exists
    rw [size, ← e]
    exact hf n i
  | infinite w =>
    intro t
    obtain ⟨n,e⟩ := ((Filter.eventually_all_finset t).mpr fun i _ => hlim i).exists
    refine le_trans ?_ (hf n t)
    exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [size,size,e i hi])


lemma variable_outer (hr : 0 ≤ r) (j : Fin g) :
    Gauge v r (MvPowerSeries.X j : Tape g K) 0 := by
  apply shrink _ hr
  apply single (Finsupp.single j 1, 0)
  · rintro ⟨i,n⟩ h
    rw [mark_pair,MvPowerSeries.coeff_X]
    split
    · have : n ≠ 0 := fun e => h (Prod.ext ‹_› e)
      simp [PowerSeries.coeff_one,this]
    · simp
  · simp [size,mark_pair,MvPowerSeries.coeff_X]

lemma variable_inner (hr : 0 ≤ r) :
    Gauge v r (MvPowerSeries.C PowerSeries.X : Tape g K) 0 := by
  apply shrink _ hr
  apply single (0, 1)
  · rintro ⟨i,n⟩ h
    rw [mark_pair,MvPowerSeries.coeff_C]
    split
    · have : n ≠ 1 := fun e => h (Prod.ext ‹_› e)
      simp [PowerSeries.coeff_X,this]
    · simp
  · simp [size,mark_pair]

end Gauge
end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
