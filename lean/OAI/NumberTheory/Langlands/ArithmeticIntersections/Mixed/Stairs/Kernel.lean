module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic
public import OAI.NumberTheory.Langlands.FirstInk
public import OAI.ArithmeticGeometry.Langlands.QuotientLength
import OAI.NumberTheory.Langlands.Digit.LocBasic

@[expose] public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands

/-!
# Finite staircase algebra

Constraints indexed i=0..n−1: (m_i, Θ(d_{i+1})). Their intersection has
an explicit generating set, admits certain letter substitutions and is
stable under shifted sums. Its length does not depend on the equations
beyond slice lengths.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stairs

open scoped ENNReal

variable (p : ℕ) [Fact p.Prime] {T : Type} [CommRing T] [Algebra (AinfC p) T]
local notation "θ" => boxScale p T

def ker (n : ℕ) (m : ℕ → T) (d : ℕ → ℚ) : Ideal T :=
  ⨅ i, ⨅ _ : i < n, boxSlice p (m i) (d (i+1))

structure Chain (m : ℕ → T) : Prop where
  anti {i j} : i ≤ j → m j ∣ m i
  cancel (i r x) : m i ∣ θ r * x → m i ∣ x

structure Depth (d : ℕ → ℚ) : Prop where
  mono : Monotone d
  zero : d 0 = 0

variable {p} {n : ℕ} {m : ℕ → T} {d : ℕ → ℚ}

lemma mem_ker {x : T} : x ∈ ker p n m d ↔ ∀ i < n, x ∈ boxSlice p (m i) (d (i+1)) := by
  simp [ker]

lemma ker_le {i} (hi : i < n) : ker p n m d ≤ boxSlice p (m i) (d (i+1)) :=
  fun _ hx ↦ mem_ker.mp hx _ hi

variable (p n m d) in
lemma ker_succ : ker p (n+1) m d = ker p n m d ⊓ boxSlice p (m n) (d (n+1)) := by
  ext x
  rw [Ideal.mem_inf, mem_ker, mem_ker]
  constructor
  · exact fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h _ (Nat.lt_succ_self _)⟩
  · rintro ⟨h,h'⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact h i hlt
    · exact h'

lemma theta_zero : θ 0 = 1 := by rw [boxScale, boxBracket_zero, map_one]

lemma theta_add {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) : θ (a+b) = θ a * θ b := by
  rw [boxScale, boxBracket_add _ ha hb, map_mul]; rfl

lemma theta_dvd {a b} (h : a ≤ b) : θ a ∣ θ b :=
  map_dvd _ (boxBracket_dvd p h)

lemma Depth.nonneg (hd : Depth d) (i) : 0 ≤ d i :=
  hd.zero ▸ hd.mono (Nat.zero_le _)

lemma terminal (hd : Depth d) : θ (d n) ∈ ker p n m d :=
  mem_ker.mpr fun _ hi ↦ Ideal.mem_of_dvd _ (theta_dvd (hd.mono hi)) slice_second

lemma gen (hc : Chain p m) (hd : Depth d) (i) :
    m i * θ (d i) ∈ ker p n m d := by
  apply mem_ker.mpr
  intro j _
  rcases le_or_gt i j with h|h
  · exact Ideal.mem_of_dvd _ (dvd_mul_of_dvd_left (hc.anti h) _) slice_first
  · exact Ideal.mem_of_dvd _ (dvd_mul_of_dvd_right (theta_dvd (hd.mono h)) _) slice_second

lemma ker_span (hc : Chain p m) (hd : Depth d) {I : Ideal T}
    (last : θ (d n) ∈ I) (prev : ∀ i < n, m i * θ (d i) ∈ I) :
    ker p n m d ≤ I := by
  induction n generalizing I with
  | zero =>
    rw [hd.zero, theta_zero] at last
    exact fun x _ ↦ Ideal.mem_of_dvd _ (one_dvd x) last
  | succ n ih =>
    let B := boxSlice p (m n) (d (n+1))
    have h : ker p n m d ≤ (I ⊓ B) ⊔ Ideal.span {θ (d n)} :=
      ih (Submodule.mem_sup_right (Ideal.subset_span rfl)) fun i hi ↦
        Submodule.mem_sup_left ⟨prev i (by omega),
          Ideal.mem_of_dvd _ (dvd_mul_of_dvd_left (hc.anti hi.le) _) slice_first⟩
    rw [ker_succ]
    rintro x ⟨hx,hB⟩
    obtain ⟨a,⟨ha,haB⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp (h hx)
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hb

    apply add_mem ha
    have hb : θ (d n) * b ∈ B := by simpa using sub_mem hB haB
    obtain ⟨c,z,eq⟩ := Ideal.mem_span_pair.mp hb
    obtain ⟨u,hu⟩ := theta_dvd (p := p) (T := T) (hd.mono (Nat.le_succ n))
    have dvd : m n ∣ b - u*z := by
      refine hc.cancel n (d n) _ ⟨c,?_⟩
      rw [mul_sub, ← mul_assoc, ← hu, ← eq]
      ring
    have h : θ (d n) * (b-u*z) ∈ I :=
      Ideal.mem_of_dvd _ (mul_dvd_mul_left _ dvd)
        (by rw [mul_comm]; exact prev n (Nat.lt_succ_self n))
    rw [mul_sub, ← mul_assoc, ← hu] at h
    simpa using add_mem h (I.mul_mem_right z last)

/-! Shifted join -/

def merge (d e : ℕ → ℚ) (q : ℚ) (i : ℕ) := min (d i + q) (e i)

lemma Depth.merge {e : ℕ → ℚ} {q : ℚ} (hd : Depth d) (he : Depth e) (hq : 0 ≤ q) :
    Depth (merge d e q) :=
  ⟨fun _ _ h ↦ min_le_min (add_le_add_left (hd.mono h) q) (he.mono h),
   by simp [Stairs.merge,hd.zero,he.zero,hq]⟩

lemma ker_merge {e : ℕ → ℚ} {q : ℚ} (hc : Chain p m)
    (hd : Depth d) (he : Depth e) (hq : 0 ≤ q) :
    ker p n m (merge d e q) =
      Submodule.map ((LinearMap.mulRight T) (θ q)) (ker p n m d) ⊔ ker p n m e := by
  apply le_antisymm
  · apply ker_span hc (hd.merge he hq)
    · unfold merge
      rcases le_total (d n + q) (e n) with h|h
      · rw [min_eq_left h, theta_add (hd.nonneg n) hq]
        exact Submodule.mem_sup_left ⟨_, terminal hd,rfl⟩
      · rw [min_eq_right h]
        exact Submodule.mem_sup_right (terminal he)

    · intro i _
      unfold merge
      rcases le_total (d i + q) (e i) with h|h
      · rw [min_eq_left h, theta_add (hd.nonneg i) hq, ← mul_assoc]
        exact Submodule.mem_sup_left ⟨_, gen hc hd i,rfl⟩
      · rw [min_eq_right h]
        exact Submodule.mem_sup_right (gen hc he i)
  · refine sup_le ?_ (fun x hx ↦ mem_ker.mpr (fun i hi ↦ slice_anti p _ (min_le_right ..)
      (ker_le hi hx)))
    rintro _ ⟨x,hx,rfl⟩
    apply mem_ker.mpr
    intro i hi
    apply slice_anti p _ (min_le_left ..)
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp (ker_le hi hx)
    refine Ideal.mem_span_pair.mpr ⟨a * θ q,b,?_⟩
    rw [theta_add (hd.nonneg _) hq, LinearMap.mulRight_apply]
    ring

/-! Length -/

variable (p) in
def len (I : Ideal T) : ℝ≥0∞ := boxOut p ⊤ (I.restrictScalars (AinfC p))

lemma len_eq (p : ℕ) [Fact p.Prime] {T : Type} [CommRing T] [Algebra (AinfC p) T]
    (I : Ideal T) : len p I = boxLen p (T ⧸ I) :=
  (boxLen_quotient (I.restrictScalars (AinfC p))).symm

variable (p) in
lemma len_modular (I J : Ideal T) :
    len p (I ⊓ J) + len p (I ⊔ J) = len p I + len p J := by
  unfold len
  rw [Submodule.restrictScalars_inf, Submodule.restrictScalars_sup]
  rw [← boxOut_add le_top inf_le_left, boxOut_inf_right, add_assoc,
    ← boxOut_sup_left (I.restrictScalars (AinfC p)),
    add_comm (boxOut p (_ ⊔ _) _), boxOut_add le_top le_sup_right]

lemma ker_join (hc : Chain p m) (hd : Depth d) :
    ker p n m d ⊔ boxSlice p (m n) (d (n+1)) = boxSlice p (m n) (d n) := by
  apply le_antisymm
  · refine sup_le (ker_span hc hd slice_second (fun i hi ↦
        Ideal.mem_of_dvd _ (dvd_mul_of_dvd_left (hc.anti hi.le) _) slice_first))
      (slice_anti p _ (hd.mono (Nat.le_succ n)))
  · exact slice_le (Submodule.mem_sup_right slice_first)
      (Submodule.mem_sup_left (terminal hd))

lemma len_succ (hc : Chain p m) (hd : Depth d) :
    len p (ker p (n+1) m d) + len p (boxSlice p (m n) (d n)) =
    len p (ker p n m d) + len p (boxSlice p (m n) (d (n+1))) := by
  rw [ker_succ, ← ker_join hc hd]
  exact len_modular p _ _

lemma ker_len {m' : ℕ → T} (hc : Chain p m) (hc' : Chain p m') (hd : Depth d)
    (same : ∀ i q, 0 ≤ q → len p (boxSlice p (m i) q) = len p (boxSlice p (m' i) q) ∧
      len p (boxSlice p (m i) q) ≠ ⊤) :
    len p (ker p n m d) = len p (ker p n m' d) := by
  induction n with
  | zero => simp [ker]
  | succ n ih =>
    apply (ENNReal.add_left_inj (same n _ (hd.nonneg n)).2).mp
    rw [len_succ hc hd, (same n _ (hd.nonneg n)).1, len_succ hc' hd, ih,
      (same n _ (hd.nonneg (n+1))).1]

/-! Substitution -/

lemma ker_subst {A : ℕ → T} {c : ℕ → ℕ} {x y : T} {δ : ℚ}
    (hx : Chain p (fun i ↦ A i * x ^ c i))
    (hy : Chain p (fun i ↦ A i * y ^ c i))
    (ha : ∀ i j, i ≤ j → A j ∣ A i)
    (drop : ∀ i k, c (i+k) ≤ c i - k)
    (hd : Depth d)
    (nonneg : 0 ≤ δ) (inc : ∀ (i k : ℕ), d (i+k) ≤ d i + k*δ)
    (same : boxSlice p x δ = boxSlice p y δ) :
    ker p n (fun i ↦ A i * x ^ c i) d =
    ker p n (fun i ↦ A i * y ^ c i) d := by
  suffices step : ∀ x y : T,
      Chain p (fun i ↦ A i * x ^ c i) →
      Chain p (fun i ↦ A i * y ^ c i) →
      boxSlice p x δ = boxSlice p y δ →
      ker p n (fun i ↦ A i * x ^ c i) d ≤ ker p n (fun i ↦ A i * y ^ c i) d from
    le_antisymm (step x y hx hy same) (step y x hy hx same.symm)
  intro x y hx hy same
  apply ker_span hx hd (terminal hd)
  intro i _
  have h : x ∈ boxSlice p y δ := same ▸ slice_first
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp h
  rw [← eq, add_comm, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  refine Ideal.mem_of_dvd _ ?_ (gen hy hd (i+k))

  have dvd : θ (d (i+k)) ∣ θ (d i) * θ δ ^ k := by
    have h := theta_dvd (p := p) (T := T) (inc i k)
    rw [theta_add (hd.nonneg i) (by positivity)] at h
    simpa only [boxScale, boxBracket_nat_mul _ k nonneg, map_pow] using h
  rw [mul_pow,mul_pow]
  refine (mul_dvd_mul (mul_dvd_mul (ha i (i+k) (by omega)) (pow_dvd_pow y (drop i k)))
    dvd).trans ?_
  refine ⟨a^(c i-k) * b^k * (c i).choose k, ?_⟩
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stairs

/-!
# Invariant shifted gaps
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stairs

open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]

section

variable {T : Type} [CommRing T] [Algebra (AinfC p) T]
variable {d e : ℕ → ℚ} {n : ℕ} {m m' : ℕ → T}

lemma len_ne_top (hc : Chain p m) (hd : Depth d)
    (fin : ∀ i q, 0 ≤ q → len p (boxSlice p (m i) q) ≠ ⊤) :
    len p (ker p n m d) ≠ ⊤ := by
  induction n with
  | zero =>
    have h : ker p 0 m d = ⊤ := by simp [ker]
    rw [h,len, boxOut_zero (show ⊤ ≤ (⊤ : Ideal T).restrictScalars (AinfC p) by exact le_rfl)]
    exact ENNReal.zero_ne_top
  | succ n ih =>
    refine (ENNReal.add_ne_top.mp (show _ + len p (boxSlice p (m n) (d n)) ≠ ⊤ from ?_)).1
    rw [len_succ hc hd]
    exact ENNReal.add_ne_top.mpr ⟨ih,fin n _ (hd.nonneg _)⟩

def out (p : ℕ) [Fact p.Prime] {T : Type} [CommRing T] [Algebra (AinfC p) T]
    (I J : Ideal T) :=
  boxOut p (I.restrictScalars (AinfC p)) (J.restrictScalars (AinfC p))

lemma len_out (I J : Ideal T) : len p (I ⊔ J) + out p I J = len p J := by
  unfold len out
  rw [Submodule.restrictScalars_sup, ← boxOut_sup_left (I.restrictScalars (AinfC p))]
  exact boxOut_add le_top le_sup_right

lemma ker_out (hc : Chain p m) (hc' : Chain p m') (hd : Depth d) (he : Depth e)
    (same : ∀ i q, 0 ≤ q → len p (boxSlice p (m i) q) = len p (boxSlice p (m' i) q) ∧
      len p (boxSlice p (m i) q) ≠ ⊤) {q} (hq : 0 ≤ q) :
    let f := (LinearMap.mulRight T) (boxScale p T q)
    out p (Submodule.map f (ker p n m d)) (ker p n m e) =
      out p (Submodule.map f (ker p n m' d)) (ker p n m' e) := by
  have h := hd.merge he hq
  have fin : len p (ker p n m (merge d e q)) ≠ ⊤ :=
    len_ne_top hc h fun i q hp ↦ (same i q hp).2
  dsimp only
  apply (ENNReal.add_right_inj fin).mp
  conv_rhs => rw [ker_len hc hc' h same]
  rw [ker_merge hc hd he hq,ker_merge hc' hd he hq,len_out,len_out]
  exact ker_len hc hc' he same

end

open Digit First

lemma shifted_out {M : Type} [AddCommGroup M] [Module (AinfC p) M]
    (X Y : Raw p M) (t : ℝ) :
    boxOut p (shift t X) Y =
      ⨆ q : {q : ℚ // t ≤ q * logP p}, boxOut p (qshift q X) Y := by
  rw [shift, iSup_subtype']
  apply boxOut_iSup
  intro i j
  rcases le_total i j with h|h
  · exact ⟨i,le_rfl,qshift_anti h⟩
  · exact ⟨j,qshift_anti h,le_rfl⟩

lemma gap_shifted_ker {K : Type} [Field K] [NumberField K]
    (ι : Type) [Fintype ι] (l : ℕ+) [PPower p (ι → OKMod K l)]
    {d e : ℕ → ℚ} {n : ℕ} {m m' : ℕ → AinfOrder p K}
    (hc : Chain p m) (hc' : Chain p m') (hd : Depth d) (he : Depth e)
    (same : ∀ i q, 0 ≤ q → len p (boxSlice p (m i) q) = len p (boxSlice p (m' i) q) ∧
      len p (boxSlice p (m i) q) ≠ ⊤)
    (prec : ((l:ℕ):AinfOrder p K) ∈ ker p n m e)
    (prec' : ((l:ℕ):AinfOrder p K) ∈ ker p n m' e)
    {t : ℝ} (ht : 0 ≤ t) :
    let r m d := ink p K ι l (ker p n m d)
    boxGap p (shift t (r m d)) (r m e) = boxGap p (shift t (r m' d)) (r m' e) := by
  dsimp only
  unfold boxGap
  rw [shifted_out,shifted_out]
  apply congrArg
  apply iSup_congr
  rintro ⟨q,hq⟩
  have hq : 0 ≤ q := by
    exact_mod_cast nonneg_of_mul_nonneg_left (ht.trans hq) (logP_pos p)
  rw [ink_qshift ι l hq,ink_qshift ι l hq, ink_out _ _ _ prec,ink_out _ _ _ prec']
  exact congrArg _ (ker_out hc hc' hd he same hq)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stairs
