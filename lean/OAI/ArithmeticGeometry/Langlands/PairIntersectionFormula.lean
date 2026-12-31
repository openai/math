module

public import OAI.ArithmeticGeometry.Langlands.BoxSmallModules
public import OAI.ArithmeticGeometry.Langlands.LetterDefs

/-!
# Pair intersection formula, bilinear in products
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands

open Function

variable {p : ℕ} [Fact p.Prime]
variable {T : Type*} [CommRing T] [Algebra (AinfC p) T]
local notation "A" => AinfC p
variable {x y z : T} {r s : ℚ} {d e : ℝ}

variable (p) in
/-- An intersection of length `d` in log units, without mutual
multiplication defects (Koszul H₁ zero). -/
structure BoxIntersection (x y : T) (d : ℝ) : Prop where
  syzygy {a b : T} : x*a = y*b → ∃ c, a = y*c ∧ b = x*c
  small : BoxSmall p (T ⧸ boxPair x y)
  length : boxReal p (T ⧸ boxPair x y) = d

namespace BoxIntersection

theorem length_en (h : BoxIntersection p x y d) :
    boxLen p (T ⧸ boxPair x y) = ENNReal.ofReal d := by
  rw [← h.length, h.small.ofReal_boxReal]

theorem symm (h : BoxIntersection p x y d) : BoxIntersection p y x d := by
  constructor
  · intro a b he
    obtain ⟨c,hb,ha⟩ := h.syzygy he.symm
    exact ⟨c,ha,hb⟩
  · rw [boxPair_comm]
    exact h.small
  · rw [boxPair_comm]
    exact h.length

theorem regularMod (h : BoxIntersection p x y d) : BoxRegularMod x y := by
  rintro a ⟨b,he⟩
  obtain ⟨c,ha,-⟩ := h.syzygy he
  exact ⟨c,ha⟩

theorem of_regular (hx : IsRegular x) (h : BoxRegularMod y x)
    (hsm : BoxSmall p (T ⧸ boxPair x y)) (hlen : boxReal p (T ⧸ boxPair x y) = d) :
    BoxIntersection p x y d := by
  refine ⟨?_, hsm, hlen⟩
  intro a b he
  obtain ⟨c,rfl⟩ := h b ⟨a,he.symm⟩
  rw [mul_left_comm y] at he
  exact ⟨c,hx.left he,rfl⟩

private theorem alongSES
    {U : Type*} [AddCommGroup U] [Module A U] [Module T U] [IsScalarTower A T U]
    {V : Type*} [AddCommGroup V] [Module A V] [Module T V] [IsScalarTower A T V]
    {W : Type*} [AddCommGroup W] [Module A W] [Module T W] [IsScalarTower A T W]
    (hu : BoxSmall p U) (hw : BoxSmall p W)
    (f : U →ₗ[T] V) (g : V →ₗ[T] W) (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    BoxSmall p V ∧ boxReal p V = boxReal p U + boxReal p W :=
  ⟨hu.of_exact hw (f.restrictScalars A) (g.restrictScalars A) hf he hg,
   hu.real_exact hw (f.restrictScalars A) (g.restrictScalars A) hf he hg⟩

theorem mul_left (hx : BoxIntersection p x z d) (hy : BoxIntersection p y z e) :
    BoxIntersection p (x * y) z (d + e) := by
  have h := alongSES hy.small hx.small (boxPairIncl x y z)
    (Submodule.factor (boxPair_mul_le x y z))
    (hx.regularMod.inj y) (boxPair_exact x y z) (Submodule.factor_surjective _)
  constructor
  · intro a b eq
    rw [mul_assoc] at eq
    obtain ⟨d',ha',rfl⟩ := hx.syzygy eq
    obtain ⟨c,ha,rfl⟩ := hy.syzygy ha'
    exact ⟨c,ha,(mul_assoc ..).symm⟩
  · exact h.1
  · rw [h.2, hy.length, hx.length, add_comm]

theorem mul_right (hy : BoxIntersection p x y d) (hz : BoxIntersection p x z e) :
    BoxIntersection p x (y * z) (d + e) :=
  (hy.symm.mul_left hz.symm).symm

variable (p) in
theorem of_top (h : boxPair x y = ⊤) : BoxIntersection p x y 0 := by
  constructor
  · intro a b he
    obtain ⟨c,d,he'⟩ := mem_boxPair.mp ((Ideal.eq_top_iff_one _).mp h)
    refine ⟨c*b + d*a, ?_, ?_⟩
    · linear_combination c * he - a * he'
    · linear_combination -d * he - b * he'
  · rw [h]
    exact BoxSmall.subsingleton _ _
  · rw [h, boxReal, boxLen_subsingleton, ENNReal.toReal_zero]

variable (p) in
theorem one_left (x : T) : BoxIntersection p 1 x 0 :=
  of_top p (boxPair_one_left x)

theorem associated_left {x' : T} (h : BoxIntersection p x y d) (ha : Associated x x') :
    BoxIntersection p x' y d := by
  obtain ⟨u,rfl⟩ := ha
  have hu : boxPair (u : T) y = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.mem_of_dvd _ u.isUnit.dvd (boxPair_left _ _))
  simpa only [add_zero] using h.mul_left (of_top p hu)

theorem pow_left (h : BoxIntersection p x y d) (n : ℕ) :
    BoxIntersection p (x ^ n) y (n * d) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact one_left ..
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_left h

theorem pow_right (h : BoxIntersection p x y d) (n : ℕ) :
    BoxIntersection p x (y ^ n) (n * d) :=
  (h.symm.pow_left n).symm

variable {ι κ : Type*}

theorem list_left (L : List ι) {x : ι → T} {d : ι → ℝ}
    (h : ∀ i ∈ L, BoxIntersection p (x i) y (d i)) :
    BoxIntersection p (L.map x).prod y (L.map d).sum := by
  induction L with
  | nil => exact one_left ..
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    rw [List.forall_mem_cons] at h
    exact h.1.mul_left (ih h.2)

theorem list (L : List ι) (M : List κ) {x : ι → T} {y : κ → T} {d : ι → κ → ℝ}
    (h : ∀ i ∈ L, ∀ j ∈ M, BoxIntersection p (x i) (y j) (d i j)) :
    BoxIntersection p (L.map x).prod (M.map y).prod
      (L.map fun i ↦ (M.map (d i)).sum).sum :=
  list_left L fun i hi ↦ (list_left M fun j hj ↦ (h i hi j hj).symm).symm

theorem prod_left (s : Finset ι) {x : ι → T} {d : ι → ℝ}
    (h : ∀ i ∈ s, BoxIntersection p (x i) y (d i)) :
    BoxIntersection p (∏ i ∈ s, x i) y (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_left ..
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul_left (ih h.2)

theorem prod (s : Finset ι) (t : Finset κ) {x : ι → T} {y : κ → T} {d : ι → κ → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ t, BoxIntersection p (x i) (y j) (d i j)) :
    BoxIntersection p (∏ i ∈ s, x i) (∏ j ∈ t, y j) (∑ i ∈ s, ∑ j ∈ t, d i j) :=
  prod_left s fun i hi ↦ (prod_left t fun j hj ↦ (h i hi j hj).symm).symm

end BoxIntersection
end OAI.ArithmeticGeometry.Langlands

/-!
# Abstract letter calculus

-/

namespace OAI.ArithmeticGeometry.Langlands

open Function

variable {p : ℕ} [Fact p.Prime]
variable {T : Type*} [CommRing T] [Algebra (AinfC p) T]
local notation "A" => AinfC p
variable {x y z : T} {r s : ℚ} {d e : ℝ}

variable (p T)

theorem boxScale_of_nonpos (hr : r ≤ 0) : boxScale p T r = 1 := by
  rw [boxScale, boxBracket_nonpos p hr, map_one]

@[simp] theorem boxScale_zero : boxScale p T 0 = 1 := boxScale_of_nonpos p T le_rfl

theorem boxScale_add (hr : 0 ≤ r) (hs : 0 ≤ s) :
    boxScale p T (r+s) = boxScale p T r * boxScale p T s := by
  rw [boxScale, boxBracket_add p hr hs, map_mul]; rfl

theorem boxScale_dvd (h : r ≤ s) : boxScale p T r ∣ boxScale p T s :=
  map_dvd (algebraMap A T) (boxBracket_dvd p h)

@[simp] theorem boxScale_self (r : ℚ) : boxScale p A r = boxBracket p r := rfl

variable {T}

theorem boxSlice_of_nonpos (x : T) (hr : r ≤ 0) : boxSlice p x r = ⊤ := by
  rw [boxSlice, boxScale_of_nonpos _ _ hr, boxPair_comm, boxPair_one_left]

theorem boxSlice_left (x : T) (r : ℚ) : x ∈ boxSlice p x r :=
  boxPair_left _ _

theorem boxSlice_scale (x : T) (r : ℚ) : boxScale p T r ∈ boxSlice p x r :=
  boxPair_right _ _

theorem boxSlice_mono (h : x ∣ y) (hle : r ≤ s) : boxSlice p y s ≤ boxSlice p x r :=
  boxPair_mono h (boxScale_dvd _ _ hle)

/-- Formal size `n`: regular and intersects each scale properly with exact length. -/
structure BoxWord (x : T) (n : ℕ) : Prop where
  regular : IsRegular x
  intersection {r : ℚ} : 0 ≤ r →
    BoxIntersection p x (boxScale p T r) (n * (r * Real.log p))

variable {p} {m n : ℕ}

namespace BoxWord

theorem one (p : ℕ) [Fact p.Prime] (T : Type*) [CommRing T] [Algebra (AinfC p) T] :
    BoxWord p (1 : T) 0 :=
  ⟨isRegular_one, fun _ ↦ by rw [Nat.cast_zero, zero_mul]; exact BoxIntersection.one_left ..⟩

theorem mul (hx : BoxWord p x m) (hy : BoxWord p y n) : BoxWord p (x*y) (m+n) :=
  ⟨hx.regular.mul hy.regular, fun hr ↦ by
    rw [Nat.cast_add, add_mul]; exact (hx.intersection hr).mul_left (hy.intersection hr)⟩

theorem pow (hx : BoxWord p x m) (n : ℕ) : BoxWord p (x^n) (m*n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact one ..
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

theorem associated (hx : BoxWord p x m) (h : Associated x y) : BoxWord p y m := by
  refine ⟨?_, fun hr ↦ (hx.intersection hr).associated_left h⟩
  obtain ⟨u,rfl⟩ := h
  exact hx.regular.mul u.isUnit.isRegular

theorem length (hx : BoxWord p x m) (hr : 0 ≤ r) :
    boxReal p (T ⧸ boxSlice p x r) = m * (r * Real.log p) :=
  (hx.intersection hr).length

theorem small (hx : BoxWord p x m) (r : ℚ) : BoxSmall p (T ⧸ boxSlice p x r) := by
  rcases le_total 0 r with hr | hr
  · exact (hx.intersection hr).small
  · rw [boxSlice_of_nonpos _ _ hr]; exact BoxSmall.subsingleton _ _

theorem cancel_scale (hx : BoxWord p x m) (r : ℚ) : BoxRegularMod (boxScale p T r) x := by
  rcases le_total 0 r with hr | hr
  · exact (hx.intersection hr).symm.regularMod
  · rw [boxScale_of_nonpos _ _ hr]; exact BoxRegularMod_one _

theorem regularMod (hx : BoxWord p x m) (r : ℚ) : BoxRegularMod x (boxScale p T r) :=
  (hx.cancel_scale r).swap hx.regular

theorem slice_mul_mem (hx : BoxWord p x m) (y z : T) (r : ℚ) :
    x*z ∈ boxSlice p (x*y) r ↔ z ∈ boxSlice p y r :=
  (hx.regularMod r).cancel _ _

theorem scale_mul_mem (hx : BoxWord p x m) (hr : 0 ≤ r) (hs : 0 ≤ s) (z : T) :
    boxScale p T r * z ∈ boxSlice p x (r+s) ↔ z ∈ boxSlice p x s := by
  rw [boxSlice, boxScale_add _ _ hr hs, boxPair_comm, (hx.cancel_scale r).cancel,
    boxPair_comm, boxSlice]

end BoxWord

theorem box_injective
    {U : Type*} [AddCommGroup U] [Module A U] [Module T U] [IsScalarTower A T U]
    {V : Type*} [AddCommGroup V] [Module A V] [Module T V] [IsScalarTower A T V]
    (hu : BoxSmall p U) (hv : BoxSmall p V)
    (f : U →ₗ[T] V) (hf : Surjective f) (hlen : boxReal p U ≤ boxReal p V) :
    Injective f := by
  have hl := ENNReal.ofReal_le_ofReal hlen
  rw [hu.ofReal_boxReal,hv.ofReal_boxReal] at hl
  exact hu.injective_of_surjective hv (f.restrictScalars A) hf hl

theorem boxIdeal_eq {I J : Ideal T}
    (hi : BoxSmall p (T ⧸ I)) (hj : BoxSmall p (T ⧸ J)) (h : I ≤ J)
    (hlen : boxReal p (T ⧸ I) ≤ boxReal p (T ⧸ J)) :
    I = J := by
  have hf := box_injective hi hj (Submodule.factor h) (Submodule.factor_surjective _) hlen
  refine le_antisymm h fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hf ?_)
  rw [map_zero]
  change Ideal.Quotient.mk J x = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

namespace BoxWord

theorem slice_eq_of_mem (hx : BoxWord p x m) (hy : BoxWord p y m)
    (h : y ∈ boxSlice p x r) : boxSlice p y r = boxSlice p x r := by
  rcases le_total 0 r with hr | hr
  · exact boxIdeal_eq (hy.small _) (hx.small _) ((boxPair_le _).mpr ⟨h, boxSlice_scale _ _ _⟩)
      (by rw [hx.length hr, hy.length hr])
  · simp only [boxSlice_of_nonpos p _ hr]

theorem list {ι : Type*} (L : List ι) {x : ι → T} {m : ι → ℕ} (h : ∀ i ∈ L, BoxWord p (x i) (m i)) :
    BoxWord p (L.map x).prod (L.map m).sum := by
  induction L with
  | nil => exact one ..
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    rw [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)

theorem prod {ι : Type*} (s : Finset ι) {x : ι → T} {m : ι → ℕ}
    (h : ∀ i ∈ s, BoxWord p (x i) (m i)) :
    BoxWord p (∏ i ∈ s, x i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one ..
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

end BoxWord

namespace BoxLetter

theorem word (h : BoxLetter p x) : BoxWord p x 1 :=
  ⟨h.regular, fun hr ↦ .of_regular h.regular (h.cancel_scale _) (h.small _)
    (by rw [Nat.cast_one, one_mul]; exact h.length hr)⟩

theorem of_word (h : BoxWord p x 1) (lift : ∀ y : T, ∃ a : A, x ∣ y - algebraMap _ _ a) :
    BoxLetter p x :=
  ⟨h.regular, h.cancel_scale, lift, h.small, fun hr ↦ by rw [h.length hr, Nat.cast_one, one_mul]⟩

theorem associated (h : BoxLetter p x) (ha : Associated x y) : BoxLetter p y :=
  of_word (h.word.associated ha) fun z ↦
    (h.lift z).imp fun _ hd ↦ ha.symm.dvd.trans hd

theorem slice_eq_of_mem (hx : BoxLetter p x) (hy : BoxLetter p y)
    (h : y ∈ boxSlice p x r) : boxSlice p y r = boxSlice p x r :=
  hx.word.slice_eq_of_mem hy.word h

variable (p) in
theorem p_letter : BoxLetter p (p : A) := by
  have sl (r) : boxSlice p (p : A) r = boxRect p 1 r := (boxRect_one ..).symm
  refine ⟨IsRegular.of_ne_zero (boxP_ne_zero p), ?_, ?_, ?_, ?_⟩
  · intro r
    have := boxBracket_regular_mod p 1 r
    rw [pow_one] at this
    exact this
  · intro y; exact ⟨y, by simp⟩
  · intro r; rw [sl]; exact boxSmall_rect ..
  · intro r hr; rw [sl, boxReal_rect _ _ hr, Nat.cast_one, one_mul]

end BoxLetter

end OAI.ArithmeticGeometry.Langlands
