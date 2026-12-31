module

public import OAI.ArithmeticGeometry.Langlands.PairIntersectionFormula

/-!
# Matches and uniform depth bounds for lists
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

theorem boxPair_mul_mul {x y z a b : T} (ha : a ∈ boxPair x y) (hb : b ∈ boxPair x z) :
    a*b ∈ boxPair x (y*z) := by
  obtain ⟨c,d,rfl⟩ := mem_boxPair.mp ha
  obtain ⟨e,f,rfl⟩ := mem_boxPair.mp hb
  exact mem_boxPair.mpr ⟨c * (e*x+f*z) + e*d*y, d*f, by ring⟩

namespace BoxMatch

theorem mem (h : BoxMatch p x y r) : y ∈ boxSlice p x r := by
  rw [← h.eq]; exact boxPair_right _ _

theorem scale (h : BoxMatch p x y r) : boxScale p T r ∈ boxPair x y := by
  rw [h.eq]; exact boxSlice_scale _ _ _

theorem mem_of_le (h : BoxMatch p x y r) (hle : s ≤ r) : y ∈ boxSlice p x s :=
  boxSlice_mono p (dvd_refl _) hle h.mem

theorem scale_of_ge (h : BoxMatch p x y r) (hle : r ≤ s) : boxScale p T s ∈ boxPair x y :=
  Ideal.mem_of_dvd _ (boxScale_dvd p T hle) h.scale

theorem of_mem (hr : 0 ≤ r) (hy : y ∈ boxSlice p x r) (hs : boxScale p T r ∈ boxPair x y) :
    BoxMatch p x y r :=
  ⟨hr, le_antisymm ((boxPair_le _).mpr ⟨boxSlice_left _ _ _, hy⟩)
    ((boxPair_le _).mpr ⟨boxPair_left _ _,hs⟩)⟩

theorem symm (h : BoxMatch p x y r) (hx : BoxLetter p x) (hy : BoxLetter p y) :
    BoxMatch p y x r :=
  ⟨h.nonneg, by rw [boxPair_comm, h.eq, hx.slice_eq_of_mem hy h.mem]⟩

theorem intersection (h : BoxMatch p x y r) (hx : BoxLetter p x) :
    BoxIntersection p x y (r * Real.log p) := by
  apply BoxIntersection.of_regular hx.regular
  · intro a ha
    apply hx.cancel_scale r
    obtain ⟨b,c,e⟩ := mem_boxPair.mp h.scale
    rw [← e, add_mul, mul_assoc c]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left ..) _) (dvd_mul_of_dvd_right ha _)
  · rw [h.eq]; exact hx.small r
  · rw [h.eq]; exact hx.length h.nonneg

theorem unique (h : BoxMatch p x y r) (hx : BoxLetter p x) (h' : BoxMatch p x y s) :
    r = s := by
  have e := (h.intersection hx).length.symm.trans (h'.intersection hx).length
  exact Rat.cast_injective (mul_right_cancel₀ (boxLog_pos p).ne' e)

theorem mul (h : BoxMatch p x y r) (h' : BoxMatch p x z s) :
    BoxMatch p x (y*z) (r+s) := by
  apply of_mem (add_nonneg h.nonneg h'.nonneg)
  · rw [boxSlice, boxScale_add _ _ h.nonneg h'.nonneg]
    exact boxPair_mul_mul h.mem h'.mem
  · rw [boxScale_add _ _ h.nonneg h'.nonneg]
    exact boxPair_mul_mul h.scale h'.scale

variable (p) in
theorem one (x : T) : BoxMatch p x 1 0 :=
  ⟨le_rfl, by rw [boxSlice, boxScale_zero]⟩

theorem pow (h : BoxMatch p x y r) (n : ℕ) : BoxMatch p x (y^n) (n*r) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact one ..
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

theorem prod {ι : Type*} (s : Finset ι) {y : ι → T} {r : ι → ℚ}
    (h : ∀ i ∈ s, BoxMatch p x (y i) (r i)) :
    BoxMatch p x (∏ i ∈ s, y i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one ..
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

theorem associated {x' y' : T} (h : BoxMatch p x y r) (hx : Associated x x')
    (hy : Associated y y') : BoxMatch p x' y' r := by
  refine ⟨h.nonneg, ?_⟩
  have e := le_antisymm (boxPair_mono hx.dvd hy.dvd)
    (boxPair_mono hx.symm.dvd hy.symm.dvd)
  rw [e, h.eq]
  exact le_antisymm (boxSlice_mono p hx.symm.dvd le_rfl) (boxSlice_mono p hx.dvd le_rfl)

theorem map_of_scale {S : Type*} [CommRing S] [Algebra A S]
    (h : BoxMatch p x y r) (f : T →+* S) (hs : 0 ≤ s)
    (hf : f (boxScale p T r) = boxScale p S s) :
    BoxMatch p (f x) (f y) s := by
  have map {a b c} (ha : a ∈ boxPair b c) : f a ∈ boxPair (f b) (f c) := by
    obtain ⟨d,e,rfl⟩ := mem_boxPair.mp ha
    exact mem_boxPair.mpr ⟨f d, f e, by rw [map_add, map_mul, map_mul]⟩
  apply of_mem hs
  · rw [boxSlice, ← hf]
    exact map h.mem
  · rw [← hf]
    exact map h.scale

theorem map {S : Type*} [CommRing S] [Algebra A S]
    (h : BoxMatch p x y r) (f : T →ₐ[A] S) : BoxMatch p (f x) (f y) r :=
  h.map_of_scale f.toRingHom h.nonneg (f.commutes _)

end BoxMatch

section bounds

omit [Algebra A T] in
private theorem strip {a b u v : T} (hu : u ∈ boxPair a b) (hx : v ∈ boxPair x (b*y))
    (hy : v ∈ boxPair (a*x) y) :
    u*v ∈ boxPair (a*x) (b*y) := by
  obtain ⟨c,d,rfl⟩ := mem_boxPair.mp hu
  rw [add_mul, mul_assoc, mul_assoc]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (boxPair_mul_mem a hx)) (Ideal.mul_mem_left _ _ ?_)
  rw [boxPair_comm]
  rw [boxPair_comm] at hy
  exact boxPair_mul_mem b hy

omit [Algebra A T] in
/-- If one element lies in every pair ideal, linearly many powers suffice for the products. -/
theorem boxPair_pow_upper (L M : List T) (u : T) (n : ℕ) (hn : L.length + M.length ≤ n+1)
    (h : ∀ x ∈ L, ∀ y ∈ M, u ∈ boxPair x y) :
    u ^ n ∈ boxPair L.prod M.prod := by
  induction L generalizing M n with
  | nil => rw [List.prod_nil, boxPair_one_left]; trivial
  | cons x L ih =>
    induction M generalizing n with
    | nil => rw [List.prod_nil, boxPair_comm, boxPair_one_left]; trivial
    | cons y M ihm =>
      rw [List.length_cons, List.length_cons] at hn
      cases n with
      | zero => omega
      | succ n =>
        rw [List.prod_cons, List.prod_cons, pow_succ']
        apply strip (h x List.mem_cons_self y List.mem_cons_self)
        · exact ih (y :: M) n (by rw [List.length_cons]; omega)
            (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))
        · exact ihm n (by rw [List.length_cons]; omega)
            (fun a ha b hb ↦ h a ha b (List.mem_cons_of_mem _ hb))

omit [Algebra A T] in
/-- Converse cutoff. If `M` is longer than `L`, its product inherits
a power at least the difference plus one. -/
theorem boxPair_pow_lower (L M : List T) (u : T) (n : ℕ) (hn : L.length + n ≤ M.length+1)
    (h : ∀ x ∈ L, ∀ y ∈ M, y ∈ boxPair x u) :
    M.prod ∈ boxPair L.prod (u ^ n) := by
  induction M generalizing L n with
  | nil =>
    rw [List.length_nil] at hn
    cases L with
    | nil => rw [List.prod_nil (α := T), boxPair_one_left]; trivial
    | cons x L =>
      rw [List.length_cons] at hn
      have : n = 0 := by omega
      rw [this, pow_zero, boxPair_comm, boxPair_one_left]; trivial
  | cons y M ih =>
    cases L with
    | nil => rw [List.prod_nil, boxPair_one_left]; trivial
    | cons x L =>
      cases n with
      | zero => rw [pow_zero, boxPair_comm, boxPair_one_left]; trivial
      | succ n =>
        rw [List.length_cons, List.length_cons] at hn
        rw [List.prod_cons, List.prod_cons, pow_succ']
        have h' := fun a ha b hb ↦ h a ha b (List.mem_cons_of_mem y hb)
        apply strip (h x List.mem_cons_self y List.mem_cons_self)
        · rw [← pow_succ']
          exact ih L (n+1) (by omega) (fun a ha ↦ h' a (List.mem_cons_of_mem _ ha))
        · exact ih (x :: L) n (by rw [List.length_cons]; omega) h'

variable (p T) in
theorem boxScale_nat_mul (n : ℕ) (hr : 0 ≤ r) :
    boxScale p T (n*r) = boxScale p T r ^ n := by
  rw [boxScale, boxBracket_nat_mul p n hr, map_pow]; rfl

theorem boxPair_upper (L M : List T) (hr : 0 ≤ r)
    (h : ∀ x ∈ L, ∀ y ∈ M, boxScale p T r ∈ boxPair x y)
    (hs : ((L.length : ℚ) + M.length - 1) * r ≤ s) :
    boxScale p T s ∈ boxPair L.prod M.prod := by
  by_cases hl : 1 ≤ L.length + M.length
  · refine Ideal.mem_of_dvd _ ?_ (boxPair_pow_upper L M _ (L.length + M.length - 1) (by omega) h)
    rw [← boxScale_nat_mul _ _ _ hr]
    apply boxScale_dvd
    rwa [Nat.cast_sub hl, Nat.cast_add, Nat.cast_one]
  · have : L = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this, List.prod_nil, boxPair_one_left]; trivial

theorem boxPair_lower (L M : List T) (hr : 0 ≤ r)
    (h : ∀ x ∈ L, ∀ y ∈ M, y ∈ boxSlice p x r)
    (hs : s ≤ ((M.length : ℚ) + 1 - L.length) * r) :
    M.prod ∈ boxSlice p L.prod s := by
  by_cases hl : L.length ≤ M.length + 1
  · have := boxPair_pow_lower L M (boxScale p T r) (M.length + 1 - L.length) (by omega) h
    rw [← boxScale_nat_mul _ _ _ hr, Nat.cast_sub hl, Nat.cast_add, Nat.cast_one] at this
    exact boxSlice_mono p (dvd_refl _) hs this
  · have : (M.length : ℚ) + 1 ≤ L.length := by exact_mod_cast le_of_not_ge hl
    have : s ≤ 0 := hs.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr this) hr)
    rw [boxSlice_of_nonpos p _ this]
    trivial

end bounds
end OAI.ArithmeticGeometry.Langlands

/-!
# Infinitesimal checks for letter lengths

It suffices to check the scale intersection law at all small positive depths.
Intersection with a scale is unchanged perturbing by a multiple of that scale.
-/

namespace OAI.ArithmeticGeometry.Langlands

open Function

variable {p : ℕ} [Fact p.Prime]
variable {T : Type*} [CommRing T] [Algebra (AinfC p) T]
local notation "A" => AinfC p
variable {x y z : T} {r s : ℚ} {d e : ℝ}

theorem boxPair_congr (h : z ∣ x - y) : boxPair x z = boxPair y z := by
  obtain ⟨c, hc⟩ := h
  apply le_antisymm
  · exact (boxPair_le _).mpr ⟨mem_boxPair.mpr ⟨1,c, by linear_combination -hc⟩, boxPair_right _ _⟩
  · exact (boxPair_le _).mpr ⟨mem_boxPair.mpr ⟨1,-c, by linear_combination hc⟩, boxPair_right _ _⟩

theorem BoxIntersection.congr (hx : BoxIntersection p x z d) (h : z ∣ y - x) :
    BoxIntersection p y z d := by
  constructor
  · intro a b he
    obtain ⟨t, ht⟩ := h
    have he' : x*a = z*(b-t*a) := by linear_combination he - a * ht
    obtain ⟨c,rfl,hc⟩ := hx.syzygy he'
    exact ⟨c,rfl, by linear_combination hc - c * ht⟩
  · rw [boxPair_congr h]; exact hx.small
  · rw [boxPair_congr h]; exact hx.length

variable {m : ℕ}

theorem BoxWord.of_small (hx : IsRegular x) (hs : 0 < s)
    (h : ∀ r : ℚ, 0 ≤ r → r ≤ s →
      BoxIntersection p x (boxScale p T r) (m * (r * Real.log p))) :
    BoxWord p x m := by
  refine ⟨hx, ?_⟩
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (r / s)
  have hn0 : (0 : ℚ) < n := (div_nonneg hr hs.le).trans_lt hn
  let t : ℚ := r / n
  have ht : 0 ≤ t := div_nonneg hr hn0.le
  have ht' : t ≤ s := by
    rw [div_lt_iff₀ hs, mul_comm] at hn
    exact (div_lt_iff₀ hn0).mpr hn |>.le
  have req : r = n*t := by unfold t; rw [mul_div_cancel₀ _ hn0.ne']
  rw [req, boxScale_nat_mul _ _ n ht, Rat.cast_mul, Rat.cast_natCast, mul_assoc (n : ℝ),
    mul_left_comm (m : ℝ)]
  exact (h t ht ht').pow_right n

theorem BoxWord.congr (hx : BoxWord p x m) (hy : IsRegular y)
    (hs : 0 < s) (h : boxScale p T s ∣ y - x) :
    BoxWord p y m :=
  BoxWord.of_small hy hs fun _ hr hle ↦
    (hx.intersection hr).congr ((boxScale_dvd _ _ hle).trans h)

variable {a : AinfC p}

theorem BoxLetter.congr_base (ha : BoxLetter p a) {b : A} (hs : 0 < s)
    (h : boxBracket p s ∣ b - a) :
    BoxLetter p b := by
  have hb : b ≠ 0 := by
    intro e
    have hreg := ((ha.word.intersection hs.le).congr h).regularMod
    have hu : boxBracket p s ∣ (1 : A) := hreg 1 (by simp [e])
    have : (1 : A) ∈ boxRect p 1 s := Ideal.mem_of_dvd _ hu (boxRect_bracket p _ s)
    rw [mem_boxRect_one, boxVal_one] at this
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast hs) (boxLog_pos p))).not_ge this
  refine BoxLetter.of_word (ha.word.congr (IsRegular.of_ne_zero hb) hs h) ?_
  intro y; exact ⟨y, by simp⟩

variable (p) in
theorem boxLetter_p_sub (hs : 0 < s) : BoxLetter p ((p : A) - boxBracket p s) :=
  (BoxLetter.p_letter p).congr_base hs ⟨-1, by ring⟩

end OAI.ArithmeticGeometry.Langlands
