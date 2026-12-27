module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Jet

/-!
# Shifting and dividing by coordinate powers
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {ι : Type} (P : ι → Pencil)

namespace MMon

/-- Shift every exponent pair. -/
@[expose] def shift (x y : ι → ℕ) (m : MMon P) : MMon P :=
  fun i => (m i).shift (x i) (y i)

@[simp] lemma shift_apply (x y m i) : shift P x y m i = (m i).shift (x i) (y i) := rfl

lemma shift_injective (x y) : Function.Injective (shift P x y) :=
  fun _ _ h => funext fun i => PencilMon.shift_injective _ _ (congrFun h i)

@[simp] lemma shift_zero (m) : shift P 0 0 m = m := rfl

lemma shift_add (x x' y y' m) :
    shift P (x + x') (y + y') m = shift P x' y' (shift P x y m) := by
  funext i
  simp [PencilMon.shift, add_assoc]

@[simp] lemma weight_shift (x y m) :
    weight P (shift P x y m) = weight P m + (x + y) := by
  ext
  simp [weight_apply, add_assoc]

lemma range_shift (x y m) :
    m ∈ Set.range (shift P x y) ↔ ∀ i, x i ≤ (m i).x ∧ y i ≤ (m i).y := by
  constructor
  · rintro ⟨m,rfl⟩ i
    simp [PencilMon.shift]
  · intro h
    refine ⟨fun i => ⟨(m i).gen, (m i).x - x i, (m i).y - y i⟩, ?_⟩
    ext i <;> simp [PencilMon.shift, (h i).1, (h i).2]

end MMon

namespace Sec

/-- Coordinate monomial as section. -/
@[expose] def XY (x y : ι → ℕ) : Sec P :=
  ofMon P (MMon.shift P x y (MMon.one P))

lemma pure_XY (x y) : (XY P x y).Pure (x+y) := by
  simpa [XY] using pure_ofMon P (MMon.shift P x y (MMon.one P))

@[simp] lemma XY_ne_zero (x y) : XY P x y ≠ 0 := ofMon_ne_zero P _

@[simp] lemma XY_zero : XY P 0 0 = 1 := rfl

variable {P}

/-- Undo multiplication by the coordinate monomial (and truncate). -/
def unshift (x y : ι → ℕ) (s : Sec P) : Sec P :=
  ofCoeff P (Finsupp.comapDomain (MMon.shift P x y) s.coeff (MMon.shift_injective P x y).injOn)

@[simp] lemma coeff_unshift (x y) (s : Sec P) (m) :
    (unshift x y s).coeff m = s.coeff (MMon.shift P x y m) := by
  simp [unshift, Finsupp.comapDomain_apply]

lemma Pure.unshift {s : Sec P} {d} (hs : s.Pure d) (x y) :
    (s.unshift x y).Pure (d - (x+y)) := by
  intro m hm
  rw [coeff_unshift] at hm
  rw [← hs _ hm, MMon.weight_shift]
  ext
  simp

variable [Finite ι] (P)

lemma ofMon_mul_XY (m x y) :
    ofMon P m * XY P x y = ofMon P (MMon.shift P x y m) := by
  classical
  cases nonempty_fintype ι
  apply Sec.ext
  intro u
  simp [XY, coeff_ofMon_mul_ofMon, Pencil.times_mOne_shift, Finsupp.single_apply,
    Finset.prod_boole, funext_iff]

lemma XY_add (x x' y y') :
    XY P (x+x') (y+y') = XY P x y * XY P x' y' := by
  rw [XY, XY, MMon.shift_add, ofMon_mul_XY]

lemma order_XY (x y i p) :
    (XY P x y).order i p =
      x i • ((P i).tX p).order + y i • ((P i).tY p).order := by
  simp [XY, order_ofMon, PencilData.term_shift, PowerSeries.order_mul, PowerSeries.order_pow]

omit [Finite ι] in
lemma order_XY_ne_top (x y i p) : (XY P x y).order i p ≠ ⊤ :=
  ((pure_XY P x y).order_le (XY_ne_zero P x y) i p).trans_lt (by exact _root_.ENat.natCast_lt_top _) |>.ne

variable {P}

lemma coeff_mul_XY_shift (s : Sec P) (x y m) :
    (s * XY P x y).coeff (MMon.shift P x y m) = s.coeff m := by
  classical
  conv_lhs => rw [← sum_ofMon s]
  simp [Finset.sum_mul, ofMon_mul_XY, Finsupp.single_apply,
    (MMon.shift_injective P x y).eq_iff, mem_support]
  exact Eq.symm

lemma coeff_mul_XY_eq_zero (s : Sec P) {x y m} (h : m ∉ Set.range (MMon.shift P x y)) :
    (s * XY P x y).coeff m = 0 := by
  classical
  rw [← sum_ofMon s]
  simp only [Set.mem_range, not_exists] at h
  simp [Finset.sum_mul, ofMon_mul_XY, h]

@[simp] lemma unshift_mul (s : Sec P) (x y) : (s * XY P x y).unshift x y = s :=
  Sec.ext fun _ => by rw [coeff_unshift, coeff_mul_XY_shift]

variable {s : Sec P} {x y d : ι → ℕ}

lemma mul_unshift_iff :
    s.unshift x y * XY P x y = s ↔ ∀ m, s.coeff m ≠ 0 → m ∈ Set.range (MMon.shift P x y) := by
  constructor
  · intro h m hm
    by_contra hh
    apply hm
    rw [← h, coeff_mul_XY_eq_zero _ hh]
  · intro h
    apply Sec.ext
    intro m
    by_cases hm : m ∈ Set.range (MMon.shift P x y)
    · obtain ⟨_,rfl⟩ := hm
      rw [coeff_mul_XY_shift, coeff_unshift]
    · rw [coeff_mul_XY_eq_zero _ hm]
      exact (not_not.mp (mt (h m) hm)).symm

lemma XY_dvd_iff : XY P x y ∣ s ↔ s.unshift x y * XY P x y = s := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [mul_comm (XY ..), unshift_mul]
  · intro h
    rw [← h]
    exact dvd_mul_left ..

private lemma step (hs : s.Pure d) (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1)
    (h : ∀ i p, (XY P x y).order i p ≤ s.order i p) :
    s.unshift x y * XY P x y = s := by
  rw [mul_unshift_iff]
  intro m hm
  rw [MMon.range_shift]
  intro i
  rw [s.coeff_eq_slice m i] at hm
  have h' (p) := (s.le_order.mp (h i p) m)
  simp only [order_XY] at h'
  constructor
  · rcases (hx i).eq_or_lt with e|e
    · rw [e]
      simp only [e, one_smul] at h'
      exact (P i).good.divisible_X _ _ (hs.slice i m)
        (fun p => le_self_add.trans (h' p)) _ hm
    · omega
  · rcases (hy i).eq_or_lt with e|e
    · rw [e]
      simp only [e, one_smul] at h'
      exact (P i).good.divisible_Y _ _ (hs.slice i m)
        (fun p => le_add_self.trans (h' p)) _ hm
    · omega

/-- Divisibility criterion via vanishing orders. -/
lemma Pure.XY_dvd (hs : s.Pure d)
    (h : ∀ i p, (XY P x y).order i p ≤ s.order i p) :
    XY P x y ∣ s := by
  obtain ⟨n,hn⟩ : ∃ n, ∀ i, max (x i) (y i) ≤ n :=
    Finite.exists_le (fun i => max (x i) (y i))
  induction n generalizing x y s d with
  | zero =>
    simp at hn
    rw [show x = 0 from funext fun i => (hn i).1,
      show y = 0 from funext fun i => (hn i).2, XY_zero]
    exact one_dvd _
  | succ n ih =>
    let X i := min (x i) 1
    let Y i := min (y i) 1
    have e : XY P x y = XY P (x-X) (y-Y) * XY P X Y := by
      rw [← XY_add]
      congr 1 <;> ext <;> simp [X, Y]
    simp only [e, order_mul] at h
    have k : s.unshift X Y * XY P X Y = s :=
      step hs (fun _ => min_le_right ..) (fun _ => min_le_right ..)
        (fun i p => le_add_self.trans (h i p))
    rw [e, ← k]
    refine mul_dvd_mul (ih (hs.unshift X Y) (fun i p => ?_) (fun i => ?_)) dvd_rfl
    · rw [← ENat.add_le_add_iff_right (order_XY_ne_top P X Y i p),
        ← order_mul (s.unshift X Y), k]
      exact h i p
    · simp only [X, Y, Pi.sub_apply]
      specialize hn i
      omega

lemma Pure.XY_dvd_iff (hs : s.Pure d) :
    XY P x y ∣ s ↔ ∀ i p, (XY P x y).order i p ≤ s.order i p := by
  refine ⟨?_, hs.XY_dvd⟩
  rintro ⟨_,rfl⟩ i p
  rw [order_mul]
  exact le_self_add

lemma Pure.unshift_mul_XY (hs : s.Pure d)
    (h : ∀ i p, (XY P x y).order i p ≤ s.order i p) :
    s.unshift x y * XY P x y = s :=
  Sec.XY_dvd_iff.mp (hs.XY_dvd h)

end Sec

namespace Pencil

variable (Q : Pencil)

private theorem exists_divTerm (m : Q.Mon) :
    ∃ D : Q.Point →₀ ℕ, (∀ p, (Q.term p m).order = (D p : ℕ∞)) ∧
      D.sum (fun _ n => n) = Q.weight m * Q.deg := by
  simpa using Q.good.divisor _ _ (PencilData.pure_single (m := m) rfl 1) (by simp)

/-- Zero divisor of a monomial. -/
def divTerm (m : Q.Mon) : Q.Point →₀ ℕ := (Q.exists_divTerm m).choose

lemma order_term (p m) : (Q.term p m).order = (Q.divTerm m p : ℕ∞) :=
  (Q.exists_divTerm m).choose_spec.1 p

lemma sum_divTerm (m) :
    (Q.divTerm m).sum (fun _ n => n) = Q.weight m * Q.deg :=
  (Q.exists_divTerm m).choose_spec.2

/-- Zero divisor of X. -/
@[expose] def divX := Q.divTerm Q.mX
/-- Zero divisor of Y. -/
@[expose] def divY := Q.divTerm Q.mY

lemma order_tX (p) : (Q.tX p).order = (Q.divX p : ℕ∞) := by
  rw [← Q.term_mX, Q.order_term]; rfl

lemma order_tY (p) : (Q.tY p).order = (Q.divY p : ℕ∞) := by
  rw [← Q.term_mY, Q.order_term]; rfl

lemma sum_divX : Q.divX.sum (fun _ n => n) = Q.deg := by
  simp [divX, sum_divTerm]

lemma sum_divY : Q.divY.sum (fun _ n => n) = Q.deg := by
  simp [divY, sum_divTerm]

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
