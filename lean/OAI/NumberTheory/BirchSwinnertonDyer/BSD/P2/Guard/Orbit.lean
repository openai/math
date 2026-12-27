module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Geometry

/-!
# Deck orbits and charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set
open scoped ENNReal

namespace BSD.P2.Guard

variable {F : Level}

@[simp] lemma none_mem_points (s : Set F.Time) : none ∈ points s := mem_insert _ _

@[simp] lemma some_mem_points {s : Set F.Time} {x} : some x ∈ points s ↔ x ∈ s := by
  simp [points]

section Finite

variable (w : FPlace F)

/-- Deck period. -/
lemma log_two_le_period : Real.log 2 ≤ period w :=
  Real.log_le_log (by norm_num) (by exact_mod_cast w.p.property.two_le)

lemma period_pos : 0 < period w :=
  (Real.log_pos (by norm_num)).trans_le (log_two_le_period w)

lemma period_ne_zero : period w ≠ 0 := (period_pos w).ne'

lemma index_pos : 0 < index w := Nat.card_pos

lemma index_ne_zero : index w ≠ 0 := (index_pos w).ne'

@[simp] lemma coe_deckGroup : (deckGroup w : Set F.Time) = deck w := rfl

variable {x y z : F.Time}

lemma mem_deck :
    x ∈ deck w ↔ ∃ k : ℤ, x.t = k * period w ∧ x.g ∈ w.frobCoset ℚ k :=
  Iff.rfl

lemma mem_orbit : y ∈ orbit w x ↔ SameOrbit w x y := Iff.rfl

lemma sameOrbit_def : SameOrbit w x y ↔ x⁻¹ * y ∈ deck w := Iff.rfl

lemma sameOrbit_iff :
    SameOrbit w x y ↔ ∃ k : ℤ, y.t - x.t = k * period w ∧ x.g⁻¹ * y.g ∈ w.frobCoset ℚ k := by
  simp [sameOrbit_def, mem_deck, sub_eq_neg_add]

@[refl, simp] lemma SameOrbit.refl (x) : SameOrbit w x x := by
  simpa only [sameOrbit_def, inv_mul_cancel] using! (deckGroup w).one_mem

@[simp] lemma self_mem_orbit (x) : x ∈ orbit w x := SameOrbit.refl w x

variable {w}

@[symm] lemma SameOrbit.symm (h : SameOrbit w x y) : SameOrbit w y x := by
  simpa only [mul_inv_rev, inv_inv] using! (deckGroup w).inv_mem h

lemma SameOrbit.trans (h : SameOrbit w x y) (k : SameOrbit w y z) : SameOrbit w x z := by
  simpa only [mul_assoc, mul_inv_cancel_left] using! (deckGroup w).mul_mem h k

lemma SameOrbit.orbit_eq (h : SameOrbit w x y) : orbit w x = orbit w y :=
  ext fun _ => ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

lemma orbit_eq_of_mem (h : y ∈ orbit w x) : orbit w y = orbit w x :=
  (SameOrbit.orbit_eq h).symm

lemma sameOrbit_iff_of_time {k : ℤ} (ht : y.t - x.t = k * period w) :
    SameOrbit w x y ↔ x.g⁻¹ * y.g ∈ w.frobCoset ℚ k := by
  refine (sameOrbit_iff w).trans ⟨?_, fun h => ⟨k, ht, h⟩⟩
  rintro ⟨m, hm, h⟩
  have : k = m := by exact_mod_cast mul_right_cancel₀ (period_ne_zero w) (ht.symm.trans hm)
  exact this.symm ▸ h

lemma sameOrbit_iff_of_eq (ht : x.t = y.t) :
    SameOrbit w x y ↔ x.g⁻¹ * y.g ∈ w.inertiaOver ℚ := by
  rw [sameOrbit_iff_of_time (k := 0) (by simp [ht]), FPlace.frobCoset_zero]
  rfl

lemma SameOrbit.place (h : SameOrbit w x y) : x.g • w = y.g • w := by
  obtain ⟨_, _, h⟩ := (sameOrbit_iff w).mp h
  rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul]
  exact FPlace.mem_decompOver.mp (w.frobCoset_subset ℚ h)

lemma SameOrbit.place' (h : SameOrbit w x y) :
    x.g • Place.finite w = y.g • Place.finite w :=
  congrArg Place.finite h.place

lemma SameOrbit.t_eq (h : SameOrbit w x y) (hsmall : |y.t - x.t| < period w) :
    x.t = y.t := by
  obtain ⟨k, hk, _⟩ := (sameOrbit_iff w).mp h
  rw [hk, abs_mul, abs_of_pos (period_pos w), mul_lt_iff_lt_one_left (period_pos w)] at hsmall
  have hk' : |k| < 1 := by exact_mod_cast hsmall
  have : k = 0 := by rw [abs_lt] at hk'; omega
  subst k
  simpa [sub_eq_zero, eq_comm] using hk

lemma SameOrbit.mul_left (h : SameOrbit w x y) (z) : SameOrbit w (z*x) (z*y) := by
  simpa [sameOrbit_def, mul_assoc] using h

@[simp] lemma sameOrbit_mul_left_iff :
    SameOrbit w (z*x) (z*y) ↔ SameOrbit w x y := by
  simp [sameOrbit_def, mul_assoc]

variable (w)

def wind (x : F.Time) (k : ℤ) (σ : F.G) : F.Time :=
  ⟨x.t + k * period w, x.g * σ⟩

@[simp] lemma wind_t (k : ℤ) (σ) : (wind w x k σ).t = x.t + k * period w := rfl

@[simp] lemma wind_g (k : ℤ) (σ) : (wind w x k σ).g = x.g * σ := rfl

lemma wind_orbit (k : ℤ) {σ} (h : σ ∈ w.frobCoset ℚ k) :
    wind w x k σ ∈ orbit w x := by
  rw [mem_orbit, sameOrbit_iff_of_time (k := k) (by simp), wind_g, inv_mul_cancel_left]
  exact h

lemma wind_inj {k m : ℤ} {σ τ} (h : wind w x k σ = wind w x m τ) : k = m ∧ σ = τ := by
  constructor
  · simpa [mul_left_inj' (period_ne_zero w)] using congrArg TimeType.t h
  · simpa using congrArg TimeType.g h

lemma mem_orbit_iff : y ∈ orbit w x ↔ ∃ k, ∃ σ ∈ w.frobCoset ℚ k, wind w x k σ = y := by
  constructor
  · rw [mem_orbit, sameOrbit_iff]
    rintro ⟨k,hk,h⟩
    exact ⟨k,_,h,TimeType.ext (by simp [← hk]) (by simp)⟩
  · rintro ⟨k,σ,h,rfl⟩; exact wind_orbit w k h

/-- Parameterize an orbit by winding number and coset element. -/
def windEquiv (x : F.Time) : (Σ k : ℤ, w.frobCoset ℚ k) ≃ orbit w x :=
  Equiv.ofBijective (fun p => ⟨wind w x p.1 p.2, wind_orbit w _ p.2.prop⟩) <| by
    constructor
    · rintro ⟨k,σ⟩ ⟨m,τ⟩ h
      obtain ⟨rfl,h⟩ := wind_inj w (congrArg Subtype.val h)
      obtain rfl := Subtype.ext h
      rfl
    · rintro ⟨y,h⟩
      obtain ⟨k,σ,hσ,rfl⟩ := (mem_orbit_iff w).mp h
      exact ⟨⟨k,σ,hσ⟩, rfl⟩

@[simp] lemma windEquiv_apply_coe (p) :
    (windEquiv w x p).val = wind w x p.1 p.2 := rfl

instance : Countable (orbit w x) := (windEquiv w x).symm.injective.countable

lemma tsum_orbit (x : F.Time) (f : F.Time → ℝ≥0∞) :
    ∑' y : orbit w x, f y =
    ∑' k : ℤ, ∑' σ : w.frobCoset ℚ k, f (wind w x k σ) := by
  rw [← (windEquiv w x).tsum_eq, ← ENNReal.tsum_sigma]
  rfl

variable {w}

/-- Any subset of an orbit with all pairwise time differences strictly less
than `m` periods has at most `m` times the inertia cardinality of elements.
No closed-interval slack. -/
lemma orbit_ncard {A : Set F.Time} (hA : A ⊆ orbit w x) {m : ℕ}
    (h : ∀ y ∈ A, ∀ z ∈ A, z.t - y.t < m * period w) :
    A.Finite ∧ A.ncard ≤ m * index w := by
  let B : Set ℤ := {k | ∃ σ ∈ w.frobCoset ℚ k, wind w x k σ ∈ A}
  have hb {k l} (hk : k ∈ B) (hl : l ∈ B) : l - k < (m : ℤ) := by
    obtain ⟨_, _, hk'⟩ := hk
    obtain ⟨_, _, hl'⟩ := hl
    specialize h _ hk' _ hl'
    rw [wind_t, wind_t, add_sub_add_left_eq_sub, ← sub_mul,
      mul_lt_mul_iff_left₀ (period_pos w)] at h
    exact_mod_cast h
  let J := Finset.Ico (sInf B) (sInf B + (m : ℤ))
  have sub {k} (hk : k ∈ B) : k ∈ J := by
    have bd : BddBelow B := ⟨k-m, fun l hl => by have := hb hl hk; omega⟩
    have := hb (Int.csInf_mem ⟨k,hk⟩ bd) hk
    exact Finset.mem_Ico.mpr ⟨csInf_le bd hk, by omega⟩
  let f : (Σ k : J, w.frobCoset ℚ k) → F.Time :=
    fun p => wind w x p.1 p.2
  have hsub : A ⊆ range f := by
    intro y hy
    obtain ⟨k,σ,hσ,rfl⟩ := (mem_orbit_iff w).mp (hA hy)
    exact ⟨⟨⟨k, sub ⟨σ,hσ,hy⟩⟩, σ,hσ⟩, rfl⟩
  refine ⟨(finite_range f).subset hsub, le_trans (ncard_le_ncard hsub) ?_⟩
  rw [← image_univ]
  refine le_trans (ncard_image_le finite_univ) ?_
  rw [ncard_univ, Nat.card_sigma]
  simp only [FPlace.card_frobCoset]
  simp [J, index]

end Finite

section Arch

variable (w : IPlace F) (g : F.G)

lemma conj_ne_one : w.conjOver ℚ ≠ 1 := by
  rw [Ne, IPlace.conjOver_eq_one_iff (IPlace.isReal_rat _)]
  exact NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
    (NumberField.IsTotallyComplex.isComplex _)

lemma mul_conj_ne : g * w.conjOver ℚ ≠ g :=
  fun h => conj_ne_one w (mul_left_cancel (h.trans (mul_one g).symm))

lemma mul_conj_mul_conj : g * w.conjOver ℚ * w.conjOver ℚ = g := by
  rw [mul_assoc, ← sq, w.conjOver_sq ℚ, mul_one]

lemma mem_chart {x : F.Time} : x ∈ chart w g ↔ x.g • w = g • w := by
  rw [eq_comm, ← eq_inv_smul_iff, ← mul_smul, eq_comm, IPlace.smul_eq_iff]
  simp [chart, inv_mul_eq_iff_eq_mul]

lemma mul_conj_smul : (g * w.conjOver ℚ) • w = g • w := by
  rw [mul_smul, IPlace.smul_eq_iff.mpr (Or.inr rfl)]

lemma chart_mul_conj : chart w (g * w.conjOver ℚ) = chart w g :=
  ext fun _ => by rw [mem_chart, mem_chart, mul_conj_smul]

@[simp] lemma coord_none : coord g none = 0 := rfl

lemma abs_coord_some (x : F.Time) : |coord g (some x)| = Real.exp (-x.t) := by
  rw [coord]
  split <;> simp [abs_of_pos (Real.exp_pos _)]

@[simp] lemma coord_some_mk (t : ℝ) : coord g (some ⟨t,g⟩) = Real.exp (-t) := by
  simp [coord]

@[simp] lemma coord_some_conj (t : ℝ) :
    coord g (some ⟨t,g * w.conjOver ℚ⟩) = - Real.exp (-t) := by
  simp only [coord, _root_.ite_eq_right (mul_conj_ne w g)]

lemma coord_mul_conj {x} (hx : x ∈ points (chart w g)) :
    coord (g * w.conjOver ℚ) x = -coord g x := by
  cases x with
  | none => simp
  | some x =>
    rcases some_mem_points.mp hx with hx|hx
    · rw [coord, coord, _root_.ite_eq_left hx, _root_.ite_eq_right (hx.trans_ne (mul_conj_ne w g).symm)]
    · rw [coord, coord, _root_.ite_eq_left hx, _root_.ite_eq_right (hx.trans_ne (mul_conj_ne w g)), neg_neg]

lemma coord_some_ne (x : F.Time) : coord g (some x) ≠ 0 :=
  abs_pos.mp (abs_coord_some g x ▸ Real.exp_pos _)

lemma coord_some_pos (x : F.Time) : 0 < coord g (some x) ↔ x.g = g := by
  rw [coord]
  split <;> simp [*, Real.exp_pos, (Real.exp_pos _).not_gt]

lemma injOn_coord : InjOn (coord g) (points (chart w g)) := by
  rintro (_|x) hx (_|y) hy h
  · rfl
  · exact (coord_some_ne g y h.symm).elim
  · exact (coord_some_ne g x h).elim
  congr 1
  refine TimeType.ext ?_ ?_
  · simpa [abs_coord_some] using congrArg abs h
  · have hh : x.g = g ↔ y.g = g := by rw [← coord_some_pos, h, coord_some_pos]
    by_cases hxg : x.g = g
    · exact hxg.trans (hh.mp hxg).symm
    · exact ((some_mem_points.mp hx).resolve_left hxg).trans
        ((some_mem_points.mp hy).resolve_left (hh.not.mp hxg)).symm

end Arch

end BSD.P2.Guard

end OAI.NumberTheory.BirchSwinnertonDyer
