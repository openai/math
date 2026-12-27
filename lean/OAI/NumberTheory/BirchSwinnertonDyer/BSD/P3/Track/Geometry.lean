module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

/-!
# Tilted slot

Permanent reserved pin. Widening geometry to compute the reserved slot
after decreasing by a tracking stamp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
open P2 SharedCat
open scoped Cut

namespace RootOrder
scoped instance {I : Type} [LinearOrder I] : LinearOrder (Option I) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl a := by cases a <;> simp
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp; exact le_trans
  le_antisymm a b := by cases a <;> cases b <;> simp; exact le_antisymm
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> simp; exact le_of_lt
  le_total a b := by cases a <;> cases b <;> simp; exact le_total ..
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := inferInstance
  min := min
  max := max
  min_def a b := by cases a <;> cases b <;> simp [min_def, apply_ite some]
  max_def a b := by cases a <;> cases b <;> simp [max_def, apply_ite some]
  compare := compare
  compare_eq_compareOfLessAndEq a b := by
    cases a <;> cases b <;> simp [compareOfLessAndEq]
    · rfl
    · rfl
    · rename_i x y
      change compare x y = _
      rw [LinearOrder.compare_eq_compareOfLessAndEq]
      simp [compareOfLessAndEq]
end RootOrder

variable {I : Type} {p : Nat.Primes}

def dur (p : Nat.Primes) (b : ℝ) : NNReal :=
  ⟨max b 0 / Phase.period p, div_nonneg (le_max_right ..) (Phase.period_pos _).le⟩

theorem dur_mul (p : Nat.Primes) (b : ℝ) :
    (dur p b : ℝ) * Real.log p = max b 0 :=
  div_mul_cancel₀ _ (Phase.period_pos p).ne'

def seat (p : Nat.Primes) (b : ℝ) : Cut (Root I) :=
  window p none (dur p b)

theorem seat_wet (p : Nat.Primes) (b : ℝ) :
    seat (I := I) p b = unaryCut none (wet p b) := by
  apply Subtype.ext
  rw [seat, coe_window, Pole.window_eq, dur_mul]
  rfl

theorem wsector_val (b : ℝ) (S : TopologicalSpace.Clopens (PhasePlace p)) :
    Pole.wsector S (dur p b) = max b 0 • Pole.sector (.finite p) S := by
  ext z
  rw [Pole.smul_apply]
  cases z with
  | inl w =>
    rw [Pole.wsector_inl, dur_mul]
    split
    · next hw =>
        erw [Pole.sector_lab _ _ ⟨w,hw⟩]
        simp
    · next hw => rw [Pole.sector_off]; simp; simpa using! hw
  | inr => rw [Pole.wsector_inr, Pole.sector_off]; simp; simp

theorem wedge_val (b : ℝ) {n} (B : PhaseBlock p n) :
    wedge (I := I) b B = wsector B.places none (dur p b) := by
  apply Subtype.ext
  rw [coe_wsector, wsector_val]
  rfl

variable [Finite I]

/-- Positive leftover width wherever there is a non-null seam to z. -/
structure Warm (D : Root I) : Prop where
  fits : Fits (shapeZ D)
  atZero (i : I) : (shapeZ D).1 i = 0 → D.seam (some i) none ∈ nulls Seam

variable {D : Root I}

theorem Warm.allow (hw : Warm D) (i) :
    ∃ a b, Allowance (D.seam (some i) none) a b ∧ a ≤ D.width (some i) := by
  rcases (hw.fits.nn i).eq_or_lt with h | h
  · exact ⟨_, _, .of_null (hw.atZero i h.symm), hw.fits.nn i⟩
  exact ⟨_,_, Seam.allow_allowance _ _, Seam.allow_mu _ h⟩

theorem Warm.bill (hw : Warm D) :
    ∃ c, D.seam.Bill Set.univ c ∧ ∀ i, SeamTuple.due Set.univ c (some i) ≤ D.width (some i) := by
  choose a b ha using hw.allow
  let c : Option I → Option I → ℝ := fun
    | some i, none => a i
    | none, some i => b i
    | _, _ => 0
  refine ⟨c, ⟨?_, fun _ _ => Set.toFinite _⟩, ?_⟩
  · rintro (_|i) _ (_|j) _
    · simp [c]
    · simpa using (ha j).1.rev
    · exact (ha i).1
    · exact .of_null (hw.fits.null i j)
  · intro i
    unfold SeamTuple.due
    rw [finsum_mem_univ, finsum_eq_single _ none]
    · exact (ha i).2
    · rintro (_|_) h
      · cases h rfl
      rfl

theorem Warm.bilateral (hw : Warm D) (p) (b) :
    ∃ q : Cut Pole, apart q.val (wet p b).val ∧
      (D + Twist.unary none q.val).Wide ∧
      (D + Twist.unary none q.val - (seat p b).val).Wide := by
  obtain ⟨c,hc,h⟩ := hw.bill
  let x := SeamTuple.due Set.univ c none + mass (wet p b).val - D.width none
  let q := dry (max x 0)
  rw [seat_wet, coe_unaryCut]
  have wide : (D + Twist.unary none q.val - Twist.unary none (wet p b).val).Wide := by
    apply Twist.wide_iff.mpr
    refine ⟨c, by simpa using hc, ?_⟩
    rintro (_|i)
    · have he : mass q.val = max x 0 := mass_dry (le_max_right ..)
      simp [he]
      change _ ≤ _ - mass (wet p b).val
      linarith [show SeamTuple.due Set.univ c none + mass (wet p b).val - D.width none ≤
        max x 0 from le_max_left ..]
    · simpa using h i
  exact ⟨q, Apart.symm ((local_wet ..).apart (away_dry ..)),
    by simpa using wide.add_unary none (wet p b).property, wide⟩

omit [Finite I] in
@[simp] theorem seam_hang_none (r : Pole) (d : Plain I) (i) :
    (hang r d).seam i none = 0 := by simp [hang]

theorem warm_hang (r : Pole) (d : Plain I) (h : Fits (shape d)) : Warm (hang r d) :=
  ⟨by simpa using h, by simp⟩

theorem Warm.downAux (hw : Warm D) (i : I) (r : ℝ)
    (h : Fits (shapeZ D - bar i r)) (hr : 0 ≤ r) (hn : D.seam (some i) none ∈ nulls Seam) :
    Warm (D - (stamp i (aux r)).val) := by
  have e : shapeZ (D - (stamp i (aux r)).val) = shapeZ D - bar i r := by
    simp [aux, stamp_pin, mass_dry hr]
  constructor
  · rwa [e]
  intro j hz
  rw [e] at hz
  simp only [aux, stamp_pin, coe_unaryCut]
  by_cases hj : j = i
  · simpa [hj] using hn
  · simpa using hw.atZero j (by simpa [hj] using hz)

theorem Warm.downStamp (hw : Warm D) (i : I) (x : Stamp)
    (h : Fits (shapeZ D - bar i (weight x))) (hr : weight x < (shapeZ D).1 i) :
    Warm (D - (stamp i x).val) := by
  constructor
  · simpa using h
  intro j hz
  by_cases hj : j = i
  · subst j
    simp at hz
    linarith
  · simpa [stamp, SeamTuple.pair_outside, hj] using hw.atZero j (by simpa [hj] using hz)

section
variable {r : Pole} {d : Plain I}

theorem Fits.plain_null (hd : Fits (shape d)) : d.Null := hd.null

theorem Fits.plain_wide (hd : Fits (shape d)) : d.Wide :=
  hd.plain_null.wide_iff.mpr hd.nn

theorem Fits.hang_wide (hd : Fits (shape d)) (hr : 0 ≤ mass r) :
    (hang r d).Wide := hd.plain_wide.inflate free hr

theorem drain (hd : Fits (shape d)) (hr : 0 ≤ mass r) (p) :
    let U := hang r d - (seat p (mass r)).val
    U.Null ∧ U.Wide ∧ U.width none = 0 := by
  rw [seat_wet, coe_unaryCut]
  intro U
  have hn : U.Null := by
    unfold U Twist.Null
    simp only [Twist.seam_sub, Twist.seam_unary, sub_zero]
    exact hd.plain_null.inflate r free
  have hz : U.width none = 0 := by
    have hw : mass (wet p (mass r)).val = mass r := mass_wet p hr
    simp [U, hang, Twist.width_inflate_outside]
    exact sub_eq_zero.mpr hw.symm
  refine ⟨hn, hn.wide_iff.mpr ?_, hz⟩
  rintro (_|i)
  · exact hz.ge
  · change 0 ≤ U.width (some i)
    simpa [U, -shapeZ_hang] using! (show 0 ≤ (shapeZ (hang r d)).1 i by rw [shapeZ_hang]; exact hd.nn i)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
