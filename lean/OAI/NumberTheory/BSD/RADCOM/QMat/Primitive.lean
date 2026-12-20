module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Entries
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Color

/-!
# Normalized wall directions

For every rational (entrywise `qRat`) nonzero row choose its primitive,
positively oriented representative, and rational scaling factor.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QMat

open scoped Quaternion

variable {ι κ : Type}

/-- Integer row with a right inverse over the integers. -/
structure Primitive (v : QRow ι) : Prop where
  int : v.EntriesIn qInt
  exists_section : ∃ w : QCol ι, w.EntriesIn qInt ∧ v * w = 1

variable {v v' : QRow ι}

lemma Primitive.rat (h : v.Primitive) : v.EntriesIn qRat :=
  fun i j => qInt_subset_qRat (h.int i j)

lemma Primitive.ne (h : v.Primitive) : v ≠ 0 := by
  obtain ⟨w, _, e⟩ := h.exists_section
  rintro rfl
  have := congrArg (fun x : QMat Unit Unit => x () ()) e
  simp [one_apply] at this

lemma Primitive.neg (h : v.Primitive) : (-v).Primitive := by
  obtain ⟨w, hw, e⟩ := h.exists_section
  exact ⟨h.int.neg, -w, hw.neg, by simp [e]⟩

lemma Primitive.pick {s : Finset ι} (h : v.Primitive) (hv : v.Cols s) :
    (v * (pick s).adj).Primitive := by
  obtain ⟨w, hw, e⟩ := h.exists_section
  have he := entriesIn_pick qInt s
  refine ⟨h.int.mul he.adj, QMat.pick s * w, he.mul hw, ?_⟩
  rw [← mul_assoc, mul_assoc v, adj_mul_pick, hv.mul_diagId, e]

lemma Primitive.mem_of_scalar (h : v.Primitive) {c : ℍ}
    (h' : (scalar c * v).EntriesIn qInt) : c ∈ qInt := by
  obtain ⟨w, hw, e⟩ := h.exists_section
  have g := h'.mul hw
  rwa [mul_assoc, e, mul_one, entriesIn_scalar] at g

lemma Primitive.eq_or_eq_neg (h : v.Primitive) (h' : v'.Primitive)
    {c : ℍ} (he : scalar c * v = v') : v' = v ∨ v' = -v := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact h'.ne (by rw [← he, scalar_zero, zero_mul])
  have e : scalar c⁻¹ * v' = v := by
    rw [← he, ← mul_assoc, ← scalar_mul, inv_mul_cancel₀ hc, scalar_one, one_mul]
  obtain ⟨a, ha⟩ := mem_qInt.mp (h.mem_of_scalar (he.symm ▸ h'.int))
  obtain ⟨b, hb⟩ := mem_qInt.mp (h'.mem_of_scalar (e.symm ▸ h.int))
  have ab : (a : ℍ) * b = 1 := by rw [ha, hb, mul_inv_cancel₀ hc]
  have : a * b = 1 := by exact_mod_cast ab
  rw [← he, ← ha]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

/-- Clear denominators of a rational matrix. -/
lemma EntriesIn.exists_nat_smul_qInt {A : QMat ι κ} (h : A.EntriesIn qRat) :
    ∃ d : ℕ, 0 < d ∧ (d • A).EntriesIn qInt := by
  obtain ⟨s, t, hst⟩ := A.isFinite
  choose q hq using fun i j => mem_qRat.mp (h i j)
  let d := ∏ ij ∈ s ×ˢ t, (q ij.1 ij.2).den
  refine ⟨d, Finset.prod_pos (fun _ _ => Rat.den_pos _), ?_⟩
  intro i j
  rw [nsmul_apply]
  by_cases hz : A i j = 0
  · rw [hz, smul_zero]
    exact zero_mem _
  have hd : (q i j).den ∣ d :=
    Finset.dvd_prod_of_mem (fun ij => (q ij.1 ij.2).den)
      (Finset.mem_product.mpr (hst hz) : (i, j) ∈ s ×ˢ t)
  obtain ⟨k, hk⟩ := hd
  have he : (d : ℚ) * (q i j) = (k : ℚ) * (q i j).num := by
    rw [hk, mul_comm (q i j).den, Nat.cast_mul, _root_.mul_assoc,
      mul_comm _ (q i j), Rat.mul_den_eq_num]
  apply mem_qInt.mpr
  refine ⟨(k : ℤ) * (q i j).num, ?_⟩
  rw [← hq, nsmul_eq_mul]
  simpa using congrArg (fun x : ℚ => (x : ℍ)) he.symm

lemma EntriesIn.exists_primitive_int (h : v.EntriesIn qInt) (hne : v ≠ 0) :
    ∃ a : ℤ, ∃ u : QRow ι, u.Primitive ∧ (a : ℝ) • u = v := by
  let H : AddSubgroup ℤ :=
    { carrier := { a | ∃ w : QCol ι, w.EntriesIn qInt ∧ v * w = scalar a }
      zero_mem' := ⟨0, entriesIn_zero _, by simp⟩
      add_mem' := by
        rintro a b ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
        exact ⟨x + y, hx.add hy, by simp [mul_add, hx', hy']⟩
      neg_mem' := by
        rintro a ⟨x, hx, hx'⟩
        exact ⟨-x, hx.neg, by simp [hx']⟩ }
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_generator (α := H)
  let d : ℝ := ((a : ℤ) : ℝ)
  have cast : (d : ℍ) = (((a : ℤ) : ℍ)) := map_intCast (algebraMap ℝ ℍ) _
  have hd (j : ι) : ∃ k : ℤ, d • (k : ℍ) = v () j := by
    obtain ⟨b, hb⟩ := mem_qInt.mp (h () j)
    have hb' : b ∈ H := by
      refine ⟨unitCol j, entriesIn_unitCol _ _, ?_⟩
      apply QMat.ext
      rintro _ _
      simp [hb]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha ⟨b, hb'⟩)
    have hk' : (a : ℤ) * k = b := by
      rw [mul_comm]
      exact congrArg Subtype.val hk
    refine ⟨k, ?_⟩
    rw [← hb, ← hk', ← Quaternion.coe_mul_eq_smul]
    rw [cast, Int.cast_mul]
  have hd' : d ≠ 0 := by
    intro hz
    apply hne
    apply QMat.ext
    rintro ⟨⟩ j
    obtain ⟨k, hk⟩ := hd j
    rw [← hk, hz, zero_smul, zero_apply]
  refine ⟨a, d⁻¹ • v, ⟨?_, ?_⟩, smul_inv_smul₀ hd' v⟩
  · rintro ⟨⟩ j
    obtain ⟨k, hk⟩ := hd j
    rw [smul_apply, ← hk, inv_smul_smul₀ hd']
    exact intCast_mem _ _
  · obtain ⟨w, hw, hw'⟩ := a.property
    refine ⟨w, hw, ?_⟩
    rw [smul_mul, hw', ← cast, scalar_real, inv_smul_smul₀ hd']

lemma EntriesIn.exists_primitive (h : v.EntriesIn qRat) (hne : v ≠ 0) :
    ∃ c : ℚ, ∃ u : QRow ι, u.Primitive ∧ (c : ℝ) • u = v := by
  obtain ⟨d, hd, hdv⟩ := h.exists_nat_smul_qInt
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hdv
  obtain ⟨a, u, hu, e⟩ := hdv.exists_primitive_int (smul_ne_zero hd' hne)
  refine ⟨(d : ℚ)⁻¹ * a, u, hu, ?_⟩
  push_cast
  rw [← smul_smul, e, inv_smul_smul₀ hd']

variable [LinearOrder ι]

/-- Normalized row: primitive with first nonzero entry positive. -/
structure Normed (v : QRow ι) : Prop extends Primitive v where
  first_pos : ∃ i, 0 < (v () i).re ∧ ∀ j, j < i → v () j = 0

lemma Primitive.normed_or_neg (h : v.Primitive) : v.Normed ∨ (-v).Normed := by
  classical
  obtain ⟨s, hs⟩ := v.exists_cols
  let t := s.filter fun i => v () i ≠ 0
  have ht (i : ι) (hi : v () i ≠ 0) : i ∈ t := Finset.mem_filter.mpr ⟨hs hi, hi⟩
  have hne : t.Nonempty := by
    by_contra hn
    apply h.ne
    apply QMat.ext
    rintro ⟨⟩ i
    by_contra hi
    exact hn ⟨i, ht i hi⟩
  let i := t.min' hne
  have hi : v () i ≠ 0 := (Finset.mem_filter.mp (t.min'_mem hne)).2
  have hi' (j : ι) (hj : j < i) : v () j = 0 := by
    by_contra hz
    exact hj.not_ge (t.min'_le j (ht j hz))
  have hz : (v () i).re ≠ 0 := by
    obtain ⟨a, ha⟩ := mem_qRat.mp (h.rat () i)
    rw [← ha] at hi ⊢
    simpa using hi
  rcases hz.lt_or_gt with hlt | hgt
  · exact .inr ⟨h.neg, i, by simpa using hlt, fun j hj => by simp [hi' j hj]⟩
  · exact .inl ⟨h, i, hgt, hi'⟩

lemma Normed.not_neg (h : v.Normed) : ¬(-v).Normed := by
  intro h'
  obtain ⟨i, hi, hi'⟩ := h.first_pos
  obtain ⟨j, hj, hj'⟩ := h'.first_pos
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hz : v () i = 0 := by simpa using hj' i hij
    simp [hz] at hi
  · exact hi.not_gt (by simpa using hj)
  · simp [hi' j hji] at hj

lemma Normed.eq_of_scalar (h : v.Normed) (h' : v'.Normed)
    {c : ℍ} (he : scalar c * v = v') : v = v' := by
  rcases h.eq_or_eq_neg h'.toPrimitive he with rfl | rfl
  · rfl
  · exact (h.not_neg h').elim

lemma Normed.eq_of_smul (h : v.Normed) (h' : v'.Normed)
    {c : ℝ} (he : c • v = v') : v = v' :=
  h.eq_of_scalar h' (c := c) (by rw [scalar_real, smul_mul, one_mul, he])

private lemma exists_normData (v : QRow ι) :
    ∃ p : ℚ × QRow ι, p.1 ≠ 0 ∧ (p.1 : ℝ) • p.2 = v ∧
      (v.EntriesIn qRat → v ≠ 0 → p.2.Normed) := by
  by_cases h : v.EntriesIn qRat ∧ v ≠ 0
  · obtain ⟨c, u, hu, e⟩ := h.1.exists_primitive h.2
    have hc : c ≠ 0 := by
      rintro rfl
      exact h.2 (by rw [← e, Rat.cast_zero, zero_smul])
    rcases hu.normed_or_neg with hn | hn
    · exact ⟨(c, u), hc, e, fun _ _ => hn⟩
    · exact ⟨(-c, -u), neg_ne_zero.mpr hc, by simp [e], fun _ _ => hn⟩
  · exact ⟨(1, v), one_ne_zero, by simp, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩

/-- Rational, nonzero scaling used to normalize direction. -/
def normScale (v : QRow ι) : ℚ := (exists_normData v).choose.1

/-- Normalized direction in case of nonzero rational input. -/
def normRow (v : QRow ι) : QRow ι := (exists_normData v).choose.2

lemma normScale_ne (v : QRow ι) : v.normScale ≠ 0 := (exists_normData v).choose_spec.1

lemma normScale_smul_normRow (v : QRow ι) : (v.normScale : ℝ) • v.normRow = v :=
  (exists_normData v).choose_spec.2.1

lemma EntriesIn.normed_normRow (h : v.EntriesIn qRat) (hne : v ≠ 0) :
    v.normRow.Normed :=
  (exists_normData v).choose_spec.2.2 h hne

lemma normRow_eq_smul (v : QRow ι) :
    v.normRow = (v.normScale : ℝ)⁻¹ • v := by
  have h := inv_smul_smul₀ (by exact_mod_cast v.normScale_ne : (v.normScale : ℝ) ≠ 0) v.normRow
  rwa [normScale_smul_normRow, eq_comm] at h

lemma Cols.normRow {s : Finset ι} (h : v.Cols s) : v.normRow.Cols s := by
  rw [normRow_eq_smul]
  exact h.smul _

lemma Normed.normRow_eq (h : v.Normed) : v.normRow = v :=
  (h.rat.normed_normRow h.ne).eq_of_smul h (normScale_smul_normRow _)

lemma Normed.normScale_eq (h : v.Normed) : v.normScale = 1 := by
  suffices (v.normScale : ℝ) = 1 by exact_mod_cast this
  apply smul_left_injective ℝ h.ne
  simpa [h.normRow_eq] using v.normScale_smul_normRow

lemma normed_of_entry_one (h : v.EntriesIn qInt) {i : ι} (hi : v () i = 1)
    (hi' : ∀ j, j < i → v () j = 0) : v.Normed := by
  refine ⟨⟨h, unitCol i, entriesIn_unitCol _ _, ?_⟩, i, by simp [hi], hi'⟩
  apply QMat.ext
  rintro ⟨⟩ j
  simp [hi, one_apply]

lemma normed_unitRow (i : ι) : (unitRow i).Normed :=
  normed_of_entry_one (entriesIn_unitRow _ _) (i := i)
    (by simp [unitRow_apply]) (fun j hj => by simp [unitRow_apply, hj.ne])

lemma normed_unitRow_add {i j : ι} (h : i ≠ j) : (unitRow i + unitRow j).Normed := by
  wlog hij : i < j generalizing i j
  · rw [add_comm]
    exact this h.symm (lt_of_le_of_ne (le_of_not_gt hij) h.symm)
  exact normed_of_entry_one ((entriesIn_unitRow _ _).add (entriesIn_unitRow _ _)) (i := i)
    (by simp [unitRow_apply, h])
    (fun k hk => by simp [unitRow_apply, hk.ne, (hk.trans hij).ne])

lemma normed_unitRow_sub {i j : ι} (h : i < j) : (unitRow i - unitRow j).Normed :=
  normed_of_entry_one ((entriesIn_unitRow _ _).sub (entriesIn_unitRow _ _)) (i := i)
    (by simp [unitRow_apply, h.ne])
    (fun k hk => by simp [unitRow_apply, hk.ne, (hk.trans h).ne])

end OAI.NumberTheory.BSD.RADCOM.QMat
