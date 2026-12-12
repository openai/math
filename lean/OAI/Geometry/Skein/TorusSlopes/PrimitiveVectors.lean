import OAI.Geometry.ExoticSphere.Charge.CollarAction

/-!
Bézout relations and determinant-one pairs give Farey induction for primitive integral slopes.
-/

namespace OAI.Geometry.Skein.TorusSlopes

open ExoticSphere.Charge.Collar Manifold.TorusGluing

def Primitive (p : TorusLabel) : Prop := Int.gcd p.1 p.2 = 1

def firstSlope : TorusLabel := (1, 0)

def secondSlope : TorusLabel := (0, 1)

section Meet
variable (p q r : TorusLabel)

lemma meet_zero_left : intersectionNumber 0 r = 0 := by
  simp [intersectionNumber]

lemma meet_zero_right : intersectionNumber r 0 = 0 := by
  simp [intersectionNumber]

lemma meet_neg_left : intersectionNumber (-p) r = -(intersectionNumber p r) := by
  simp [intersectionNumber]; ring

lemma meet_neg_right : intersectionNumber r (-p) = -(intersectionNumber r p) := by
  simp [intersectionNumber]; ring

lemma meet_add_left :
    intersectionNumber (p + q) r = intersectionNumber p r + intersectionNumber q r := by
  simp [intersectionNumber]; ring

lemma meet_add_right :
    intersectionNumber r (p + q) = intersectionNumber r p + intersectionNumber r q := by
  simp [intersectionNumber]; ring

lemma meet_sub_left :
    intersectionNumber (p - q) r = intersectionNumber p r - intersectionNumber q r := by
  simp [intersectionNumber]; ring

lemma meet_sub_right :
    intersectionNumber r (p - q) = intersectionNumber r p - intersectionNumber r q := by
  simp [intersectionNumber]; ring

lemma meet_nsmul_left (n : ℕ) : intersectionNumber (n • p) r = n * intersectionNumber p r := by
  simp [intersectionNumber]; ring

lemma meet_nsmul_right (n : ℕ) : intersectionNumber r (n • p) = n * intersectionNumber r p := by
  simp [intersectionNumber]; ring

lemma meet_zsmul_left (n : ℤ) : intersectionNumber (n • p) r = n * intersectionNumber p r := by
  simp [intersectionNumber]; ring

lemma meet_zsmul_right (n : ℤ) : intersectionNumber r (n • p) = n * intersectionNumber r p := by
  simp [intersectionNumber]; ring

lemma meet_self : intersectionNumber p p = 0 := by unfold intersectionNumber; ring

lemma meet_skew : intersectionNumber p q = -(intersectionNumber q p) := by
  unfold intersectionNumber; ring

lemma meet_firstSlope : intersectionNumber p firstSlope = p.2 := by
  simp [intersectionNumber, firstSlope]

lemma meet_secondSlope : intersectionNumber p secondSlope = -p.1 := by
  simp [intersectionNumber, secondSlope]

lemma firstSlope_meet : intersectionNumber firstSlope p = -p.2 := by
  simp [intersectionNumber, firstSlope]

lemma meet_ext_left {p q : TorusLabel} (h : ∀ r, intersectionNumber p r = intersectionNumber q r) :
    p = q :=
  Prod.ext (by simpa [meet_secondSlope] using h secondSlope)
    (by simpa [meet_firstSlope] using h firstSlope)

end Meet

section
variable {p q : TorusLabel}

lemma primitive_firstSlope : Primitive firstSlope := by unfold Primitive; decide

lemma primitive_secondSlope : Primitive secondSlope := by unfold Primitive; decide

lemma Primitive.ne_zero (h : Primitive p) : p ≠ 0 := by
  rintro rfl; simp [Primitive] at h

lemma Primitive.bezout (h : Primitive p) : ∃ q, intersectionNumber q p = 1 := by
  use (-Int.gcdB p.1 p.2, Int.gcdA p.1 p.2)
  have e := Int.gcd_eq_gcd_ab p.1 p.2
  rw [h] at e; push_cast at e
  simp only [intersectionNumber]; linear_combination -e

lemma primitive_right (h : intersectionNumber q p = 1) : Primitive p := by
  let g := Int.gcd p.1 p.2
  have hg : (g : ℤ) = 1 := by
    apply Int.eq_one_of_dvd_one (Int.natCast_nonneg _)
    rw [← h]
    exact dvd_sub
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
  change g = 1
  exact_mod_cast hg

lemma primitive_left (h : intersectionNumber q p = 1) : Primitive q :=
  primitive_right (q := -p) (by rw [meet_skew, meet_neg_right, neg_neg, h])

lemma Primitive.neg (h : Primitive p) : Primitive (-p) := by
  obtain ⟨q, hq⟩ := h.bezout
  exact primitive_right (q := -q) (by rw [meet_neg_left, meet_neg_right, neg_neg, hq])

lemma primitive_neg : Primitive (-p) ↔ Primitive p := ⟨fun h => neg_neg p ▸ h.neg, Primitive.neg⟩

lemma primitive_sum (h : intersectionNumber q p = 1) : Primitive (p + q) :=
  primitive_right (q := q) (by rw [meet_add_right, meet_self, add_zero, h])

lemma primitive_diff (h : intersectionNumber q p = 1) : Primitive (p - q) :=
  primitive_right (q := q) (by rw [meet_sub_right, meet_self, sub_zero, h])

lemma bezout_coords (h : intersectionNumber q p = 1) (r : TorusLabel) :
    intersectionNumber q r • p + intersectionNumber r p • q = r := by
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    unfold intersectionNumber at *
    linear_combination r.1 * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    unfold intersectionNumber at *
    linear_combination r.2 * h

lemma Primitive.parallel (h : Primitive p) (hq : intersectionNumber q p = 0) :
    ∃ n : ℤ, q = n • p := by
  obtain ⟨r, hr⟩ := h.bezout
  use intersectionNumber r q
  simpa [hq] using (bezout_coords hr q).symm

lemma Primitive.same (h : Primitive p) (g : Primitive q) (hq : intersectionNumber q p = 0) :
    EqualUpToSign q p := by
  obtain ⟨n, rfl⟩ := h.parallel hq
  unfold Primitive at *
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, h, mul_one] at g
  have hg : n = 1 ∨ n = -1 := by omega
  rcases hg with rfl|rfl
  · left; rw [one_smul]
  · right; rw [neg_smul, one_smul]

lemma multiple_gcd (p : TorusLabel) : ∃ q, Primitive q ∧ p = Int.gcd p.1 p.2 • q := by
  by_cases hg : Int.gcd p.1 p.2 = 0
  · refine ⟨firstSlope, primitive_firstSlope, ?_⟩
    rw [hg, zero_smul]
    exact Prod.ext (Int.eq_zero_of_gcd_eq_zero_left hg)
      (Int.eq_zero_of_gcd_eq_zero_right hg)
  obtain ⟨x, y, hxy, hx, hy⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero hg)
  refine ⟨(x, y), hxy, Prod.ext ?_ ?_⟩
  · simp only [nsmul_eq_mul]
    rw [mul_comm]; exact hx
  · simp only [nsmul_eq_mul]
    rw [mul_comm]; exact hy

lemma multiple (p : TorusLabel) : ∃ q, Primitive q ∧ ∃ n : ℕ, p = n • q := by
  obtain ⟨q, hq, e⟩ := multiple_gcd p
  exact ⟨q, hq, _, e⟩

end

section
variable (t u : TorusMatrix) (p q : TorusLabel)

lemma move_zero : transform t 0 = 0 := by ext <;> simp [transform]

lemma move_neg : transform t (-p) = -transform t p := by
  ext <;> simp [transform] <;> ring

lemma move_add : transform t (p + q) = transform t p + transform t q := by
  ext <;> simp [transform] <;> ring

lemma move_sub : transform t (p - q) = transform t p - transform t q := by
  ext <;> simp [transform] <;> ring

lemma move_nsmul (n : ℕ) : transform t (n • p) = n • transform t p := by
  exact map_nsmul (⟨⟨transform t, move_zero t⟩, move_add t⟩ : TorusLabel →+ TorusLabel) ..

scoped instance instGroupTurn : Group TorusMatrix where
  mul_assoc := TorusMatrix.assoc
  one_mul := TorusMatrix.left_one
  mul_one := TorusMatrix.right_one
  inv_mul_cancel := TorusMatrix.inv_mul

lemma move_one : transform 1 p = p := by simp [transform]

lemma move_mul : transform (t*u) p = transform t (transform u p) := by
  ext <;> simp [transform] <;> ring

lemma move_inv : transform t⁻¹ (transform t p) = p := by
  rw [← move_mul, inv_mul_cancel, move_one]

lemma move_inv' : transform t (transform t⁻¹ p) = p := by
  rw [← move_mul, mul_inv_cancel, move_one]

lemma move_injective : Function.Injective (transform t) :=
  Function.LeftInverse.injective (move_inv _)

lemma move_surjective : Function.Surjective (transform t) :=
  Function.RightInverse.surjective (move_inv' _)

lemma move_firstSlope : transform t firstSlope = (t.a, t.c) := by simp [transform, firstSlope]

lemma move_secondSlope : transform t secondSlope = (t.b, t.d) := by simp [transform, secondSlope]

lemma det_one : (1 : TorusMatrix).det = 1 := rfl

lemma det_mul : (t*u).det = t.det * u.det := by
  simp [TorusMatrix.det]; ring

lemma det_det : t.det * t.det = 1 := t.det_sq

lemma det_inv : t⁻¹.det = t.det := by
  calc t⁻¹.det
    _ = t⁻¹.det * (t.det * t.det) := by rw [det_det, mul_one]
    _ = t.det := by
      rw [← mul_assoc, ← det_mul, inv_mul_cancel, det_one, one_mul]

lemma det_or : t.det = 1 ∨ t.det = -1 := by
  have e : (t.det - 1) * (t.det + 1) = 0 := by linear_combination det_det t
  rw [mul_eq_zero] at e; omega

lemma meet_move :
    intersectionNumber (transform t p) (transform t q) = t.det * intersectionNumber p q := by
  simp only [intersectionNumber, transform, TorusMatrix.det]; ring

lemma Primitive.map {p} (h : Primitive p) : Primitive (transform t p) := by
  obtain ⟨r, hr⟩ := h.bezout
  exact primitive_right (q := t.det • transform t r) (by
    rw [meet_zsmul_left, meet_move, hr, mul_one, det_det])

lemma primitive_move : Primitive (transform t p) ↔ Primitive p :=
  ⟨fun h => move_inv t p ▸ h.map t⁻¹, Primitive.map t⟩

def unimodularPair {p q} (h : intersectionNumber q p = 1) : TorusMatrix :=
  ⟨p.1, q.1, p.2, q.2, by
    rw [mul_comm p.1, show q.2 * p.1 - q.1 * p.2 = 1 from h, one_mul]⟩

variable {p q} (h : intersectionNumber q p = 1)

lemma det_unimodularPair : (unimodularPair h).det = 1 := by
  unfold TorusMatrix.det
  rw [mul_comm]
  exact h

lemma unimodularPair_firstSlope : transform (unimodularPair h) firstSlope = p := by
  rw [move_firstSlope]; rfl

lemma unimodularPair_secondSlope : transform (unimodularPair h) secondSlope = q := by
  rw [move_secondSlope]; rfl

lemma Primitive.turn (hp : Primitive p) :
    ∃ t : TorusMatrix, t.det = 1 ∧ transform t firstSlope = p := by
  obtain ⟨r, hr⟩ := hp.bezout
  exact ⟨_, det_unimodularPair hr, unimodularPair_firstSlope hr⟩

end

/-! Choose a coordinate projection `intersectionNumber v`. -/

lemma farey_pos {v p} (hv : Primitive v) (hp : Primitive p) (h : 1 < intersectionNumber v p) :
    ∃ a b, intersectionNumber b a = 1 ∧ p = a + b ∧
      0 < intersectionNumber v a ∧ intersectionNumber v a < intersectionNumber v p ∧
      0 < intersectionNumber v b ∧ intersectionNumber v b < intersectionNumber v p := by
  obtain ⟨q, hq⟩ := hp.bezout
  let b := q - (intersectionNumber v q / intersectionNumber v p) • p
  have hb : intersectionNumber b p = 1 := by
    rw [meet_sub_left, hq, meet_zsmul_left, meet_self, mul_zero, sub_zero]
  have h1 : intersectionNumber v b = intersectionNumber v q % intersectionNumber v p := by
    rw [meet_sub_right, meet_zsmul_right, mul_comm]
    have := Int.emod_add_mul_ediv (intersectionNumber v q) (intersectionNumber v p)
    omega
  have hlo : 0 ≤ intersectionNumber v b := by
    rw [h1]; exact Int.emod_nonneg _ (by omega)
  have hhi : intersectionNumber v b < intersectionNumber v p := by
    rw [h1]; exact Int.emod_lt_of_pos _ (by omega)
  have hne : intersectionNumber v b ≠ 0 := by
    intro h0
    rcases (primitive_left hb).same hv h0 with he|he
    · rw [he] at h; omega
    · rw [he, meet_neg_left] at h; omega
  refine ⟨p - b, b, ?_, (sub_add_cancel _ _).symm, ?_⟩
  · rw [meet_sub_right, hb, meet_self, sub_zero]
  · rw [meet_sub_right]; omega

lemma farey {v p} (hv : Primitive v) (hp : Primitive p) (h : 1 < (intersectionNumber v p).natAbs) :
    ∃ a b, intersectionNumber b a = 1 ∧ p = a + b ∧
      (intersectionNumber v a).natAbs < (intersectionNumber v p).natAbs ∧
      (intersectionNumber v b).natAbs < (intersectionNumber v p).natAbs ∧
      (intersectionNumber v (a - b)).natAbs < (intersectionNumber v p).natAbs := by
  rcases (show 1 < intersectionNumber v p ∨ intersectionNumber v p < -1 from by omega) with h|h
  · obtain ⟨a, b, hb, e, hg⟩ := farey_pos hv hp h
    exact ⟨a, b, hb, e, by rw [meet_sub_right]; omega⟩
  · obtain ⟨a, b, hb, e, hg⟩ := farey_pos hv.neg hp (by rw [meet_neg_left]; omega)
    simp only [meet_neg_left] at hg
    exact ⟨a, b, hb, e, by rw [meet_sub_right]; omega⟩

@[elab_as_elim]
theorem farey_induction {motive : TorusLabel → Prop} {v} (hv : Primitive v) (p : TorusLabel)
    (hp : Primitive p)
    (base : ∀ p, Primitive p → (intersectionNumber v p).natAbs ≤ 1 → motive p)
    (join : ∀ a b, intersectionNumber b a = 1 →
      motive a → motive b → motive (a - b) → motive (a + b)) :
    motive p := by
  induction p using (measure fun p => (intersectionNumber v p).natAbs).wf.induction with
  | h p ih =>
    by_cases small : (intersectionNumber v p).natAbs ≤ 1
    · exact base p hp small
    obtain ⟨a, b, h, rfl, ha, hb, hd⟩ := farey hv hp (by omega)
    exact join a b h
      (ih _ ha (primitive_right h)) (ih _ hb (primitive_left h)) (ih _ hd (primitive_diff h))

@[elab_as_elim]
theorem primitive_induction {motive : TorusLabel → Prop} (p : TorusLabel) (hp : Primitive p)
    (x : motive firstSlope) (y : motive secondSlope)
    (neg : ∀ p, Primitive p → motive p → motive (-p))
    (join : ∀ a b, intersectionNumber b a = 1 → motive a → motive b → motive (a + b)) :
    motive p := by
  have lat (i : ℤ) : motive (i, 1) := by
    induction i using Int.induction_on with
    | zero => exact y
    | succ i ih =>
      rw [show ((i : ℤ)+1, 1) = firstSlope + ((i : ℤ), 1) by ext <;> simp [firstSlope, add_comm]]
      exact join _ _ (meet_firstSlope _) x ih
    | pred i ih =>
      rw [show (-(i : ℤ)-1, 1) = (-(i : ℤ), 1) + -firstSlope by ext <;> simp [firstSlope, sub_eq_add_neg]]
      exact join _ _ (by rw [meet_neg_left, firstSlope_meet, neg_neg]) ih
        (neg _ primitive_firstSlope x)
  refine farey_induction primitive_firstSlope p hp ?_ (fun a b e ha hb _ => join a b e ha hb)
  · intro p hp h
    rcases (show intersectionNumber firstSlope p = 0 ∨ p.2 = 1 ∨ p.2 = -1 from by rw [firstSlope_meet] at *; omega)
      with h|h|h
    · rcases primitive_firstSlope.same hp (by rw [meet_skew, h, neg_zero]) with rfl|rfl
      · exact x
      exact neg _ primitive_firstSlope x
    · exact (show p = (p.1, 1) from Prod.ext rfl h) ▸ lat p.1
    · have hn : motive (-p) := by
        simpa [show -p = (-p.1, 1) by ext <;> simp [h]] using lat (-p.1)
      exact neg_neg p ▸ neg _ hp.neg hn

end OAI.Geometry.Skein.TorusSlopes
