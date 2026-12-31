module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.Frame
import Mathlib.Tactic.FieldSimp

/-!
# Laurent layouts

Paper 1, `mixed:sections` (see `Frame`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent

open IsUltrametricDist

/-- Outer and finitely many hole gauges.

`scale` allows undoing any shrinking of the second panel coordinate.
Use dimensionless gauges on the first coordinate already; e.g. after
`z=α Z`, the quotient `(z-α C)/(α R)` means `(Z-C)/R`. -/
structure Layout (K : Type) [NormedField K] where
  holes : ℕ
  ctr : Fin (holes + 1) → K
  rad : Fin (holes + 1) → K
  scale : K
  ctr_norm : ∀ i, ‖ctr i‖ ≤ 1
  rad_norm : ∀ i, ‖rad i‖ ≤ 1
  rad_ne : ∀ i, rad i ≠ 0
  scale_norm : 1 ≤ ‖scale‖

namespace Layout

variable {K : Type} [NormedField K] (G : Layout K)

/-- 0 is the outer disk; the other axes are holes. -/
abbrev Axis := Fin (G.holes + 1)

def allows (i : G.Axis) (z : K) : Prop :=
  if i ≠ 0 then ‖G.rad i‖ ≤ ‖z - G.ctr i‖ else ‖z - G.ctr i‖ ≤ ‖G.rad i‖

def Guard (z : K) : Prop := ∀ i, G.allows i z

def gauge (i : G.Axis) (z : K) : K :=
  if i ≠ 0 then G.rad i / (z - G.ctr i) else (z - G.ctr i) / G.rad i

/-- For geometric-series approximation outside the guard. -/
def ratio (i : G.Axis) (v : K) : K :=
  if i ≠ 0 then (v - G.ctr i) / G.rad i else G.rad i / (v - G.ctr i)

def degree (i : G.Axis) (k : ℕ) : ℕ := if i ≠ 0 then k + 1 else k

/-- Columns at truncation length N (N outer powers 0 through N−1;
orders 1 through N for each hole), for a cover of degree b. -/
abbrev Idx (N b : ℕ) := G.Axis × Fin b × Fin N

def col {N b : ℕ} (j : G.Idx N b) (z u : K) : K :=
  G.gauge j.1 z ^ (G.degree j.1 j.2.2) * (G.scale * u) ^ (j.2.1 : ℕ)

structure Descends (E : Subfield K) : Prop where
  ctr : ∀ i, G.ctr i ∈ E
  rad : ∀ i, G.rad i ∈ E
  scale : G.scale ∈ E

variable {G}

theorem rad_pos (G : Layout K) (i : G.Axis) : 0 < ‖G.rad i‖ :=
  norm_pos_iff.mpr (G.rad_ne i)

theorem scale_ne (G : Layout K) : G.scale ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le G.scale_norm)

theorem Guard.gauge_norm {z : K} (h : G.Guard z) (i : G.Axis) :
    ‖G.gauge i z‖ ≤ 1 := by
  specialize h i
  unfold gauge allows at *
  split at h
  · rename_i hi
    rw [ite_eq_left hi, norm_div]
    exact (div_le_one ((G.rad_pos i).trans_le h)).mpr h
  · rename_i hi
    rw [ite_eq_right hi, norm_div]
    exact (div_le_one (G.rad_pos i)).mpr h

theorem ratio_lt {i : G.Axis} {v : K} (h : ¬ G.allows i v) :
    ‖G.ratio i v‖ < 1 := by
  unfold ratio allows at *
  split at h
  · rename_i hi
    rw [ite_eq_left hi, norm_div]
    exact (div_lt_one (G.rad_pos i)).mpr (lt_of_not_ge h)
  · rename_i hi
    rw [ite_eq_right hi, norm_div]
    have h' := lt_of_not_ge h
    exact (div_lt_one ((G.rad_pos i).trans h')).mpr h'

private def factor (G : Layout K) (i : G.Axis) (v : K) : K :=
  if i ≠ 0 then (G.rad i)⁻¹ else (G.ctr i - v)⁻¹

private theorem factor_norm {i : G.Axis} {v : K} (h : ¬ G.allows i v) :
    ‖G.factor i v‖ ≤ ‖G.rad i‖⁻¹ := by
  unfold factor allows at *
  split at h
  · rename_i hi
    rw [ite_eq_left hi, norm_inv]
  · rename_i hi
    rw [ite_eq_right hi, norm_inv, norm_sub_rev]
    exact inv_anti₀ (G.rad_pos i) (lt_of_not_ge h).le

private theorem inv_sub {i : G.Axis} {z v : K} (h : G.Guard z) (hv : ¬ G.allows i v) :
    (z - v)⁻¹ = G.factor i v * ((1 - G.ratio i v * G.gauge i z)⁻¹ *
      (if i ≠ 0 then G.gauge i z else 1)) := by
  have hz : z - v ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hv (h i))
  have hd : 1 - G.ratio i v * G.gauge i z ≠ 0 := by
    refine sub_ne_zero.mpr (Ne.symm <| ne_of_apply_ne _ <| ne_of_lt
      (show ‖G.ratio i v * G.gauge i z‖ < ‖(1 : K)‖ from ?_))
    rw [norm_mul, norm_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.gauge_norm _)).trans_lt (ratio_lt hv)
  field_simp
  specialize h i
  have hr := G.rad_ne i
  by_cases hi : i ≠ 0
  · simp only [factor, ratio, gauge, allows, ite_eq_left hi] at h ⊢
    have : z - G.ctr i ≠ 0 := norm_pos_iff.mp ((G.rad_pos i).trans_le h)
    field_simp
    ring
  · simp only [factor, ratio, gauge, allows, ite_eq_right hi] at hv ⊢
    have : v - G.ctr i ≠ 0 := norm_pos_iff.mp ((G.rad_pos i).trans (lt_of_not_ge hv))
    rw [← neg_sub v (G.ctr i)]
    field_simp
    ring

private theorem Descends.ratio {E : Subfield K} (d : G.Descends E)
    (i : G.Axis) {v : K} (hv : v ∈ E) : G.ratio i v ∈ E := by
  unfold Layout.ratio
  split
  · exact E.div_mem (E.sub_mem hv (d.ctr _)) (d.rad _)
  · exact E.div_mem (d.rad _) (E.sub_mem hv (d.ctr _))

private theorem Descends.factor {E : Subfield K} (d : G.Descends E)
    (i : G.Axis) {v : K} (hv : v ∈ E) : G.factor i v ∈ E := by
  unfold Layout.factor
  split
  · exact E.inv_mem (d.rad _)
  · exact E.inv_mem (E.sub_mem (d.ctr _) hv)

theorem Guard.stable [IsUltrametricDist K] {z z' : K} (h : G.Guard z)
    (he : ∀ i, ‖z' - z‖ < ‖G.rad i‖) : G.Guard z' := by
  intro i
  specialize h i
  unfold allows at *
  by_cases hi : i ≠ 0
  · rw [ite_eq_left hi] at h ⊢
    have he' := (he i).trans_le h
    rw [← sub_add_sub_cancel z' z (G.ctr i), norm_add_eq_max_of_norm_ne_norm he'.ne]
    exact le_max_of_le_right h
  · rw [ite_eq_right hi] at h ⊢
    rw [← sub_add_sub_cancel z' z (G.ctr i)]
    exact (norm_add_le_max ..).trans (max_le (he i).le h)

/-!
### Partial fractions in the layout
-/

variable {X : Type}

def frame (G : Layout K) (E : Subfield K) (z u : X → K) (N b : ℕ) :
    Frame K X (G.Idx N b) where
  field := E
  zone := {x | G.Guard (z x)}
  col i x := G.col i (z x) (u x)

variable {E : Subfield K} {z u : X → K} {N b : ℕ}

private theorem fits_basis (d : G.Descends E) (i : G.Axis)
    {j : ℕ} (hj : j < b) {k : ℕ} (hk : k < N) :
    (G.frame E z u N b).Fits 1 0 (fun x => G.gauge i (z x) ^ k * u x ^ j) := by
  have hnorm : ‖G.scale⁻¹ ^ j‖ ≤ 1 := by
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_le_one_of_one_le₀ G.scale_norm)
  have key (a : G.Axis) (l : ℕ) (hl : l < N) :
      (G.frame E z u N b).Fits 1 0 (fun x => G.gauge a (z x) ^ G.degree a l * u x ^ j) := by
    refine (((G.frame E z u N b).fits_col (a, ⟨j, hj⟩, ⟨l, hl⟩)).unit_mul
      (E.pow_mem (E.inv_mem d.scale) _) hnorm).congr ?_
    intro x _
    change G.scale⁻¹ ^ j * (G.gauge a (z x) ^ G.degree a l * (G.scale * u x) ^ j) = _
    rw [mul_left_comm, ← mul_pow, inv_mul_cancel_left₀ G.scale_ne]
  by_cases hi : i ≠ 0
  · cases k with
    | zero =>
      simpa [degree] using key 0 0 hk
    | succ k =>
      simpa only [degree, ite_eq_left hi] using key i k (by omega)
  · simpa only [degree, ite_eq_right hi] using key i k hk

variable [IsUltrametricDist K]

/-- Polynomial columns re-centered and without scale. -/
theorem fits_poly (d : G.Descends E)
    {c : K} (hc : c ∈ E) (hc' : ‖c‖ ≤ 1)
    {k j : ℕ} (hk : k < N) (hj : j < b) :
    (G.frame E z u N b).Fits 1 0 (fun x => (z x - c) ^ k * u x ^ j) := by
  have hn : ‖G.ctr 0 - c‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le (G.ctr_norm _) (by simpa))
  refine Frame.fits_pos (Y := fun x => G.gauge 0 (z x))
    (U := fun x => u x ^ j) (T := fun x => z x - c)
    (fun l hl => fits_basis d 0 hj (hl.trans_lt hk))
    (E.sub_mem (d.ctr 0) hc) (d.rad 0) hn (G.rad_norm _) ?_
  intro x hx
  change z x - c = G.ctr 0 - c + G.rad 0 * ((z x - G.ctr 0) / G.rad 0)
  rw [mul_div_cancel₀ _ (G.rad_ne 0)]
  ring

private theorem fits_pole (d : G.Descends E) (hu : ∀ x, ‖u x‖ ≤ 1)
    {v : K} (hv : v ∈ E) {i : G.Axis} (hi : ¬ G.allows i v)
    {R : ℝ} (hR : ‖G.rad i‖⁻¹ ≤ R)
    {m k n j : ℕ} (hk : k ≤ n) (hN : m + n ≤ N) (hj : j < b) :
    (G.frame E z u N b).Fits (R ^ n) (R ^ n * ‖G.ratio i v‖ ^ m)
      (fun x => (z x - v)⁻¹ ^ k * u x ^ j) := by
  have hR1 : 1 ≤ R := (one_le_inv_iff₀.mpr ⟨G.rad_pos _, G.rad_norm _⟩).trans hR
  let k' := if i ≠ 0 then k else 0
  have hk' : k' ≤ n := by unfold k'; split <;> omega
  have geo := Frame.fits_neg (L := G.frame E z u N b)
    (Y := fun x => G.gauge i (z x)) (U := fun x => u x ^ j) (N := N)
    (fun _ h => fits_basis d i hj h)
    (fun _ hx => Guard.gauge_norm hx _)
    (fun x _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu x))
    (d.ratio i hv) le_rfl (ratio_lt hi)
    m k' (by omega) k
  have hnorm : ‖G.factor i v ^ k‖ ≤ R ^ n := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((factor_norm hi).trans hR) _).trans
      (pow_le_pow_right₀ hR1 hk)
  have h := geo.mul (E.pow_mem (d.factor i hv) _) hnorm
  rw [mul_one] at h
  refine h.congr ?_
  intro x hx
  rw [inv_sub hx hi, mul_pow, mul_pow]
  by_cases hc : i ≠ 0
  · simp only [k', ite_eq_left hc, mul_assoc]
  · simp only [k', ite_eq_right hc, pow_zero, one_pow, one_mul, mul_one, mul_assoc]

/-- Approximate a principal-part column at an exterior pole, multiplied by a
polynomial column. Indeed we decompose into polynomial and principal parts
(`fits_shift`), and the latter can be approximated by geometric expansion
if `v` is outside the guard at *some* axis. -/
theorem fits_product (d : G.Descends E) (hu : ∀ x, ‖u x‖ ≤ 1)
    {c v : K} (hc : c ∈ E) (hc' : ‖c‖ ≤ 1) (hv : v ∈ E) (hv' : ‖v‖ ≤ 1)
    {i : G.Axis} (hi : ¬ G.allows i v)
    {R : ℝ} (hR : ‖G.rad i‖⁻¹ ≤ R)
    {m t k n j : ℕ} (ht : t ≤ n) (hk : k ≤ n) (hN : m + n < N) (hj : j < b) :
    (G.frame E z u N b).Fits (R ^ n) (R ^ n * ‖G.ratio i v‖ ^ m)
      (fun x => (z x - c) ^ t * ((z x - v)⁻¹ ^ k * u x ^ j)) := by
  have hR1 : 1 ≤ R := (one_le_inv_iff₀.mpr ⟨G.rad_pos _, G.rad_norm _⟩).trans hR
  refine Frame.fits_shift (T := fun x => z x - c) (S := fun x => z x - v)
    (U := fun x => u x ^ j)
    ?_ (fun _ h => fits_pole d hu hv hi hR h hN.le hj)
    (E.sub_mem hv hc) ?_ ?_ ?_ t ht k hk
  · intro a ha
    exact (fits_poly d hc hc' (by omega) hj).mono (one_le_pow₀ hR1)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hR1) _) (pow_nonneg (norm_nonneg _) _))
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le hv' (by simpa))
  · intro x hx
    exact sub_ne_zero.mpr (fun h => hi (h ▸ hx i))
  · intro x _
    ring

end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent
