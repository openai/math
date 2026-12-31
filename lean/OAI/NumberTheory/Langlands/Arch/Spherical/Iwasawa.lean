module

public import OAI.NumberTheory.Langlands.Blocks.ArchIndLower
public import OAI.NumberTheory.Langlands.LocalIwasawa
public import OAI.NumberTheory.Langlands.Blocks.MatrixGroupLower
public import OAI.NumberTheory.Langlands.MGL.BorelDelta
import OAI.NumberTheory.Langlands.IwasawaWeight

/-!
# Lower-Borel Iwasawa weight

For Harish-Chandra's spherical function. We record in particular its
factorization on each lower parabolic through the weight on the Levi.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MGL Blocks

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}
variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma half_k (p : s.lower K) (h : p.val ∈ maxK n K) : (s.lowerSpec K).half p = 1 := by
  rw [lowerSpec_half, s.delta_of_mem_maxK (s.lowerProj_mem_maxK p h)]
  simp

/-- The lower-Borel Iwasawa weight. -/
def P (g : MGL n K) : ℝ :=
  ((ones n).lowerSpec K).half ((ones n).iwasawa_lower g).choose

lemma P_pos (g : MGL n K) : 0 < P g := by
  rw [P, lowerSpec_half]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (delta_pos ..))

lemma P_apply (p : (ones n).lower K) (k : maxK n K) :
    P (p.val * k.val) = ((ones n).lowerSpec K).half p := by
  let q := ((ones n).iwasawa_lower (p.val * k.val)).choose
  obtain ⟨l,e⟩ := ((ones n).iwasawa_lower (p.val * k.val)).choose_spec
  change _ = q.val * l.val at e
  change ((ones n).lowerSpec K).half q = _
  have h : (p⁻¹ * q).val ∈ maxK n K := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_inv_eq_iff_eq_mul.mpr e, ← mul_assoc,
      inv_mul_cancel_left]
    exact mul_mem k.property (inv_mem l.property)
  calc
    _ = ((ones n).lowerSpec K).half (p * (p⁻¹ * q)) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul, half_k _ _ h, mul_one]

@[fun_prop] lemma continuous_P : Continuous (P (K:=K) (n:=n)) := by
  rw [(isQuotientMap_subgroup_mul (ones n).isClosed_lower (ones n).iwasawa_lower).continuous_iff]
  simp only [Function.comp_def, P_apply, lowerSpec_half]
  exact (((ones n).continuous_delta.comp
    ((ones n).continuous_lowerProj.comp continuous_fst)).sqrt).inv₀
    fun _ => (Real.sqrt_pos.mpr (delta_pos ..)).ne'

lemma P_b (p : (ones n).lower K) :
    P p.val = ((ones n).lowerSpec K).half p := by
  simpa using P_apply p 1

lemma P_mul (p : (ones n).lower K) (g : MGL n K) :
    P (p.val * g) = P p.val * P g := by
  obtain ⟨q,l,rfl⟩ := (ones n).iwasawa_lower g
  rw [← mul_assoc, ← Subgroup.coe_mul, P_apply, map_mul, P_b, P_apply]

lemma P_right (g : MGL n K) (k : maxK n K) :
    P (g * k.val) = P g := by
  obtain ⟨q,l,rfl⟩ := (ones n).iwasawa_lower g
  rw [mul_assoc, ← Subgroup.coe_mul, P_apply, P_apply]

lemma P_k (k : maxK n K) : P k.val = 1 := by simpa using P_apply 1 k

/-- Diagonal entries on lower Borel. -/
def entries (p : (ones n).lower K) (i : Fin n) := det ((ones n).lowerProj p i)

omit [LocalFld K] in
lemma entries_val (p : (ones n).lower K) (i : Fin n) :
    (entries p i : K) = p.val.val i i :=
  (Matrix.det_fin_one _).trans (by rw [lowerProj_apply, coord_ones])

omit [LocalFld K] in
lemma det_entries (p : (ones n).lower K) : det p.val = ∏ i, entries p i :=
  (ones n).det_lower _

omit [LocalFld K] in
lemma lower_iff {g : MGL n K} :
    g ∈ (ones n).lower K ↔ ∀ ⦃i j : Fin n⦄, i < j → g.val i j = 0 := by
  rw [mem_lower_iff_transpose, mem_parabolic]
  simp only [idx_ones]
  exact ⟨fun h _ _ ij => h ij, fun h _ _ ij => h ij⟩

lemma P_entries (p : (ones n).lower K) :
    P p.val = (√(borelDelta (entries p)))⁻¹ := by
  rw [P_b, lowerSpec_half, ← borelDelta_det]
  rfl

omit [LocalFld K] in
lemma diagonal_lower (a : Fin n → Kˣ) : diag a ∈ (ones n).lower K := by
  rw [lower_iff]; intro i j ij; simp [ij.ne]

lemma P_diag (a : Fin n → Kˣ) : P (diag a) = (√(borelDelta a))⁻¹ := by
  let p : (ones n).lower K := ⟨diag a, diagonal_lower a⟩
  have : entries p = a := by funext i; apply Units.ext; rw [entries_val]; simp [p]
  exact (P_entries p).trans (by rw [this])

lemma delta_parts (a : Fin n → Kˣ) (m : ∀ i, MGL (s.size i) K)
    (h : ∀ i, det (m i) = ∏ j, a (s.coord i j)) :
    borelDelta a = s.delta m * ∏ i, borelDelta (a ∘ s.coord i) := by
  let r x y := if x < y then uvol (a x) / uvol (a y) else 1
  have pair (i j) :
      ∏ x, ∏ y, r (s.coord i x) (s.coord j y) =
      (if i < j then detNorm (m i) ^ s.size j / detNorm (m j) ^ s.size i else 1) *
      (if i = j then borelDelta (a ∘ s.coord i) else 1) := by
    have d i : detNorm (m i) = ∏ x, uvol (a (s.coord i x)) := by
      change uvol (det (m i)) = _
      rw [h, map_prod]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [r, s.coord_lt_coord_of_lt hij, Finset.prod_div_distrib, hij, hij.ne,
        Finset.prod_pow, d]
    · simp only [r, (s.strictMono_coord i).lt_iff_lt, borelDelta_apply, Finset.prod_filter]
      simp
    · simp [r, (s.coord_lt_coord_of_lt hij _ _).not_gt, hij.not_gt, hij.ne']
  rw [borelDelta_apply]
  simp only [Finset.prod_filter]
  change ∏ x, ∏ y, r x y = _
  simp only [s.prod_coord]
  rw [delta_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_comm]
  simp only [pair, Finset.prod_mul_distrib, Finset.prod_filter]
  simp

lemma P_parts_base (p : s.lower K) (hp : p.val ∈ (ones n).lower K) :
    P p.val = (s.lowerSpec K).half p * ∏ i, P (s.lowerProj p i) := by
  let b := (⟨p.val,hp⟩ : (ones n).lower K)
  let m i : (ones (s.size i)).lower K := ⟨s.lowerProj p i, lower_iff.mpr fun x y h =>
    lower_iff.mp hp (s.strictMono_coord i h)⟩
  have e (i) : entries (m i) = entries b ∘ s.coord i := by
    funext j
    apply Units.ext
    rw [Function.comp_apply, entries_val, entries_val]
    rfl
  have d (i) := det_entries (m i)
  simp_rw [e] at d
  change P b.val = _ * ∏ i, P (m i).val
  simp only [P_entries, e, lowerSpec_half]
  rw [delta_parts s _ _ d, Real.sqrt_mul (delta_pos ..).le,
    Real.sqrt_prod _ (fun i _ => (borelDelta_pos _).le),
    mul_inv, Finset.prod_inv_distrib]

omit [LocalFld K] in
lemma lower_le : (ones n).lower K ≤ s.lower K := by
  intro g hg
  rw [mem_lower_iff_transpose, mem_parabolic]
  exact fun _ _ h => lower_iff.mp hg (lt_of_not_ge (fun v => h.not_ge (s.monotone_idx v)))

lemma P_parts (p : s.lower K) :
    P p.val = (s.lowerSpec K).half p * ∏ i, P (s.lowerProj p i) := by
  obtain ⟨q,k,e⟩ := (ones n).iwasawa_lower p.val
  let b : s.lower K := ⟨q.val,lower_le s q.property⟩
  let l := b⁻¹ * p
  have lk : l.val = k.val := by rw [show l.val = q.val⁻¹ * p.val from rfl,e,inv_mul_cancel_left]
  have hk : l.val ∈ maxK n K := lk ▸ k.property
  rw [show p = b * l from (mul_inv_cancel_left ..).symm, map_mul,
    half_k s l hk, mul_one, Subgroup.coe_mul, lk, P_right,
    P_parts_base s b q.property, map_mul]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    (P_right _ ⟨_,s.lowerProj_mem_maxK l hk i⟩).symm

end OAI.NumberTheory.Langlands.Arch.Spherical
