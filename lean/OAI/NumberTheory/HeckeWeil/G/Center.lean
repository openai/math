module
public import OAI.NumberTheory.HeckeWeil.G.Drift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped unitInterval Topology

/-! # The center in complete CAT webs -/

variable {F : Frame} {A B : F} {W : Web F} [CompleteCat W]
variable {x x' : W A} {y y' : W B}

/-- Simultaneous interpolation follows automatically from
separate isometry. -/
lemma ten_chord (x x' : W A) (y y' : W B) (t : I) :
    chord x x' t ⊗ᵍ chord y y' t = chord (x ⊗ᵍ y) (x' ⊗ᵍ y') t :=
  ((fraction_chord ..).ten (fraction_chord ..)).eq

lemma powPt_chord (x x' : W A) (t : I) (n : ℕ) :
    powPt (chord x x' t) n = chord (powPt x n) (powPt x' n) t := by
  induction n <;> simp [powPt_succ, *, ten_chord]

lemma drift_triangle (x y z : W A) : drift x z ≤ drift x y + drift y z :=
  Short.drift_triangle (short ..) (short ..) (short ..)

lemma drift_ten_le (x x' : W A) (y y' : W B) :
    drift (x ⊗ᵍ y) (x' ⊗ᵍ y') ≤ drift x x' + drift y y' :=
  Short.drift_ten (short ..) (short ..)

lemma drift_lipschitz (x y z : W A) : |drift x z - drift y z| ≤ dist x y := by
  have h := drift_triangle y x z
  rw [drift_comm y x] at h
  rw [abs_le]
  constructor <;> linarith [drift_triangle x y z, drift_le x y]

lemma tendsto_drift (x y : W A) :
    Tendsto (fun n => dist (powPt x n) (powPt y n) / n) atTop (𝓝 (drift x y)) :=
  (short ..).tendsto_drift

lemma dist_sq_pow (x y : W A) (n : ℕ) :
    dist (powPt x n) (powPt y n) ^ 2 =
      n * dist x y ^ 2 + n * ((n : ℝ) - 1) * drift x y ^ 2 := by
  rw [(short ..).dist_sq_pow, (short ..).drift_sq]; ring

lemma drift_chord_le (x y z w : W A) (t : I) :
    drift (chord x y t) (chord z w t) ≤ (1 - t) * drift x z + t * drift y w := by
  refine le_of_tendsto_of_tendsto' (tendsto_drift ..)
    (((tendsto_drift ..).const_mul _).add ((tendsto_drift ..).const_mul _)) ?_
  intro n
  rw [powPt_chord, powPt_chord, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (dist_chord_le ..) (by positivity)

lemma center_iff_drift : Center x ↔ drift x 0 = 0 :=
  ⟨Center.drift_zero, (short ..).center⟩

namespace Center

lemma radial (hx : Center x) : Radial x := ⟨hx, short ..⟩

lemma ten (hx : Center x) (hy : Center y) : Center (x ⊗ᵍ y) :=
  (hx.radial.ten hy.radial).center

lemma drift_eq (hx : Center x) (hx' : Center x') : drift x x' = 0 :=
  hx.radial.drift_eq_zero hx'.radial (short ..)

lemma dist_sq_ten (hx : Center x) (hx' : Center x') (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  hx.radial.dist_sq_ten hx'.radial (short ..) y y'

lemma dist_sq_ten' (hy : Center y) (hy' : Center y') (x x' : W A) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [dist_ten_comm, hy.dist_sq_ten hy', add_comm]

lemma size_sq_ten (hx : Center x) (y : W B) :
    size (x ⊗ᵍ y) ^ 2 = size x ^ 2 + size y ^ 2 := by
  simpa [size] using hx.dist_sq_ten center_zero y 0

lemma size_sq_ten' (hy : Center y) (x : W A) :
    size (x ⊗ᵍ y) ^ 2 = size x ^ 2 + size y ^ 2 := by
  rw [size_ten_comm, hy.size_sq_ten, add_comm]

lemma pair_ten (hx : Center x) (hx' : Center x') (y y' : W B) :
    pair (x ⊗ᵍ y) (x' ⊗ᵍ y') = pair x x' + pair y y' := by
  unfold pair
  rw [hx.dist_sq_ten hx', hx.size_sq_ten, hx'.size_sq_ten]; ring

lemma dist_sq_pow (hx : Center x) (hx' : Center x') (n : ℕ) :
    dist (powPt x n) (powPt x' n) ^ 2 = n * dist x x' ^ 2 := by
  simp [G.dist_sq_pow, hx.drift_eq hx']

lemma dist_pow (hx : Center x) (hx' : Center x') (n : ℕ) :
    dist (powPt x n) (powPt x' n) = √n * dist x x' := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), hx.dist_sq_pow hx', mul_pow,
      Real.sq_sqrt (by positivity)]

lemma size_sq_pow (hx : Center x) (n : ℕ) :
    size (powPt x n) ^ 2 = n * size x ^ 2 := by
  simpa [size] using hx.dist_sq_pow center_zero n

lemma size_pow (hx : Center x) (n : ℕ) :
    size (powPt x n) = √n * size x := by
  simpa [size] using hx.dist_pow center_zero n

lemma pow (hx : Center x) (n : ℕ) : Center (powPt x n) := by
  induction n with
  | zero => exact center_zero
  | succ n ih => exact hx.ten ih

lemma chord (hx : Center x) (hx' : Center x') (t : I) :
    Center (AR.chord x x' t) := by
  rw [center_iff_drift]
  refine le_antisymm ?_ (drift_nonneg ..)
  simpa [hx.drift_zero, hx'.drift_zero] using drift_chord_le x x' 0 0 t

end Center

lemma drift_sq_ten (x x' : W A) (y y' : W B) :
    drift (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 =
      drift x x' ^ 2 + drift y y' ^ 2 + coupling x x' y y' := by
  simp only [(short ..).drift_sq]
  rw [(short ..).couple_ten (short ..),
    coupling_comm x, (short ..).couple_ten (short ..),
    coupling_comm y _ (x ⊗ᵍ y), (short ..).couple_ten (short ..),
    coupling_comm y _ x]
  ring

lemma Center.drift_left (hx : Center x) (x' : W A) : drift x x' = drift 0 x' := by
  have h := hx.drift_zero
  have h' := (drift_comm ..).trans h
  linarith [drift_triangle x 0 x', drift_triangle 0 x x']

lemma Center.coupling (hx : Center x) (hy : Center y) (x' : W A) (y' : W B) :
    G.coupling x x' y y' = G.coupling 0 x' 0 y' := by
  have h := drift_sq_ten x x' y y'
  rw [(hx.ten hy).drift_left, hx.drift_left, hy.drift_left] at h
  have g := drift_sq_ten 0 x' 0 y'
  rw [ten_zero] at g
  linarith

lemma Center.pair_ten_left (hx : Center x) (hy : Center y) (x' : W A) (y' : W B) :
    pair (x ⊗ᵍ y) (x' ⊗ᵍ y') = pair x x' + pair y y' := by
  have h := hx.coupling hy x' y'
  unfold G.coupling at h
  rw [ten_zero, dist_origin_left, dist_origin_left, dist_origin_left] at h
  unfold pair
  rw [hx.size_sq_ten]
  linarith

lemma Center.ten_iff (hx : Center x) : Center (x ⊗ᵍ y) ↔ Center y := by
  rw [center_iff_drift, center_iff_drift]
  have h := hx.ten (center_zero (W := W) (A := B))
  rw [drift_comm (x ⊗ᵍ y), ← h.drift_left, drift_ten_l, drift_comm]

end OAI.NumberTheory.HeckeWeil.G
