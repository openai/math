module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Gluing

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Display a rack on the laurentComplex

Turning the polynomial data from Lattice into the two Laurent
patches, and relating degree bounds.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}
open OAI.NumberTheory.Transcendence

lemma up_toLaurent {f : R[X]} {k} (h : LogLattice.Deg f k) :
    Up f.toLaurent k := by
  intro j hj
  rw [cf_toLaurent']
  split
  · exact h _ (by omega)
  · rfl

/-- z as unit in the Laurent ring. -/
def zUnit : (LP R)ˣ := (isUnit_T 1).unit

lemma zUnit_pow (k : ℤ) :
    ((zUnit : (LP R)ˣ)^k).val = T k := by
  cases k with
  | ofNat n =>
    change (T 1)^n = (T n : LP R)
    rw [T_pow, mul_one]
  | negSucc n =>
    apply (zUnit^(n+1)).mul_right_inj.mp
    rw [← Units.val_mul, zpow_negSucc, mul_inv_cancel, Units.val_one, Units.val_pow_eq_pow_val]
    change 1 = T 1 ^ (n+1) * (T _ : LP R)
    rw [T_pow, mul_one, ← T_add, show (↑(n+1) : ℤ)+Int.negSucc n = 0 by omega, T_zero]

variable {ι : Type}

def display (d : ℕ) (κ : n → ℤ) (w : ℤ) (K : LogLattice.SplitBundle R ι n) (g : R[X]) :
    LaurentComplex R d n where
  δ := K.δ
  g := g.toLaurent
  N := (K.num none).map toLaurent
  s := GeneralLinearGroup.map toLaurent K.S
  t := (gradeUnit K.δ zUnit *
    GeneralLinearGroup.map (invert.toRingHom.comp toLaurent) K.T)⁻¹
  Q := GeneralLinearGroup.map toLaurent K.Q
  grade := κ
  w := w

namespace Display
variable (d) (κ : n → ℤ) (w : ℤ) (K : LogLattice.SplitBundle R ι n) (g : R[X])
local notation "U" => display d κ w K g

lemma t_inv (i j) :
    ((U).t⁻¹).val i j = T (K.δ i) * invert (K.T.val i j).toLaurent := by
  unfold display
  dsimp only
  rw [inv_inv, Units.val_mul, gradeUnit_val, diagonal_mul, zUnit_pow]; rfl

lemma t_val (i j) :
    (U).t.val i j = invert ((K.T⁻¹).val i j).toLaurent * T (-K.δ j) := by
  unfold display
  dsimp only
  rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, Units.val_mul, gradeUnit_val, mul_diagonal,
    inv_zpow, ← zpow_neg, zUnit_pow]; rfl

lemma map (φ : R →+* S) :
    (U).map φ = display d κ w (K.map φ) (g.map φ) := by
  apply LaurentComplex.ext
  · rfl
  · exact lmap_toLaurent ..
  · ext i j : 1; exact lmap_toLaurent ..
  · apply Units.ext; ext i j : 1; exact lmap_toLaurent ..
  · apply inv_injective
    apply Units.ext; ext i j : 1
    change lmap φ (((U).t⁻¹).val i j) = _
    rw [t_inv, t_inv, map_mul, lmap_T, lmap_invert, lmap_toLaurent]; rfl
  · apply Units.ext; ext i j : 1; exact lmap_toLaurent ..
  · rfl
  · rfl

lemma transition :
    K.transition C zUnit = (U).s * (U).t⁻¹ := by
  have a : eval₂RingHom C (zUnit : (LP R)ˣ).val = toLaurent := by
    apply Polynomial.ringHom_ext
    · intro r; rw [coe_eval₂RingHom, Polynomial.eval₂_C, toLaurent_C]
    · rw [coe_eval₂RingHom, Polynomial.eval₂_X, toLaurent_X]; rfl
  have b : eval₂RingHom C ((zUnit : (LP R)ˣ)⁻¹).val =
      invert.toRingHom.comp toLaurent := by
    apply Polynomial.ringHom_ext
    · intro r; simp
    · simpa using (zUnit_pow (R := R) (-1))
  rw [LogLattice.SplitBundle.transition, a, b, mul_assoc]
  unfold display; dsimp only; rw [inv_inv]

omit [DecidableEq n] in
lemma std_mulVec {κ : n → ℤ} {A : Matrix n n R} (h : ShiftGE κ κ 0 A)
    {x : n → R} {p} (hx : x ∈ std κ p) : A *ᵥ x ∈ std κ p := by
  apply mem_std.mpr
  intro i hi
  apply Finset.sum_eq_zero; intro j _
  by_cases hj : κ j < p
  · rw [mem_std.mp hx j hj, mul_zero]
  · change A i j * _ = _
    rw [h (by omega), zero_mul]

lemma patch (h : K.Adapted κ) : (U).Patch where
  face_plus := by
    intro x
    constructor
    · intro hx
      rw [← (U).face.symm_apply_apply x, LaurentComplex.face_symm_eq]
      exact hx.mulVec_plus fun i j => Bound.toLaurent _
    · intro hx; rw [LaurentComplex.face_eq]
      exact hx.mulVec_plus fun i j => Bound.toLaurent _
  tail_wt := by
    intro x k
    constructor
    · intro hx
      rw [← (U).tail.symm_apply_apply x, LaurentComplex.tail_symm_eq]
      refine hx.mulVec fun i j => ?_
      rw [t_inv]
      exact ((Bound.T _).mul (Bound.toLaurent _).invert_up).mono
        (by change K.δ i + -0 ≤ k + K.δ i - k; omega)
    · intro hx; rw [LaurentComplex.tail_eq]
      refine hx.mulVec fun i j => ?_
      rw [t_val]
      exact ((Bound.toLaurent _).invert_up.mul (Bound.T _)).mono
        (by change -0 + -K.δ j ≤ k-(k + K.δ j); omega)
  tail_step := by
    have hA : ShiftGE κ κ 0 ((U).s * (U).t⁻¹).val := by rw [← transition]; exact h _ _
    intro x p
    rw [LaurentComplex.mem_step, LaurentComplex.tail_eq, LaurentComplex.face_eq]
    constructor
    · intro hx
      have hy := std_mulVec hA hx
      rwa [Units.val_mul, mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one] at hy
    · intro hx
      have hy := std_mulVec hA.inv hx
      rwa [_root_.mul_inv_rev, inv_inv, Units.val_mul, mulVec_mulVec,
        mul_assoc, Units.inv_mul, mul_one] at hy

variable [Algebra ℚ R]

lemma errorMat_eq :
    (U).errorMat = (K.topNum g (LaurentComplex.half R)).map toLaurent := by
  ext i j : 1
  simp only [LaurentComplex.errorMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
    display, LogLattice.SplitBundle.topNum, map_apply, map_add, map_mul, apply_ite toLaurent, toLaurent_C,
    toLaurent_X, map_zero]

lemma reg (hm : g.Monic) (hd : g.natDegree = d+1)
    (h : K.NumDeg g (d+1) (LaurentComplex.half R)) :
    (U).Reg where
  g_plus := Bound.toLaurent _
  N_plus _ _ := Bound.toLaurent _
  g_up := up_toLaurent (by simpa [hd] using (LogLattice.Deg.natural (a := g)))
  g_top := by
    rw [show (d+1 : ℤ) = ↑(g.natDegree) by simp [hd]]
    exact (cf_toLaurent _ g).trans hm.coeff_natDegree
  error i j := by
    rw [errorMat_eq, map_apply]
    exact up_toLaurent (by simpa using! (h.top i j))
