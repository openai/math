module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Arch.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Arch.Dampen

/-!
# Full matrix units, equal ranks and diagonal determinant

The desk of commuting columns gives an action of matrices of size
`n^d` at every dyadic stage. This section includes the equal-rank
summands argument: equivalence via the matrix units identifies the
ranks; a scalar determinant gives the normalization.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

namespace Arch

open _root_.CategoryTheory CategoryTheory Vol Vol.Ban Matrix

attribute [-simp] End.one_def End.mul_def

variable {d j : ℕ}

section
variable {R : Type*} [Ring R]

variable (D : Desk R d)

variable [Algebra ℂ R]

abbrev Mat (d j : ℕ) := Matrix (Board d j) (Board d j) ℂ

def sound (M : Mat d j) : R := ∑ a, ∑ b, M a b • tile D a b

theorem sound_tile (M : Mat d j) (b c : Board d j) :
    sound D M * tile D b c = ∑ a, M a b • tile D a c := by
  simp [sound, Finset.sum_mul, tile_mul, smul_ite]

theorem sound_diagonal (w : Board d j → ℂ) :
    sound D (diagonal w) = ∑ a, w a • tile D a a := by
  simp [sound, diagonal_apply, ite_smul]

def keyboard : Mat d j →+* R where
  toFun := sound D
  map_zero' := by simp [sound]
  map_add' _ _ := by simp [sound, add_smul, Finset.sum_add_distrib]
  map_one' := by
    rw [← diagonal_one, sound_diagonal]
    simpa using tile_sum D j
  map_mul' M N := by
    change sound D (M*N) = sound D M * ∑ b, ∑ c, N b c • tile D b c
    simp_rw [Finset.mul_sum, mul_smul_comm, sound_tile, Finset.smul_sum, smul_smul,
      _root_.mul_comm (N _ _)]
    rw [Finset.sum_comm]
    simp only [sound, mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

end

variable {P : Probe} {X : Ban ℂ P} (D : Desk (End X) d)

def chord : (Board d j → ℂ) →+* End X :=
  (keyboard D).comp (diagonalRingHom ..)

theorem chord_sum (w : Board d j → ℂ) : chord D w = ∑ a, w a • tile D a a :=
  sound_diagonal D w

theorem chord_note (a : Board d j) (z : ℂ) :
    chord D (Pi.mulSingle a z) = 1 + (z-1) • tile D a a := by
  rw [← sub_eq_iff_eq_add', ← (chord D (j := j)).map_one, ← map_sub, chord_sum]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

variable [P.Saturated]

theorem interval_eq (hx : X.Finite) (a b : Board d j) :
    rval (tile D a a) = rval (tile D b b) := by
  have le (x y : Board d j) : rval (tile D x x) ≤ rval (tile D y y) := by
    rw [show tile D x x = tile D x y * (tile D y y * tile D y x) by simp [tile_mul]]
    exact (rval_mul_left hx ..).trans (rval_mul_right hx ..)
  exact le_antisymm (le a b) (le b a)

/-- Pointwise nonzero values as a unit. -/
def perUnit {ι : Type*} (w : ι → ℂ) (h : ∀ a, w a ≠ 0) : (ι → ℂ)ˣ where
  val := w
  inv := w⁻¹
  val_inv := funext (fun i => mul_inv_cancel₀ (h i))
  inv_val := funext (fun i => inv_mul_cancel₀ (h i))

private theorem chord_dval_aux (hx : X.Finite) (o : Board d j)
    (w : Board d j → ℂ) (h : ∀ a, w a ≠ 0) :
    dval (chord D w) = rval (tile D o o) * ∑ a, Real.log ‖w a‖ := by
  let v (a : Board d j) : Board d j → ℂ := Pi.mulSingle a (w a)
  have uv (a) : IsUnit (v a) := by
    have ne (b) : v a b ≠ 0 := by
      dsimp [v]; rw [Pi.mulSingle_apply]; split
      · exact h _
      · exact one_ne_zero
    exact (perUnit _ ne).isUnit
  have aux (s : Finset (Board d j)) : dval (chord D (∏ a ∈ s, v a)) =
      rval (tile D o o) * ∑ a ∈ s, Real.log ‖w a‖ := by
    induction s using Finset.induction with
    | empty => simp [dval_one hx]
    | @insert a s ha ih =>
      have u := (uv a).map (chord D)
      have us : IsUnit (∏ b ∈ s, v b) :=
        Finset.prod_induction v IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun b _ => uv b)
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul,
        dval_mul hx u (us.map _), ih, mul_add]
      refine congrArg (· + _) ?_
      have eq := chord_note D a (w a)
      change chord D (v a) = _ at eq
      rw [eq] at u ⊢
      rw [minor hx (by simp [tile_mul]) (h a) u, interval_eq D hx a o]
  have eq : ∏ a, v a = w := by
    funext i
    simp [v, Finset.prod_apply, Pi.mulSingle_apply]
  simpa only [eq] using aux Finset.univ

theorem interval_size (hx : X.Finite) (a : Board d j) :
    rval (tile D a a) = X.dim / ((2:ℝ)^j)^d := by
  let z : ℂ := Real.exp 1
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have vol : Real.log ‖z‖ = 1 := by
    unfold z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
  have e := chord_dval_aux D hx a (fun _ => z) (fun _ => hz)
  rw [chord_sum, ← Finset.smul_sum, tile_sum, dval_scalar hx hz, vol, Finset.sum_const,
    Finset.card_univ, card_box, nsmul_eq_mul, mul_one, mul_one] at e
  push_cast at e
  exact (eq_div_iff (by positivity)).mpr e.symm

theorem chord_dval (hx : X.Finite) (w : Board d j → ℂ) (h : ∀ a, w a ≠ 0) :
    dval (chord D w) = X.dim / ((2:ℝ)^j)^d * ∑ a, Real.log ‖w a‖ := by
  rw [chord_dval_aux D hx 0 w h, interval_size D hx]

/-- Zero on the interior inputs. -/
theorem boundary (hx : X.Finite) (f : End X) (h : ℕ)
    (vanish : ∀ a : Board d j, Deep h a → f * tile D a a = 0) :
    rval f ≤ d * (2*h : ℝ) * X.dim / 2^j := by
  let t (a : Board d j) := f * tile D a a
  let v := X.dim / ((2:ℝ)^j)^d
  have eq : f = ∑ a : Rim d j h, t a.val := by
    calc
      f = ∑ a, t a := by rw [← Finset.mul_sum, tile_sum, mul_one]
      _ = _ := by
        rw [← Fintype.sum_subtype_add_sum_subtype (Deep h) t]
        rw [Finset.sum_eq_zero (fun a _ => vanish _ a.property), zero_add]
  have bound (s : Finset (Rim d j h)) : rval (∑ a ∈ s, t a.val) ≤ s.card * v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul]
      exact (rval_add hx ..).trans (add_le_add
        ((rval_mul_left hx ..).trans_eq (interval_size D hx _)) ih)
  have l := bound Finset.univ
  rw [← eq, Finset.card_univ] at l
  refine l.trans ?_
  have r : (Fintype.card (Rim d j h) : ℝ) * 2 ^ j ≤ (d * (2*h)) * (2 ^ j) ^ d := by
    exact_mod_cast card_rim d j h
  unfold v
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : 0 ≤ X.dim := dim_nonneg _
  linarith only [mul_le_mul_of_nonneg_right r hd]

end Arch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
