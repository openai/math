module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Layer

/-!
# Rectangular lifts and table coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar Gantry

variable {N D : ℕ}

def tick (u : Pinch N D) (b : Bool) :=
  if b then -u.tooth else u.tooth

def grid (u v : Pinch N D) (b c : Bool) :=
  diagonal (tick u b) (tick v c)

lemma tick_val (u : Pinch N D) (b) :
    (tick u b).val = u.tooth.val * (flick b : ZMod D) := by
  cases b <;> simp [tick, flick]

private lemma peel (Y : Label D) (P V : Tile D) (u : Pinch N D) (b : Bool) :
    display Y (u.n • P) = flick b • V ↔
    display Y P = (tick u b).val • V := by
  rw [map_nsmul, tick_val, mul_smul, Int.cast_smul_eq_zsmul]
  constructor
  · intro h
    rw [← h, ←Nat.cast_smul_eq_nsmul (ZMod D), smul_smul, u.cancel, one_smul]
  · intro h
    rw [h, ←Nat.cast_smul_eq_nsmul (ZMod D), smul_smul, mul_comm, u.cancel, one_smul]

namespace Split

variable {B M : ℕ} (s : Split B M D)

/-- Solve for seed given the target pre-display matrix. -/
private lemma seed_iff (Z : Mat (ZMod D)) (j : Tile B) :
    (s.seed j = Z 0 ∧ ![0, 1] = Z 1) ↔
    (s.Ink 1 Z ∧ j = redTile s.left (Z 0)) := by
  rw [s.tile_eq (s.seed j), s.seed_left, s.seed_right]
  have e : (1 : Mat (ZMod D)) 1 = ![0, 1] := by
    funext i;fin_cases i <;> rfl
  have d : redTile s.right ((1 : Mat (ZMod D)) 0) = ![1, 0] := by
    funext i; change trim s.right _ = _; fin_cases i <;> [exact map_one _; exact map_zero _]
  rw [←e, ←d]
  constructor
  · rintro ⟨⟨h, h'⟩, k⟩
    refine ⟨⟨fun i j => ?_, congrFun k⟩, h⟩
    fin_cases i
    · exact congrFun h' j
    · exact congrArg _ (congrFun k j)
  · rintro ⟨h, l⟩
    exact ⟨⟨l, funext (h.top 0)⟩, funext h.bottom⟩

lemma display_iff (X : Mat (ZMod D)) (Y : Label D) (j) :
    (display Y (s.seed j) = X 0 ∧ display Y ![0, 1] = X 1) ↔
    (s.Ink X Y ∧ j = redTile s.left ((X * (Y⁻¹).val) 0)) := by
  have eq (i) (P) : display Y P = X i ↔ P = (X * (Y⁻¹).val) i := by
    change _ ↔ _ = display Y⁻¹ (X i)
    rw [← (display Y⁻¹).injective.eq_iff, display_inv]
  rw [eq, eq, s.seed_iff]
  apply and_congr_left'
  constructor
  · intro h
    simpa [mul_assoc] using h.symm.right Y.val
  · intro h
    simpa using h.symm.right (Y⁻¹).val

open scoped Classical in
lemma solve [NeZero B] (A : Mat ℤ) (Y : Label D) (u v : Pinch N D) (b c) (z : ℂ) :
    (∑ j, if display Y (u.n • s.seed j) = flick b • tile D (A 0) ∧
        display Y (v.n • ![0, 1]) = flick c • tile D (A 1) then z else 0) =
      if s.Ink ((grid u v b c).val * A.castInt (ZMod D)) Y then z else 0 := by
  let X := (grid u v b c).val * A.castInt (ZMod D)
  have e : X 0 = (tick u b).val • tile D (A 0) := by
    funext j
    simp [X, grid, diagonal_val, vecMul, dotProduct, Fin.sum_univ_two]
  have e' : X 1 = (tick v c).val • tile D (A 1) := by
    funext j
    simp [X, grid, diagonal_val, vecMul, dotProduct, Fin.sum_univ_two]
  simp_rw [peel, ←e, ←e', s.display_iff]
  change _ = if s.Ink X Y then z else 0
  by_cases h : s.Ink X Y <;> simp [h]

end Split

namespace Yard

variable {E : EC ℚ} {B M : ℕ} {t : Style}
variable (s : Yard E.conductor t B M D) (c : Comb E) (i : Bool)
variable (χ : DirichletCharacter ℂ M)

lemma move_ok :
    trim s.left ((tagger D t.move).val 1 0) = 0 ∧
    trim s.left (((tagger D t.move)⁻¹).val 1 0) = 0 := by
  cases t with
  | square γ =>
    obtain rfl : B = 1 := s.small trivial
    exact ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
  | plus =>
    rw [←map_inv, tagger_apply, tagger_apply]
    simp [Style.move, shear, adjugate_fin_two]

def wt (_ : Tile B) (Y : Label D) : ℂ := χ (trim s.right Y.val.det)

def dish (t : Style) (W : Label D) : Cargo D := ((t.dress W).val, route)

lemma det_tag (γ : Mob) : (tagger D γ).val.det = 1 := by
  change (γ.val.castInt (ZMod D)).det = _
  rw [cast_det, γ.property, Int.cast_one]

open scoped Classical in
lemma collapse [NeZero D] (W : Label D) (A : Mat ℤ) :
    (∑ Y : Label D,
      (if s.Ink (W.val * A.castInt (ZMod D)) Y then χ (trim s.right Y.val.det) else 0) *
        c.leap i t s.band A Y) =
      knots B * s.hue χ (c.echo i) (course.act (dish t W) A) := by
  let X := W.val * A.castInt (ZMod D)
  let T := tagger D t.move
  rw [dish, course_step, Style.dress, Units.val_mul, mul_assoc, hue]
  change _ = (knots B : ℂ) *
    (χ (trim s.right (T.val * X).det) * c.echo i (s.chain (T.val * X, _)))
  rw [det_mul, det_tag, one_mul]
  by_cases hx : s.Valid X
  · refine s.imprint X hx _ _ (fun Y h => ?_) (fun Y h => ?_)
    · rw [_root_.ite_eq_left h, ←h.det, s.chain_lift (Y := t.dress Y) (h.left _ s.move_ok.1)]
      rfl
    · rw [_root_.ite_eq_right h, zero_mul]
  have hx' : ¬ s.Valid (T.val * X) := fun g =>
    hx (by simpa [←mul_assoc] using g.left (T⁻¹) s.move_ok.2)
  rw [s.chain_bad hx', map_zero, mul_zero, mul_zero]
  refine Finset.sum_eq_zero fun Y _ => ?_
  rw [_root_.ite_eq_right (fun h => hx (h.symm.valid (s.label Y))), zero_mul]

def card [NeZero B] (n : ℕ) (u v : Pinch E.conductor D) : ChartTable D :=
  gust n (fun j => dot (u.n • s.seed j)) (fun _ => dot (v.n • ![0, 1]))
    (s.wt χ)

def tint (n : ℕ) (a b : Bool) : ℂ := ((flick a : ℂ) * flick b) ^ (n + 1) / 4

lemma collapse_card [NeZero B] [NeZero D] (n) (u v : Pinch E.conductor D) (A : Mat ℤ) :
    (∑ Y, fleck (s.card χ n u v) Y A * c.leap i t s.band A Y) =
      knots B * ∑ a, ∑ b, tint n a b *
        s.hue χ (c.echo i) (course.act (dish t (grid u v a b)) A) := by
  classical
  simp_rw [fleck, card, gust_dot, wt, s.solve, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, s.collapse, mul_left_comm]
  rfl

lemma beam_euler [NeZero B] [NeZero D] (n d) (u v : Pinch E.conductor D) :
    c.beam i t s.band d (s.card χ n u v) =
      knots B * (χ d * E.an d *
        ∑ a, ∑ b, tint n a b * s.hue χ (c.echo i) (dish t (grid u v a b))) := by
  rw [Comb.beam, panes_index]
  simp_rw [s.collapse_card]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (_ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [←Finset.mul_sum]
  conv_rhs => rw [mul_left_comm, ← s.spectral, Orbit.H, panes_index]

lemma hue_dish (W : Label D) :
    s.hue χ (c.echo i) (dish t W) =
      χ (trim s.right W.val.det) * c.echo i (s.band.axis (t.dress W)) := by
  rw [dish, hue, s.chain_lift (s.mark _)]
  simp only [Style.dress, Units.val_mul, det_mul, det_tag, one_mul]
  rfl

variable (u v : Pinch E.conductor D)

lemma grid11 : grid u v true true = -plate u v := by
  apply Units.ext
  simp [grid, tick, plate, diagonal_val]

lemma grid10 : grid u v true false = plate u v * frostJ D := by
  apply Units.ext
  simp [grid, tick, plate, diagonal_val]

lemma grid01 : grid u v false true = -(plate u v * frostJ D) := by
  apply Units.ext
  simp [grid, tick, plate, diagonal_val]

lemma hue_neg (W) :
    s.hue χ (c.echo i) (dish t (-W)) =
    s.hue χ (c.echo i) (dish t W) := by
  simp [s.hue_dish, Style.dress, Band.axis_neg, det_fin_two]

lemma hue_J (W) :
    s.hue χ (c.echo i) (dish t (W * frostJ D)) =
      χ (-1) * c.η * χ (trim s.right W.val.det) *
        conj (c.echo i (s.band.axis (t.dress W))) := by
  rw [s.hue_dish, Style.dress, ← mul_assoc, s.band.axis_J, c.echo_reflect,
    Units.val_mul, det_mul, map_mul, frostJ_det, map_neg, map_one, map_mul, Style.dress]
  ring

lemma plate_det :
    χ (trim s.right (plate u v).val.det) = (χ u.n)⁻¹ * (χ v.n)⁻¹ := by
  have k (a : Pinch E.conductor D) :
      χ (trim s.right a.tooth.val) = (χ a.n)⁻¹ := by
    have h := congrArg (fun z => χ (trim s.right z)) a.cancel
    simp only [map_mul, map_natCast, map_one] at h
    exact eq_inv_of_mul_eq_one_left h
  simp [plate, diagonal_val, det_fin_two, k]

/-- Dot-input coefficient with flick parity. -/
theorem beam_card [NeZero B] [NeZero D] (n d)
    (h : (-1 : ℂ) ^ (n + 1) * (χ (-1) * c.η) = 1) :
    c.beam i t s.band d (s.card χ n u v) =
      knots B * ((χ u.n)⁻¹ * (χ v.n)⁻¹ * c.tip t u.n v.n) * (χ d * E.an d) := by
  rw [s.beam_euler, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    grid11, grid10, grid01, show grid u v false false = plate u v from rfl,
    s.hue_neg, s.hue_neg, s.hue_J, s.hue_dish]
  let z := c.echo i (s.band.axis (t.dress (plate u v)))
  let w := χ (trim s.right (plate u v).val.det)
  have alt : (-1 : ℂ) ^ (n + 1) / 4 * (χ (-1) * c.η * w * conj z) = w * conj z / 4 := by
    linear_combination w * conj z / 4 * h
  conv_lhs => simp [tint, flick]
  unfold z w at alt
  rw [alt, ←s.plate_det, ← Complex.ofReal_intCast (c.tip ..),
    ← c.echo_plate i t s.band u v, Complex.re_eq_add_conj]
  ring

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
