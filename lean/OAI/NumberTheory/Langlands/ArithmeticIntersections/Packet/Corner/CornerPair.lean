module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerAPI
import OAI.NumberTheory.Langlands.ArrayCost
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Corner padding preserves rank geometry and cost bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter
open scoped Topology ENNReal

namespace Corner

variable {K : WordKit} {X Y Z : Word} {h : K.Height} (c : Choice h)

private theorem express (x : P K X) (y : P K Y) :
    (K.sys (X.pair Y)).cols Mat.one (pair x y) =
    (K.sys (X.pair Y)).rect (K.cyl (X.inl Y) x) (K.cyl (X.inr Y) y) := by
  rw [pair, PP.cols_inf]
  rfl

theorem pair_len (x : P K X) (y : P K Y) :
    rk (pair x y) = rk x * rk y := by
  have := K.len_rect x y
  rw [← express, RawPP.Length.cols, Fintype.card_unique, one_smul] at this
  exact this

theorem piece_cost (x : P K X) (p : Piece (h Y)) :
    (p.n : ℝ≥0∞) * h _ (pair x p.cell) ≤ h _ x := by
  have := h.rect_le x p.cell
  rw [← express, RawPP.Height.cols, Fintype.card_unique, one_smul,
      p.flat, mul_zero, zero_add] at this
  refine (mul_le_mul_right this (p.n : ℝ≥0∞)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    p.len, ENNReal.ofReal_one, one_mul]

theorem pair_mono {x x' : P K X} {y y' : P K Y} (hx : x ≤ x') (hy : y ≤ y') :
    pair x y ≤ pair x' y' :=
  inf_le_inf ((K.cyl _).mono hx) ((K.cyl _).mono hy)

theorem pair_meet (a b : P K X) (x y : P K Y) :
    pair (a ⊓ b) (x ⊓ y) = pair a x ⊓ pair b y := by
  simp only [pair, RawPP.Hom.app_inf]
  ac_rfl

private theorem map_sup {A B : Type} [Lattice A] [Lattice B] [Ranked A] [Ranked B]
    (f : A → B) (r : ℝ) (len : ∀ x, rk (f x) = r * rk x)
    (mono : Monotone f) (x y : A) (meet : f (x ⊓ y) = f x ⊓ f y) :
    f (x ⊔ y) = f x ⊔ f y := by
  rcases (sup_le (mono (le_sup_left (a := x) (b := y))) (mono le_sup_right)).eq_or_lt with e | h
  · exact e.symm
  exfalso
  apply (add_lt_add_of_lt_of_le (rk_strictMono h) (congrArg rk meet.symm).le).ne
  rw [rk_sup_add_rk_inf, len, len, len, len, ← mul_add, ← mul_add, rk_sup_add_rk_inf]

theorem pair_sup (a : P K X) (x y : P K Y) :
    pair a (x ⊔ y) = pair a x ⊔ pair a y :=
  map_sup (pair a) (rk a) (pair_len a) (fun _ _ => pair_mono le_rfl) x y
    (by simpa using pair_meet a a x y)

theorem sup_pair (a b : P K X) (x : P K Y) :
    pair (a ⊔ b) x = pair a x ⊔ pair b x :=
  map_sup (pair · x) (rk x) (by intro; rw [pair_len,mul_comm])
    (fun _ _ h => pair_mono h le_rfl) a b (by simpa using pair_meet a b x x)

theorem piece_len (x : P K X) (p : Piece (h Y)) :
    p.n * rk (pair x p.cell) = rk x := by
  have : p.n * rk p.cell = (1:ℝ) := p.len
  rw [pair_len, mul_left_comm, this, mul_one]

theorem pad_cost (x : P K X) (l) :
    scale c l * h _ (pad c l x) ≤ h _ x := by
  induction l with
  | nil => simp [scale, pad, extend]
  | cons a l ih =>
    rw [scale, Nat.cast_mul, mul_assoc, pad]
    exact (mul_le_mul_right (piece_cost ..) _).trans ih

theorem pad_len (x : P K X) (l) :
    scale c l * rk (pad c l x) = rk x := by
  induction l with
  | nil => rw [scale, Nat.cast_one, one_mul]; rfl
  | cons a l ih =>
    change (_:ℝ) * rk (pair (pad c l x) (c a).cell) = _
    rw [scale, Nat.cast_mul, mul_assoc, piece_len, ih]

theorem pad_sup (x y : P K X) (l) : pad c l (x ⊔ y) = pad c l x ⊔ pad c l y := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pad, ih, sup_pair]; rfl

theorem pad_inf (x y : P K X) (l) : pad c l (x ⊓ y) = pad c l x ⊓ pad c l y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    suffices pair (pad c l x ⊓ pad c l y) (c a).cell = pair (pad c l x) _ ⊓ pair (pad c l y) _ by
      rw [pad, ih, this]; rfl
    rw [← pair_meet, inf_idem]

theorem pad_dist (x y : P K X) (l) :
    scale c l * dist (pad c l x) (pad c l y) = dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist x, rdist_eq, rdist_eq x, ← pad_sup, ← pad_inf,
    mul_sub, pad_len, pad_len]

theorem le_cap (x : P K X) (l) : pad c l x ≤ pad c l (⊤ : P K X) := by
  rw [← sup_eq_right, ← pad_sup, sup_top_eq]

theorem scale_ne (l) : scale c l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons a l ih =>
    refine mul_ne_zero ih fun e => ?_
    have := (c a).len
    rw [e, Nat.cast_zero, zero_mul] at this
    exact zero_ne_one this

theorem cap_flat (l) : h _ (pad c l (⊤ : P K X)) = 0 := by
  have := pad_cost c (⊤ : P K X) l
  rwa [RawPP.Height.top, nonpos_iff_eq_zero, mul_eq_zero, Nat.cast_eq_zero,
    or_iff_right (scale_ne c l)] at this

end Corner
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
