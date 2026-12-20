module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Reverse
public import OAI.NumberTheory.HeckeWeil.T.Volume.Frame
public import OAI.NumberTheory.HeckeWeil.T.Volume.Determinant

/-!
# Square ribbons and their fundamental quote
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K}
variable {s : Finset Plane} {k : ℕ}

/-- Full square generator data. -/
structure Square (K N : Type) [Field K] [Fintype N] [DecidableEq N] where
  view : View Plane N
  sep : view.Separates
  weight : N → ℝ
  score : view.Score weight
  mat : Matrix N N K
  det : mat.det ≠ 0

variable {N : Type} [Fintype N] [DecidableEq N]

namespace Square

open scoped Matrix

variable (h : Square K N)

/-- View as generator. -/
def gen : Gen K N where
  X := N
  view := h.view
  sep := h.sep
  s := h.weight
  hs := h.score
  T := h.mat

/-- Inverse transpose and negated scores. -/
def dual : Square K N where
  view := h.view
  sep := h.sep
  weight n := -h.weight n
  score := h.score.neg
  mat := h.mat⁻¹ᵀ
  det := by simp [Matrix.det_nonsing_inv, h.det]

lemma dual_dual : h.dual.dual = h := by
  cases h with
  | mk v s w sc m d =>
    simp [dual, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr d)]

lemma pair (x y : N) : ∑ i, h.dual.mat x i * h.mat y i = if x = y then 1 else 0 := by
  change (h.mat⁻¹ᵀ * h.matᵀ) x y = _
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det)]
  simp [Matrix.one_apply, eq_comm]

/-- Fundamental quote. -/
def lot (C : Tariff K) := (∑ i, h.weight i) + C.amount h.mat.det

lemma full : h.gen.Full := Matrix.linearIndependent_rows_of_det_ne_zero h.det

lemma tiled_dual (ht : h.gen.Tiled k) : h.dual.gen.Tiled k := by
  obtain ⟨b, hb⟩ := ht
  exact ⟨b, hb.tiles, hb.tag, fun _ _ e => congrArg Neg.neg (hb.const e)⟩

lemma amount_dual (C : Tariff K) :
    C.amount h.dual.mat.det = -C.amount h.mat.det := by
  simp [dual, Tariff.amount, Matrix.det_nonsing_inv, Real.log_inv]

lemma lot_dual (C : Tariff K) : h.dual.lot C = -h.lot C := by
  rw [lot, lot, amount_dual]
  simp [dual, Finset.sum_neg_distrib]
  ring

/-- Unscored blank. -/
def raw (F : Type) [Field F] : Square F N where
  view := h.view
  sep := h.sep
  weight _ := 0
  score := .const _
  mat := 1
  det := by simp

lemma tiled_raw (F : Type) [Field F] (ht : h.gen.Tiled k) : (h.raw F).gen.Tiled k := by
  obtain ⟨b, hb⟩ := ht
  exact ⟨b, hb.tiles, hb.tag, fun _ _ _ => rfl⟩

lemma lot_raw {F : Type} [Field F] (C : Tariff F) :
    (h.raw F).lot C = 0 := by simp [lot, raw, Tariff.amount]

lemma quote_upper (r : ℝ) (ih : h.gen.In s) (ht : h.gen.Tiled k) (P : Price Site C) :
    P.total r h.gen ≤ h.lot C + Nat.card N * fog C r s k := by
  let q : Square K N := { h with mat := 1, det := by simp }
  have qt : q.gen.Tiled k := by
    obtain ⟨b, hb⟩ := ht
    exact ⟨b, hb.tiles, hb.tag, hb.const⟩
  have fr : q.gen.Frame (Equiv.refl N) := by
    refine ⟨fun _ _ e => e, fun i x => ?_⟩
    change (1 : Matrix N N K) i x = if x = i then 1 else 0
    split
    next e =>
      subst x
      exact Matrix.one_apply_eq i
    next e => exact Matrix.one_apply_ne' e
  have lim := le_of_abs_le (P.frame_total r (g := q.gen) ih qt _ fr)
  rw [finsum_eq_sum_of_fintype] at lim
  change P.total r q.gen - ∑ i, h.weight i ≤ _ at lim
  have eq : q.gen.left h.mat = h.gen := by
    exact congrArg (fun M : Matrix N N K => { h.gen with T := M })
      (Matrix.mul_one h.mat)
  rw [← eq, P.t_left r q.full h.det, lot]
  linarith [mul_le_mul_of_nonneg_left (fog_log C r s k) (Nat.cast_nonneg (α := ℝ) (Nat.card N))]

lemma raw_upper [Nonempty N] (r : ℝ) (ih : h.gen.In s) (ht : h.gen.Tiled k)
    {F : Type} [Field F] (Q : Price Site (Tariff.cold F)) (C : Tariff K) :
    Q.vol r (h.raw F).gen ≤ fog C r s k := by
  have hm := (h.raw F).quote_upper r ih (h.tiled_raw F ht) Q
  rw [Price.total, lot_raw, zero_add] at hm
  refine ((mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Nat.card_pos)).mp hm).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Tariff.c_nonarch _ not_false]
  exact C.c_nonneg

end Square

lemma square_form {g : Gen K N} (hg : g.Full) (ig : g.In s)
    (card : Nat.card g.X = Nat.card N) (tile : g.Tiled k) :
    ∃ h : Square K N, h.gen.In s ∧ h.gen.Tiled k ∧ ∃ e, g.Iso h.gen e := by
  obtain ⟨e⟩ := Finite.card_eq.mp card.symm
  let q := g.restrict e.toEmbedding
  have eq : q.Iso g e := ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩
  have nd : (q.T : Matrix N N K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp (hg.iso eq.symm))).ne_zero
  refine ⟨⟨q.view, q.sep, q.s, q.hs, q.T, nd⟩, ?_, ?_, _, eq.symm⟩
  · rintro a ⟨x, y, h⟩
    exact ig ⟨_, _, h⟩
  · obtain ⟨b, hb⟩ := tile
    refine ⟨b ∘ e, ?_, fun _ _ r => hb.tag r, fun _ _ r => hb.const r⟩
    intro i x hx
    obtain ⟨y, hy, m⟩ := hb.tiles i (fun a => e (x a)) hx
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, hy, m⟩

end Strip

end OAI.NumberTheory.HeckeWeil.T
