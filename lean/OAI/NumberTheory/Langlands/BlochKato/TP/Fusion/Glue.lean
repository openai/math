module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FusionDefs
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-! # Gluing disjoint tests in a rectangle -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Fusion

variable {P L : Type*} [Lattice L]

/-- Exact length on a sublattice. -/
structure Length (L : Type*) [Lattice L] where
  ok : L → Prop
  d : L → ℝ
  inf {x y} : ok x → ok y → ok (x ⊓ y)
  sup {x y} : ok x → ok y → ok (x ⊔ y)
  valuation {x y} : ok x → ok y → d (x ⊓ y) + d (x ⊔ y) = d x + d y
  mono {x y} : ok x → ok y → x ≤ y → d x ≤ d y
  eq {x y} : ok x → ok y → x ≤ y → d y ≤ d x → x = y

/-- If A,B cover C compatibly, a distributive law holds. -/
theorem Length.glue (D : Length L) {A B C : L} (a : D.ok A) (b : D.ok B) (c : D.ok C)
    (h : D.d (A ⊓ C) + D.d (B ⊓ C) = D.d (A ⊓ B ⊓ C) + D.d C) :
    (A ⊔ C) ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ C := by
  let ac := D.sup a c
  let bc := D.sup b c
  let ab := D.inf a b
  refine le_of_eq (D.eq (D.sup ab c) (D.inf ac bc) ?_ ?_).symm
  · exact le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)
  · have w := D.mono (D.sup a b) (D.sup ac bc) (sup_le_sup le_sup_left le_sup_left)
    linear_combination D.valuation ac bc - D.valuation ab c + D.valuation a c +
      D.valuation b c - D.valuation a b - h + w

variable [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- One axis's decrements. -/
structure Cuts (D : Length L) (w : P →ₗ[ℝ] ℝ) (X : P → L) (r k : ℝ) : Prop where
  ok {x} : 0 ≤ x → D.ok (X x)
  anti {x y} : 0 ≤ x → x ≤ y → X y ≤ X x
  add {x y} : x ⊓ y = 0 → X x ⊓ X y = X (x+y)
  len {x} : 0 ≤ x → D.d (X x) = max (r - w x) 0 * k

variable {D : Length L} {X : P → L} {w : P →ₗ[ℝ] ℝ}
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {r k : ℝ}

private theorem glue_len {r a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (h : a + b ≤ max r 0) :
    max (r-a) 0 + max (r-b) 0 = max (r-(a+b)) 0 + max r 0 := by
  rcases le_total r 0 with h0|h0
  · rw [max_eq_right h0, max_eq_right (sub_nonpos.mpr (h0.trans a0)),
      max_eq_right (sub_nonpos.mpr (h0.trans b0)),
      max_eq_right (sub_nonpos.mpr (h0.trans (add_nonneg a0 b0)))]
  · rw [max_eq_left h0] at h ⊢
    have ha := (le_add_of_nonneg_right b0).trans h
    have hb := (le_add_of_nonneg_left a0).trans h
    rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr ha),
      max_eq_left (sub_nonneg.mpr hb)]
    linear_combination

theorem Cuts.fuses (h : Cuts D w X r k) (hw : Monotone w)
    {C Z : L} (ok : D.ok C) (sub : C ≤ X 0)
    (l : ℝ) (len : ∀ x, 0 ≤ x → D.d (X x ⊓ C) = max (r - w x) 0 * l)
    (hz : Z ≤ X 0) :
    Fuses (fun x => Z ≤ X x ⊔ C) where
  zero := hz.trans le_sup_left
  mono a le hb := hb.trans (sup_le_sup (h.anti a le) le_rfl)
  add := by
    have pos (x) (a : 0 ≤ x) : 0 ≤ w x := by simpa using hw a
    have merge {x y} (hxy : x ⊓ y = 0)
        (hlo : w (x + y) ≤ max r 0) :
        (X x ⊔ C) ⊓ (X y ⊔ C) ≤ X (x+y) ⊔ C := by
      have x0 := hxy.ge.trans inf_le_left
      have y0 := hxy.ge.trans inf_le_right
      rw [← h.add hxy]
      apply D.glue (h.ok x0) (h.ok y0) ok
      have e := len 0 le_rfl
      rw [inf_eq_right.mpr sub, map_zero, sub_zero] at e
      rw [len _ x0, len _ y0, h.add hxy, len _ (add_nonneg x0 y0), e]
      rw [map_add] at hlo ⊢
      rw [← add_mul, ← add_mul, glue_len (pos _ x0) (pos _ y0) hlo]
    intro x y hd hx hy
    rcases le_or_gt (w (x+y)) (max r 0) with hlo|hhi
    · exact (le_inf hx hy).trans (merge hd hlo)
    have x0 := hd.ge.trans inf_le_left
    have y0 := hd.ge.trans inf_le_right
    have wp := (le_max_right ..).trans_lt hhi
    let t := max r 0 / w (x+y)
    have ht := div_nonneg (le_max_right r _) wp.le
    have t1 : t ≤ 1 := (div_le_one wp).mpr hhi.le
    have x' : t • x ≤ x := by simpa using smul_le_smul_of_nonneg_right t1 x0
    have y' : t • y ≤ y := by simpa using smul_le_smul_of_nonneg_right t1 y0
    have a := smul_nonneg ht x0
    have b := smul_nonneg ht y0
    have e : w (t • x + t • y) = max r 0 := by
      rw [← smul_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ wp.ne']
    have eq : X (x+y) = X (t • x + t • y) := by
      refine D.eq (h.ok (add_nonneg x0 y0)) (h.ok (add_nonneg a b))
        (h.anti (add_nonneg a b) (add_le_add x' y')) ?_
      rw [h.len (add_nonneg a b), h.len (add_nonneg x0 y0), e,
        max_eq_right (sub_nonpos.mpr (le_max_left r 0)),
        max_eq_right (sub_nonpos.mpr ((le_max_left ..).trans hhi.le))]
    rw [eq]
    refine (le_inf (hx.trans (sup_le_sup (h.anti a x') le_rfl))
      (hy.trans (sup_le_sup (h.anti b y') le_rfl))).trans (merge ?_ e.le)
    exact le_antisymm ((inf_le_inf x' y').trans hd.le) (le_inf a b)

end OAI.NumberTheory.Langlands.BlochKato.TP.Fusion
