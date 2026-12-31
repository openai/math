module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Kinetic
import Mathlib.Tactic.Linarith

/-!
Negative kinetic bound for tests via panes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {L P : Type*} [ConditionallyCompleteLattice L] [OrderBot L]
    [Ranked L] [Valley L] [AddCommGroup P] [Fuel P] [Lattice P]
    [IsOrderedAddMonoid P] [Flowing P] [Banks P]
variable {t : Weight} {W : Box P → L} {i j k : ℕ} {B C T : Box P} {x y z : P}

omit [OrderBot L] [Valley L] [Banks P] in
theorem Rect.pane_fee (h : Rect t W) (ne : i ≠ j) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap (W B) (pane W B i j x y) ≤ mass x * mass y * (t.atBox B).coeff {i,j} := by
  let r := (t.atBox B).w i
  let s := (t.atBox B).w j
  have cost : gap (W B) (pane W B i j x y) =
      (max r 0 - max (r-mass x) 0) * (max s 0 - max (s-mass y) 0) * (t.atBox B).coeff {i,j} := by
    have g := rk_sup_add_rk_inf (W (cut B i x)) (W (cut B j y))
    rw [h.pair ne hx hy] at g
    rw [gap, inf_eq_right.mpr (h.pane_le hx hy), pane,
      show rk (W (cut B i x) ⊔ W (cut B j y)) = _ from eq_sub_of_add_eq g]
    rw [h.len,h.len,h.len,h.len]
    simp only [Weight.vol_two _ ne]
    rw [Weight.w_away _ ne, Weight.w_away _ ne.symm, Weight.w_away _ ne.symm,
      Weight.w_cut, Weight.w_cut, Weight.w_cut, Weight.w_away _ ne,
      Weight.coeff_cut _ (by simp), Weight.coeff_cut _ (by simp),
      Weight.coeff_cut _ (by simp), Weight.coeff_cut _ (by simp)]
    unfold r s; ring
  rw [cost]
  have cap (a b : ℝ) (hb : 0 ≤ b) : max a 0 - max (a-b) 0 ≤ b := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (a-b) 0]) (add_nonneg hb (le_max_right ..))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (cap _ _ (money hx)) (cap _ _ (money hy))
      (sub_nonneg.mpr (max_le_max (sub_le_self _ (money hy)) le_rfl)) (money hx))
    (Weight.coeff_nn ..)

omit [OrderBot L] [Valley L] in
theorem gap_inf (z u v : L) : gap z (u ⊓ v) ≤ gap z u + gap z v := by
  have g := gap_sup_add_gap_inf z z u v
  rw [sup_idem, inf_idem] at g
  linarith [gap_nonneg z (u ⊔ v)]

omit [Flowing P] in
/-- Kinetic bound needing only rectangle pane data at a fixed box. -/
theorem cool_cut {test : P → P → Prop} {a b : ℝ} (r s c : ℝ)
    (fa : Fires test a) (fb : Fires (Function.swap test) b)
    (u v : P → L) (z : L)
    (dieL : ∀ x, r ≤ mass x → u x = ⊥)
    (dieR : ∀ y, s ≤ mass y → v y = ⊥)
    (splitL : ∀ x y w, Apart x w → 0 ≤ y → (u x ⊔ v y) ⊓ (u w ⊔ v y) = u (x+w) ⊔ v y)
    (splitR : ∀ x y w, 0 ≤ x → Apart y w → (u x ⊔ v y) ⊓ (u x ⊔ v w) = u x ⊔ v (y+w))
    (cost : ∀ x y, 0 ≤ x → 0 ≤ y → gap z (u x ⊔ v y) ≤ mass x * mass y * c)
    (hit : ∀ x y, Left x → Left y → test x y → z ≤ u x ⊔ v y) :
    rk z ≤ max (r-a) 0 * max (s-b) 0 * c := by
  let f x y := z ⊓ (u x ⊔ v y)
  have comm (x y : L) : z ⊓ (x ⊓ y) = (z ⊓ x) ⊓ (z ⊓ y) := by
    rw [← inf_assoc (z ⊓ x), inf_eq_left.mpr (inf_le_left (a := z) (b := x)), inf_assoc]
  have kin : Kinetic (L := Lᵒᵈ) test r s c
      (fun x y => OrderDual.toDual (f x y)) (fun w => gap z (OrderDual.ofDual w)) := by
    constructor
    · exact fun _ _ h => gap_anti_right (α := L) h _
    · intro x y w _ hy _ d
      change f (x+w) y = f x y ⊓ f w y
      unfold f; rw [← splitL x y w d hy.nn, comm]
    · intro x y w hx _ _ d
      have e : f x (y+w) = f x y ⊓ f x w := by
        unfold f; rw [← splitR x y w hx.nn d, comm]
      exact ⟨e, show gap z (f x (y+w)) ≤ _ from e.symm ▸ gap_inf z (f x y) (f x w)⟩
    · intro x y w _ _ _ d
      exact show f w y ≤ f x y from
        inf_le_inf le_rfl (sup_le_sup (by rw [dieL _ d]; exact bot_le) le_rfl)
    · intro x y w _ _ _ d
      exact show f x w ≤ f x y from
        inf_le_inf le_rfl (sup_le_sup le_rfl (by rw [dieR _ d]; exact bot_le))
    · intro x y hx hy
      change gap z (f x y) ≤ _
      unfold f
      rw [gap,← inf_assoc,inf_idem]; exact cost _ _ hx.nn hy.nn
    · intro x y _ _ hx hy _ _ xy
      change z ⊓ _ ≤ z ⊓ _
      rw [inf_eq_left.mpr (hit x y hx hy xy)]
      exact inf_le_left
  obtain ⟨x,lx,ex⟩ := get_side (P := P) false (le_max_right r 0)
  obtain ⟨y,ly,ey⟩ := get_side (P := P) false (le_max_right s 0)
  have h : gap z (f x y) ≤ _ := kin.bound fa fb lx ly
  unfold f at h
  rwa [dieL _ (by rw [ex]; exact le_max_left ..),
    dieR _ (by rw [ey]; exact le_max_left ..), sup_bot_eq, inf_bot_eq,
    gap, inf_bot_eq, Valley.zero, sub_zero] at h

theorem Rect.cool (h : Rect t W) {test : P → P → Prop} {a b}
    (ne : i ≠ j) (fa : Fires test a) (fb : Fires (Function.swap test) b)
    {z : L} (le : z ≤ W B)
    (hit : ∀ x y, Left x → Left y → test x y → z ≤ pane W B i j x y) :
    rk z ≤ max ((t.atBox B).w i - a) 0 * max ((t.atBox B).w j - b) 0 *
      (t.atBox B).coeff {i,j} :=
  cool_cut _ _ _ fa fb (fun x => W (cut B i x)) (fun y => W (cut B j y)) z
    (fun _ => h.zero) (fun _ => h.zero)
    (fun _ _ _ => h.pane_split ne) (fun _ _ _ => h.pane_split' ne)
    (fun _ _ hx hy => (gap_mono_left le _).trans (h.pane_fee ne hx hy)) hit

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
