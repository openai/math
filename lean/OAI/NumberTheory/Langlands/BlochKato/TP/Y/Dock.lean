module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Apart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Breadth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Tactic.Linarith
public import Mathlib.Basic.ENNReal.Real

/-!
# Rectangular spaces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad
open scoped ENNReal

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (A : Chart P) (w : Widths)

variable (E : Point) {G : Type} [AddCommGroup G] [Module E.R G]

def size (X : Submodule E.R G) : ℝ := (E.length X).toReal

lemma size_bot : size E (⊥ : Submodule E.R G) = 0 := by simp [size, Point.length_bot]

structure Dock (W : Cost P → Submodule E.R G) (c : ℝ) : Prop where
  stone : E.Stone G
  meet (d e) : W (d ⊓ e) = W d ⊓ W e
  compact (d) : E.Compact (W d : Set G)
  finite (d) : E.length (W d) ≠ ∞
  mass (d) : size E (W d) = A.vol w d * c

namespace Dock

variable {A w E} {W : Cost P → Submodule E.R G} {c : ℝ} (H : Dock A w E W c)
variable {d : Cost P} {X Y : Submodule E.R G}

include H

lemma mono : Monotone W := fun _ _ h =>
  inf_eq_left.mp (by rw [← H.meet, inf_eq_left.mpr h])

lemma finite_of_le (h : X ≤ W d) : E.length X ≠ ∞ :=
  ((E.length_mono h).trans_lt (lt_top_iff_ne_top.mpr (H.finite d))).ne

lemma size_mono (h : X ≤ Y) (h' : Y ≤ W d) : size E X ≤ size E Y :=
  ENNReal.toReal_mono (H.finite_of_le h') (E.length_mono h)

lemma size_add (hx : X ≤ W d) (hy : Y ≤ W d) :
    size E (X ⊔ Y) + size E (X ⊓ Y) = size E X + size E Y := by
  unfold size
  rw [← ENNReal.toReal_add (H.finite_of_le (sup_le hx hy))
      (H.finite_of_le (inf_le_left.trans hx)),
    ← ENNReal.toReal_add (H.finite_of_le hx) (H.finite_of_le hy),
    Point.length_sup_add_length_inf]

lemma eq_of_size (hc : E.Compact (X : Set G)) (h : X ≤ W d) (hs : size E X = size E (W d)) :
    X = W d :=
  H.stone.eq_of_length_le hc (H.finite_of_le h) h
    ((ENNReal.toReal_le_toReal (H.finite d) (H.finite_of_le h)).mp hs.ge)

lemma bot {x : ℕ} (hd : A.wide w (.inl x) d ≤ 0) : W d = ⊥ := by
  refine (H.eq_of_size E.compact_zero bot_le ?_).symm
  rw [size_bot, H.mass, vol _ _ _ x, max_eq_right hd, mul_zero, zero_mul]

variable [IsOrderedAddMonoid P]
variable {x : ℕ} {p q : P}

lemma cut (hp : 0 ≤ p) : W (d - poi x p) ≤ W d :=
  H.mono (sub_le_self _ (poi_nonneg.mpr hp))

lemma extend (hp : 0 ≤ p) : W d ≤ W (d + poi x p) :=
  H.mono (le_add_of_nonneg_right (poi_nonneg.mpr hp))

lemma pull (h : Apart p q) :
    W d ⊓ W (d + poi x q - poi x p) = W (d - poi x p) := by
  rw [← H.meet, (h.poi' x).restrict]

lemma inf (h : Apart p q) :
    W (d - poi x p) ⊓ W (d - poi x q) = W (d - poi x (p + q)) := by
  rw [← H.meet, (h.poi' x).meet, map_add]

lemma sup (h : Apart p q) (hw : A.width (p + q) ≤ A.wide w (.inl x) d) :
    W (d - poi x p) ⊔ W (d - poi x q) = W d := by
  have hp := width_nonneg A h.fst
  have hq := width_nonneg A h.snd
  rw [map_add] at hw
  have hd : 0 ≤ A.wide w (.inl x) d := (add_nonneg hp hq).trans hw
  refine H.eq_of_size (H.stone.sup (H.compact _) (H.compact _))
    (sup_le (H.cut h.fst) (H.cut h.snd)) ?_
  have l := H.size_add (H.cut (d := d) (x := x) h.fst) (H.cut (x := x) h.snd)
  rw [H.inf h, H.mass, H.mass, H.mass, vol_sub, vol_sub, vol_sub, map_add,
    max_eq_left (sub_nonneg.mpr hw),
    max_eq_left (sub_nonneg.mpr ((le_add_of_nonneg_right hq).trans hw)),
    max_eq_left (sub_nonneg.mpr ((le_add_of_nonneg_left hp).trans hw))] at l
  rw [H.mass, vol _ _ _ x, max_eq_left hd]
  linarith only [l]

lemma stair (h : Apart p q) (hw : A.width p ≤ A.wide w (.inl x) d) :
    W (d + poi x q) ≤ W d ⊔ W (d + poi x q - poi x p) := by
  have h' : A.width (p + q) ≤ A.wide w (.inl x) (d + poi x q) := by
    rw [wide_add, map_add]
    exact add_le_add hw le_rfl
  simpa only [add_sub_cancel_right, sup_comm] using (H.sup h h').ge

end Dock

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
