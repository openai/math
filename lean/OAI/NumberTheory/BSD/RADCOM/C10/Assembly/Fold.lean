module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Ends
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import Mathlib.Data.Finset.Sum
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-!
# Narrow folds

Folding endpoint pairs is functorial for lattice homomorphisms.
Gluing two families on independent tensor factors gives the box of
the separate folds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Ends
open Finset

variable {L M I J : Type*}

theorem Valid.lo [Preorder L] {a} {e : Ends L} (h : e.Valid a) :
    e.lo ≤ a := h.le.trans h.hi

theorem Valid.map [Preorder L] [Preorder M] {a b} {e : Ends L}
    (h : e.Valid a) {f : L → M} (hf : Monotone f) (ha : f a ≤ b) :
    (e.map f).Valid b := ⟨hf h.le, (hf h.hi).trans ha⟩

section
variable [Lattice L] [OrderBot L]

open scoped Classical
/-- Collect intervals, indexed. -/
def fold (a : L) (s : Finset I) (e : I → Ends L) : Ends L :=
  collect a (s.image e)

variable {a b : L} {s : Finset I} {e : I → Ends L}

theorem valid_fold (a : L) (s : Finset I) (e : I → Ends L) :
    (fold a s e).Valid a := collect_valid ..

theorem fold_lo (a : L) (s : Finset I) (e : I → Ends L) :
    (fold a s e).lo = s.sup fun i => (fold a s e).hi ⊓ (e i).lo := by
  unfold fold; rw [collect_lo, sup_image]; rfl

theorem le_fold_hi :
    b ≤ (fold a s e).hi ↔ b ≤ a ∧ ∀ i ∈ s, b ≤ (e i).hi := by
  simp [fold, le_collect_hi]

theorem fold_hi_empty : (fold a ∅ e).hi = a := by
  simp [le_antisymm_iff, le_fold_hi, (valid_fold a ∅ e).hi]

theorem fold_hi_insert [DecidableEq I] (i : I) :
    (fold a (insert i s) e).hi = (e i).hi ⊓ (fold a s e).hi := by
  apply eq_of_forall_le_iff
  simp [le_fold_hi, and_left_comm]

theorem fold_singleton {i} (h : (e i).Valid a) :
    fold a {i} e = e i := by
  have hh : (fold a {i} e).hi = (e i).hi :=
    eq_of_forall_le_iff (fun x => by simp [le_fold_hi]; exact fun hx => hx.trans h.hi)
  exact Ends.ext (by rw [fold_lo, hh, sup_singleton, inf_eq_right.mpr h.le]) hh

theorem fold_congr {e' : I → Ends L} (h : ∀ i ∈ s, e i = e' i) :
    fold a s e = fold a s e' := by
  rw [fold, fold, image_congr h]

theorem fold_image [DecidableEq J] (a : L) (s : Finset I) (p : I → J) (f : J → Ends L) :
    fold a (s.image p) f = fold a s (fun i => f (p i)) := by
  rw [fold, image_image]; rfl

theorem fold_hi_disjSum (a : L) (s : Finset I) (t : Finset J) (e) :
    (fold a (s.disjSum t) e).hi =
      (fold a s (e <| .inl ·)).hi ⊓ (fold a t (e <| .inr ·)).hi := by
  apply eq_of_forall_le_iff
  simp [le_fold_hi, Sum.forall, and_assoc, and_left_comm]

theorem fold_union_image {K : Type*} [DecidableEq K]
    (a : L) (s : Finset I) (t : Finset J)
    (p : I → K) (q : J → K) (g : K → Ends L) :
    fold a (s.image p ∪ t.image q) g =
      fold a (s.disjSum t) (Sum.elim (g ∘ p) (g ∘ q)) := by
  unfold fold
  rw [image_union, image_image, image_image]
  congr 1
  ext
  simp [Sum.exists]

theorem map_fold [Lattice M] [OrderBot M] (he : ∀ i ∈ s, (e i).Valid a)
    (g : L → M) (hbot : g ⊥ = ⊥)
    (hsup : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (hinf : ∀ x y, x ≤ a → y ≤ a → g (x ⊓ y) = g x ⊓ g y) :
    (fold a s e).map g = fold (g a) s (fun i => (e i).map g) := by
  have hh : g (fold a s e).hi = (fold (g a) s (fun i => (e i).map g)).hi := by
    induction s using Finset.induction_on with
    | empty => rw [fold_hi_empty, fold_hi_empty]
    | @insert i s _ ih =>
      rw [fold_hi_insert, fold_hi_insert,
        hinf _ _ (he i (by simp)).hi (valid_fold ..).hi, ih (fun j hj => he j (by simp [hj]))]
      rfl
  refine Ends.ext ?_ hh
  rw [map_lo, fold_lo, apply_sup_eq_sup_comp g hsup hbot, fold_lo, ← hh]
  exact sup_congr rfl fun i hi => hinf _ _ (valid_fold ..).hi (he i hi).lo

end

open Sheet Ob Cut

variable {G : Sheet} [G.Tensor] [G.Rectangle] {X Y : G.Ob}

theorem Valid.mul {e f : Ends G.Cut} (he : e.Valid X.full) (hf : f.Valid Y.full) :
    (e * f).Valid (X * Y).full where
  hi := mul_le_full he.hi hf.hi
  le := sup_le (mul_le_mul_left he.le _) (mul_le_mul_right hf.le _)

variable [G.PureRects]

theorem fold_mul {s : Finset I} {t : Finset J}
    {e : I → Ends G.Cut} {f : J → Ends G.Cut}
    (he : ∀ i ∈ s, (e i).Valid X.full) (hf : ∀ j ∈ t, (f j).Valid Y.full) :
    fold X.full s e * fold Y.full t f =
      fold (X * Y).full (s.disjSum t)
        (Sum.elim (fun i => (e i).map (· * Y.full)) (fun j => (f j).map (X.full * ·))) := by
  let E := fold X.full s e
  let F := fold Y.full t f
  have hE : E.hi ≤ X.full := (valid_fold ..).hi
  have hF : F.hi ≤ Y.full := (valid_fold ..).hi
  have hl := map_fold he (· * Y.full) (bot_mul_cut _) (sup_mul_cut · · _)
    (fun _ _ hx hy => inf_mul_cut hx hy le_rfl)
  have hr := map_fold hf (X.full * ·) (mul_bot_cut _) (mul_sup_cut _)
    (fun _ _ hx hy => mul_inf_cut le_rfl hx hy)
  let g := Sum.elim (fun i => (e i).map (· * Y.full)) (fun j => (f j).map (X.full * ·))
  have hh : (fold (X * Y).full (s.disjSum t) g).hi = E.hi * F.hi := by
    rw [fold_hi_disjSum, full_mul]
    simp only [g, Sum.elim_inl, Sum.elim_inr, ← hl, ← hr]
    exact exchange hE hF
  symm
  refine Ends.ext ?_ hh
  rw [fold_lo, sup_disjSum, hh, mul_lo, fold_lo, fold_lo, finset_sup_mul, mul_finset_sup]
  refine congrArg₂ (· ⊔ ·) (sup_congr rfl fun i hi => ?_) (sup_congr rfl fun i hi => ?_)
  · simp only [Sum.elim_inl, map_lo]
    rw [mul_inf_mul_cut hE (he i hi).lo hF le_rfl, inf_eq_left.mpr hF]
  · simp only [Sum.elim_inr, map_lo]
    rw [mul_inf_mul_cut hE le_rfl hF (hf i hi).lo, inf_eq_left.mpr hE]

end OAI.NumberTheory.BSD.RADCOM.C10.Ends
