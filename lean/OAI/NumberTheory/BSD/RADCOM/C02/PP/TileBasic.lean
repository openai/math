module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Tile
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.MatBasic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Tile and rank operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Layout Moment
open scoped ENNReal

/-! ## Dimension -/

section
variable {ι : Type*} {A B : Rows ι}

theorem Iso.card_eq (e : Iso A B) (i) : Fintype.card (A i) = Fintype.card (B i) := by
  classical
  have h := Matrix.trace_mul_comm (e.inv i) (e.hom i)
  rw [← Mat.comp_val, ← Mat.comp_val, e.inv_hom, e.hom_inv,
    Mat.id_val, Mat.id_val, Matrix.trace_one, Matrix.trace_one] at h
  exact Nat.cast_injective h

theorem Iso.mass_eq [Nonempty ι] (e : Iso A B) : mass A = mass B := by
  simp only [mass, e.card_eq]

theorem Iso.bal [Nonempty ι] (e : Iso A B) : Bal A B := by
  intro i
  rw [e.card_eq i, e.mass_eq]

end

variable {ι : Type 1} {τ : Type} {A B C D : Rows ι} {L M : Layout τ} {X : Tile ι τ}

namespace Tile
variable (X)

lemma push_mono (f : Mat A B) {x y : X A L} (h : x ≤ y) : X.push f x ≤ X.push f y := by
  rw [← sup_eq_right, ← push_sup, sup_eq_right.mpr h]

lemma push_smul (q : ℚ) (f : Mat A B) (x : X A L) : X.push (q • f) x ≤ X.push f x := by
  simpa only [← push_comp, Mat.smul_comp, Mat.id_comp] using X.push_scalar q (X.push f x)

lemma rel_mono (r : L.Hom M) {x y : X A L} (h : x ≤ y) : X.rel r x ≤ X.rel r y := by
  rw [← sup_eq_right, ← rel_sup, sup_eq_right.mpr h]

lemma ten_mono {x x' : X A L} {y y' : X B M} (h : x ≤ x') (k : y ≤ y') :
    X.ten x y ≤ X.ten x' y' := by
  apply le_trans (b := X.ten x' y)
  · rw [← sup_eq_right, ← sup_ten, sup_eq_right.mpr h]
  · rw [← sup_eq_right, ← ten_sup, sup_eq_right.mpr k]

lemma sum_mono {x x' : X A L} {y y' : X B L} (h : x ≤ x') (k : y ≤ y') :
    X.sum x y ≤ X.sum x' y' :=
  sup_le_sup (X.push_mono _ h) (X.push_mono _ k)

/-! ## Origins and sums -/

lemma push_o_eq (f : Mat A B) (s : Mat B A) (h : f ⋄ s = .id) (L : Layout τ) :
    X.push f (X A L).o = (X B L).o := by
  refine le_antisymm (X.push_o ..) ?_
  simpa only [← push_comp, h, push_id] using X.push_mono f (X.push_o s L)

lemma inl_le (x : X A L) (y : X B L) :
    X.push .inl x ≤ X.sum x y := le_sup_left

lemma inr_le (x : X A L) (y : X B L) :
    X.push .inr y ≤ X.sum x y := le_sup_right

lemma push_sum (f : Mat (A.sum B) C) (x : X A L) (y : X B L) :
    X.push f (X.sum x y) = X.push (f ⋄ .inl) x ⊔ X.push (f ⋄ .inr) y := by
  rw [sum, push_sup, push_comp, push_comp]

lemma fst_sum (x : X A L) (y : X B L) : X.push .fst (X.sum x y) = x := by
  rw [push_sum, Mat.fst_inl, push_id, Mat.fst_inr]
  exact sup_eq_left.mpr (X.push_zero ..)

lemma snd_sum (x : X A L) (y : X B L) : X.push .snd (X.sum x y) = y := by
  rw [push_sum, Mat.snd_inr, push_id, Mat.snd_inl]
  exact sup_eq_right.mpr (X.push_zero ..)

lemma diag_sum (f : Mat A C) (g : Mat B D) (x : X A L) (y : X B L) :
    X.push (f.diag g) (X.sum x y) = X.sum (X.push f x) (X.push g y) := by
  rw [push_sum, Mat.diag_inl, Mat.diag_inr, push_comp, push_comp, sum]

lemma push_pair_le (f : Mat C A) (g : Mat C B) (x : X C L) :
    X.push (f.pair g) x ≤ X.sum (X.push f x) (X.push g x) := by
  rw [Mat.pair, sum, ← push_comp, ← push_comp]
  exact X.push_add ..

lemma le_sum (x : X (A.sum B) L) : x ≤ X.sum (X.push .fst x) (X.push .snd x) := by
  simpa only [Mat.pair_fst_snd, push_id] using X.push_pair_le .fst .snd x

lemma sum_o (A B : Rows ι) (L : Layout τ) :
    X.sum (X A L).o (X B L).o = (X (A.sum B) L).o :=
  le_antisymm (sup_le (X.push_o ..) (X.push_o ..))
    ((X.le_sum _).trans (X.sum_mono (X.push_o ..) (X.push_o ..)))

end Tile

/-! ## Rank -/

variable [Nonempty ι]

namespace IsRank

variable {J : ℝ} {r : Rank X} (hr : IsRank X J r)
include hr

lemma iso (e : Iso A B) (x : X A L) : r (X.push e.hom x) = r x := by
  refine le_antisymm (hr.push e.bal e.hom x) ?_
  simpa only [← X.push_comp, e.inv_hom, X.push_id]
    using hr.push e.bal.symm e.inv (X.push e.hom x)

lemma push_comp_iso (e : Iso B C) (f : Mat A B) (x : X A L) :
    r (X.push (e.hom ⋄ f) x) = r (X.push f x) := by
  rw [X.push_comp, hr.iso]

lemma push_finite {x : X A L} (hx : r x ≠ ⊤) (bal : Bal A B) (f : Mat A B) :
    r (X.push f x) ≠ ⊤ :=
  ne_top_of_le_ne_top hx (hr.push bal f x)

lemma sum_finite {x : X A L} {y : X B L} (hx : r x ≠ ⊤) (hy : r y ≠ ⊤)
    (bal : Bal A B) : r (X.sum x y) ≠ ⊤ := by
  rw [hr.sum bal]
  exact ENNReal.add_ne_top.mpr ⟨hx,hy⟩

lemma lift_finite {x : X A L} (hx : r x ≠ ⊤) (t : ℝ) : r (X.lift x t) ≠ ⊤ := by
  rw [hr.lift]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx

end IsRank

namespace Env

variable (E : Env X)

lemma rank_ne_top {x : X A L} {J} : E.rank J x ≠ ⊤ ↔ E.Q x J ≠ ⊤ := by
  constructor
  · intro h k
    apply h
    unfold rank
    rw [k, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mass_pos _)).ne']
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top

lemma real_rank (x : X A L) (J) :
    (E.rank J x).toReal = mass A * (E.Q x J).toReal := by
  unfold rank
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mass_pos A).le]

variable {E}

lemma Fair.rank {x : X A L} (hx : E.Fair x) {J} (hJ : 0 < J) : E.rank J x ≠ ⊤ :=
  E.rank_ne_top.mpr (hx hJ)

variable [E.Laws]

lemma Fair.push {x : X A L} (hx : E.Fair x) (h : Bal A B) (f : Mat A B) :
    E.Fair (X.push f x) :=
  fun _ hJ => E.rank_ne_top.mp ((Laws.isRank hJ).push_finite (hx.rank hJ) h f)

namespace Gen
variable {x : X A L}

lemma iso (hx : E.Gen x) (e : Iso A B) : E.Gen (X.push e.hom x) :=
  Laws.gen_iso e hx

lemma gate (hx : E.Gen x) (g : A.Gate B) : E.Gen (X.push (.gate g) x) :=
  hx.iso (.gate g)

lemma rel (hx : E.Gen x) (r : L.Hom M) : E.Gen (X.rel r x) :=
  Laws.gen_rel r hx

lemma lift (hx : E.Gen x) (t) : E.Gen (X.lift x t) := Laws.gen_lift hx t

lemma sum (hx : E.Gen x) {y : X B L} (hy : E.Gen y) (h : Bal A B) :
    E.Gen (X.sum x y) := Laws.gen_sum h hx hy

lemma ten (hx : E.Gen x) {y : X B M} (hy : E.Gen y) :
    E.Gen (X.ten x y) := Laws.gen_ten hx hy

lemma fair (hx : E.Gen x) : E.Fair x := Laws.fair hx

end Gen
end Env
end OAI.NumberTheory.BSD.RADCOM.PP
