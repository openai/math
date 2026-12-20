module
public import OAI.NumberTheory.BSD.C02.Tape.Hub
public import OAI.NumberTheory.BSD.C02.Tape.Price

/-!
# Hub: basic consequences
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage.Obj

variable {s : Scale}

lemma Coord.vol_nonneg (X : Coord s) (K : NF) : 0 ≤ X.vol K :=
  mul_nonneg X.mult_nonneg (by positivity)

lemma Coord.mass_nonneg (X : Coord s) (K : NF) (B : Box) (c : Tint) : 0 ≤ X.mass K B c :=
  mul_nonneg (div_nonneg (X.vol_nonneg K) (by positivity)) B.m_pos.le

variable {K : NF}

namespace Tbl

variable {v : K.Pl} {A : Finset K.Gal} {X Y Z W : Coord s}

lemma Intg.definedAt {a : Tbl X Y ℂ} (ha : a.Intg K) (v : K.Pl) (A : Finset K.Gal) :
    a.DefinedAt v A :=
  fun _ _ => ha.localAt _

open Filter

lemma DefinedAt.neg {a : Tbl X Y ℂ} (ha : DefinedAt v A a) : DefinedAt v A (-a) :=
  fun g hg => (ha g hg).neg

lemma DefinedAt.add {a b : Tbl X Y ℂ} (ha : DefinedAt v A a) (hb : DefinedAt v A b) :
    DefinedAt v A (a + b) :=
  fun g hg => (ha g hg).add (hb g hg)

lemma DefinedAt.sub {a b : Tbl X Y ℂ} (ha : DefinedAt v A a) (hb : DefinedAt v A b) :
    DefinedAt v A (a - b) :=
  fun g hg => (ha g hg).sub (hb g hg)

lemma DefinedAt.mul {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ} (ha : DefinedAt v A a) (hb : DefinedAt v A b) :
    DefinedAt v A (a.mul b) :=
  fun g hg => (ha g hg).mul (hb g hg)

lemma DefinedAt.fromRows {a : Tbl X Z ℂ} {b : Tbl Y Z ℂ} (ha : DefinedAt v A a)
    (hb : DefinedAt v A b) : DefinedAt v A (a.fromRows b) :=
  fun g hg => (ha g hg).fromRows (hb g hg)

lemma DefinedAt.fromCols {a : Tbl X Y ℂ} {b : Tbl X Z ℂ} (ha : DefinedAt v A a)
    (hb : DefinedAt v A b) : DefinedAt v A (a.fromCols b) :=
  fun g hg => (ha g hg).fromCols (hb g hg)

lemma DefinedAt.transp {a : Tbl X Y ℂ} (ha : DefinedAt v A a) : DefinedAt v A a.transp :=
  fun g hg => (ha g hg).transp

lemma DefinedAt.submatrix {a : Tbl X Y ℂ} (ha : DefinedAt v A a)
    (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) : DefinedAt v A (a.submatrix r c) :=
  fun g hg => (ha g hg).submatrix r c

lemma DefinedAt.congr {a : Tbl X Y ℂ} (ha : DefinedAt v A a)
    {b : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = b n) : DefinedAt v A b :=
  fun g hg => (ha g hg).congr h

end Tbl

namespace Hub

variable {C : ℝ} (H : Hub C s K)
  {v : K.Pl} {d : ℝ} {k : ℕ} (X Y : Coord s) {B : Box}

lemma vol_T (w : ℝ) : (H.T X w).vol = X.vol K * max w 0 :=
  (H.vol _).trans (X.tape_rate K w)

lemma vol_TL (v : K.Pl) (d : ℝ) (X : Coord s) (w : ℝ) :
    (H.TL v d X w).vol = max d 0 * (X.vol K * max w 0) :=
  (H.vol_L v d _).trans (congrArg _ (X.tape_rate K w))

lemma len_slot_tint {c : Tint} (he : Enough v.1 k B d) (hc : c.F ≤ K) :
    len (H.slot v d k X B (c.colors hc)) = max d 0 * X.mass K B c := by
  rw [H.len_slot _ _ he, Tint.card_colors, Coord.mass, Coord.vol]
  ring

lemma onD_radix_map (A : Finset K.Gal) {p : Nat.Primes}
    (he : Enough v.1 k B d) (hp : p ≠ v.1) (t : ℝ) :
    (H.onD v d k (Tbl.radix X ℂ p t)).map (H.slot v d k X B A) =
      H.slot v d k X B A := by
  exact eq_of_len_eq (H.maps_slot _ _ he)
    (Hom.len_map_of_injective (H.onD_radix_inj _ _ _ hp _) _)

variable (v d k) (w w' : ℝ)

lemma act_zero (X Y : Coord s) : H.act w w' (0 : Tbl X Y ℂ) = 0 := by
  have h := H.act_add w w' (Tbl.intg_zero K X Y) (Tbl.intg_zero K X Y)
  rwa [add_zero, eq_comm, add_eq_left] at h

lemma actL_zero (X Y : Coord s) : H.actL v d w w' (0 : Tbl X Y ℂ) = 0 := by
  have h := H.actL_add v d w w' (Tbl.intg_zero K X Y) (Tbl.intg_zero K X Y)
  rwa [add_zero, eq_comm, add_eq_left] at h

lemma onD_zero (X Y : Coord s) : H.onD v d k (0 : Tbl X Y ℂ) = 0 := by
  have h := H.onD_add v d k (Tbl.intg_zero K X Y) (Tbl.intg_zero K X Y)
  rwa [add_zero, eq_comm, add_eq_left] at h

variable {X Y}

lemma act_neg {a : Tbl X Y ℂ} (ha : a.Intg K) :
    H.act w w' (-a) = -H.act w w' a := by
  rw [eq_neg_iff_add_eq_zero, ← H.act_add w w' ha.neg ha, neg_add_cancel, H.act_zero]

lemma act_sub {a b : Tbl X Y ℂ} (ha : a.Intg K) (hb : b.Intg K) :
    H.act w w' (a - b) = H.act w w' a - H.act w w' b := by
  rw [sub_eq_add_neg, H.act_add w w' ha hb.neg, H.act_neg w w' hb, sub_eq_add_neg]

lemma actL_neg {a : Tbl X Y ℂ} (ha : a.Intg K) :
    H.actL v d w w' (-a) = -H.actL v d w w' a := by
  rw [eq_neg_iff_add_eq_zero, ← H.actL_add v d w w' ha.neg ha, neg_add_cancel, H.actL_zero]

lemma actL_sub {a b : Tbl X Y ℂ} (ha : a.Intg K) (hb : b.Intg K) :
    H.actL v d w w' (a - b) = H.actL v d w w' a - H.actL v d w w' b := by
  rw [sub_eq_add_neg, H.actL_add v d w w' ha hb.neg, H.actL_neg v d w w' hb, sub_eq_add_neg]

lemma onD_neg {a : Tbl X Y ℂ} (ha : a.Intg K) :
    H.onD v d k (-a) = -H.onD v d k a := by
  rw [eq_neg_iff_add_eq_zero, ← H.onD_add v d k ha.neg ha, neg_add_cancel, H.onD_zero]

lemma onD_sub {a b : Tbl X Y ℂ} (ha : a.Intg K) (hb : b.Intg K) :
    H.onD v d k (a - b) = H.onD v d k a - H.onD v d k b := by
  rw [sub_eq_add_neg, H.onD_add v d k ha hb.neg, H.onD_neg v d k hb, sub_eq_add_neg]

variable {v d k}

lemma onD_neg_slot {A} {a : Tbl X Y ℂ}
    (he : Enough v.1 k B d) (ha : a.DefinedAt v A)
    {x} (hx : x ∈ H.slot v d k X B A) :
    H.onD v d k (-a) x = -H.onD v d k a x := by
  rw [eq_neg_iff_add_eq_zero, ← H.onD_add_slot he ha.neg ha hx, neg_add_cancel, H.onD_zero]
  rfl

lemma onD_sub_slot {A} {a b : Tbl X Y ℂ}
    (he : Enough v.1 k B d) (ha : a.DefinedAt v A) (hb : b.DefinedAt v A)
    {x} (hx : x ∈ H.slot v d k X B A) :
    H.onD v d k (a - b) x = H.onD v d k a x - H.onD v d k b x := by
  rw [sub_eq_add_neg, H.onD_add_slot he ha hb.neg hx, H.onD_neg_slot he hb hx, sub_eq_add_neg]

end Hub
end OAI.NumberTheory.BSD.C02
