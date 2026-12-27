module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near

/-!
# Leakage calculus

Leak measured in target dimension units. With sources and targets
in one comparable size class, multiply by target relative dimension
to switch normalizations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud

open H.Row Mat H2
variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D] {e : Env}
variable {f : Op B A}

section
variable (hf : e.Admits f) (X X' : Cloud e A) (Y Y' : Cloud e B)
include hf

theorem leak_nonneg : 0 ≤ X.leak f Y := sub_nonneg.mpr (vol_mono (le_extend hf X Y))

theorem leak_gap : X.leak f Y = gap (X.extend f Y) Y := (gap_of_ge (le_extend hf X Y)).symm

theorem vol_cut : vol (X.cut f Y) = vol X - e.ratio B A * X.leak f Y := by
  rw [leak_cut hf, ← mul_assoc, hf.peers.symm.ratio_inv, one_mul]
  abel

theorem balance :
    e.ratio A B * vol (X.cut f Y) + vol (X.extend f Y) = e.ratio A B * vol X + vol Y := by
  rw [vol_cut hf, mul_sub, ← mul_assoc, hf.peers.ratio_inv, one_mul, leak]
  abel

theorem gap_pair :
    e.ratio A B * gap (X.cut f Y) (X'.cut f Y') +
        gap (X.extend f Y) (X'.extend f Y') ≤ e.ratio A B * gap X X' + gap Y Y' := by
  have he := vol_mono (sup_le (extend_mono hf (le_sup_left (a:=X) (b:=X'))
    (le_sup_left (a:=Y) (b:=Y'))) (extend_mono hf le_sup_right le_sup_right))
  have hc := vol_mono (sup_le (cut_mono hf (le_sup_left (a:=X) (b:=X'))
    (le_sup_left (a:=Y) (b:=Y'))) (cut_mono hf le_sup_right le_sup_right))
  unfold gap
  linarith only [he, mul_le_mul_of_nonneg_left hc hf.peers.pos.le, balance hf X' Y',
    balance hf (X ⊔ X') (Y ⊔ Y')]

theorem gap_extend :
    gap (X.extend f Y) (X'.extend f Y') ≤ e.ratio A B * gap X X' + gap Y Y' :=
  (le_add_of_nonneg_left (mul_nonneg hf.peers.pos.le (gap_nonneg ..))).trans (gap_pair hf ..)

theorem gap_cut :
    gap (X.cut f Y) (X'.cut f Y') ≤ gap X X' + e.ratio B A * gap Y Y' := by
  apply le_of_mul_le_mul_left _ hf.peers.pos
  rw [mul_add, ← mul_assoc, hf.peers.ratio_inv, one_mul]
  exact (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_pair hf ..)

end

variable {X X' : Cloud e A} {Y Y' : Cloud e B}

theorem Carry.no_leak (h : X.Carry f Y) : X.leak f Y = 0 := by simp [leak, h.eq]

theorem leak_eq_zero (hf : e.Admits f) : X.leak f Y = 0 ↔ X.Carry f Y := by
  rw [leak_gap hf, gap_eq_zero, extend_le hf]
  simp

theorem leak_mono (hf : e.Admits f) (hx : X ≤ X') (hy : Y' ≤ Y) :
    X.leak f Y ≤ X'.leak f Y' :=
  calc
    _ ≤ X'.leak f Y := sub_le_sub (vol_mono (extend_mono hf hx le_rfl)) le_rfl
    _ ≤ _ := by
      rw [leak_cut hf, leak_cut hf]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl (vol_mono (cut_mono hf le_rfl hy))) hf.peers.pos.le

theorem leak_mm {g : Op C B} (hf : e.Admits f) (hg : e.Admits g)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    X.leak (g ◆ f) Z ≤ e.ratio B C * X.leak f Y + Y.leak g Z := by
  calc
    _ ≤ gap ((X.extend f Y).extend g Z) Z := by
      rw [leak_gap (hg.mm hf)]
      refine gap_mono ((extend_le (hg.mm hf)).mpr ⟨?_, le_extend hg ..⟩) le_rfl
      exact (Carry.extend hf ..).mm (.extend hg ..)
    _ ≤ gap ((X.extend f Y).extend g Z) (Y.extend g Z) + gap (Y.extend g Z) Z :=
      gap_triangle ..
    _ ≤ _ := by
      rw [leak_gap hg, leak_gap hf]
      simpa using gap_extend hg (X.extend f Y) Y Z Z

theorem leak_lip (hf : e.Admits f) (X X' : Cloud e A) (Y Y' : Cloud e B) :
    X.leak f Y ≤ e.ratio A B * gap X X' + X'.leak f Y' + gap Y' Y := by
  have h := leak_mm hf .one X Y' Y
  have k := leak_mm .one hf X X' Y'
  simp at h k
  linarith only [h, k]

theorem leak_add (hf : e.Admits f) {g : Op B A} (hg : e.Admits g)
    (X : Cloud e A) (Y : Cloud e B) :
    X.leak (f + g) Y ≤ X.leak f Y + X.leak g Y := by
  have h : X.extend (f + g) Y ≤ X.extend f (X.extend g Y) :=
    (extend_le (hf.add hg)).mpr
      ⟨(Carry.extend hf ..).add ((Carry.extend hg ..).mono le_rfl (le_extend hf ..)),
        (le_extend hg ..).trans (le_extend hf ..)⟩
  have k : X.leak f (X.extend g Y) ≤ X.leak f Y := leak_mono hf le_rfl (le_extend hg ..)
  unfold leak at *
  linarith only [k, vol_mono h]

theorem extend_neg (hf : e.Admits f) (X : Cloud e A) (Y : Cloud e B) :
    X.extend (-f) Y = X.extend f Y := by
  apply eq_of_forall_ge_iff
  intro V
  rw [extend_le hf.neg, extend_le hf]
  exact and_congr ⟨fun h => by simpa using h.neg, Carry.neg⟩ Iff.rfl

theorem leak_neg (hf : e.Admits f) (X : Cloud e A) (Y : Cloud e B) :
    X.leak (-f) Y = X.leak f Y := by simp [leak, extend_neg hf]

@[simp] theorem gap_ten_left (X : Cloud e A) (Y Y' : Cloud e B) :
    gap (X.ten Y) (X.ten Y') = gap Y Y' := by simp [gap, ← ten_sup]

@[simp] theorem gap_ten_right (X X' : Cloud e A) (Y : Cloud e B) :
    gap (X.ten Y) (X'.ten Y) = gap X X' := by simp [gap, ← sup_ten]

theorem gap_ten (X X' : Cloud e A) (Y Y' : Cloud e B) :
    gap (X.ten Y) (X'.ten Y') ≤ gap X X' + gap Y Y' := by
  simpa using gap_triangle (X.ten Y) (X'.ten Y) (X'.ten Y')

theorem gap_sum (h : e.Peers A B) (X X' : Cloud e A) (Y Y' : Cloud e B) :
    gap (X.sum Y) (X'.sum Y') =
      e.ratio A (A + B) * gap X X' + e.ratio B (A + B) * gap Y Y' := by
  unfold gap
  rw [← sum_sup h, vol_sum h, vol_sum h]
  ring

theorem leak_bidi (h : e.Peers A B) (k : e.Peers C D)
    {f : Op C A} {g : Op D B} (hf : e.Admits f) (hg : e.Admits g)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) (W : Cloud e D) :
    (X.sum Y).leak (f.bidi g) (Z.sum W) =
      e.ratio C (C + D) * X.leak f Z + e.ratio D (C + D) * Y.leak g W := by
  unfold leak
  rw [extend_bidi h k hf hg, vol_sum k, vol_sum k]
  ring

theorem gap_act {u : BasisChange B A} (h : e.Ready u) (X X' : Cloud e A) :
    gap (act u X) (act u X') = gap X X' := by
  rw [gap, ← act_sup h, vol_act h, vol_act h, add_sub_add_right_eq_sub]
  rfl

@[simp] theorem gap_perm (s : Reindex A B) (X X' : Cloud e A) :
    gap (perm s X) (perm s X') = gap X X' :=
  gap_act (.perm s) _ _

theorem extend_cols {f : Op C A} {g : Op C B} (hf : e.Admits f) (hg : e.Admits g)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    (X.sum Y).extend (cols f g) Z = X.extend f (Y.extend g Z) :=
  eq_of_forall_ge_iff fun _ => by
    rw [extend_le (hf.cols hg), carry_cols (hf.peers.trans hg.peers.symm),
      extend_le hf, extend_le hg, and_assoc]

theorem cut_rows {f : Op B A} {g : Op C A} (hf : e.Admits f) (hg : e.Admits g)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    X.cut (rows f g) (Y.sum Z) = (X.cut f Y).cut g Z :=
  eq_of_forall_le_iff fun _ => by
    rw [le_cut (hf.rows hg), carry_rows (hf.peers.symm.trans hg.peers),
      le_cut hg, le_cut hf, and_assoc]

theorem leak_cols {f : Op C A} {g : Op C B} (hf : e.Admits f) (hg : e.Admits g)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    (X.sum Y).leak (cols f g) Z = X.leak f (Y.extend g Z) + Y.leak g Z := by
  unfold leak
  rw [extend_cols hf hg]
  abel

theorem leak_rows {f : Op B A} {g : Op C A} (hf : e.Admits f) (hg : e.Admits g)
    (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    X.leak (rows f g) (Y.sum Z) =
      e.ratio B (B + C) * X.leak f Y + e.ratio C (B + C) * (X.cut f Y).leak g Z := by
  have h := hf.peers.symm.trans hg.peers
  rw [leak_cut (hf.rows hg), leak_cut hf, leak_cut hg, cut_rows hf hg,
    mul_left_comm _ (e.ratio A B), ← mul_assoc (e.ratio A B), hf.peers.mul_ratio h.left,
    mul_left_comm _ (e.ratio A C), ← mul_assoc (e.ratio A C), hg.peers.mul_ratio h.right]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
