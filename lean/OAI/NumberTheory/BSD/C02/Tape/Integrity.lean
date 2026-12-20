module

public import OAI.NumberTheory.BSD.C02.Tape.Operations
public import OAI.NumberTheory.BSD.C02.Tape.Radix
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Table integrality closure properties
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Tbl

open Classical Filter RankCircuits

variable {s : Scale} {X Y Z W : Coord s}
  {K F : NF} {v : K.Pl}

lemma Based.extend {a : Tbl X Y ℂ} (ha : a.Based F) (h : F ≤ K) : a.Based K :=
  ha.mono fun _ hn i j => h (hn i j)

lemma Intg.mono {a : Tbl X Y ℂ} (ha : a.Intg F) (h : F ≤ K) : a.Intg K :=
  ⟨ha.based.extend h,ha.isIntegral⟩

lemma Intg.localAt {a : Tbl X Y ℂ} (ha : a.Intg K) (v : K.Pl) : a.Local v :=
  ⟨ha.based, ha.isIntegral.mono fun _ hn i j =>
    finEmb_norm_le_one v.lift.toRingHom ⟨_,hn i j⟩⟩

section

private def Over (R : Subring ℂ) (a : Tbl X Y ℂ) : Prop :=
  ∀ᶠ n in divF, ∀ i j, a n i j ∈ R

variable {R : Subring ℂ}

private lemma Over.neg {a : Tbl X Y ℂ} (ha : Over R a) : Over R (-a) :=
  ha.mono fun _ h i j => R.neg_mem (h i j)

private lemma Over.add {a b : Tbl X Y ℂ} (ha : Over R a) (hb : Over R b) : Over R (a + b) :=
  (ha.and hb).mono fun _ h i j => R.add_mem (h.1 i j) (h.2 i j)

private lemma Over.sub {a b : Tbl X Y ℂ} (ha : Over R a) (hb : Over R b) : Over R (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

private lemma Over.mul {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ} (ha : Over R a) (hb : Over R b) :
    Over R (a.mul b) :=
  (ha.and hb).mono fun _ h i j =>
    R.sum_mem fun k _ => R.mul_mem (h.1 i k) (h.2 k j)

private lemma Over.fromRows {a : Tbl X Z ℂ} {b : Tbl Y Z ℂ} (ha : Over R a) (hb : Over R b) :
    Over R (a.fromRows b) :=
  (ha.and hb).mono fun _ h i j => by cases i; exact h.1 _ j; exact h.2 _ j

private lemma Over.fromCols {a : Tbl X Y ℂ} {b : Tbl X Z ℂ} (ha : Over R a) (hb : Over R b) :
    Over R (a.fromCols b) :=
  (ha.and hb).mono fun _ h i j => by cases j; exact h.1 i _; exact h.2 i _

private lemma Over.transp {a : Tbl X Y ℂ} (ha : Over R a) : Over R a.transp :=
  ha.mono fun _ h i j => h j i

private lemma Over.submatrix {a : Tbl X Y ℂ} (ha : Over R a)
    (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) : Over R (a.submatrix r c) :=
  ha.mono fun _ h i j => h (r _ i) (c _ j)

private lemma Over.congr {a : Tbl X Y ℂ} (ha : Over R a)
    {b : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = b n) : Over R b :=
  (ha.and h).mono fun _ hh i j => hh.2 ▸ hh.1 i j

private lemma overR_zero (R : Subring ℂ) (X Y : Coord s) : Over R (0 : Tbl X Y ℂ) :=
  Eventually.of_forall fun _ _ _ => R.zero_mem

private lemma overR_ident (R : Subring ℂ) (X : Coord s) : Over R (ident X ℂ) :=
  Eventually.of_forall fun n i j => by
    rw [ident_apply, Matrix.one_apply]; split <;> simp

private lemma overR_radix (R : Subring ℂ) (X : Coord s) (p : Nat.Primes) (t : ℝ) :
    Over R (radix X ℂ p t) :=
  Eventually.of_forall fun n i j => by
    rw [radix_apply, Matrix.diagonal_apply]; split <;> simp

private lemma overR_inl (R : Subring ℂ) (X Y : Coord s) : Over R (inl X Y ℂ) :=
  (overR_ident _ _).fromCols (overR_zero _ _ _)

private lemma overR_inr (R : Subring ℂ) (X Y : Coord s) : Over R (inr X Y ℂ) :=
  (overR_zero _ _ _).fromCols (overR_ident _ _)

private lemma overR_fst (R : Subring ℂ) (X Y : Coord s) : Over R (fst X Y ℂ) :=
  (overR_ident _ _).fromRows (overR_zero _ _ _)

private lemma overR_snd (R : Subring ℂ) (X Y : Coord s) : Over R (snd X Y ℂ) :=
  (overR_zero _ _ _).fromRows (overR_ident _ _)

private lemma based_iff {a : Tbl X Y ℂ} :
    a.Based K ↔ Over K.field.toSubalgebra.toSubring a :=
  Iff.rfl

private lemma intg_iff {a : Tbl X Y ℂ} :
    a.Intg K ↔ Over (K.field.toSubalgebra.toSubring ⊓ (integralClosure ℤ ℂ).toSubring) a :=
  ⟨fun h => (h.based.and h.isIntegral).mono fun _ hh i j => ⟨hh.1 i j, hh.2 i j⟩,
   fun h => ⟨h.mono fun _ hh i j => (hh i j).1, h.mono fun _ hh i j => (hh i j).2⟩⟩

private lemma local_iff {a : Tbl X Y ℂ} :
    a.Local v ↔ Over (K.field.toSubalgebra.toSubring ⊓
      (cpInt v.1).toSubring.comap v.lift.toRingHom) a :=
  ⟨fun h => (h.based.and h.bound).mono fun _ hh i j => ⟨hh.1 i j, hh.2 i j⟩,
   fun h => ⟨h.mono fun _ hh i j => (hh i j).1, h.mono fun _ hh i j => (hh i j).2⟩⟩

end

lemma Based.neg {a : Tbl X Y ℂ} (ha : Based K a) : Based K (-a) :=
  based_iff.mpr ((based_iff.mp ha).neg)

lemma Based.add {a b : Tbl X Y ℂ} (ha : Based K a) (hb : Based K b) : Based K (a + b) :=
  based_iff.mpr ((based_iff.mp ha).add (based_iff.mp hb))

lemma Based.sub {a b : Tbl X Y ℂ} (ha : Based K a) (hb : Based K b) : Based K (a - b) :=
  based_iff.mpr ((based_iff.mp ha).sub (based_iff.mp hb))

lemma Based.mul {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ} (ha : Based K a) (hb : Based K b) :
    Based K (a.mul b) :=
  based_iff.mpr ((based_iff.mp ha).mul (based_iff.mp hb))

lemma Based.fromRows {a : Tbl X Z ℂ} {b : Tbl Y Z ℂ} (ha : Based K a) (hb : Based K b) :
    Based K (a.fromRows b) :=
  based_iff.mpr ((based_iff.mp ha).fromRows (based_iff.mp hb))

lemma Based.fromCols {a : Tbl X Y ℂ} {b : Tbl X Z ℂ} (ha : Based K a) (hb : Based K b) :
    Based K (a.fromCols b) :=
  based_iff.mpr ((based_iff.mp ha).fromCols (based_iff.mp hb))

lemma Based.transp {a : Tbl X Y ℂ} (ha : Based K a) : Based K a.transp :=
  based_iff.mpr ((based_iff.mp ha).transp)

lemma Based.submatrix {a : Tbl X Y ℂ} (ha : Based K a) (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) :
    Based K (a.submatrix r c) :=
  based_iff.mpr ((based_iff.mp ha).submatrix r c)

lemma Based.congr {a : Tbl X Y ℂ} (ha : Based K a) {b : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = b n) :
    Based K b :=
  based_iff.mpr ((based_iff.mp ha).congr h)

lemma based_zero (K : NF) (X Y : Coord s) : Based K (0 : Tbl X Y ℂ) :=
  based_iff.mpr (overR_zero _ X Y)

lemma based_ident (K : NF) (X : Coord s) : Based K (ident X ℂ) :=
  based_iff.mpr (overR_ident _ X)

lemma based_radix (K : NF) (X : Coord s) (p : Nat.Primes) (t : ℝ) : Based K (radix X ℂ p t) :=
  based_iff.mpr (overR_radix _ X p t)

lemma based_inl (K : NF) (X Y : Coord s) : Based K (inl X Y ℂ) :=
  based_iff.mpr (overR_inl _ X Y)

lemma based_inr (K : NF) (X Y : Coord s) : Based K (inr X Y ℂ) :=
  based_iff.mpr (overR_inr _ X Y)

lemma based_fst (K : NF) (X Y : Coord s) : Based K (fst X Y ℂ) :=
  based_iff.mpr (overR_fst _ X Y)

lemma based_snd (K : NF) (X Y : Coord s) : Based K (snd X Y ℂ) :=
  based_iff.mpr (overR_snd _ X Y)

lemma Intg.neg {a : Tbl X Y ℂ} (ha : Intg K a) : Intg K (-a) :=
  intg_iff.mpr ((intg_iff.mp ha).neg)

lemma Intg.add {a b : Tbl X Y ℂ} (ha : Intg K a) (hb : Intg K b) : Intg K (a + b) :=
  intg_iff.mpr ((intg_iff.mp ha).add (intg_iff.mp hb))

lemma Intg.sub {a b : Tbl X Y ℂ} (ha : Intg K a) (hb : Intg K b) : Intg K (a - b) :=
  intg_iff.mpr ((intg_iff.mp ha).sub (intg_iff.mp hb))

lemma Intg.mul {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ} (ha : Intg K a) (hb : Intg K b) :
    Intg K (a.mul b) :=
  intg_iff.mpr ((intg_iff.mp ha).mul (intg_iff.mp hb))

lemma Intg.fromRows {a : Tbl X Z ℂ} {b : Tbl Y Z ℂ} (ha : Intg K a) (hb : Intg K b) :
    Intg K (a.fromRows b) :=
  intg_iff.mpr ((intg_iff.mp ha).fromRows (intg_iff.mp hb))

lemma Intg.fromCols {a : Tbl X Y ℂ} {b : Tbl X Z ℂ} (ha : Intg K a) (hb : Intg K b) :
    Intg K (a.fromCols b) :=
  intg_iff.mpr ((intg_iff.mp ha).fromCols (intg_iff.mp hb))

lemma Intg.transp {a : Tbl X Y ℂ} (ha : Intg K a) : Intg K a.transp :=
  intg_iff.mpr ((intg_iff.mp ha).transp)

lemma Intg.submatrix {a : Tbl X Y ℂ} (ha : Intg K a) (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) :
    Intg K (a.submatrix r c) :=
  intg_iff.mpr ((intg_iff.mp ha).submatrix r c)

lemma Intg.congr {a : Tbl X Y ℂ} (ha : Intg K a) {b : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = b n) :
    Intg K b :=
  intg_iff.mpr ((intg_iff.mp ha).congr h)

lemma intg_zero (K : NF) (X Y : Coord s) : Intg K (0 : Tbl X Y ℂ) :=
  intg_iff.mpr (overR_zero _ X Y)

lemma intg_ident (K : NF) (X : Coord s) : Intg K (ident X ℂ) :=
  intg_iff.mpr (overR_ident _ X)

lemma intg_radix (K : NF) (X : Coord s) (p : Nat.Primes) (t : ℝ) : Intg K (radix X ℂ p t) :=
  intg_iff.mpr (overR_radix _ X p t)

lemma intg_inl (K : NF) (X Y : Coord s) : Intg K (inl X Y ℂ) :=
  intg_iff.mpr (overR_inl _ X Y)

lemma intg_inr (K : NF) (X Y : Coord s) : Intg K (inr X Y ℂ) :=
  intg_iff.mpr (overR_inr _ X Y)

lemma intg_fst (K : NF) (X Y : Coord s) : Intg K (fst X Y ℂ) :=
  intg_iff.mpr (overR_fst _ X Y)

lemma intg_snd (K : NF) (X Y : Coord s) : Intg K (snd X Y ℂ) :=
  intg_iff.mpr (overR_snd _ X Y)

lemma Local.neg {a : Tbl X Y ℂ} (ha : Local v a) : Local v (-a) :=
  local_iff.mpr ((local_iff.mp ha).neg)

lemma Local.add {a b : Tbl X Y ℂ} (ha : Local v a) (hb : Local v b) : Local v (a + b) :=
  local_iff.mpr ((local_iff.mp ha).add (local_iff.mp hb))

lemma Local.sub {a b : Tbl X Y ℂ} (ha : Local v a) (hb : Local v b) : Local v (a - b) :=
  local_iff.mpr ((local_iff.mp ha).sub (local_iff.mp hb))

lemma Local.mul {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ} (ha : Local v a) (hb : Local v b) :
    Local v (a.mul b) :=
  local_iff.mpr ((local_iff.mp ha).mul (local_iff.mp hb))

lemma Local.fromRows {a : Tbl X Z ℂ} {b : Tbl Y Z ℂ} (ha : Local v a) (hb : Local v b) :
    Local v (a.fromRows b) :=
  local_iff.mpr ((local_iff.mp ha).fromRows (local_iff.mp hb))

lemma Local.fromCols {a : Tbl X Y ℂ} {b : Tbl X Z ℂ} (ha : Local v a) (hb : Local v b) :
    Local v (a.fromCols b) :=
  local_iff.mpr ((local_iff.mp ha).fromCols (local_iff.mp hb))

lemma Local.transp {a : Tbl X Y ℂ} (ha : Local v a) : Local v a.transp :=
  local_iff.mpr ((local_iff.mp ha).transp)

lemma Local.submatrix {a : Tbl X Y ℂ} (ha : Local v a) (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) :
    Local v (a.submatrix r c) :=
  local_iff.mpr ((local_iff.mp ha).submatrix r c)

lemma Local.congr {a : Tbl X Y ℂ} (ha : Local v a) {b : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = b n) :
    Local v b :=
  local_iff.mpr ((local_iff.mp ha).congr h)

lemma local_zero (v : K.Pl) (X Y : Coord s) : Local v (0 : Tbl X Y ℂ) :=
  local_iff.mpr (overR_zero _ X Y)

lemma local_ident (v : K.Pl) (X : Coord s) : Local v (ident X ℂ) :=
  local_iff.mpr (overR_ident _ X)

lemma local_radix (v : K.Pl) (X : Coord s) (p : Nat.Primes) (t : ℝ) : Local v (radix X ℂ p t) :=
  local_iff.mpr (overR_radix _ X p t)

lemma local_inl (v : K.Pl) (X Y : Coord s) : Local v (inl X Y ℂ) :=
  local_iff.mpr (overR_inl _ X Y)

lemma local_inr (v : K.Pl) (X Y : Coord s) : Local v (inr X Y ℂ) :=
  local_iff.mpr (overR_inr _ X Y)

lemma local_fst (v : K.Pl) (X Y : Coord s) : Local v (fst X Y ℂ) :=
  local_iff.mpr (overR_fst _ X Y)

lemma local_snd (v : K.Pl) (X Y : Coord s) : Local v (snd X Y ℂ) :=
  local_iff.mpr (overR_snd _ X Y)

lemma Local.extend {a : Tbl X Y ℂ} (h : F ≤ K) (ha : a.Local (v.restrict h)) :
    a.Local v := by
  refine ⟨ha.based.extend h, ?_⟩
  filter_upwards [ha.based, ha.bound] with n hn hall i j
  let x : F := ⟨_, hn i j⟩
  have h1 := v.lift_coe (NF.inclusion h x)
  have h2 := (v.restrict h).lift_coe x
  change ‖v.lift (NF.inclusion h x)‖ ≤ 1
  rw [h1]
  change ‖(v.restrict h).2 x‖ ≤ 1
  rw [← h2]
  exact hall i j

end OAI.NumberTheory.BSD.C02.Tbl
