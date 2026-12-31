module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Gap
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix.Total

/-!
# Peeling columns

Canonical short exact sequence for a bicomplex:

    0 → Tot(tail)[-1] → Tot → col(0) → 0

(`tail` sign chosen accordingly). Gives total quasi-isomorphism criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix

variable (A B : Bix)

def proj : A.total.Hom (A.col 0) where
  f n := A.coord (Nat.zero_add n)
  comm n x := by
    induction x using Bix.induction with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single i j e x =>
      rw [d_single, map_add, map_zsmul, coord_single_other _ _ _ _ (Nat.zero_ne_add_one i), zero_add]
      cases i with
      | zero =>
        obtain rfl : n = j := by omega
        rw [coord_single_same, coord_single_same, sgn_zero, one_smul]
      | succ i =>
        rw [coord_single_other _ _ _ _ (Nat.zero_ne_add_one i),
          coord_single_other _ _ _ _ (Nat.zero_ne_add_one i), map_zero, smul_zero]

@[instance_reducible]
def tail : Bix where
  col i := A.col (i+1)
  d i := -A.d (i+1)
  d_d := by simp

variable {A B} in
def Hom.tail (u : A.Hom B) : A.tail.Hom B.tail where
  col i := u.col (i+1)
  comm i j x := by simp [Bix.tail, u.comm]

def includeTail (n : ℕ) : A.tail.totalX n →+ A.totalX (n+1) :=
  A.tail.lift (fun i j e => A.single (i := i+1) (by omega))

@[simp] lemma includeTail_single {i j n : ℕ} (e : i+j=n) (x : A.tail.X i j) :
    A.includeTail n (A.tail.single e x) = A.single (i := i+1) (by omega) x :=
  A.tail.lift_single ..

lemma includeTail_comm (n : ℕ) (x : A.tail.totalX n) :
    A.total.d _ (A.includeTail n x) = -A.includeTail (n+1) (A.tail.total.d _ x) := by
  induction x using Bix.induction with
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, neg_add]
  | single i j e x =>
    rw [includeTail_single, d_single, d_single, map_add, map_zsmul, includeTail_single,
      includeTail_single, sgn_succ]
    simp only [tail, Cx.Hom.neg_f, AddMonoidHom.neg_apply, map_neg, neg_add, neg_smul, neg_neg]

def incl : A.tail.total.shift.Hom A.total where
  f
    | 0 => 0
    | n+1 => A.includeTail n
  comm n x := by
    cases n with
    | zero => simp
    | succ n => rw [includeTail_comm, Cx.shift_d_succ, AddMonoidHom.neg_apply, map_neg]

lemma coord_includeTail {i j n : ℕ} (e : i+j=n) (x) :
    A.coord (i := i+1) (j := j) (by omega) (A.includeTail n x) = A.tail.coord e x := by
  induction x using Bix.induction with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single k l e' x =>
    rw [includeTail_single]
    obtain rfl | h := eq_or_ne i k
    · obtain rfl : j = l := by omega
      rw [coord_single_same, coord_single_same]
    · rw [coord_single_other _ _ _ _ (Nat.succ_ne_succ_iff.mpr h), coord_single_other _ _ _ _ h]

lemma proj_incl (n) (x) : A.proj.f n (A.incl.f n x) = 0 := by
  cases n with
  | zero => exact map_zero _
  | succ n =>
    change A.coord _ (A.includeTail n x) = 0
    induction x using Bix.induction with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single i j e x => rw [includeTail_single, coord_single_other _ _ _ _ (Nat.zero_ne_add_one i)]

lemma tail_ses : Cx.SES A.incl A.proj :=
  fun n => {
    inj := by
      intro x y h
      cases n with
      | zero => rfl
      | succ n =>
        change A.includeTail _ x = A.includeTail _ y at h
        exact A.tail.ext (fun i j e => by rw [← coord_includeTail, ← coord_includeTail, h])
    exact := by
      intro x
      constructor
      · intro h
        cases n with
        | zero =>
          refine ⟨0, A.ext ?_⟩
          intro i j e
          obtain rfl : i = 0 := by omega
          obtain rfl : j = 0 := by omega
          exact (A.proj_incl ..).trans h.symm
        | succ n =>
          let y : A.tail.totalX n := fun k =>
            A.coord (i := k.val.1+1) (j := k.val.2) (by
              rw [Nat.succ_add, Finset.mem_antidiagonal.mp k.property]) x
          refine ⟨y, A.ext ?_⟩
          intro i j e
          cases i with
          | zero =>
            obtain rfl : j = n+1 := by omega
            exact (A.proj_incl ..).trans h.symm
          | succ i => exact A.coord_includeTail (show i+j=n by omega) y
      · rintro ⟨x, rfl⟩
        exact A.proj_incl ..
    surj := fun x => ⟨A.single _ x, A.coord_single_same (Nat.zero_add _) x⟩
  }

variable {A B} (f : A.Hom B)

lemma Hom.incl_comm (n) (x) :
    B.incl.f n (f.tail.total.shift.f n x) = f.total.f n (A.incl.f n x) := by
  cases n with
  | zero => exact (map_zero _).symm
  | succ n =>
    change B.includeTail _ (f.tail.total.f _ x) = f.total.f _ (A.includeTail _ x)
    induction x using Bix.induction with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single i j e x => rw [total_single, includeTail_single, includeTail_single, total_single]; rfl

/-- If all columns have gap on specified antidiagonal, then total has gap. -/
lemma Hom.total_gap {n : ℕ}
    (h : ∀ i j, i+j=n → (f.col i).Gap j) :
    f.total.Gap n := by
  have reduce {A B : Bix} (f : A.Hom B) {n : ℕ}
      (hc : (f.col 0).Gap n) (ht : f.tail.total.shift.Gap n) :
      f.total.Gap n :=
    A.tail_ses.gap B.tail_ses f.incl_comm (fun _ _ => rfl) ht hc
  induction n generalizing A B with
  | zero => exact reduce f (h 0 0 rfl) (Cx.Hom.shift_gap_zero _)
  | succ n ih =>
    exact reduce f (h 0 _ (Nat.zero_add _))
      (ih f.tail (fun i j e => h (i+1) j (by omega))).shift

lemma Hom.total_qi (h : ∀ i, (f.col i).QI) : f.total.QI :=
  f.total.qi_iff.mpr (fun _ => f.total_gap (fun i j _ => (f.col i).qi_iff.mp (h i) j))


/-! ## Rows -/

variable (A)

@[instance_reducible]
def row (j : ℕ) : Cx where
  X i := A.X i j
  d i := (A.d i).f j
  d_d i := A.d_d i j

@[instance_reducible]
def flip : Bix where
  col := A.row
  d j := {
    f i := (A.col i).d j
    comm i x := ((A.d i).comm j x).symm
  }
  d_d j i := (A.col i).d_d j

def swapX (n : ℕ) : A.totalX n →+ A.flip.totalX n :=
  A.lift fun i j _ => sgn (i*j) • A.flip.single (i := j) (j := i) (by omega)

lemma swapX_single {i j n : ℕ} (e : i+j=n) (x : A.X i j) :
    A.swapX n (A.single e x) = sgn (i*j) • A.flip.single (by omega) x := by
  rw [swapX, lift_single]
  rfl

def swap : A.total.Hom A.flip.total where
  f := A.swapX
  comm n x := by
    induction x using Bix.induction with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | single i j e x =>
      rw [swapX_single, map_zsmul, d_single, d_single, map_add, map_zsmul,
        swapX_single, swapX_single, smul_add, smul_smul, smul_smul]
      rw [Nat.add_mul, Nat.one_mul, sgn_add, Nat.mul_add, Nat.mul_one, sgn_add,
        mul_left_comm (sgn i), sgn_mul_self, mul_one]
      exact add_comm ..

lemma swap_twice (n) (x) : A.flip.swap.f n (A.swap.f n x) = x := by
  change A.flip.swapX n (A.swapX n x) = x
  induction x using Bix.induction with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | single i j e x =>
    rw [swapX_single, map_zsmul, swapX_single, Nat.mul_comm j i, smul_smul, sgn_mul_self, one_smul]
    rfl

lemma swap_twice_H (n) (c) : A.flip.swap.H n (A.swap.H n c) = c := by
  induction c using Cx.induction with
  | cls x hx =>
    rw [Cx.Hom.H_cls, Cx.Hom.H_cls]
    exact A.total.cls_congr (A.swap_twice n x)

lemma swap_qi : A.swap.QI :=
  fun n => Function.bijective_iff_has_inverse.mpr ⟨_, A.swap_twice_H n, A.flip.swap_twice_H n⟩

variable {A}

@[instance_reducible]
def Hom.row (j : ℕ) : (A.row j).Hom (B.row j) where
  f i := (f.col i).f j
  comm i := f.comm i j

def Hom.flip : A.flip.Hom B.flip where
  col := f.row
  comm j i := (f.col i).comm j

lemma Hom.swap_comm (n) (x) :
    f.flip.total.f n (A.swap.f n x) = B.swap.f n (f.total.f n x) := by
  change f.flip.total.f n (A.swapX n x) = B.swapX n (f.total.f n x)
  induction x using Bix.induction with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single i j e x =>
    rw [swapX_single, map_zsmul, total_single, total_single, swapX_single]
    rfl

lemma Hom.total_gap_row {n : ℕ}
    (h : ∀ i j, i+j=n → (f.row j).Gap i) :
    f.total.Gap n := by
  have h' := f.flip.total_gap (n := n) (fun j i e => h i j (by omega))
  have hs := Cx.comm_H f.swap_comm
  constructor
  · intro x y e
    exact (A.swap_qi n).1 (h'.inj (by rw [hs, hs, e]))
  · intro i e b
    obtain ⟨a, ha⟩ := h'.surj e (B.swap.H i b)
    obtain ⟨x, rfl⟩ := (A.swap_qi i).2 a
    exact ⟨x, (B.swap_qi i).1 (by rw [← hs, ha])⟩

lemma Hom.total_qi_row (h : ∀ j, (f.row j).QI) : f.total.QI :=
  f.total.qi_iff.mpr (fun _ => f.total_gap_row (fun i j _ => (f.row j).qi_iff.mp (h j) i))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix
