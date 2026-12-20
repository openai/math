module

public import OAI.NumberTheory.BSD.C02.Mat
public import OAI.NumberTheory.BSD.C02.Weight
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Row matrix toolkit

* heterogeneous matrix composition
* biproduct calculus (`pair`, `copair`)
* Kronecker products
* central scalar families
* invertible changes, shears

For transpose see `OAI.NumberTheory.BSD.C02.Transpose`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open scoped Classical Kronecker

universe u
variable {I : Type u} {K : Type} [Field K] {a : Atmos I K} {A B C D E F : Row I}
variable {c d : ℝ}

namespace Mat

theorem sub_mul (x y : Mat a C B) (z : Mat a B A) :
    (x-y)*z = x*z - y*z := by rw [sub_eq_add_neg, add_mul, neg_mul, sub_eq_add_neg]

theorem mul_sub (x : Mat a C B) (y z : Mat a B A) :
    x*(y-z) = x*y - x*z := by rw [sub_eq_add_neg, mul_add, mul_neg, sub_eq_add_neg]

theorem Weigh.sub {x y : Mat a B A} (hx : x.Weigh c) (hy : y.Weigh c) :
    (x-y).Weigh c := by rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem Integral.sub {x y : Mat a B A} : x.Integral → y.Integral → (x-y).Integral := Weigh.sub

theorem Weigh.mono {x : Mat a B A} (hx : x.Weigh c) (h : c ≤ d) : x.Weigh d :=
  Atmos.WeighM.mono hx h

theorem Weigh.mul' {x : Mat a C B} {y : Mat a B A} (hx : x.Weigh c) (hy : y.Integral) :
    (x*y).Weigh c := by simpa using Weigh.mul hx hy

theorem Integral.mul' {x : Mat a C B} {y : Mat a B A} (hx : x.Integral) (hy : y.Weigh c) :
    (x*y).Weigh c := by simpa using Weigh.mul hx hy

/-! ## Biproduct -/

theorem integral_inl : (inl a A B).Integral := integral_one.pair integral_zero
theorem integral_inr : (inr a A B).Integral := integral_zero.pair integral_one
theorem integral_fst : (fst a A B).Integral := integral_one.copair integral_zero
theorem integral_snd : (snd a A B).Integral := integral_zero.copair integral_one

theorem Weigh.block {x : Mat a B A} {y : Mat a D C} (hx : x.Weigh c) (hy : y.Weigh c) :
    (Mat.block x y).Weigh c :=
  (hx.copair (weigh_zero _)).pair ((weigh_zero _).copair hy)

theorem Integral.block {x : Mat a B A} {y : Mat a D C} (hx : x.Integral) (hy : y.Integral) :
    (Mat.block x y).Integral := Weigh.block hx hy

@[simp] theorem fst_mul_pair (x : Mat a B A) (y : Mat a C A) :
    fst a B C * x.pair y = x := by simp [fst, copair_mul_pair]
@[simp] theorem snd_mul_pair (x : Mat a B A) (y : Mat a C A) :
    snd a B C * x.pair y = y := by simp [snd, copair_mul_pair]
@[simp] theorem copair_mul_inl (x : Mat a C A) (y : Mat a C B) :
    x.copair y * inl a A B = x := by simp [inl, copair_mul_pair]
@[simp] theorem copair_mul_inr (x : Mat a C A) (y : Mat a C B) :
    x.copair y * inr a A B = y := by simp [inr, copair_mul_pair]

theorem fst_mul_inl : fst a A B * inl a A B = 1 := fst_mul_pair _ _
theorem snd_mul_inr : snd a A B * inr a A B = 1 := snd_mul_pair _ _
theorem fst_mul_inr : fst a A B * inr a A B = 0 := fst_mul_pair _ _
theorem snd_mul_inl : snd a A B * inl a A B = 0 := snd_mul_pair _ _

@[simp] theorem pair_fst_snd : pair (fst a A B) (snd a A B) = 1 := block_one

theorem copair_pair (x : Mat a C A) (y : Mat a D A) (z : Mat a C B) (w : Mat a D B) :
    copair (pair x y) (pair z w) = pair (copair x z) (copair y w) := by
  ext i (_|_) (_|_) <;> rfl

@[simp] theorem copair_inl_inr : copair (inl a A B) (inr a A B) = 1 :=
  (copair_pair ..).trans block_one

@[simp] theorem pair_fst_snd_mul (x : Mat a (B+C) A) :
    pair (fst a B C * x) (snd a B C * x) = x := by
  rw [← pair_mul, pair_fst_snd, one_mul]

@[simp] theorem copair_mul_inl_inr (x : Mat a C (A+B)) :
    copair (x * inl a A B) (x * inr a A B) = x := by
  rw [← mul_copair, copair_inl_inr, mul_one]

theorem pair_ext {x y : Mat a (B+C) A}
    (hl : fst a B C * x = fst a B C * y)
    (hr : snd a B C * x = snd a B C * y) : x = y := by
  rw [← pair_fst_snd_mul x, hl, hr, pair_fst_snd_mul]

theorem copair_ext {x y : Mat a C (A+B)}
    (hl : x * inl a A B = y * inl a A B)
    (hr : x * inr a A B = y * inr a A B) : x = y := by
  rw [← copair_mul_inl_inr x, hl, hr, copair_mul_inl_inr]

theorem pair_eq (x : Mat a B A) (y : Mat a C A) :
    pair x y = inl a B C * x + inr a B C * y := by
  conv => lhs; rw [← one_mul (pair x y), ← copair_inl_inr, copair_mul_pair]

theorem copair_eq (x : Mat a C A) (y : Mat a C B) :
    copair x y = x * fst a A B + y * snd a A B := by
  conv => lhs; rw [← mul_one (copair x y), ← pair_fst_snd, copair_mul_pair]

@[simp] theorem inl_fst_add_inr_snd :
    inl a A B * fst a A B + inr a A B * snd a A B = 1 := by
  rw [← pair_eq, pair_fst_snd]

@[simp] theorem pair_zero_zero : pair (0 : Mat a B A) (0 : Mat a C A) = 0 := by
  rw [pair_eq, mul_zero, mul_zero, zero_add]
@[simp] theorem copair_zero_zero : copair (0 : Mat a C A) (0 : Mat a C B) = 0 := by
  rw [copair_eq, zero_mul, zero_mul, zero_add]

theorem inl_mul (x : Mat a B A) :
    inl a B C * x = pair x 0 := by
  conv => rhs; rw [pair_eq]
  simp
theorem inr_mul (y : Mat a C A) :
    inr a B C * y = pair 0 y := by
  conv => rhs; rw [pair_eq]
  simp
theorem mul_fst (x : Mat a C A) :
    x * fst a A B = copair x 0 := by
  conv => rhs; rw [copair_eq]
  simp
theorem mul_snd (y : Mat a C B) :
    y * snd a A B = copair 0 y := by
  conv => rhs; rw [copair_eq]
  simp

theorem block_eq (x : Mat a C A) (y : Mat a D B) :
    block x y = copair (pair x 0) (pair 0 y) := (copair_pair ..).symm

theorem fst_mul_block (x : Mat a C A) (y : Mat a D B) :
    fst a C D * block x y = x * fst a A B :=
  (fst_mul_pair ..).trans (mul_fst x).symm
theorem snd_mul_block (x : Mat a C A) (y : Mat a D B) :
    snd a C D * block x y = y * snd a A B :=
  (snd_mul_pair ..).trans (mul_snd y).symm
theorem block_mul_inl (x : Mat a C A) (y : Mat a D B) :
    block x y * inl a A B = inl a C D * x := by rw [block_eq, copair_mul_inl, inl_mul]
theorem block_mul_inr (x : Mat a C A) (y : Mat a D B) :
    block x y * inr a A B = inr a C D * y := by rw [block_eq, copair_mul_inr, inr_mul]

theorem block_mul_pair (x : Mat a C A) (y : Mat a D B)
    (z : Mat a A E) (w : Mat a B E) :
    block x y * pair z w = pair (x*z) (y*w) := by
  simp [block, pair_mul, copair_mul_pair]

theorem copair_mul_block (z : Mat a E C) (w : Mat a E D)
    (x : Mat a C A) (y : Mat a D B) :
    copair z w * block x y = copair (z*x) (w*y) := by
  rw [block_eq]
  simp [mul_copair, copair_mul_pair]

/-! ## Kronecker product and scalar matrices -/

@[simp] theorem zero_kron (y : Mat a D C) : kron (0 : Mat a B A) y = 0 :=
  ext (fun _ => Matrix.zero_kronecker ..)
@[simp] theorem kron_zero (x : Mat a B A) : kron x (0 : Mat a D C) = 0 :=
  ext (fun _ => Matrix.kronecker_zero ..)

theorem add_kron (x x' : Mat a B A) (y : Mat a D C) :
    kron (x+x') y = kron x y + kron x' y := ext (fun _ => Matrix.add_kronecker ..)
theorem kron_add (x : Mat a B A) (y y' : Mat a D C) :
    kron x (y+y') = kron x y + kron x y' := ext (fun _ => Matrix.kronecker_add ..)

@[simp] theorem neg_kron (x : Mat a B A) (y : Mat a D C) :
    kron (-x) y = -kron x y := by rw [eq_neg_iff_add_eq_zero, ← add_kron]; simp
@[simp] theorem kron_neg (x : Mat a B A) (y : Mat a D C) :
    kron x (-y) = -kron x y := by rw [eq_neg_iff_add_eq_zero, ← kron_add]; simp

theorem sub_kron (x x' : Mat a B A) (y : Mat a D C) :
    kron (x-x') y = kron x y - kron x' y := by simp [sub_eq_add_neg, add_kron]
theorem kron_sub (x : Mat a B A) (y y' : Mat a D C) :
    kron x (y-y') = kron x y - kron x y' := by simp [sub_eq_add_neg, kron_add]

section
variable {z w : I → K}

theorem scalar_congr (A : Row I) (hz : a.Weigh z c) (hw : a.Weigh w d) (he : ∀ i, z i = w i) :
    scalar A hz = scalar A hw := by
  ext i : 1
  simp [scalar, he]

theorem scalar_apply (A : Row I) (hz : a.Weigh z c) (i : I) :
    scalar A hz i = z i • 1 := rfl
theorem scalar_mul_apply (hz : a.Weigh z c) (x : Mat a B A) (i : I) :
    (scalar B hz * x) i = z i • x i := by simp [scalar_apply]
theorem mul_scalar_apply (hz : a.Weigh z c) (x : Mat a B A) (i : I) :
    (x * scalar A hz) i = z i • x i := by simp [scalar_apply]
theorem scalar_mul_comm (hz : a.Weigh z c) (x : Mat a B A) :
    scalar B hz * x = x * scalar A hz :=
  ext (fun i => (scalar_mul_apply hz x i).trans (mul_scalar_apply hz x i).symm)
theorem scalar_mul_scalar (A : Row I) (hz : a.Weigh z c) (hw : a.Weigh w d) :
    scalar A hz * scalar A hw = scalar A (hz.mul hw) :=
  ext (fun i => by rw [scalar_mul_apply, scalar_apply, smul_smul, scalar_apply])

theorem scalar_one (A : Row I) : scalar A a.weigh_one = 1 := ext (fun _ => one_smul K _)
theorem scalar_neg (A : Row I) (hz : a.Weigh z c) :
    scalar A hz.neg = -scalar A hz := ext (fun _ => neg_smul ..)

theorem block_scalar (hz : a.Weigh z c) :
    block (scalar A hz) (scalar B hz) = scalar (A+B) hz := by
  apply pair_ext
  · rw [fst_mul_block, scalar_mul_comm]
  · rw [snd_mul_block, scalar_mul_comm]

theorem scalar_kron_one (hz : a.Weigh z c) :
    kron (scalar A hz) (1 : Mat a B B) = scalar (A*B) hz :=
  ext (fun i => by
    rw [kron_apply, scalar_apply, Matrix.smul_kronecker, scalar_apply]
    exact congrArg (z i • ·) (congrArg (fun x : Mat a (A*B) (A*B) => x i) kron_one))

theorem one_kron_scalar (hz : a.Weigh z c) :
    kron (1 : Mat a A A) (scalar B hz) = scalar (A*B) hz :=
  ext (fun i => by
    rw [kron_apply, scalar_apply, Matrix.kronecker_smul, scalar_apply]
    exact congrArg (z i • ·) (congrArg (fun x : Mat a (A*B) (A*B) => x i) kron_one))
end

section
variable [CharZero K] [a.Air]

theorem scalar_rat (q : ℚ) :
    scalar A (Atmos.Air.rat (a:=a) q) = q • (1 : Mat a A A) := by
  ext i j k
  simp [scalar_apply, Rat.smul_def]

theorem smul_kron (q : ℚ) (x : Mat a B A) (y : Mat a D C) :
    kron (q • x) y = q • kron x y := ext (fun _ => Matrix.smul_kronecker ..)

theorem kron_smul (q : ℚ) (x : Mat a B A) (y : Mat a D C) :
    kron x (q • y) = q • kron x y := ext (fun _ => Matrix.kronecker_smul ..)
end

/-! ## Reindexing -/

theorem perm_apply (e : Row.Iso A B) (i : I) (j : B i) (k : A i) :
    perm a e i j k = if j = e i k then 1 else 0 := by
  simp [perm, Matrix.one_apply, Equiv.symm_apply_eq]

theorem mul_perm_apply (x : Mat a C B) (e : Row.Iso A B) (i : I) (j : C i) (k : A i) :
    (x * perm a e) i j k = x i j (e i k) := by simp [Matrix.mul_apply, perm_apply]

@[simp] theorem perm_refl : perm a (Row.Iso.refl A) = 1 := ext (fun _ => rfl)

theorem perm_sum (e : Row.Iso A B) (f : Row.Iso C D) :
    perm a (e.sum f) = block (perm a e) (perm a f) := by
  ext i j k
  rw [perm_apply]
  rcases j with j|j <;> rcases k with k|k
  · change _ = perm a e i j k
    simp only [perm_apply, show Sum.inl j = (e.sum f) i (Sum.inl k) ↔ j = e i k from
      (Sum.inl.injEq ..).to_iff]
  · exact ite_eq_right (fun h => by cases h)
  · exact ite_eq_right (fun h => by cases h)
  · change _ = perm a f i j k
    simp only [perm_apply, show Sum.inr j = (e.sum f) i (Sum.inr k) ↔ j = f i k from
      (Sum.inr.injEq ..).to_iff]

theorem perm_prod (e : Row.Iso A B) (f : Row.Iso C D) :
    perm a (e.prod f) = kron (perm a e) (perm a f) := by
  ext i ⟨j,l⟩ ⟨k,m⟩
  rw [perm_apply]
  change _ = perm a e i j k * perm a f i l m
  simp only [show (j,l) = (e.prod f) i (k,m) ↔ j = e i k ∧ l = f i m from Prod.mk.injEq .. |>.to_iff]
  rw [perm_apply, perm_apply]
  simp [ite_and]
  split_ifs <;> rfl

end Mat

/-! ## Changes -/

namespace Change

theorem card (g : Change a A B) (i : I) : Fintype.card (A i) = Fintype.card (B i) :=
  Matrix.square_of_invertible (g.inv i) (g.hom i)
    (congrArg (fun x : Mat a A A => x i) g.inv_hom)
    (congrArg (fun x : Mat a B B => x i) g.hom_inv)

/-- Some shape isomorphism, unrelated to the actual change. -/
def shape (g : Change a A B) : Row.Iso A B := fun i => Fintype.equivOfCardEq (g.card i)

theorem «matches» (g : Change a A B) : Row.Match a.U A B := g.shape.matches
theorem wt_eq (g : Change a A B) : Row.wt a.U A = Row.wt a.U B := g.shape.wt_eq _

@[simp] theorem refl_hom : (refl a A).hom = 1 := rfl
@[simp] theorem refl_inv : (refl a A).inv = 1 := rfl
@[simp] theorem symm_hom (g : Change a A B) : g.symm.hom = g.inv := rfl
@[simp] theorem symm_inv (g : Change a A B) : g.symm.inv = g.hom := rfl
theorem trans_hom (g : Change a A B) (h : Change a B C) :
    (g.trans h).hom = h.hom * g.hom := rfl
theorem trans_inv (g : Change a A B) (h : Change a B C) :
    (g.trans h).inv = g.inv * h.inv := rfl

@[simp] theorem refl_trans (g : Change a A B) : (refl a A).trans g = g := ext (Mat.mul_one _)
@[simp] theorem trans_refl (g : Change a A B) : g.trans (refl a B) = g := ext (Mat.one_mul _)
@[simp] theorem symm_symm (g : Change a A B) : g.symm.symm = g := rfl
@[simp] theorem trans_symm (g : Change a A B) : g.trans g.symm = refl a A := ext g.inv_hom
@[simp] theorem symm_trans (g : Change a A B) : g.symm.trans g = refl a B := ext g.hom_inv

theorem trans_assoc (g : Change a A B) (h : Change a B C) (k : Change a C D) :
    (g.trans h).trans k = g.trans (h.trans k) := ext (Mat.mul_assoc ..).symm

theorem symm_trans_eq (g : Change a A B) (h : Change a B C) :
    (g.trans h).symm = h.symm.trans g.symm := rfl

@[simp] theorem refl_symm : (refl a A).symm = refl a A := rfl

@[simp] theorem hom_inv_cancel_left (g : Change a A B) (m : Mat a B C) :
    g.hom * (g.inv * m) = m := by rw [← Mat.mul_assoc, hom_inv, Mat.one_mul]
@[simp] theorem inv_hom_cancel_left (g : Change a A B) (m : Mat a A C) :
    g.inv * (g.hom * m) = m := by rw [← Mat.mul_assoc, inv_hom, Mat.one_mul]
@[simp] theorem hom_inv_cancel_right (m : Mat a C B) (g : Change a A B) :
    m * g.hom * g.inv = m := by rw [Mat.mul_assoc, hom_inv, Mat.mul_one]

@[simp] theorem inv_hom_cancel_right (m : Mat a C A) (g : Change a A B) :
    m * g.inv * g.hom = m := by rw [Mat.mul_assoc, inv_hom, Mat.mul_one]

theorem integral_refl : (refl a A).Integral := ⟨Mat.integral_one, Mat.integral_one⟩

theorem Integral.symm {g : Change a A B} (hg : g.Integral) :
    g.symm.Integral := ⟨hg.2,hg.1⟩

theorem Integral.trans {g : Change a A B} {h : Change a B C} (hg : g.Integral) (hh : h.Integral) :
    (g.trans h).Integral := ⟨hh.1.mul hg.1, hg.2.mul hh.2⟩

instance : Group (Change a A A) where
  one := refl a A
  inv := symm
  mul g h := h.trans g
  mul_assoc _ _ _ := (trans_assoc ..).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm

theorem one_eq : (1 : Change a A A) = refl a A := rfl
theorem mul_eq (g h : Change a A A) : g*h = h.trans g := rfl
theorem inv_eq (g : Change a A A) : g⁻¹ = g.symm := rfl
theorem mul_hom (g h : Change a A A) : (g*h).hom = g.hom * h.hom := rfl
theorem mul_inv (g h : Change a A A) : (g*h).inv = h.inv * g.inv := rfl

theorem perm_hom (e : Row.Iso A B) : (perm a e).hom = Mat.perm a e := rfl
theorem perm_inv (e : Row.Iso A B) : (perm a e).inv = Mat.perm a e.symm := rfl

@[simp] theorem perm_refl : perm a (Row.Iso.refl A) = refl a A := ext Mat.perm_refl

theorem perm_trans (e : Row.Iso A B) (f : Row.Iso B C) :
    perm a (e.trans f) = (perm a e).trans (perm a f) :=
  ext (Mat.perm_mul_perm ..).symm

theorem perm_symm (e : Row.Iso A B) : perm a e.symm = (perm a e).symm := rfl

theorem sum_hom (g : Change a A B) (h : Change a C D) :
    (g.sum h).hom = g.hom.block h.hom := rfl
theorem sum_inv (g : Change a A B) (h : Change a C D) :
    (g.sum h).inv = g.inv.block h.inv := rfl

theorem sum_symm (g : Change a A B) (h : Change a C D) :
    g.symm.sum h.symm = (g.sum h).symm := rfl

@[simp] theorem sum_refl : (refl a A).sum (refl a B) = refl a _ := ext Mat.block_one

theorem sum_trans (g : Change a A C) (h : Change a B D)
    (k : Change a C E) (l : Change a D F) :
    (g.trans k).sum (h.trans l) = (g.sum h).trans (k.sum l) :=
  ext (Mat.block_mul_block ..).symm

theorem prod_hom (g : Change a A B) (h : Change a C D) :
    (g.prod h).hom = g.hom.kron h.hom := rfl
theorem prod_inv (g : Change a A B) (h : Change a C D) :
    (g.prod h).inv = g.inv.kron h.inv := rfl

theorem prod_symm (g : Change a A B) (h : Change a C D) :
    g.symm.prod h.symm = (g.prod h).symm := rfl

@[simp] theorem prod_refl : (refl a A).prod (refl a B) = refl a _ := ext Mat.kron_one

theorem prod_trans (g : Change a A C) (h : Change a B D)
    (k : Change a C E) (l : Change a D F) :
    (g.trans k).prod (h.trans l) = (g.prod h).trans (k.prod l) :=
  ext (Mat.kron_mul_kron ..).symm

theorem Integral.sum {g : Change a A B} {h : Change a C D} (hg : g.Integral) (hh : h.Integral) :
    (g.sum h).Integral := ⟨hg.1.block hh.1, hg.2.block hh.2⟩

theorem perm_sum (e : Row.Iso A B) (f : Row.Iso C D) :
    perm a (e.sum f) = (perm a e).sum (perm a f) := ext (Mat.perm_sum ..)

theorem Integral.prod {g : Change a A B} {h : Change a C D} (hg : g.Integral) (hh : h.Integral) :
    (g.prod h).Integral := ⟨hg.1.kron hh.1, hg.2.kron hh.2⟩

theorem perm_prod (e : Row.Iso A B) (f : Row.Iso C D) :
    perm a (e.prod f) = (perm a e).prod (perm a f) := ext (Mat.perm_prod ..)

section
variable {z w : I → Kˣ}

theorem scalar_hom (hz : a.Rate z c) : (scalar A hz).hom = Mat.scalar A hz.1 := rfl
theorem scalar_inv (hz : a.Rate z c) : (scalar A hz).inv = Mat.scalar A hz.2 := rfl
theorem scalar_symm (hz : a.Rate z c) : (scalar A hz).symm = scalar A hz.inv := ext rfl

theorem trans_scalar (hz : a.Rate z c) (hw : a.Rate w d) :
    (scalar A hz).trans (scalar A hw) = scalar A (hw.mul hz) :=
  ext (Mat.scalar_mul_scalar A hw.1 hz.1)

theorem scalar_trans_comm (hz : a.Rate z c) (g : Change a A B) :
    (scalar A hz).trans g = g.trans (scalar B hz) :=
  ext (Mat.scalar_mul_comm hz.1 g.hom).symm

theorem sum_scalar (hz : a.Rate z c) :
    (scalar A hz).sum (scalar B hz) = scalar (A+B) hz :=
  ext (Mat.block_scalar hz.1)

theorem scalar_prod_refl (hz : a.Rate z c) :
    (scalar A hz).prod (refl a B) = scalar (A*B) hz :=
  ext (Mat.scalar_kron_one hz.1)

theorem refl_prod_scalar (hz : a.Rate z c) :
    (refl a A).prod (scalar B hz) = scalar (A*B) hz :=
  ext (Mat.one_kron_scalar hz.1)

theorem weigh_scalar_hom (hz : a.Rate z c) : (scalar A hz).hom.Weigh c :=
  Mat.weigh_scalar _ hz.1
theorem weigh_scalar_inv (hz : a.Rate z c) : (scalar A hz).inv.Weigh (-c) :=
  Mat.weigh_scalar _ hz.2
theorem integral_scalar (hz : a.Rate z 0) : (scalar A hz).Integral :=
  ⟨weigh_scalar_hom _, by simpa using weigh_scalar_inv (A:=A) hz⟩

end

section
variable [CharZero K] [a.Air]

theorem token_trans_comm (s : ℝ) (g : Change a A B) :
    (token a A s).trans g = g.trans (token a B s) := scalar_trans_comm _ _

theorem sum_token (s : ℝ) :
    (token a A s).sum (token a B s) = token a (A+B) s := sum_scalar _

theorem token_prod_refl (s : ℝ) :
    (token a A s).prod (refl a B) = token a (A*B) s := scalar_prod_refl _

theorem refl_prod_token (s : ℝ) :
    (refl a A).prod (token a B s) = token a (A*B) s := refl_prod_scalar _

theorem weigh_token_hom (s : ℝ) : (token a A s).hom.Weigh s := weigh_scalar_hom _
theorem weigh_token_inv (s : ℝ) : (token a A s).inv.Weigh (-s) := weigh_scalar_inv _

end

/-! ## Shears -/

private theorem shear_mul (m n : Mat a A B) :
    (Mat.copair 1 m).pair (Mat.snd a A B) *
      (Mat.copair 1 n).pair (Mat.snd a A B) =
      (Mat.copair 1 (n+m)).pair (Mat.snd a A B) := by
  rw [Mat.pair_mul, Mat.snd_mul_pair, Mat.copair_mul_pair]
  congr 1
  apply Mat.copair_ext <;> simp [Mat.add_mul, Mat.mul_assoc]

/-- Upper triangular shear. -/
def shear (m : Mat a A B) : Change a (A+B) (A+B) where
  hom := (Mat.copair 1 m).pair (Mat.snd a A B)
  inv := (Mat.copair 1 (-m)).pair (Mat.snd a A B)
  hom_inv := by rw [shear_mul, neg_add_cancel]; exact Mat.block_one
  inv_hom := by rw [shear_mul, add_neg_cancel]; exact Mat.block_one

theorem shear_hom (m : Mat a A B) : (shear m).hom = (Mat.copair 1 m).pair (Mat.snd a A B) := rfl
theorem shear_inv (m : Mat a A B) : (shear m).inv = (Mat.copair 1 (-m)).pair (Mat.snd a A B) := rfl

theorem trans_shear (m n : Mat a A B) :
    (shear m).trans (shear n) = shear (m+n) := ext (shear_mul ..)

@[simp] theorem shear_zero : shear (0 : Mat a A B) = refl a (A+B) := ext Mat.block_one
theorem shear_neg (m : Mat a A B) : shear (-m) = (shear m).symm := ext rfl

theorem integral_shear {m : Mat a A B} (hm : m.Integral) : (shear m).Integral :=
  ⟨(Mat.integral_one.copair hm).pair Mat.integral_snd,
    (Mat.integral_one.copair hm.neg).pair Mat.integral_snd⟩

private theorem lower_mul (m n : Mat a B A) :
    (Mat.fst a A B).pair (m.copair 1) *
      (Mat.fst a A B).pair (n.copair 1) =
      (Mat.fst a A B).pair ((n+m).copair 1) := by
  rw [Mat.pair_mul, Mat.fst_mul_pair, Mat.copair_mul_pair]
  congr 1
  apply Mat.copair_ext <;> simp [Mat.add_mul, Mat.mul_assoc, add_comm]

/-- Lower triangular shear. -/
def lower (m : Mat a B A) : Change a (A+B) (A+B) where
  hom := (Mat.fst a A B).pair (m.copair 1)
  inv := (Mat.fst a A B).pair ((-m).copair 1)
  hom_inv := by rw [lower_mul, neg_add_cancel]; exact Mat.block_one
  inv_hom := by rw [lower_mul, add_neg_cancel]; exact Mat.block_one

theorem lower_hom (m : Mat a B A) : (lower m).hom = (Mat.fst a A B).pair (m.copair 1) := rfl
theorem lower_inv (m : Mat a B A) : (lower m).inv = (Mat.fst a A B).pair ((-m).copair 1) := rfl

theorem trans_lower (m n : Mat a B A) :
    (lower m).trans (lower n) = lower (m+n) := ext (lower_mul ..)

@[simp] theorem lower_zero : lower (0 : Mat a B A) = refl a (A+B) := ext Mat.block_one
theorem lower_neg (m : Mat a B A) : lower (-m) = (lower m).symm := ext rfl

theorem integral_lower {m : Mat a B A} (hm : m.Integral) : (lower m).Integral :=
  ⟨Mat.integral_fst.pair (hm.copair Mat.integral_one),
    Mat.integral_fst.pair (hm.neg.copair Mat.integral_one)⟩

end Change
end OAI.NumberTheory.BSD.C02
