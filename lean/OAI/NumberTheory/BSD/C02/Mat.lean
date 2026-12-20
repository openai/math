module
public import OAI.NumberTheory.BSD.C02.Atmos
public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter HeckeWeil.T
open scoped Classical Kronecker

universe u
variable {I : Type u} {K : Type} [Field K]

namespace Atmos

variable (a : Atmos I K)
variable {A B C D : I → Type} {c d : ℝ} {m : ∀ i, Matrix (B i) (A i) K}

def WeighM (m : ∀ i, Matrix (B i) (A i) K) (c : ℝ) : Prop :=
  ∀ d : ℝ, c < d → ∀ᶠ i in a.U, ∀ b j, (a.tariff i).scalar (m i b j) ≤ ↑d

theorem weighM_zero (c : ℝ) :
    a.WeighM (fun i => (0 : Matrix (B i) (A i) K)) c := by
  intro _ _
  simp

variable {a}

theorem WeighM.entry (h : a.WeighM m c) (r : ∀ i, B i) (s : ∀ i, A i) :
    a.Weigh (fun i => m i (r i) (s i)) c := by
  intro _ he
  filter_upwards [h _ he] with i hi
  exact hi _ _

theorem WeighM.mono (h : a.WeighM m c) (hcd : c ≤ d) : a.WeighM m d :=
  fun b hb => h b (hcd.trans_lt hb)

theorem WeighM.neg (h : a.WeighM m c) : a.WeighM (fun i => -m i) c := by
  intro _ he
  filter_upwards [h _ he] with i hi b j
  simpa only [Matrix.neg_apply, scalar_neg] using hi b j

theorem WeighM.add {n : ∀ i, Matrix (B i) (A i) K}
    (h : a.WeighM m c) (h' : a.WeighM n c) : a.WeighM (fun i => m i + n i) c := by
  intro _ he
  filter_upwards [h _ he, h' _ he] with i hi hi' b j
  rw [Matrix.add_apply]
  exact (a.scalar_add_le ..).trans (max_le (hi b j) (hi' b j))

theorem WeighM.mul [∀ i, Fintype (A i)] {n : ∀ i, Matrix (A i) (C i) K}
    (h : a.WeighM m c) (h' : a.WeighM n d) : a.WeighM (fun i => m i * n i) (c+d) := by
  intro e he
  obtain ⟨c', hc', he'⟩ := exists_between (show c < e-d by linarith)
  filter_upwards [h _ hc', h' (e-c') (by linarith)] with i hi hi' b j
  rw [Matrix.mul_apply]
  refine a.scalar_sum_le _ _ _ _ (fun k _ => ?_)
  rw [Tariff.scalar_mul]
  refine (add_le_add (hi b k) (hi' k j)).trans ?_
  rw [← WithBot.coe_add, add_sub_cancel]

theorem WeighM.smul {z : I → K} (h : a.WeighM m c) (h' : a.Weigh z d) :
    a.WeighM (fun i => z i • m i) (d+c) := by
  intro e he
  obtain ⟨d', hd', he'⟩ := exists_between (show d < e-c by linarith)
  filter_upwards [h (e-d') (by linarith), h' _ hd'] with i hi hi' b j
  rw [Matrix.smul_apply, smul_eq_mul, Tariff.scalar_mul]
  refine (add_le_add hi' (hi b j)).trans ?_
  rw [← WithBot.coe_add, add_sub_cancel]

theorem WeighM.kronecker {n : ∀ i, Matrix (D i) (C i) K}
    (h : a.WeighM m c) (h' : a.WeighM n d) :
    a.WeighM (fun i => m i ⊗ₖ n i) (c+d) := by
  intro e he
  obtain ⟨c', hc', he'⟩ := exists_between (show c < e-d by linarith)
  filter_upwards [h _ hc', h' (e-c') (by linarith)] with i hi hi' b j
  rw [Matrix.kroneckerMap_apply, Tariff.scalar_mul]
  refine (add_le_add (hi ..) (hi' ..)).trans ?_
  rw [← WithBot.coe_add, add_sub_cancel]

theorem WeighM.transpose (h : a.WeighM m c) :
    a.WeighM (fun i => (m i).transpose) c := by
  intro _ he
  filter_upwards [h _ he] with i hi b j
  exact hi j b

theorem WeighM.submatrix (h : a.WeighM m c) (r : ∀ i, C i → B i) (s : ∀ i, D i → A i) :
    a.WeighM (fun i => (m i).submatrix (r i) (s i)) c := by
  intro _ he
  filter_upwards [h _ he] with i hi b j
  exact hi _ _

theorem WeighM.fromRows {n : ∀ i, Matrix (C i) (A i) K}
    (h : a.WeighM m c) (h' : a.WeighM n c) :
    a.WeighM (fun i => Matrix.fromRows (m i) (n i)) c := by
  intro _ he
  filter_upwards [h _ he, h' _ he] with i hi hi' b j
  cases b
  · exact hi _ _
  · exact hi' _ _

theorem WeighM.fromCols {n : ∀ i, Matrix (B i) (C i) K}
    (h : a.WeighM m c) (h' : a.WeighM n c) :
    a.WeighM (fun i => Matrix.fromCols (m i) (n i)) c := by
  intro _ he
  filter_upwards [h _ he, h' _ he] with i hi hi' b j
  cases j
  · exact hi _ _
  · exact hi' _ _

theorem weighM_one (a : Atmos I K) [∀ i, DecidableEq (A i)] :
    a.WeighM (fun i => (1 : Matrix (A i) (A i) K)) 0 := by
  intro _ he
  filter_upwards with i b j
  rw [Matrix.one_apply]
  split <;> simp [he.le]

end Atmos

structure Mat (a : Atmos I K) (B A : Row I) where
  val : ∀ i, Matrix (B i) (A i) K
  bound : ∃ c, a.WeighM val c

variable {a : Atmos I K} {A B C D E F : Row I} {c d : ℝ}

namespace Mat

instance : CoeFun (Mat a B A) (fun _ => ∀ i, Matrix (B i) (A i) K) := ⟨val⟩

theorem val_injective : Function.Injective (Mat.val (a := a) (B := B) (A := A)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[ext] theorem ext {x y : Mat a B A} (h : ∀ i, x i = y i) : x = y :=
  val_injective (funext h)

abbrev Weigh (x : Mat a B A) (c : ℝ) : Prop := a.WeighM x.val c
abbrev Integral (x : Mat a B A) : Prop := x.Weigh 0

instance : Zero (Mat a B A) := ⟨⟨fun _ => 0, 0, a.weighM_zero _⟩⟩
instance : One (Mat a A A) := ⟨⟨fun _ => 1, 0, a.weighM_one⟩⟩

theorem weigh_zero (c : ℝ) : (0 : Mat a B A).Weigh c := a.weighM_zero _
theorem integral_zero : (0 : Mat a B A).Integral := weigh_zero _
theorem integral_one : (1 : Mat a A A).Integral := a.weighM_one

instance : Neg (Mat a B A) where
  neg x := ⟨fun i => -x i, x.bound.imp fun _ h => h.neg⟩

instance : Add (Mat a B A) where
  add x y := ⟨fun i => x i + y i, by
    obtain ⟨c,h⟩ := x.bound
    obtain ⟨d,h'⟩ := y.bound
    exact ⟨max c d, (h.mono <| le_max_left ..).add (h'.mono <| le_max_right ..)⟩⟩

instance : AddCommGroup (Mat a B A) where
  add_assoc _ _ _ := val_injective (add_assoc _ _ _)
  zero_add _ := val_injective (zero_add _)
  add_zero _ := val_injective (add_zero _)
  neg_add_cancel _ := val_injective (neg_add_cancel _)
  add_comm _ _ := val_injective (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem zero_apply (i : I) : (0 : Mat a B A) i = 0 := rfl
@[simp] theorem add_apply (x y : Mat a B A) (i : I) : (x+y) i = x i + y i := rfl
@[simp] theorem neg_apply (x : Mat a B A) (i : I) : (-x) i = -x i := rfl
@[simp] theorem sub_apply (x y : Mat a B A) (i : I) : (x-y) i = x i - y i := by
  simp [sub_eq_add_neg]

theorem Weigh.add {x y : Mat a B A} (hx : x.Weigh c) (hy : y.Weigh c) :
    (x+y).Weigh c := Atmos.WeighM.add hx hy
theorem Weigh.neg {x : Mat a B A} (hx : x.Weigh c) : (-x).Weigh c := Atmos.WeighM.neg hx

theorem Integral.add {x y : Mat a B A} : x.Integral → y.Integral → (x+y).Integral := Weigh.add
theorem Integral.neg {x : Mat a B A} : x.Integral → (-x).Integral := Weigh.neg

instance : HMul (Mat a C B) (Mat a B A) (Mat a C A) where
  hMul x y := ⟨fun i => x i * y i, by
    obtain ⟨c,h⟩ := x.bound
    obtain ⟨d,h'⟩ := y.bound
    exact ⟨c+d, h.mul h'⟩⟩

theorem Weigh.mul {x : Mat a C B} {y : Mat a B A} (hx : x.Weigh c) (hy : y.Weigh d) :
    (x*y).Weigh (c+d) := Atmos.WeighM.mul hx hy
theorem Integral.mul {x : Mat a C B} {y : Mat a B A} (hx : x.Integral) (hy : y.Integral) :
    (x*y).Integral := by simpa using Weigh.mul hx hy

@[simp] theorem mul_apply (x : Mat a C B) (y : Mat a B A) (i : I) :
    (x*y) i = x i * y i := rfl
@[simp] theorem one_apply (i : I) : (1 : Mat a A A) i = 1 := rfl

theorem mul_assoc (x : Mat a D C) (y : Mat a C B) (z : Mat a B A) :
    x * y * z = x * (y * z) := ext (fun _ => Matrix.mul_assoc ..)
-- Explicit type annotations on 1 / 0 due to heterogeneous `*`.
@[simp] theorem one_mul (x : Mat a B A) : (1 : Mat a B B) * x = x := ext (fun _ => Matrix.one_mul ..)
@[simp] theorem mul_one (x : Mat a B A) : x * (1 : Mat a A A) = x := ext (fun _ => Matrix.mul_one ..)
@[simp] theorem zero_mul (x : Mat a B A) : (0 : Mat a C B) * x = 0 := ext (fun _ => Matrix.zero_mul ..)
@[simp] theorem mul_zero (x : Mat a C B) : x * (0 : Mat a B A) = 0 := ext (fun _ => Matrix.mul_zero ..)
@[simp] theorem neg_mul (x : Mat a C B) (y : Mat a B A) :
    -x * y = -(x * y) := ext (fun _ => Matrix.neg_mul ..)
@[simp] theorem mul_neg (x : Mat a C B) (y : Mat a B A) :
    x * -y = -(x * y) := ext (fun _ => Matrix.mul_neg ..)
theorem add_mul (x y : Mat a C B) (z : Mat a B A) :
    (x+y)*z = x*z + y*z := ext (fun _ => Matrix.add_mul ..)
theorem mul_add (x : Mat a C B) (y z : Mat a B A) :
    x*(y+z) = x*y + x*z := ext (fun _ => Matrix.mul_add ..)

section
variable [CharZero K] [a.Air]


theorem weigh_rat_smul {x : Mat a B A} (h : x.Weigh c) (q : ℚ) :
    a.WeighM (fun i => q • x i) c := by
  have e : (fun i => q • x i) = (fun i => (q : K) • x i) := by
    funext i
    ext b j
    simp [Rat.smul_def]
  rw [e]
  simpa using Atmos.WeighM.smul h (Atmos.Air.rat (a:=a) q)

instance : SMul ℚ (Mat a B A) where
  smul q x := ⟨fun i => q • x i, x.bound.imp fun _ h => weigh_rat_smul h q⟩

instance : Module ℚ (Mat a B A) :=
  Function.Injective.module _
    (show Mat a B A →+ (∀ i, Matrix (B i) (A i) K) from
      { toFun := val, map_zero' := rfl, map_add' := by intros; rfl })
    val_injective (fun _ _ => rfl)

@[simp] theorem smul_apply (q : ℚ) (x : Mat a B A) (i : I) : (q • x) i = q • x i := rfl

theorem Weigh.smul {x : Mat a B A} (h : x.Weigh c) (q : ℚ) : (q • x).Weigh c :=
  weigh_rat_smul h q

theorem Integral.smul {x : Mat a B A} (h : x.Integral) (q : ℚ) : (q • x).Integral :=
  Weigh.smul h q

theorem smul_mul (q : ℚ) (x : Mat a C B) (y : Mat a B A) :
    (q • x) * y = q • (x * y) := ext (fun _ => Matrix.smul_mul ..)

theorem mul_smul (q : ℚ) (x : Mat a C B) (y : Mat a B A) :
    x * (q • y) = q • (x * y) := ext (fun _ => Matrix.mul_smul ..)

end

def transpose (x : Mat a B A) : Mat a A B :=
  ⟨fun i => (x i).transpose, by
    obtain ⟨c,hx⟩ := x.bound
    exact ⟨_, Atmos.WeighM.transpose hx⟩⟩

theorem transpose_apply (x : Mat a B A) (i : I) : transpose x i = (x i).transpose := rfl

theorem Weigh.transpose {x : Mat a B A} (hx : x.Weigh c) :
    (Mat.transpose x).Weigh c := Atmos.WeighM.transpose hx

def kron (x : Mat a B A) (y : Mat a D C) : Mat a (B*D) (A*C) :=
  ⟨fun i => x i ⊗ₖ y i, by
    obtain ⟨c,hx⟩ := x.bound
    obtain ⟨d,hy⟩ := y.bound
    exact ⟨_, Atmos.WeighM.kronecker hx hy⟩⟩

theorem kron_apply (x : Mat a B A) (y : Mat a D C) (i : I) : kron x y i = x i ⊗ₖ y i := rfl

theorem Weigh.kron {x : Mat a B A} {y : Mat a D C} (hx : x.Weigh c) (hy : y.Weigh d) :
    (Mat.kron x y).Weigh (c+d) := Atmos.WeighM.kronecker hx hy

def pair (x : Mat a B A) (y : Mat a C A) : Mat a (B+C) A :=
  ⟨fun i => Matrix.fromRows (x i) (y i), by
    obtain ⟨c,hx⟩ := x.bound
    obtain ⟨d,hy⟩ := y.bound
    exact ⟨_, Atmos.WeighM.fromRows (hx.mono <| le_max_left ..) (hy.mono <| le_max_right ..)⟩⟩

theorem pair_apply (x : Mat a B A) (y : Mat a C A) (i : I) : pair x y i = Matrix.fromRows (x i) (y i) := rfl

theorem Weigh.pair {x : Mat a B A} {y : Mat a C A} (hx : x.Weigh c) (hy : y.Weigh c) :
    (Mat.pair x y).Weigh c := Atmos.WeighM.fromRows hx hy

def copair (x : Mat a C A) (y : Mat a C B) : Mat a C (A+B) :=
  ⟨fun i => Matrix.fromCols (x i) (y i), by
    obtain ⟨c,hx⟩ := x.bound
    obtain ⟨d,hy⟩ := y.bound
    exact ⟨_, Atmos.WeighM.fromCols (hx.mono <| le_max_left ..) (hy.mono <| le_max_right ..)⟩⟩

theorem copair_apply (x : Mat a C A) (y : Mat a C B) (i : I) : copair x y i = Matrix.fromCols (x i) (y i) := rfl

theorem Weigh.copair {x : Mat a C A} {y : Mat a C B} (hx : x.Weigh c) (hy : y.Weigh c) :
    (Mat.copair x y).Weigh c := Atmos.WeighM.fromCols hx hy

theorem Integral.transpose {x : Mat a B A} (hx : x.Integral) :
    (Mat.transpose x).Integral := Weigh.transpose hx

theorem Integral.kron {x : Mat a B A} {y : Mat a D C} (hx : x.Integral) (hy : y.Integral) :
    (Mat.kron x y).Integral := by simpa using Weigh.kron hx hy

theorem Integral.pair {x : Mat a B A} {y : Mat a C A} (hx : x.Integral) (hy : y.Integral) :
    (Mat.pair x y).Integral := Weigh.pair hx hy

theorem Integral.copair {x : Mat a C A} {y : Mat a C B} (hx : x.Integral) (hy : y.Integral) :
    (Mat.copair x y).Integral := Weigh.copair hx hy

abbrev block (x : Mat a B A) (y : Mat a D C) : Mat a (B+D) (A+C) :=
  (x.copair 0).pair (copair 0 y)

/-- Direct-sum inclusion. -/
abbrev inl (a : Atmos I K) (A B : Row I) : Mat a (A+B) A := pair 1 0
abbrev inr (a : Atmos I K) (A B : Row I) : Mat a (A+B) B := pair 0 1
abbrev fst (a : Atmos I K) (A B : Row I) : Mat a A (A+B) := copair 1 0
abbrev snd (a : Atmos I K) (A B : Row I) : Mat a B (A+B) := copair 0 1

def scalar {z : I → K} (A : Row I) (hz : a.Weigh z c) : Mat a A A :=
  ⟨fun i => z i • 1, ⟨c+0, a.weighM_one.smul hz⟩⟩

theorem weigh_scalar {z : I → K} (A : Row I) (hz : a.Weigh z c) :
    (scalar A hz).Weigh c := by
  simpa using (show (scalar A hz).Weigh (c+0) from a.weighM_one.smul hz)

end Mat

namespace Mat

theorem pair_mul (x : Mat a C B) (y : Mat a D B) (z : Mat a B A) :
    x.pair y * z = (x*z).pair (y*z) := ext (fun _ => Matrix.fromRows_mul ..)

theorem mul_copair (x : Mat a D C) (y : Mat a C A) (z : Mat a C B) :
    x * y.copair z = (x*y).copair (x*z) := ext (fun _ => Matrix.mul_fromCols ..)

theorem copair_mul_pair (x : Mat a D B) (y : Mat a D C)
    (z : Mat a B A) (t : Mat a C A) :
    x.copair y * z.pair t = x*z + y*t := ext (fun _ => Matrix.fromCols_mul_fromRows ..)

theorem block_one : block (1 : Mat a A A) (1 : Mat a B B) = 1 := by
  ext i (l|l) (r|r)
  all_goals simp only [one_apply, Matrix.one_apply]
  · change (1 : Matrix _ _ K) l r = _
    simp [Matrix.one_apply]
  · change (0 : K) = _
    simp
  · change (0 : K) = _
    simp
  · change (1 : Matrix _ _ K) l r = _
    simp [Matrix.one_apply]

theorem block_mul_block (x : Mat a E C) (y : Mat a F D)
    (z : Mat a C A) (t : Mat a D B) :
    x.block y * z.block t = (x*z).block (y*t) := by
  simp [block, pair_mul, copair_mul_pair, mul_copair]

theorem kron_mul_kron (x : Mat a E C) (y : Mat a F D)
    (z : Mat a C A) (t : Mat a D B) :
    x.kron y * z.kron t = (x*z).kron (y*t) :=
  ext (fun _ => (Matrix.mul_kronecker_mul ..).symm)

theorem kron_one : kron (1 : Mat a A A) (1 : Mat a B B) = 1 := by
  ext i ⟨l₁,l₂⟩ ⟨r₁,r₂⟩
  change (1 : Matrix _ _ K) l₁ r₁ * (1 : Matrix _ _ K) l₂ r₂ = _
  simp [Matrix.one_apply, ite_and]
  split_ifs <;> rfl

/-- Reindexing matrix. Sends basis vector j to e(j). -/
def perm (a : Atmos I K) (e : Row.Iso A B) : Mat a B A :=
  ⟨fun i => (1 : Matrix _ _ K).submatrix (e i).symm id, ⟨0, a.weighM_one.submatrix _ _⟩⟩

theorem integral_perm (e : Row.Iso A B) : (perm a e : Mat a B A).Integral :=
  a.weighM_one.submatrix _ _

theorem perm_mul_apply (e : Row.Iso B C) (x : Mat a B A) (i : I) (j : C i) (k : A i) :
    (perm a e * x) i j k = x i ((e i).symm j) k := by
  simp [perm, Matrix.mul_apply, Matrix.one_apply]

theorem perm_mul_perm (e : Row.Iso B C) (f : Row.Iso A B) :
    (perm a e : Mat a C B) * perm a f = perm a (f.trans e) := by
  ext i j k
  rw [perm_mul_apply]
  rfl

end Mat

/-- A change from A to B with inverse bounded as well. -/
structure Change (a : Atmos I K) (A B : Row I) where
  hom : Mat a B A
  inv : Mat a A B
  hom_inv : hom * inv = 1
  inv_hom : inv * hom = 1

namespace Change

attribute [simp] hom_inv inv_hom

@[ext] theorem ext {g h : Change a A B} (e : g.hom = h.hom) : g = h := by
  have einv : g.inv = h.inv := by
    rw [← Mat.mul_one g.inv, ← h.hom_inv, ← Mat.mul_assoc, ← e, inv_hom, Mat.one_mul]
  cases g; cases h; congr

abbrev Integral (g : Change a A B) : Prop := g.hom.Integral ∧ g.inv.Integral

def refl (a : Atmos I K) (A : Row I) : Change a A A where
  hom := 1
  inv := 1
  hom_inv := Mat.one_mul _
  inv_hom := Mat.one_mul _

def symm (g : Change a A B) : Change a B A :=
  ⟨g.inv, g.hom, g.inv_hom, g.hom_inv⟩

def trans (g : Change a A B) (h : Change a B C) : Change a A C where
  hom := h.hom * g.hom
  inv := g.inv * h.inv
  hom_inv := by rw [Mat.mul_assoc, ← Mat.mul_assoc g.hom, hom_inv, Mat.one_mul, hom_inv]
  inv_hom := by rw [Mat.mul_assoc, ← Mat.mul_assoc h.inv, inv_hom, Mat.one_mul, inv_hom]

def perm (a : Atmos I K) (e : Row.Iso A B) : Change a A B where
  hom := Mat.perm a e
  inv := Mat.perm a e.symm
  hom_inv := by
    rw [Mat.perm_mul_perm]
    ext i x y
    simp [Mat.perm, Row.Iso.trans, Row.Iso.symm]
  inv_hom := by
    rw [Mat.perm_mul_perm]
    ext i x y
    simp [Mat.perm, Row.Iso.trans, Row.Iso.symm]

theorem integral_perm (e : Row.Iso A B) : (perm a e).Integral :=
  ⟨Mat.integral_perm _,Mat.integral_perm _⟩

def sum (g : Change a A C) (h : Change a B D) : Change a (A+B) (C+D) where
  hom := g.hom.block h.hom
  inv := g.inv.block h.inv
  hom_inv := by rw [Mat.block_mul_block, hom_inv, hom_inv, Mat.block_one]
  inv_hom := by rw [Mat.block_mul_block, inv_hom, inv_hom, Mat.block_one]

def prod (g : Change a A C) (h : Change a B D) : Change a (A*B) (C*D) where
  hom := g.hom.kron h.hom
  inv := g.inv.kron h.inv
  hom_inv := by rw [Mat.kron_mul_kron, hom_inv, hom_inv, Mat.kron_one]
  inv_hom := by rw [Mat.kron_mul_kron, inv_hom, inv_hom, Mat.kron_one]

def scalar {z : I → Kˣ} (A : Row I) (hz : a.Rate z c) : Change a A A where
  hom := Mat.scalar A hz.1
  inv := Mat.scalar A hz.2
  hom_inv := Mat.ext (fun i => by simp [Mat.scalar, smul_smul])
  inv_hom := Mat.ext (fun i => by simp [Mat.scalar, smul_smul])

def token (a : Atmos I K) [CharZero K] [a.Air] (A : Row I) (s : ℝ) : Change a A A :=
  scalar A (a.rate_token s)

end Change
end OAI.NumberTheory.BSD.C02
