module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Tariff.Tariff

/-!
# Matrix-family algebra

Bounds, operations and side extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.BoardMat

open P2 Filter

section
variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)
variable {ι μ ν : Type} [Fintype ι]

theorem entry_mul_le {A : Matrix μ ι K} {B : Matrix ι ν K}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, v.abs (A i j) ≤ a)
    (hB : ∀ i j, v.abs (B i j) ≤ b) :
    ∀ i j, v.abs ((A * B) i j) ≤ a*b := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_induction _ (fun z => v.abs z ≤ a*b)
    (fun _ _ h h' => (v.isNonarchimedean_abs ..).trans (max_le h h'))
    (by simpa using mul_nonneg ha hb)
    (by intro k _; rw [map_mul]; exact mul_le_mul (hA _ _) (hB _ _) (v.abs.nonneg _) ha)

end

variable {K : Level} {A B : Axis}
variable {M N : BoardMat A K} {b c : Tariff K} {v : FPlace K} {t t' : ℝ}

/-! ### Finite-place entries -/

namespace Deep

theorem weaken (h : Deep M v t) (h' : t' ≤ t) : Deep M v t' :=
  h.mono fun _ hx i j => (hx i j).trans (by gcongr)

theorem congr (h : Deep M v t) (h' : ∀ᶠ n in atTop, M n = N n) : Deep N v t := by
  filter_upwards [h,h'] with _ hx he using he ▸ hx

theorem zero : Deep (0 : BoardMat A K) v t :=
  .of_forall fun _ _ _ => by simpa using Real.exp_nonneg _

theorem neg (h : Deep M v t) : Deep (-M) v t :=
  h.mono fun _ hx i j => by simpa using hx i j

theorem add (h : Deep M v t) (k : Deep N v t) : Deep (M+N) v t := by
  filter_upwards [h,k] with _ h k i j using
    (v.isNonarchimedean_abs ..).trans (max_le (h i j) (k i j))

theorem sub (h : Deep M v t) (k : Deep N v t) : Deep (M-N) v t := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : Deep M v t) (k : Deep N v t') : Deep (M*N) v (t+t') := by
  filter_upwards [h,k] with _ h k i j
  rw [mul_add, neg_add, Real.exp_add]
  exact entry_mul_le v (Real.exp_nonneg _) (Real.exp_nonneg _) h k i j

end Deep

@[simp] theorem deep_zero_iff : Deep M v 0 ↔ LocalMat M v := by
  simp [Deep, LocalMat]

theorem Deep.localMat (h : Deep M v t) (h' : 0 ≤ t) : LocalMat M v :=
  deep_zero_iff.mp (h.weaken h')

namespace LocalMat

theorem deep (h : LocalMat M v) : Deep M v 0 := deep_zero_iff.mpr h

theorem congr (h : LocalMat M v) (h' : ∀ᶠ n in atTop, M n = N n) : LocalMat N v :=
  deep_zero_iff.mp (h.deep.congr h')

theorem zero : LocalMat (0 : BoardMat A K) v := deep_zero_iff.mp .zero

theorem one : LocalMat (1 : BoardMat A K) v :=
  .of_forall fun _ i j => by by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem neg (h : LocalMat M v) : LocalMat (-M) v := deep_zero_iff.mp h.deep.neg

theorem add (h : LocalMat M v) (k : LocalMat N v) : LocalMat (M+N) v :=
  deep_zero_iff.mp (h.deep.add k.deep)

theorem sub (h : LocalMat M v) (k : LocalMat N v) : LocalMat (M-N) v :=
  deep_zero_iff.mp (h.deep.sub k.deep)

theorem mul (h : LocalMat M v) (k : LocalMat N v) : LocalMat (M*N) v := by
  simpa using h.deep.mul k.deep

end LocalMat

theorem Deep.mul_right (h : Deep M v t) (k : LocalMat N v) : Deep (M*N) v t := by
  simpa using h.mul k.deep

theorem Deep.mul_left (h : Deep M v t) (k : LocalMat N v) : Deep (N*M) v t := by
  simpa using k.deep.mul h

namespace UnitAt

theorem mul_inv (h : UnitAt M v) : ∀ᶠ n in atTop, M n * (M n)⁻¹ = 1 :=
  h.isUnit.mono fun _ u => Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)

theorem inv_mul (h : UnitAt M v) : ∀ᶠ n in atTop, (M n)⁻¹ * M n = 1 :=
  h.isUnit.mono fun _ u => Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u)

theorem of_mul_eq_one (h : LocalMat M v) (k : LocalMat N v)
    (h' : ∀ᶠ n in atTop, M n * N n = 1) : UnitAt M v :=
  ⟨h, h'.mono fun _ e => isUnit_iff_exists_inv.mpr ⟨_,e⟩,
    k.congr (h'.mono fun _ e => (Matrix.inv_eq_right_inv e).symm)⟩

theorem one : UnitAt (1 : BoardMat A K) v :=
  of_mul_eq_one .one .one (by simp)

theorem inv (h : UnitAt M v) : UnitAt M⁻¹ v :=
  of_mul_eq_one h.intInv h.int h.inv_mul

theorem mul (h : UnitAt M v) (k : UnitAt N v) : UnitAt (M*N) v :=
  ⟨h.int.mul k.int, (h.isUnit.and k.isUnit).mono fun _ u => u.1.mul u.2,
    (k.intInv.mul h.intInv).congr (.of_forall fun _ => (Matrix.mul_inv_rev ..).symm)⟩

end UnitAt

/-! ### Growth -/

namespace Bound

theorem weaken (h : Bound M b) (h' : b ≤ c) : Bound M c :=
  h.mono fun _ h w i j => (h w i j).trans (by have := h' w; gcongr)

theorem moderate (h : Bound M b) : Moderate M := ⟨b,h⟩

theorem congr (h : Bound M b) (h' : ∀ᶠ n in atTop, M n = N n) : Bound N b := by
  filter_upwards [h,h'] with _ h he using he ▸ h

theorem deep (h : Bound M b) (h' : b (.finite v) ≤ -t) : Deep M v t :=
  h.mono fun _ h i j => (h _ i j).trans (by rw [← mul_neg]; gcongr)

theorem localMat (h : Bound M b) (h' : b (.finite v) ≤ 0) : LocalMat M v :=
  deep_zero_iff.mp (h.deep (by simpa))

theorem localMat_zero (h : Bound M 0) (w : FPlace K) : LocalMat M w :=
  h.localMat le_rfl

theorem zero : Bound (0 : BoardMat A K) b :=
  .of_forall fun _ _ _ _ => by simpa using Real.exp_nonneg _

theorem one : Bound (1 : BoardMat A K) 0 :=
  .of_forall fun _ _ i j => by by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem neg (h : Bound M b) : Bound (-M) b :=
  h.mono fun _ h w i j => by simpa using h w i j

variable {ε : ℝ}

theorem exp_dominates (hε : 0 < ε) (C : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, C * (↑(n+1:ℕ) : ℝ)^d ≤ Real.exp (↑(n+1:ℕ) * ε) := by
  have h : Tendsto (fun n : ℕ => (↑(n+1:ℕ) : ℝ)*ε) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hε
  filter_upwards [((Real.tendsto_exp_div_pow_atTop d).comp h).eventually_ge_atTop
    (C / ε^d)] with n hn
  rwa [Function.comp_apply, mul_pow, ← div_div, div_le_div_iff_of_pos_right
    (by positivity), le_div_iff₀ (by positivity)] at hn

theorem card_le (A : Axis) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Fintype.card (A.idx n) : ℝ) ≤ Real.exp (↑(n+1:ℕ) * ε) := by
  obtain ⟨C,d,h⟩ := A.poly
  filter_upwards [h, exp_dominates hε C d] with n hn k
  exact le_trans (by exact_mod_cast hn) k

theorem add (h : Bound M b) (k : Bound N b) (hε : 0 < ε) :
    Bound (M+N) (b + Tariff.infinity K ε) := by
  filter_upwards [h,k,exp_dominates hε 2 0] with n h k h₂ w i j
  rw [Pi.add_apply, Matrix.add_apply, Finsupp.add_apply]
  cases w with
  | finite w =>
    rw [Tariff.infinity_finite, add_zero]
    exact (w.isNonarchimedean_abs ..).trans (max_le (h _ i j) (k _ i j))
  | infinite w =>
    rw [Tariff.infinity_infinite, mul_add, Real.exp_add]
    refine (w.abs.add_le ..).trans ((add_le_add (h _ i j) (k _ i j)).trans ?_)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by simpa using h₂) (Real.exp_nonneg _)

theorem mul (h : Bound M b) (k : Bound N c) (hε : 0 < ε) :
    Bound (M*N) (b + c + Tariff.infinity K ε) := by
  filter_upwards [h,k,card_le A hε] with n h k h₂ w i j
  rw [Pi.mul_apply, Finsupp.add_apply, Finsupp.add_apply]
  cases w with
  | finite w =>
    rw [Tariff.infinity_finite, add_zero, mul_add, Real.exp_add]
    exact entry_mul_le w (Real.exp_nonneg _) (Real.exp_nonneg _) (h _) (k _) i j
  | infinite w =>
    rw [Tariff.infinity_infinite, Matrix.mul_apply, mul_add, Real.exp_add, mul_comm (Real.exp _)]
    refine (w.abs.sum_le ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _))
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [map_mul, mul_add, Real.exp_add]
    exact mul_le_mul (h _ i l) (k _ l j) (w.abs.nonneg _) (Real.exp_nonneg _)

end Bound

namespace Moderate

theorem zero : Moderate (0 : BoardMat A K) := ⟨0, .zero⟩
theorem one : Moderate (1 : BoardMat A K) := ⟨_, .one⟩

theorem congr (h : Moderate M) (h' : ∀ᶠ n in atTop, M n = N n) : Moderate N :=
  let ⟨_,hb⟩ := h
  (hb.congr h').moderate

theorem neg (h : Moderate M) : Moderate (-M) :=
  let ⟨_,hb⟩ := h
  hb.neg.moderate

theorem add (h : Moderate M) (k : Moderate N) : Moderate (M+N) :=
  let ⟨_,hb⟩ := h
  let ⟨_,kc⟩ := k
  ((hb.weaken le_sup_left).add (kc.weaken le_sup_right) one_pos).moderate

theorem sub (h : Moderate M) (k : Moderate N) : Moderate (M-N) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : Moderate M) (k : Moderate N) : Moderate (M*N) :=
  let ⟨_,hb⟩ := h
  let ⟨_,kc⟩ := k
  (hb.mul kc one_pos).moderate

theorem sum {ι : Type*} {s : Finset ι} {f : ι → BoardMat A K}
    (h : ∀ i ∈ s, Moderate (f i)) : Moderate (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Moderate

/-! ### Rank -/

namespace Low

theorem congr (h : Low M t) (h' : ∀ᶠ n in atTop, M n = N n) : Low N t := by
  filter_upwards [h,h'] with _ h he using he ▸ h

theorem nonneg (h : Low M t) : 0 ≤ t := by
  obtain ⟨n,hn,h⟩ := (A.live.and h).exists
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h) (by positivity)

theorem weaken (h : Low M t) (h' : t ≤ t') : Low M t' :=
  h.mono fun _ h => h.trans (by gcongr)


theorem mul_right (h : Low M t) (N : BoardMat A K) : Low (M*N) t :=
  h.mono fun _ h => (Nat.cast_le.mpr (Matrix.rank_mul_le_left ..)).trans h

theorem mul_left (h : Low M t) (N : BoardMat A K) : Low (N*M) t :=
  h.mono fun _ h => (Nat.cast_le.mpr (Matrix.rank_mul_le_right ..)).trans h

end Low

/-! ### Coordinate projections -/

variable (p q : ∀ n, A.idx n → Prop)
open Classical

theorem project_apply (n : ℕ) (i j) [Decidable (p n i)] :
    project K p n i j = if p n i then (if i = j then 1 else 0) else 0 := by
  by_cases h : i=j <;> simp [project, h]

theorem project_mul_apply (M : BoardMat A K) (n : ℕ) (i j) [Decidable (p n i)] :
    (project K p * M) n i j = if p n i then M n i j else 0 := by
  by_cases h : p n i <;> simp [project, h]

theorem mul_project_apply (M : BoardMat A K) (n : ℕ) (i j) [Decidable (p n j)] :
    (M * project K p) n i j = if p n j then M n i j else 0 := by
  by_cases h : p n j <;> simp [project, h]

theorem bound_project : Bound (project K p) 0 := by
  apply Eventually.of_forall
  intro n w i j
  rw [project_apply]; split_ifs <;> simp

theorem moderate_project : Moderate (project K p) := (bound_project p).moderate

theorem localMat_project : LocalMat (project K p) v :=
  (bound_project p).localMat_zero v

theorem rank_project (K : Level) (n : ℕ) :
    (project K p n).rank = Nat.card {i // p n i} := by
  simp [project, Matrix.rank_diagonal, Nat.card_eq_fintype_card]

theorem project_mul_project :
    project K p * project K q = project K (fun n i => p n i ∧ q n i) := by
  ext n i j
  rw [project_mul_apply]
  by_cases h : p n i <;> simp [project_apply, h]

theorem commute_project : Commute (project K p) (project K q) := by
  rw [Commute, SemiconjBy, project_mul_project, project_mul_project]
  simp [and_comm]

@[simp] theorem project_true :
    project K (fun n (_ : A.idx n) => True) = 1 := by
  ext; simp [project]

@[simp] theorem project_false :
    project K (fun n (_ : A.idx n) => False) = 0 := by
  ext; simp [project]

theorem project_not :
    project K (fun n i => ¬ p n i) = 1 - project K p := by
  ext n i j
  by_cases h : p n i <;> simp [project_apply, h, Matrix.one_apply]

theorem sum_project {ι : Type*} (s : Finset ι) (a : ∀ n, A.idx n → ι) :
    ∑ k ∈ s, project K (fun n i => a n i = k) = project K (fun n i => a n i ∈ s) := by
  ext
  simp [Finset.sum_apply, Matrix.sum_apply, project_apply]

/-! ### Side extension -/

/-- A ring action enlarging an axis; nonzero entries come from the input. -/
structure Expansion (A B : Axis) (K : Level) where
  lift : BoardMat A K →+* BoardMat B K
  entry (M : BoardMat A K) (n) (i j) : lift M n i j = 0 ∨ ∃ k l, lift M n i j = M n k l

namespace Expansion

variable (e : Expansion A B K)

theorem congr (h : ∀ᶠ n in atTop, M n = N n) :
    ∀ᶠ n in atTop, e.lift M n = e.lift N n := by
  filter_upwards [h] with n h
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  ext i j : 1
  rcases e.entry (M-N) n i j with h | ⟨k,l,h'⟩
  · exact h
  · rw [h', Pi.sub_apply, h, sub_self]; rfl

theorem bound (h : Bound M b) : Bound (e.lift M) b := by
  filter_upwards [h] with n h w i j
  rcases e.entry M n i j with h' | ⟨k,l,h'⟩
  · rw [h', map_zero]
    exact Real.exp_nonneg _
  rw [h']; exact h _ _ _

theorem moderate (h : Moderate M) : Moderate (e.lift M) :=
  let ⟨_,hb⟩ := h
  (e.bound hb).moderate

theorem deep (h : Deep M v t) : Deep (e.lift M) v t := by
  filter_upwards [h] with n h i j
  rcases e.entry M n i j with h' | ⟨k,l,h'⟩
  · rw [h', map_zero]
    exact Real.exp_nonneg _
  rw [h']; exact h _ _

theorem localMat (h : LocalMat M v) : LocalMat (e.lift M) v :=
  deep_zero_iff.mp (e.deep h.deep)

theorem mul_inv (h : UnitAt M v) :
    ∀ᶠ n in atTop, e.lift M n * e.lift M⁻¹ n = 1 := by
  simpa using e.congr (M := M*M⁻¹) (N := 1) h.mul_inv

theorem lift_inv (h : UnitAt M v) :
    ∀ᶠ n in atTop, e.lift M⁻¹ n = (e.lift M n)⁻¹ :=
  (e.mul_inv h).mono fun _ k => (Matrix.inv_eq_right_inv k).symm

theorem unitAt (h : UnitAt M v) : UnitAt (e.lift M) v :=
  .of_mul_eq_one (e.localMat h.int) (e.localMat h.intInv) (e.mul_inv h)

end Expansion

theorem kron_mul_kron (M N : BoardMat A K) (U V : BoardMat B K) :
    M.kron U * N.kron V = kron (M*N) (U*V) :=
  funext fun _ => (Matrix.mul_kronecker_mul ..).symm

theorem commute_side (M : BoardMat A K) (N : BoardMat B K) :
    Commute (M.sideL B) (N.sideR A) := by
  simp [Commute, SemiconjBy, sideL, sideR, kron_mul_kron]

theorem sideL_apply (M : BoardMat A K) (B : Axis) (n) (i j) :
    M.sideL B n i j = if i.2 = j.2 then M n i.1 j.1 else 0 := by
  simp [sideL, kron, Matrix.kroneckerMap, Matrix.one_apply]

def expandL (B : Axis) : Expansion A (A.prod B) K where
  lift := {
    toFun := fun M => M.sideL B
    map_one' := funext fun _ => Matrix.one_kronecker_one
    map_zero' := funext fun _ => Matrix.zero_kronecker _
    map_mul' := by intro M N; rw [sideL, sideL, sideL, kron_mul_kron, one_mul]
    map_add' := fun M N => funext fun _ => Matrix.add_kronecker ..
  }
  entry M n i j := by
    change M.sideL B n i j = 0 ∨ ∃ k l, M.sideL B n i j = _
    rw [sideL_apply]
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact .inl rfl

theorem sideL_project (B : Axis) :
    (project K p).sideL B = project (A := A.prod B) K (fun n i => p n i.1) := by
  funext n
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [sideL_apply, project_apply]
  split_ifs <;> simp_all

theorem sideR_apply (M : BoardMat A K) (B : Axis) (n) (i j) :
    M.sideR B n i j = if i.1 = j.1 then M n i.2 j.2 else 0 := by
  simp [sideR, kron, Matrix.kroneckerMap, Matrix.one_apply]

def expandR (B : Axis) : Expansion A (B.prod A) K where
  lift := {
    toFun := fun M => M.sideR B
    map_one' := funext fun _ => Matrix.one_kronecker_one
    map_zero' := funext fun _ => Matrix.kronecker_zero _
    map_mul' := by intro M N; rw [sideR, sideR, sideR, kron_mul_kron, one_mul]
    map_add' := fun M N => funext fun _ => Matrix.kronecker_add ..
  }
  entry M n i j := by
    change M.sideR B n i j = 0 ∨ ∃ k l, M.sideR B n i j = _
    rw [sideR_apply]
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact .inl rfl

theorem sideR_project (B : Axis) :
    (project K p).sideR B = project (A := B.prod A) K (fun n i => p n i.2) := by
  funext n
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [sideR_apply, project_apply]
  split_ifs <;> simp_all

@[simp] theorem sideL_one (B : Axis) : sideL (1 : BoardMat A K) B = 1 :=
  map_one (expandL (A := A) (K := K) B).lift

theorem sideL_mul (M N : BoardMat A K) (B : Axis) :
    sideL (M*N) B = M.sideL B * N.sideL B :=
  map_mul (expandL B).lift _ _

theorem Bound.sideL (h : Bound M b) (B : Axis) :
    Bound (M.sideL B) b := (expandL B).bound h

theorem Moderate.sideL (h : Moderate M) (B : Axis) :
    Moderate (M.sideL B) := (expandL B).moderate h

theorem Deep.sideL (h : Deep M v t) (B : Axis) :
    Deep (M.sideL B) v t := (expandL B).deep h

theorem LocalMat.sideL (h : LocalMat M v) (B : Axis) :
    LocalMat (M.sideL B) v := (expandL B).localMat h

theorem UnitAt.sideL (h : UnitAt M v) (B : Axis) :
    UnitAt (M.sideL B) v := (expandL B).unitAt h

theorem UnitAt.sideL_inv (h : UnitAt M v) (B : Axis) :
    ∀ᶠ n in atTop, (M⁻¹).sideL B n = (M.sideL B n)⁻¹ := (expandL B).lift_inv h

@[simp] theorem sideR_one (B : Axis) : sideR (1 : BoardMat A K) B = 1 :=
  map_one (expandR (A := A) (K := K) B).lift

theorem sideR_mul (M N : BoardMat A K) (B : Axis) :
    sideR (M*N) B = M.sideR B * N.sideR B :=
  map_mul (expandR B).lift _ _

theorem Bound.sideR (h : Bound M b) (B : Axis) :
    Bound (M.sideR B) b := (expandR B).bound h

theorem Moderate.sideR (h : Moderate M) (B : Axis) :
    Moderate (M.sideR B) := (expandR B).moderate h

theorem Deep.sideR (h : Deep M v t) (B : Axis) :
    Deep (M.sideR B) v t := (expandR B).deep h

theorem LocalMat.sideR (h : LocalMat M v) (B : Axis) :
    LocalMat (M.sideR B) v := (expandR B).localMat h

theorem UnitAt.sideR (h : UnitAt M v) (B : Axis) :
    UnitAt (M.sideR B) v := (expandR B).unitAt h

theorem UnitAt.sideR_inv (h : UnitAt M v) (B : Axis) :
    ∀ᶠ n in atTop, (M⁻¹).sideR B n = (M.sideR B n)⁻¹ := (expandR B).lift_inv h

@[simp] theorem onProbe_one : onProbe (1 : BoardMat A K) = 1 :=
  map_one (expandR (A := A) (K := K) probe).lift

theorem onProbe_mul (M N : BoardMat A K) :
    onProbe (M*N) = M.onProbe * N.onProbe :=
  map_mul (expandR probe).lift _ _

theorem Bound.onProbe (h : Bound M b) :
    Bound (M.onProbe) b := (expandR probe).bound h

theorem Moderate.onProbe (h : Moderate M) :
    Moderate (M.onProbe) := (expandR probe).moderate h

theorem Deep.onProbe (h : Deep M v t) :
    Deep (M.onProbe) v t := (expandR probe).deep h

theorem LocalMat.onProbe (h : LocalMat M v) :
    LocalMat (M.onProbe) v := (expandR probe).localMat h

theorem UnitAt.onProbe (h : UnitAt M v) :
    UnitAt (M.onProbe) v := (expandR probe).unitAt h

theorem UnitAt.onProbe_inv (h : UnitAt M v) :
    ∀ᶠ n in atTop, (M⁻¹).onProbe n = (M.onProbe n)⁻¹ := (expandR probe).lift_inv h

theorem onProbe_apply (M : BoardMat A K) (n) (i j) :
    M.onProbe n i j = if i.1 = j.1 then M n i.2 j.2 else 0 := sideR_apply ..

theorem onProbe_project :
    (project K p).onProbe = project (A := A.lab) K (fun n i => p n i.2) := sideR_project ..

theorem Low.onProbe_project {p : ∀ n, A.idx n → Prop}
    (h : Low (project K p) t) : Low (project K p).onProbe t := by
  filter_upwards [h] with n h
  let e : {i : A.lab.idx n // p n i.2} ≃ probe.idx n × {j // p n j} :=
    ⟨fun i => (i.1.1,⟨_,i.2⟩), fun j => ⟨(j.1,j.2.1),j.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [rank_project] at h
  rw [BoardMat.onProbe_project, rank_project, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_left_comm t]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.BoardMat
