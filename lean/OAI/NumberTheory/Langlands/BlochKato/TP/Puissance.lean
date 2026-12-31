module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Standard finite coefficients for p-adic systems

`digit p n : Coef` is just `ZMod (p^n)`; `digits p n ι` is vectors thereof.
Here are the transition maps, truncations, matrices on these groups.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

variable (p : ℕ) [Fact p.Prime] {m n : ℕ}

abbrev digit (n : ℕ) : Coef := Coef.of (ZMod (p ^ n))

abbrev digits (n : ℕ) (ι : Type) [Finite ι] : Coef := Coef.of (ι → digit p n)

namespace digit

def trunc (n : ℕ) : ℤ_[p] →+* digit p n := PadicInt.toZModPow n

lemma trunc_surjective (n : ℕ) : Surjective (trunc p n) := fun x =>
  ⟨x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩


lemma trunc_eq_zero_iff_dvd (n : ℕ) (x : ℤ_[p]) :
    trunc p n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [trunc, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma trunc_eq_zero_iff (n : ℕ) (x : ℤ_[p]) :
    trunc p n x = 0 ↔ ∃ y, p ^ n • y = x := by
  rw [trunc_eq_zero_iff_dvd, dvd_def]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  exact exists_congr fun _ => eq_comm

lemma locallyConstant_trunc (n : ℕ) : IsLocallyConstant (trunc p n) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.ball x ((p : ℝ) ^ (-(n : ℤ))), Metric.isOpen_ball,
    Metric.mem_ball_self (zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _), fun y h => ?_⟩
  rw [← sub_eq_zero, ← map_sub, trunc_eq_zero_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact h.le

def downRing (h : m ≤ n) : digit p n →+* digit p m :=
  ZMod.castHom (pow_dvd_pow p h) _

def down (h : m ≤ n) : digit p n →+ digit p m := (downRing p h).toAddMonoidHom

@[simp] lemma down_trunc (h : m ≤ n) (x : ℤ_[p]) :
    down p h (trunc p n x) = trunc p m x :=
  PadicInt.cast_toZModPow _ _ h x

lemma down_surjective (h : m ≤ n) : Surjective (down p h) := by
  rintro x
  obtain ⟨y, rfl⟩ := trunc_surjective p m x
  exact ⟨_, down_trunc p h y⟩

@[simp] lemma down_self (x : digit p n) : down p le_rfl x = x := by
  obtain ⟨y, rfl⟩ := trunc_surjective p n x
  rw [down_trunc]

@[simp] lemma down_down {l : ℕ} (h : l ≤ m) (k : m ≤ n) (x : digit p n) :
    down p h (down p k x) = down p (h.trans k) x := by
  obtain ⟨y, rfl⟩ := trunc_surjective p n x
  rw [down_trunc, down_trunc, down_trunc]

lemma trunc_shift (m k : ℕ) (x : ℤ_[p]) :
    trunc p (m+k) (p ^ k • x) = 0 ↔ trunc p m x = 0 := by
  rw [trunc_eq_zero_iff_dvd, trunc_eq_zero_iff_dvd, nsmul_eq_mul, Nat.cast_pow, pow_add,
    mul_comm _ (_ ^ k), mul_dvd_mul_iff_left]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def up (m k : ℕ) : digit p m →+ digit p (m+k) :=
  (trunc p m).toAddMonoidHom.liftOfSurjective (trunc_surjective p m)
    ⟨(trunc p (m+k)).toAddMonoidHom.comp (nsmulAddMonoidHom (p^k)),
      fun x h => (trunc_shift p m k x).mpr h⟩

@[simp] lemma up_trunc (m k : ℕ) (x : ℤ_[p]) :
    up p m k (trunc p m x) = trunc p (m+k) (p ^ k • x) := by
  unfold up
  rw [show trunc p m x = (trunc p m).toAddMonoidHom x from rfl]
  rw [AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

lemma up_injective (m k : ℕ) : Injective (up p m k) :=
  (injective_iff_map_eq_zero _).mpr fun x => by
    obtain ⟨y, rfl⟩ := trunc_surjective p m x
    rw [up_trunc, trunc_shift]
    exact id

lemma up_down (m k : ℕ) (x : digit p (m+k)) :
    up p m k (down p (Nat.le_add_right m k) x) = p ^ k • x := by
  obtain ⟨y, rfl⟩ := trunc_surjective p _ x
  rw [down_trunc, up_trunc, map_nsmul]

lemma down_up (m k : ℕ) (x : digit p m) :
    down p (Nat.le_add_right m k) (up p m k x) = p ^ k • x := by
  obtain ⟨y, rfl⟩ := trunc_surjective p _ x
  rw [up_trunc, down_trunc, map_nsmul]

lemma exact (m k : ℕ) : Exact (up p m k) (down p (Nat.le_add_left k m)) := by
  intro x
  constructor
  · obtain ⟨y, rfl⟩ := trunc_surjective p _ x
    rw [down_trunc, trunc_eq_zero_iff]
    rintro ⟨z, rfl⟩
    exact ⟨_, up_trunc p m k z⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := trunc_surjective p _ z
    rw [up_trunc, down_trunc, trunc_eq_zero_iff]
    exact ⟨y, rfl⟩

end digit

namespace digits


def trunc (n : ℕ) (ι : Type) [Finite ι] : (ι → ℤ_[p]) →+ digits p n ι where
  toFun x i := digit.trunc p n (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

section
variable (ι : Type) [Finite ι]

lemma card (n : ℕ) : Nat.card (digits p n ι) = (p ^ n) ^ Nat.card ι := by
  change Nat.card (ι → ZMod (p^n)) = _
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod _), ZMod.card]

@[simp] lemma trunc_apply (n : ℕ) (x : ι → ℤ_[p]) (i : ι) :
    trunc p n ι x i = digit.trunc p n (x i) := rfl

def down (h : m ≤ n) : digits p n ι →+ digits p m ι where
  toFun x i := digit.down p h (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

@[simp] lemma down_apply (h : m ≤ n) (x : digits p n ι) (i : ι) :
    down p ι h x i = digit.down p h (x i) := rfl

def up (m k : ℕ) : digits p m ι →+ digits p (m+k) ι where
  toFun x i := digit.up p m k (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

@[simp] lemma up_apply (m k : ℕ) (x : digits p m ι) (i : ι) :
    up p ι m k x i = digit.up p m k (x i) := rfl

@[simp] lemma down_trunc (h : m ≤ n) (x) :
    down p ι h (trunc p n ι x) = trunc p m ι x :=
  funext fun _ => digit.down_trunc p h ..

@[simp] lemma down_self (x : digits p n ι) : down p ι le_rfl x = x :=
  funext fun _ => digit.down_self ..

@[simp] lemma down_down {l : ℕ} (h : l ≤ m) (k : m ≤ n) (x) :
    down p ι h (down p ι k x) = down p ι (h.trans k) x :=
  funext fun _ => digit.down_down p h k ..

@[simp] lemma up_trunc (m k : ℕ) (x) :
    up p ι m k (trunc p m ι x) = trunc p (m+k) ι (p ^ k • x) :=
  funext fun _ => digit.up_trunc ..

lemma up_down (m k : ℕ) (x) :
    up p ι m k (down p ι (Nat.le_add_right m k) x) = p ^ k • x :=
  funext fun _ => digit.up_down ..

lemma down_up (m k : ℕ) (x) :
    down p ι (Nat.le_add_right m k) (up p ι m k x) = p ^ k • x :=
  funext fun _ => digit.down_up ..

lemma down_surjective (h : m ≤ n) : Surjective (down p ι h) :=
  Surjective.piMap fun _ => digit.down_surjective p h

lemma up_injective (m k : ℕ) : Injective (up p ι m k) :=
  Injective.piMap fun _ => digit.up_injective ..

lemma exact (m k : ℕ) : Exact (up p ι m k) (down p ι (Nat.le_add_left k m)) := by
  intro x
  simp only [funext_iff, Set.mem_range]
  exact (forall_congr' fun _ => digit.exact ..).trans Classical.skolem

end

lemma trunc_surjective (n : ℕ) (ι : Type) [Finite ι] : Surjective (trunc p n ι) :=
  Surjective.piMap fun _ => digit.trunc_surjective p n

lemma trunc_eq_zero_iff (n : ℕ) (ι : Type) [Finite ι] (x : ι → ℤ_[p]) :
    trunc p n ι x = 0 ↔ ∃ y, p ^ n • y = x := by
  simp only [funext_iff]
  exact (forall_congr' fun _ => digit.trunc_eq_zero_iff ..).trans Classical.skolem

lemma locallyConstant_trunc (n : ℕ) (ι : Type) [Finite ι] :
    IsLocallyConstant (trunc p n ι) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  simp only [funext_iff]
  intro x
  exact Filter.eventually_all.mpr fun i =>
    ((digit.locallyConstant_trunc p n).comp_continuous (continuous_apply i)).eventually_eq x

open Matrix
variable {p} {ι κ : Type} [Finite ι] [Fintype κ]

def mat (n : ℕ) (A : Matrix ι κ ℤ_[p]) :
    digits p n κ →+ digits p n ι where
  toFun x := (A.map (digit.trunc p n)) *ᵥ x
  map_zero' := mulVec_zero _
  map_add' := mulVec_add _

@[simp] lemma mat_trunc (A : Matrix ι κ ℤ_[p]) (x : κ → ℤ_[p]) :
    mat n A (trunc p n κ x) = trunc p n ι (A *ᵥ x) :=
  funext fun i => ((digit.trunc p n).map_mulVec A x i).symm

lemma mat_add (A B : Matrix ι κ ℤ_[p]) (x) :
    mat n (A+B) x = mat n A x + mat n B x := by
  obtain ⟨y, rfl⟩ := trunc_surjective p _ _ x
  rw [mat_trunc, mat_trunc, mat_trunc, add_mulVec, map_add]

lemma mat_mul {ι' : Type} [Fintype ι'] (A : Matrix ι κ ℤ_[p]) (B : Matrix κ ι' ℤ_[p]) (x) :
    mat n (A*B) x = mat n A (mat n B x) := by
  obtain ⟨y, rfl⟩ := trunc_surjective p _ _ x
  rw [mat_trunc, mat_trunc, mat_trunc, mulVec_mulVec]

lemma mat_one [DecidableEq κ] (x : digits p n κ) : mat n (1 : Matrix κ κ ℤ_[p]) x = x := by
  obtain ⟨y, rfl⟩ := trunc_surjective p _ _ x
  rw [mat_trunc, one_mulVec]

lemma down_mat (A : Matrix ι κ ℤ_[p]) (h : m ≤ n) (x) :
    down p ι h (mat n A x) = mat m A (down p κ h x) := by
  obtain ⟨y, rfl⟩ := trunc_surjective p _ _ x
  rw [mat_trunc, down_trunc, down_trunc, mat_trunc]

lemma up_mat (A : Matrix ι κ ℤ_[p]) (m k : ℕ) (x) :
    up p ι m k (mat m A x) = mat (m+k) A (up p κ m k x) := by
  obtain ⟨y, rfl⟩ := down_surjective p κ (Nat.le_add_right m k) x
  rw [← down_mat, up_down, up_down, map_nsmul]

open Filter Topology in
lemma locallyConstant_mat (n : ℕ) :
    IsLocallyConstant (fun A : Matrix ι κ ℤ_[p] => mat n A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro A
  have h : ∀ᶠ B in 𝓝 A, ∀ i j, digit.trunc p n (B i j) = digit.trunc p n (A i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((digit.locallyConstant_trunc p n).comp_continuous
        (continuous_id.matrix_elem i j)).eventually_eq A
  filter_upwards [h] with B he
  refine AddMonoidHom.ext fun x => ?_
  exact congrArg (· *ᵥ x)
    (show B.map (digit.trunc p n) = A.map (digit.trunc p n) from Matrix.ext he)

end digits
end OAI.NumberTheory.Langlands.BlochKato.TP
