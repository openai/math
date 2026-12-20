module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Horn
public import OAI.NumberTheory.RankCircuits.Leaf.Descent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

section
structure ForkStd (d : ℕ) where
  k : ℕ
  j : ℕ
  le : k ≤ d
  lt : j < 2^k

theorem ForkStd.model (d : ℕ) :
    Finite (ForkStd d) ∧ Nat.card (ForkStd d) ≤ (d+1)*2^d := by
  let f : ForkStd d → Fin (d+1) × Fin (2^d) := fun a =>
    (⟨a.k, Nat.lt_succ_of_le a.le⟩,
      ⟨a.j, a.lt.trans_le (Nat.pow_le_pow_right (by decide) a.le)⟩)
  have h : Function.Injective f := by rintro ⟨⟩ ⟨⟩; simp [f]
  exact ⟨Finite.of_injective _ h,by simpa using Nat.card_le_card_of_injective f h⟩

end

@[internal] def Forks (d : ℕˢ) : Obj := ★(ForkStd d)

abbrev Fork (d : ℕˢ) := (Forks d).El

variable {d : ℕˢ}

namespace Fork

@[internal] def k (u : Fork d) : ℕˢ := ★(u.k)
@[internal] def j (u : Fork d) : ℕˢ := ★(u.j)
@[internal] def pack (d k j : ℕˢ) : Fork d :=
  ★(if h : k ≤ d ∧ j < 2^k then ⟨k,j,h.1,h.2⟩ else ⟨0,0,by simp,by simp⟩)
instance : Nonempty (Fork d) := ⟨pack d 0 0⟩
instance : HFinite (Forks d) := by
  constructor; standardize; exact (ForkStd.model _).1

variable (u : Fork d)

theorem le : u.k ≤ d := by standardize; exact u.le
theorem lt : u.j < 2^u.k := by standardize; exact u.lt

@[internal] def left := pack d (u.k+1) u.j
@[internal] def right := pack d (u.k+1) (u.j+2^u.k)

theorem proj {k j : ℕˢ} (a : k ≤ d) (b : j < 2^k) :
    (pack d k j).k = k ∧ (pack d k j).j = j := by
  standardize with a b; norm_num at b; simp [a,b]

@[simp] theorem eta : pack d u.k u.j = u := by
  standardize; simp [u.lt,u.le]

theorem coords (h : u.k < d) :
    u.left.k = u.k+1 ∧ u.right.k = u.k+1 ∧
    u.left.j = u.j ∧ u.right.j = u.j + 2^u.k := by
  obtain ⟨a,b,c⟩ : u.k+1 ≤ d ∧ u.j < 2^(u.k+1) ∧ u.j+2^u.k < 2^(u.k+1) := by
    standardize with h; norm_num [pow_succ]; have := u.lt; omega
  exact ⟨(proj a b).1,(proj a c).1,(proj a b).2,(proj a c).2⟩

end Fork

theorem forks_card (d : ℕˢ) :
    (hcard (Forks d) : ℝˢ) ≤ (d+1)*2^d := by
  standardize; norm_num; exact_mod_cast (ForkStd.model d).2

theorem cube_budget (a : d ≤ full) :
    (d : ℝˢ) ≤ full ∧ (2 : ℝˢ)^d ≤ Q 1200000 := by
  rw [show Q 1200000 = (2 : ℝˢ)^full by unfold Q QN full; standardize; norm_num]
  standardize with a; norm_num [a]; exact pow_le_pow_right₀ (by norm_num) a

theorem cube_mod (a : d ≤ full) : topS.Mod d := by trop [(cube_budget a).1]

theorem forks_small (a : d ≤ full) : topS.Small (Forks d) := by
  refine ⟨inferInstance,?_⟩
  trop [cube_budget a,forks_card d]

theorem forks_test (a : d ≤ full) : Testable (Forks d) := by
  have := forks_small a; infer_instance

theorem both_lt {k j : ℕˢ} (h : j < 2^k) :
    j < 2^(k+1) ∧ j+2^k < 2^(k+1) := by standardize with h; rw [pow_succ]; norm_num at *; omega

theorem base_lt : (0 : ℕˢ) < 2^(0 : ℕˢ) := by standardize; simp
