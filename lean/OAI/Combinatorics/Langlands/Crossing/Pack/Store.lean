module

public import OAI.Combinatorics.Langlands.Crossing.Entropy
import Mathlib.Data.Nat.Log

/-!
# A store of blocks around shifts
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing.Pack

open Finset

def size (k : ℤ) : ℕ := 2 ^ k.toNat

theorem size_pos (k : ℤ) : 0 < size k := pow_pos (by decide) _

theorem size_add {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    size (x+y) = size x * size y := by rw [size,Int.toNat_add hx hy,pow_add]; rfl

theorem size_mono : Monotone size :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (Int.toNat_le_toNat h)

theorem size_nat (n : ℕ) : size (n:ℤ) = 2^n := by simp [size]

open Real in
theorem log_size {x : ℤ} (hx : 0 ≤ x) : log (size x) = x * log 2 := by
  have e : (x.toNat:ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hx
  simp [size, log_pow, e]

structure Store (N : ℕ) where
  H : ℤ
  K : ℤ
  le : H ≤ K
  scale : ℤ
  port : ℤ → Finset World
  mid : ℤ → Finset World
  lower (a : ℤ) : |a| ≤ H → size (K+a) ≤ #(port a)
  upper (c : ℤ) : |c| ≤ H → #(mid c) ≤ size (K+4+c)
  unique {a b : ℤ} : |a| ≤ H → |b| ≤ H → ∀ x ∈ port a, x ∈ port b → a = b
  cover {a c : ℤ} : |a| ≤ H → |c| ≤ H →
    ∀ x ∈ port a, ∀ y, |(wt y:ℤ) - wt x.1 - (c-a)*scale| ≤ N → (y,x.2) ∈ mid c

end OAI.Combinatorics.Langlands.Crossing.Pack
end
end

noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing.Pack

open Finset

def withTags (s : Finset State) (t : State → Finset ℕ) : Finset World :=
  s.biUnion (fun x => {x} ×ˢ t x)

theorem mem_tags {s : Finset State} {t : State → Finset ℕ} {x : State} {n : ℕ} :
    (x,n) ∈ withTags s t ↔ x ∈ s ∧ n ∈ t x := by simp [withTags]

theorem card_tags (s : Finset State) (t : State → Finset ℕ) :
    #(withTags s t) = ∑ x ∈ s, #(t x) := by
  rw [withTags,card_biUnion]
  · simp
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro p hx hy
  exact ne ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
    (mem_singleton.mp (mem_product.mp hy).1))

structure Warehouse where
  S : ℕ
  H : ℕ
  pos : 0 < S
  one : 1 ≤ H
  bound : #(bath (4*H*S)) ≤ 2^H

namespace Warehouse

variable (w : Warehouse)

def core := bath (w.H*w.S)
def large := bath (4*w.H*w.S)

theorem sub : w.core ⊆ w.large := by
  intro x hx
  apply mem_bath.mpr
  exact (mem_bath.mp hx).trans (Nat.mul_le_mul_right _ (by omega))

def grade (x : State) : ℤ := (wt x:ℤ) / w.S
def q (x : State) := size (4*w.H - w.grade x)
def mass := ∑ x ∈ w.core, w.q x

theorem scale_pos : (0:ℤ) < w.S := by exact_mod_cast w.pos

theorem low : size (4*w.H) ≤ w.mass := by
  have h : ∅ ∈ w.core := by simp [core]
  simpa [q,grade,mass] using single_le_sum (f := w.q) (by intros; omega) h

theorem high : w.mass ≤ size (5*w.H) := by
  have lim (x) : w.q x ≤ size (4*w.H) :=
    size_mono (sub_le_self _ (Int.ediv_nonneg (by omega) w.scale_pos.le))
  calc
    _ ≤ ∑ _ ∈ w.core, size (4*w.H) := sum_le_sum (fun _ _ => lim _)
    _ = #w.core * size (4*w.H) := by simp
    _ ≤ size w.H * size (4*w.H) :=
      Nat.mul_le_mul_right _ (by rw [size_nat]; exact (card_le_card w.sub).trans w.bound)
    _ = _ := by rw [← size_add (by omega) (by omega)]; congr 1; omega

theorem large_le : ∑ x ∈ w.large, w.q x ≤ 2 * w.mass := by
  have lim (x) (hx : x ∈ w.large \ w.core) : w.q x ≤ size (3*w.H) := by
    have h := (mem_sdiff.mp hx).2
    rw [core,mem_bath] at h
    have hg : w.H ≤ w.grade x := (Int.le_ediv_iff_mul_le w.scale_pos).mpr
      (by exact_mod_cast (not_le.mp h).le)
    exact size_mono (by omega)
  rw [← sum_sdiff w.sub,two_mul]
  refine Nat.add_le_add ?_ le_rfl
  apply (sum_le_sum lim).trans
  rw [sum_const,smul_eq_mul]
  apply le_trans _ w.low
  rw [show 4*(w.H:ℤ) = w.H + 3*w.H by omega,size_add (by omega) (by omega),size_nat]
  exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans w.bound)

def k := Nat.log 2 w.mass

def tags (a : ℤ) (x : State) := size (w.H + a) * w.q x

def port (a : ℤ) :=
  withTags w.core (fun x => Ico (w.tags a x) (2 * w.tags a x))

def mid (c : ℤ) :=
  withTags w.large (fun x => range (4 * w.tags c x))

theorem ports (a : ℤ) (ha : |a| ≤ w.H) :
    size (w.H + (w.k:ℤ) + a) ≤ #(w.port a) := by
  have hm := (size_pos _).trans_le w.low
  rw [add_right_comm,size_add (by rw [abs_le] at ha; omega) (by omega),size_nat]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hm.ne'))
  rw [port,card_tags,mass,mul_sum]
  apply sum_le_sum
  intro x _
  rw [Nat.card_Ico,tags]
  omega

theorem mids (c : ℤ) (hc : |c| ≤ w.H) :
    #(w.mid c) ≤ size (w.H + (w.k:ℤ) + 4 + c) := by
  have hm : w.mass ≤ size w.k * 2 := by
    rw [size_nat,←pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  rw [abs_le] at hc
  rw [show w.H + (w.k:ℤ) + 4 + c = 4 + (w.H+c) + w.k by omega,
    size_add (by omega) (by omega),size_add (by omega) (by omega)]
  simp only [mid, card_tags, card_range, tags, ←mul_sum]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (w.large_le.trans (Nat.mul_le_mul_left _ hm))))
  rw [show size 4 = 16 from rfl]
  exact le_of_eq (by ring)

theorem unique {a b : ℤ} (ha : |a| ≤ w.H) (hb : |b| ≤ w.H) :
    ∀ x ∈ w.port a, x ∈ w.port b → a = b := by
  rintro ⟨x,n⟩ h k
  rw [port,mem_tags,mem_Ico] at h k
  have step {a b : ℤ} (ha : |a| ≤ w.H) (hab : a < b) :
      2 * w.tags a x ≤ w.tags b x := by
    rw [tags,tags,← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [show 2 = size 1 from rfl,← size_add (by omega) (by rw [abs_le] at ha; omega)]
    exact size_mono (by omega)
  rcases lt_trichotomy a b with hab|e|hba
  · have := step ha hab; omega
  · exact e
  · have := step hb hba; omega

theorem grade_le (x) (hx : x ∈ w.large) : w.grade x ≤ 4*w.H := by
  have h : (wt x : ℤ) ≤ 4*w.H*w.S := by exact_mod_cast mem_bath.mp hx
  rw [grade,← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul w.scale_pos, add_mul, one_mul]
  have := w.scale_pos; omega

theorem tags_formula (x) (hx : x ∈ w.large) {a : ℤ} (ha : - (w.H:ℤ) ≤ a) :
    w.tags a x = size (w.H + a + (4*w.H - w.grade x)) :=
  (size_add (by omega) (by have := w.grade_le x hx; omega)).symm

theorem cover {N : ℕ} (hN : N ≤ w.S)
    {a c : ℤ} (ha : |a| ≤ w.H) (hc : |c| ≤ w.H) :
    ∀ x ∈ w.port a, ∀ y,
      |(wt y:ℤ) - wt x.1 - (c-a) * w.S| ≤ N → (y,x.2) ∈ w.mid c := by
  rintro ⟨x,n⟩ hx y hy
  rw [abs_le] at ha hc hy
  dsimp only at hy
  rw [port,mem_tags,mem_Ico] at hx
  have shift : (wt y:ℤ) ≤ wt x + (c-a+1) * w.S := by rw [add_mul,one_mul]; omega
  have yle : y ∈ w.large := by
    apply mem_bath.mpr
    have hx' : (wt x:ℤ) ≤ w.H * w.S := by exact_mod_cast mem_bath.mp hx.1
    have h : (wt y:ℤ) ≤ 4*w.H*w.S := by
      calc
        _ ≤ _ := shift.trans (add_le_add hx' le_rfl)
        _ ≤ _ := by
          rw [←add_mul]
          exact mul_le_mul_of_nonneg_right (by have := w.one; omega) w.scale_pos.le
    exact_mod_cast h
  have gd : w.grade y ≤ w.grade x + (c-a+1) := by
    unfold grade; rw [← Int.add_mul_ediv_right _ _ w.scale_pos.ne']
    exact Int.ediv_le_ediv w.scale_pos shift
  have tag : w.tags a x ≤ 2 * w.tags c y := by
    rw [w.tags_formula _ (w.sub hx.1) ha.1, w.tags_formula _ yle hc.1,
      show 2 = size 1 from rfl, ← size_add (by omega) (by have := w.grade_le y yle; omega)]
    exact size_mono (by omega)
  rw [mid,mem_tags,mem_range]
  exact ⟨yle,show n < _ by omega⟩

def store {N : ℕ} (hN : N ≤ w.S) : Store N where
  H := w.H
  K := w.H + (w.k:ℤ)
  le := by omega
  scale := w.S
  port := w.port
  mid := w.mid
  lower := w.ports
  upper := w.mids
  unique := w.unique
  cover := w.cover hN

theorem k_le : w.k ≤ 5*w.H := by
  have hm := (size_pos _).trans_le w.low
  have h : w.mass ≤ 2^(5*w.H) := by rw [← size_nat]; push_cast; exact w.high
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 hm.ne').trans h)

end Warehouse

open Real

public theorem half_log : 1 / 2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

public theorem stock {N S : ℕ} (hS : 0 < S) (hN : N ≤ S) :
    ∃ s : Store N, S ≤ s.H ∧ s.K ≤ 384*(S:ℤ) := by
  have c : #(bath (4*(64*S)*S)) ≤ 2^(64*S) := by
    have sp : (0:ℝ) < S := by positivity
    have h : (#(bath (4*(64*S)*S)):ℝ) ≤ 2^(64*S) := by
      apply (crude _ (by positivity : (0:ℝ) < 1/(16*S))).trans
      rw [← exp_log (by positivity : (0:ℝ) < 2^(64*S)),log_pow,exp_le_exp]
      push_cast
      apply le_trans _ (mul_le_mul_of_nonneg_left half_log (by positivity))
      apply le_of_eq
      field_simp
      ring
    exact_mod_cast h
  let w : Warehouse := ⟨S,64*S,hS,by omega,c⟩
  refine ⟨w.store hN,?_,?_⟩
  · change (S:ℤ) ≤ ((64*S : ℕ):ℤ)
    omega
  · have h : w.k ≤ 5*(64*S) := w.k_le
    change ((64*S : ℕ):ℤ) + w.k ≤ _
    omega

end OAI.Combinatorics.Langlands.Crossing.Pack
