module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Chart

/-!
# Parities modulo constants

The simplicity calculation in the quintic example:
the order of 2 mod 5 is 4. Done directly in integer coordinates.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

abbrev Seq5 := Five → ℤ
abbrev Four := {i : Five // i ≠ 0}
abbrev Bits := Four → ZMod 2

namespace Binary

def level (x : Seq5) : Prop := ∀ j, 2 ∣ (x j - x 0)

def reduce : Seq5 →+ Bits where
  toFun x i := (x i : ZMod 2) - x 0
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp; abel

def expand (b : Bits) : Seq5 := fun i =>
  if h : i ≠ 0 then (b ⟨i,h⟩).val else 0

lemma reduce_expand (b : Bits) : reduce (expand b) = b := by
  funext i
  simp [reduce, expand, i.property]

lemma reduce_zero (x) : reduce x = 0 ↔ level x := by
  have h (i : Four) : reduce x i = 0 ↔ 2 ∣ x i - x 0 := by
    simp [reduce,← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro e i
    by_cases hi : i = 0
    · simp [hi]
    exact (h ⟨i,hi⟩).mp (congrFun e _)
  · exact fun e => funext fun i => (h i).mpr (e i)

lemma surjective : Function.Surjective reduce := fun b => ⟨_,reduce_expand b⟩

lemma card : Nat.card Bits = 16 := by
  have : Fintype.card Four = 4 := by decide
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,this]
  rfl

def shift (a : Five) (x : Seq5) : Seq5 := fun j => x (j-a)
def dbl (x : Seq5) : Seq5 := fun j => x (3*j)

private lemma total (x : Seq5) (i) :
    ∑ k, x k = x i + (x (i+1) + x (i-1)) + (x (i+2) + x (i-2)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) x,
    show (Finset.univ : Finset Five) = {0,1,-1,2,-2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [sub_eq_add_neg]
  abel

private lemma convolution (x : Seq5) (j) :
    2 ∣ ((∑ i, x i • shift i x) - dbl x) j := by
  let k := (3:Five)*j
  have : j = k+k := (by decide : ∀ t : Five, t = 3*t + 3*t) j
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, shift, smul_eq_mul]
  rw [total _ k]
  have kp (a) : j-(k+a)=k-a := by rw [this]; abel
  have km (a) : j-(k-a)=k+a := by rw [this]; abel
  rw [kp,km,kp,km,show j-k=k by rw [this]; abel]
  rw [show dbl x j = x k from rfl,
    mul_comm (x (k-1)), mul_comm (x (k-2))]
  have h : (x k * x k)%2 = x k%2 := by
    rw [Int.mul_emod]
    rcases show x k%2 = 0 ∨ x k%2 = 1 by omega with h|h <;> rw [h] <;> decide
  omega

def one : Seq5 := Pi.single 0 1

private lemma trace (y : Seq5) (h : ¬2 ∣ (∑ j, y j) - y 0) :
    level (y + dbl y + dbl (dbl y) + dbl (dbl (dbl y)) - one) := by
  intro j
  by_cases hj : j = 0
  · simp [hj]
  have tests : ∀ j : Five, j ≠ 0 →
      Finset.univ = {0,3*(3*(3*j)),3*(3*j),3*j,j} ∧
      0 ∉ ({3*(3*(3*j)),3*(3*j),3*j,j} : Finset Five) ∧
      3*(3*(3*j)) ∉ ({3*(3*j),3*j,j} : Finset Five) ∧
      3*(3*j) ∉ ({3*j,j} : Finset Five) ∧ 3*j ∉ ({j} : Finset Five) := by decide
  obtain ⟨a,b,c,d,e⟩ := tests j hj
  rw [a, Finset.sum_insert b, Finset.sum_insert c, Finset.sum_insert d,
    Finset.sum_insert e, Finset.sum_singleton] at h
  simp only [Pi.add_apply,Pi.sub_apply,dbl,mul_zero,one,Pi.single_eq_same,
    Pi.single_eq_of_ne hj]
  omega

lemma decompose (x : Seq5) : ∑ a, x a • shift a one = x := by
  funext i
  simp [Finset.sum_apply,shift,one,Pi.single_apply,sub_eq_zero]

/-- Simplicity in coefficient form. -/
lemma simple (B : AddSubgroup Seq5) (proper : B ≠ ⊤)
    (level_le : ∀ x, level x → x ∈ B)
    (stable : ∀ a, ∀ x ∈ B, shift a x ∈ B) :
    ∀ x ∈ B, level x := by
  have diff {x y} (hx : x ∈ B) (h : level (x-y)) : y ∈ B := by
    simpa using B.sub_mem hx (level_le _ h)
  -- Frobenius, viewed as self-convolution modulo two
  have d {x} (hx : x ∈ B) : dbl x ∈ B :=
    diff (B.sum_mem (t := Finset.univ) (fun i _ => B.zsmul_mem (stable i x hx) (x i)))
      (fun j => dvd_sub (convolution x j) (convolution x 0))
  -- Trace of a translate to pull out a coefficient
  intro x hx j
  have h (i) : 2 ∣ (∑ r, x r) - x i := by
    by_contra hn
    let y := shift (-i) x
    have hy : y ∈ B := stable _ _ hx
    have ht : ¬2 ∣ (∑ r, y r) - y 0 := by
      rw [show (∑ r, y r) = ∑ r, x r from Equiv.sum_comp (Equiv.subRight (-i)) x]
      simpa [y,shift] using hn
    have ho : one ∈ B :=
      diff (B.add_mem (B.add_mem (B.add_mem hy (d hy)) (d (d hy))) (d (d (d hy))))
        (trace y ht)
    apply proper
    refine top_unique (fun w _ => ?_)
    rw [← decompose w]
    exact B.sum_mem fun i _ => B.zsmul_mem (stable i _ ho) _
  exact (by simpa using dvd_sub (h 0) (h j))

end Binary

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
