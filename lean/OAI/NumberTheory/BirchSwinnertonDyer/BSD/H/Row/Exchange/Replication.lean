module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Tangency
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Replication and product derivatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real Filter Set
open scoped Topology

universe u

/-- Block price data closed under products. -/
structure Bourse where
  Panel (I : Type) [Fintype I] : Type u
  price {I : Type} [Fintype I] : Panel I → (I → ℝ) → ℝ
  pair {I J : Type} [Fintype I] [Fintype J] : Panel I → Panel J → Panel (I × J)
  stack {I : Type} [Fintype I] (X : Panel I) : Stack (price X)
  factor {I J : Type} [Fintype I] [Fintype J] (X : Panel I) (Y : Panel J)
    (a : I → ℝ) {b : J → ℝ} : 0 ≤ b →
    price (pair X Y) (fun k => a k.1 * b k.2) = price X a * price Y b
  rotate {I J : Type} [Fintype I] [Fintype J] (X : Panel I) (Y : Panel J)
    (a : I × J → ℝ) :
    price (pair X Y) a = price (pair Y X) (fun k => a (k.2,k.1))
  assoc {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : Panel I) (Y : Panel J) (Z : Panel K) (a : (I × J) × K → ℝ) :
    price (pair (pair X Y) Z) a =
      price (pair X (pair Y Z)) (fun k => a ((k.1,k.2.1),k.2.2))

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private def tilt (f : (I → ℝ) → ℝ) (a : I → ℝ) (t : ℝ) :=
  f (fun i => exp (t*a i)) / f 1

private theorem small {f : (I → ℝ) → ℝ} (hf : Regular f) {a : I → ℝ} {c}
    (hc : expect f a < c) :
    ∃ t, 0 < t ∧ tilt f a t ≤ exp (c*t) := by
  have d : HasDerivAt (tilt f a) (expect f a) 0 := by
    have e : HasDerivAt (fun t => fun i => exp (t*a i)) a 0 :=
      hasDerivAt_pi.mpr fun i => by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (a i)).exp
    have df := hf.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by ext; simp)
    rw [← hf.mul] at df
    unfold tilt
    simpa [hf.pos.ne'] using df.div_const (f 1)
  have z : tilt f a 0 = 1 := by simp [tilt, show (fun _ : I => (1:ℝ)) = 1 from rfl,hf.pos.ne']
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and
    (d.tendsto_slope_zero_right.eventually (ge_mem_nhds hc))).exists
  simp only [zero_add,smul_eq_mul,inv_mul_le_iff₀ (show 0 < t from ht),z] at h
  exact ⟨t,ht,by linarith [add_one_le_exp (c*t)]⟩

namespace Bourse

variable (M : Bourse.{u})
variable {X : M.Panel I} {Y : M.Panel J} {Z : M.Panel K}

theorem fst (X : M.Panel I) (Y : M.Panel J) (a) :
    M.price (M.pair X Y) (a ∘ Prod.fst) = M.price X a * M.price Y 1 := by
  simpa [Function.comp_def] using M.factor X Y a zero_le_one

theorem snd (X : M.Panel I) (Y : M.Panel J) (a) :
    M.price (M.pair X Y) (a ∘ Prod.snd) = M.price Y a * M.price X 1 := by
  rw [M.rotate]
  exact M.fst ..

theorem joint (hX : Regular (M.price X)) (hY : Regular (M.price Y)) :
    Regular (M.price (M.pair X Y)) :=
  hX.joint hY (M.stack _) (M.fst X Y) (M.snd X Y)

private theorem tilt_add (X : M.Panel I) (Y : M.Panel J) (a b t) :
    tilt (M.price (M.pair X Y)) (fun k => a k.1 + b k.2) t =
      tilt (M.price X) a t * tilt (M.price Y) b t := by
  have e : M.price (M.pair X Y) 1 = _ := M.fst X Y 1
  simp only [tilt,mul_add,exp_add,e]
  rw [M.factor X Y (fun i => exp (t*a i)) (b:=fun j => exp (t*b j))
    (fun _ => (exp_pos _).le), div_mul_div_comm]

private def corr (X : M.Panel I) (Z : M.Panel K) (a : I → ℝ) (g : K → ℝ) :=
  expect (M.price (M.pair X Z)) (fun k => a k.1 * g k.2)

private theorem corr_add (hX : Regular (M.price X)) (hY : Regular (M.price Y))
    (hZ : Regular (M.price Z)) (a b g) :
    M.corr (M.pair X Y) Z (fun k => a k.1 + b k.2) g =
      M.corr X Z a g + M.corr Y Z b g := by
  let p : (I × J) × K → I × K := fun k => (k.1.1,k.2)
  let q : (I × J) × K → J × K := fun k => (k.1.2,k.2)
  have hx u : M.price (M.pair (M.pair X Y) Z) (u ∘ p) =
      M.price (M.pair X Z) u * M.price Y 1 := by
    let v := u ∘ Prod.swap
    rw [M.rotate]
    refine (M.assoc Z X Y (v ∘ Prod.fst)).symm.trans ?_
    rw [M.fst, M.rotate]; rfl
  have hy u : M.price (M.pair (M.pair X Y) Z) (u ∘ q) =
      M.price (M.pair Y Z) u * M.price X 1 := by
    rw [M.assoc]; exact M.snd ..
  have h := M.joint (M.joint hX hY) hZ
  unfold corr
  rw [← (M.joint hX hZ).marginal h p _ hx, ← (M.joint hY hZ).marginal h q _ hy, ← map_add]
  congr 1
  ext; exact add_mul ..

private theorem replicate (hX : Regular (M.price X)) (hZ : Regular (M.price Z))
    (a g) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (J : Type) (_ : Fintype J) (Y : M.Panel J) (S : J → ℝ),
      Regular (M.price Y) ∧
      (∀ t, tilt (M.price Y) S t = tilt (M.price X) a t ^ n) ∧
      M.corr Y Z S g = n * M.corr X Z a g := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨I,inferInstance,X,a,hX,by simp⟩
  | succ n hn ih =>
    obtain ⟨J,inst,Y,S,hY,e,k⟩ := ih
    refine ⟨_,_, M.pair Y X, fun j => S j.1 + a j.2, M.joint hY hX,
      fun t => by rw [M.tilt_add, e,pow_succ], ?_⟩
    rw [M.corr_add hY hX hZ, k]; push_cast; ring

/-- Positive-part Markov estimate (for positive t, also controls, up to a factor, the
expectation of the indicator of exceeding any slightly higher threshold). -/
private theorem markov (hY : Regular (M.price Y)) (S : J → ℝ) (t b : ℝ) :
    expect (M.price Y) (fun i => max (t*(S i - b)) 0) ≤
      exp (-t*b) * tilt (M.price Y) S t := by
  have u := hY.support (fun i => exp (t*S i))
  apply le_trans _ (mul_le_mul_of_nonneg_left u (exp_pos _).le)
  rw [← smul_eq_mul, ← map_smul]
  apply hY.mono
  intro i
  rw [Pi.smul_apply,smul_eq_mul, ← exp_add]
  exact max_le (by linarith [add_one_le_exp (-t*b+t*S i)]) (exp_pos _).le

private theorem test (hY : Regular (M.price Y)) (hZ : Regular (M.price Z))
    (S : J → ℝ) (t b : ℝ) {g : K → ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) :
    t * (M.corr Y Z S g - b * expect (M.price Z) g) ≤
      exp (-t*b) * tilt (M.price Y) S t := by
  have h := M.joint hY hZ
  apply le_trans _ (M.markov hY S t b)
  rw [← hY.marginal h _ _ (M.fst Y Z), ← hZ.marginal h _ _ (M.snd Y Z),
    ← smul_eq_mul, ← smul_eq_mul, ← map_smul, corr, ← map_sub, ← map_smul]
  apply h.mono
  rintro ⟨i,j⟩
  change t * (S i * g j - b * g j) ≤ max (t * (S i-b)) 0
  rw [← sub_mul, ← mul_assoc]
  exact (mul_le_mul (le_max_left ..) (hg' j) (hg j) (le_max_right ..)).trans_eq (mul_one _)

private theorem corr_le (hX : Regular (M.price X)) (hZ : Regular (M.price Z))
    (a : I → ℝ) {g : K → ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) :
    M.corr X Z a g ≤ expect (M.price X) a * expect (M.price Z) g := by
  apply ge_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (expect (M.price X) a)))).mul_const _)
  filter_upwards [eventually_mem_nhdsWithin] with c hc
  obtain ⟨t,ht,e⟩ := small hX hc
  suffices t * (M.corr X Z a g - c * expect (M.price Z) g) ≤ 0 from
    sub_nonpos.mp (nonpos_of_mul_nonpos_right this ht)
  apply ge_of_tendsto tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  obtain ⟨J,inst,Y,S,hY,p,k⟩ := M.replicate hX hZ a g n hn
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
  have r := M.test hY hZ S t (n*c) hg hg'
  rw [k,p] at r
  apply le_trans (le_trans (le_of_eq (by ring)) r)
  have u : 0 ≤ tilt (M.price X) a t :=
    div_nonneg (hX.stack.nonneg _) hX.pos.le
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u e _) (exp_pos _).le).trans_eq
  rw [← exp_nat_mul, ← exp_add]; ring_nf; simp

private theorem corr_eq (hX : Regular (M.price X)) (hZ : Regular (M.price Z))
    (a : I → ℝ) {g : K → ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) :
    M.corr X Z a g = expect (M.price X) a * expect (M.price Z) g := by
  apply le_antisymm (M.corr_le hX hZ a hg hg')
  have h := M.corr_le hX hZ (-a) hg hg'
  rw [corr,map_neg,neg_mul, ← neg_le_neg_iff,neg_neg, ← map_neg] at h
  simpa [corr, ← Pi.neg_def] using h

theorem partial_derivative [DecidableEq I] [DecidableEq K]
    (hX : Regular (M.price X)) (hZ : Regular (M.price Z))
    (i : I) (j : K) :
    fderiv ℝ (M.price (M.pair X Z)) 1 (Pi.single (i,j) 1) =
      fderiv ℝ (M.price X) 1 (Pi.single i 1) * fderiv ℝ (M.price Z) 1 (Pi.single j 1) := by
  have eq : (Pi.single (i,j) 1 : I × K → ℝ) =
      fun k => (Pi.single i 1 : I → ℝ) k.1 * (Pi.single j 1 : K → ℝ) k.2 := by
    ext ⟨a,b⟩
    by_cases h : b = j <;> simp [Pi.single_apply,h]
  have e := M.corr_eq hX hZ (Pi.single i 1) (g:=Pi.single j 1)
    (fun k => by simp [Pi.single_apply]; split <;> norm_num)
    (fun k => by simp [Pi.single_apply]; split <;> norm_num)
  unfold corr at e
  have one : M.price (M.pair X Z) 1 = _ := M.fst X Z 1
  rw [← (M.joint hX hZ).mul, ← hX.mul, ← hZ.mul, eq, e, one]
  ring

end Bourse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
