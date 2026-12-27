module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Outside
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FiberJets.FiberJets
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Interpolation

/-!
# Reduced expansions, or echoes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special

open Grid PowerSeries
open scoped Classical

variable {v : AbsPlace} (A : Air v) {P : Pencil} {n m : ℕ} {s t : P.USec}

/-- A system of local expansions. -/
structure Branch (v : AbsPlace) (P : Pencil) where
  exp (n : ℕ) : P.USec →ₗ[Qbar] Qbar⟦X⟧
  mul (n m : ℕ) (s t : P.USec) : exp (n+m) (s*t) = exp n s * exp m t
  integral {n : ℕ} {s : P.USec} (h : P.At n s) (hw : P.WholeAt v s) (i) :
    v.abs (coeff i (exp n s)) ≤ 1

namespace Air

/-- Reduction of a section in the integral basis. -/
def shade (n : ℕ) (s : P.USec) : P.HMon n → A.k := A.bar (row P n s)

lemma row_int (hw : P.WholeAt v s) (n : ℕ) : Int v (row P n s) := fun _ ↦ hw _

lemma shade_add (hs : P.WholeAt v s) (ht : P.WholeAt v t) (n : ℕ) :
    A.shade n (s+t) = A.shade n s + A.shade n t := by
  rw [shade, map_add, A.bar_add (row_int hs _) (row_int ht _)]
  rfl

lemma whole_assemble {x : P.HMon n → Qbar} (hx : Int v x) :
    P.WholeAt v (assemble P n x) := by
  intro i
  by_cases he : (assemble P n x).uni i = 0
  · simp [he]
  have hi := At.ws (pure_assemble x) he
  rw [← row_assemble x] at hx; exact hx ⟨i, hi⟩

lemma shade_ne (hs : P.Primitive v n s) : A.shade n s ≠ 0 := by
  obtain ⟨i,hi⟩ := hs.coeff
  have ne : s.uni i ≠ 0 := by intro h; simp [h] at hi
  exact fun he ↦ (A.unit (hs.wholeAt i)).mpr hi
    (congrFun he ⟨i, At.ws hs.pure ne⟩)

lemma primitive (hs : P.At n s) (hw : P.WholeAt v s) (ne : A.shade n s ≠ 0) :
    P.Primitive v n s := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact primitive_of_coeff hs hw i.val ((A.unit (hw _)).mp hi)

lemma lift (z : P.HMon n → A.k) :
    ∃ s : P.USec, P.At n s ∧ P.WholeAt v s ∧ A.shade n s = z := by
  obtain ⟨x,hx,rfl⟩ := A.bar_onto z
  exact ⟨_, pure_assemble x, whole_assemble hx, by rw [shade, row_assemble]⟩

/-- Product formed using any lifts; identified later by any faithful echo. -/
def times (z : P.HMon n → A.k) (w : P.HMon m → A.k) : P.HMon (n+m) → A.k :=
  A.shade _ ((A.lift z).choose * (A.lift w).choose)

variable (B : Branch v P)

def echo (n : ℕ) : (P.HMon n → A.k) →ₗ[A.k] A.k⟦X⟧ :=
  Fintype.linearCombination A.k fun i ↦ A.series (B.exp n (P.uMon i.val))

lemma echo_shade (hs : P.At n s) (hw : P.WholeAt v s) :
    A.echo B n (A.shade n s) = A.series (B.exp n s) := by
  ext j
  rw [echo, Fintype.linearCombination_apply, map_sum, A.cf]
  have eq := congrArg (fun x ↦ coeff j (B.exp n x)) hs.sum
  rw [← eq, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, A.cf]
  have hi (i : P.HMon n) := B.integral (uMon_pure i) (P.whole_uMon v _) j
  rw [A.sum _ _ (fun i ↦ ok_mul (hw _) (hi i))]
  exact Finset.sum_congr rfl (fun i _ ↦ (A.mul (hw _) (hi i)).symm)

lemma echo_mul (hs : P.At n s) (ws : P.WholeAt v s)
    (ht : P.At m t) (wt : P.WholeAt v t) :
    A.echo B (n+m) (A.shade _ (s*t)) =
      A.echo B n (A.shade n s) * A.echo B m (A.shade m t) := by
  rw [A.echo_shade B (hs.times ht) (ws.mul A.nonarch wt), A.echo_shade B hs ws,
    A.echo_shade B ht wt, B.mul, A.series_mul (B.integral hs ws) (B.integral ht wt)]

lemma echo_times (z : P.HMon n → A.k) (w : P.HMon m → A.k) :
    A.echo B (n+m) (A.times z w) = A.echo B n z * A.echo B m w := by
  obtain ⟨hz,wz,ez⟩ := (A.lift z).choose_spec
  obtain ⟨hw,ww,ew⟩ := (A.lift w).choose_spec
  rw [times, A.echo_mul B hz wz hw ww, ez, ew]

lemma prod_of_inj (faith : ∀ n, Function.Injective (A.echo B n)) : P.ProdLaw v := by
  intro n m s t hs ht
  apply A.primitive (At.times hs.pure ht.pure) (hs.wholeAt.mul A.nonarch ht.wholeAt)
  rw [← (faith _).ne_iff, A.echo_mul B hs.pure hs.wholeAt ht.pure ht.wholeAt, map_zero]
  exact mul_ne_zero ((map_ne_zero_iff _ (faith _)).mpr (A.shade_ne hs))
    ((map_ne_zero_iff _ (faith _)).mpr (A.shade_ne ht))

end Air

/-- The original Taylor expansions, at a place where their matrices are integral. -/
def raw (x : P.Point) (base : ∀ i j, v.abs (coeff j (P.term x i)) ≤ 1)
    (h : ¬ v.IsArch) : Branch v P where
  exp _ := (P.uExpansion x).toLinearMap
  mul _ _ _ _ := map_mul (P.uExpansion x) _ _
  integral {n s} hs hw j := by
    obtain ⟨B⟩ := Air.exists_of h
    change v.abs (coeff j (P.uExpansion x s)) ≤ 1
    rw [← hs.sum, map_sum, map_sum]
    refine B.ok_sum _ _ fun i ↦ ?_
    rw [map_smul, P.uExpansion_uMon, map_smul]
    exact Air.ok_mul (hw _) (base _ _)

/-!
Multiplying by X and Y (the pencil sections) is just shifting the two indices.
If the raw echo has nonzero kernel at some degree, these shifts make the kernel
grow with slope at least 1. Here's one proof: multiply kernel by Y, injectively;
additionally, take an element with highest X-index and multiply by X. No
description of multiplication in reduced coordinates needed.
-/

namespace LiftIndex

private def step (P : Pencil) (n a b : ℕ) (h : a+b=1) :
    P.HMon n ↪ P.HMon (n+1) where
  toFun i := ⟨i.1.shift a b, by rw [P.weight_shift, i.2, add_assoc, h]⟩
  inj' := fun _ _ he ↦
    Subtype.ext (PencilMon.shift_injective _ _ (congrArg Subtype.val he))

variable (x : P.Point) (base : ∀ i j, v.abs (coeff j (P.term x i)) ≤ 1)

private def shift (P : Pencil) (n a b : ℕ) (h : a+b=1) :
    (P.HMon n → A.k) →ₗ[A.k] (P.HMon (n+1) → A.k) where
  toFun z := Function.extend (step P n a b h) z 0
  map_add' z w := by
    ext i; simp only [Pi.add_apply, Function.extend]
    split <;> simp
  map_smul' c z := by
    ext i; simp only [Pi.smul_apply, Function.extend]
    split <;> simp

private lemma shift_apply (a b : ℕ) (h : a+b=1) (z : P.HMon n → A.k) (i) :
    shift A P n a b h z (step P n a b h i) = z i :=
  (step P n a b h).injective.extend_apply z 0 i

private lemma shift_off (a b : ℕ) (h : a+b=1) (z : P.HMon n → A.k) (j)
    (hj : j ∉ Set.range (step P n a b h)) : shift A P n a b h z j = 0 :=
  Function.extend_apply' z (0 : P.HMon (n+1) → A.k) j hj

private def K (n : ℕ) := (A.echo (raw x base A.nonarch) n).ker

private lemma echo (z : P.HMon n → A.k) :
    A.echo (raw x base A.nonarch) n z = ∑ i, z i • A.series (P.term x i.val) := by
  simp only [Air.echo, Fintype.linearCombination_apply, raw, AlgHom.toLinearMap_apply,
    P.uExpansion_uMon]

private lemma kernel (a b : ℕ) (h : a+b=1) :
    (K A x base n).map (shift A P n a b h) ≤ K A x base (n+1) := by
  rintro _ ⟨z,hz,rfl⟩
  let t := P.mOne.shift a b
  change z ∈ K A x base n at hz
  rw [K, LinearMap.mem_ker] at hz ⊢
  suffices A.echo (raw x base A.nonarch) n z * A.series (P.term x t) =
      A.echo (raw x base A.nonarch) (n+1) (shift A P n a b h z) by
    rw [← this, hz, zero_mul]
  rw [echo, echo, Finset.sum_mul]
  refine Fintype.sum_of_injective _ (step P n a b h).injective _ _ ?_ ?_
  · intro j hj
    rw [shift_off A a b h z j hj, zero_smul]
  · intro i
    rw [shift_apply, smul_mul_assoc, ← A.series_mul (base _) (base t)]
    have he : P.term x (step P n a b h i).val = P.term x i.val * P.term x t := by
      change P.term x (i.1.shift a b) = _
      rw [P.term_shift, P.term_shift, P.term_mOne, one_mul, mul_assoc]
    rw [he]

open Module

private lemma step_dim (n : ℕ) (h : 0 < finrank A.k (K A x base n)) :
    finrank A.k (K A x base n) < finrank A.k (K A x base (n+1)) := by
  let s := Finset.univ.filter (fun i : P.HMon n ↦ ∃ z ∈ K A x base n, z i ≠ 0)
  have mem (i : P.HMon n) : i ∈ s ↔ ∃ z ∈ K A x base n, z i ≠ 0 := by simp [s]
  obtain ⟨i,hi,hi'⟩ := s.exists_max_image (fun i ↦ i.1.x) (by
    obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.finrank_eq_zero.mpr h.ne')
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,(mem i).mpr ⟨z,hz,hi⟩⟩)
  have inj : Function.Injective (shift A P n 0 1 rfl) := by
    intro z w he
    ext i
    rw [← shift_apply A 0 1 rfl z i, he, shift_apply]
  rw [(Submodule.equivMapOfInjective _ inj (K A x base n)).finrank_eq]
  refine Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (kernel A x base 0 1 rfl) ?_)
  intro le
  obtain ⟨z,hz,ne⟩ := (mem i).mp hi
  have : shift A P n 1 0 rfl z ∈ K A x base (n+1) :=
    kernel A x base 1 0 rfl ⟨z,hz,rfl⟩
  obtain ⟨w,hw,e⟩ := le this
  rw [← shift_apply A 1 0 rfl z i, ← e] at ne
  obtain ⟨j,hj⟩ : step P n 1 0 rfl i ∈ Set.range (step P n 0 1 rfl) :=
    by_contra fun hh ↦ ne (shift_off A _ _ _ w _ hh)
  rw [← hj, shift_apply] at ne
  have he : j.1.x = i.1.x + 1 := congrArg (fun u ↦ u.1.x) hj
  exact (hi' j ((mem j).mpr ⟨w,hw,ne⟩)).not_gt (Nat.lt_of_succ_le he.ge)

lemma grows (h : ¬ Function.Injective (A.echo (raw x base A.nonarch) n)) (m) :
    m ≤ finrank A.k (A.echo (raw x base A.nonarch) m).ker + n := by
  by_cases hm : m < n
  · omega
  push Not at hm
  suffices m < finrank A.k (K A x base m) + n by exact this.le
  induction m, hm using Nat.le_induction with
  | base =>
    rw [← LinearMap.ker_eq_bot] at h
    have : 0 < finrank A.k (K A x base n) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp h)
    omega
  | succ m hm ih =>
    have := step_dim A x base m (by omega)
    omega

end LiftIndex

/-! ### Bootstrapping the raw echoes  -/

namespace Boot

open Module Filter

private lemma many (B : Branch v P) (d r : ℕ)
    (seed : ∀ j ≤ r, ∃ z, (A.echo B d z).order = j)
    (k : ℕ) (hk : 1 ≤ k) :
    k*r + 1 ≤ finrank A.k (A.echo B (k*d)).range := by
  have aux : ∀ j ≤ k*r, ∃ z, (A.echo B (k*d) z).order = j := by
    induction k, hk using Nat.le_induction with
    | base => rw [one_mul, one_mul]; exact seed
    | succ k hk ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      intro j hj
      obtain ⟨z,hz⟩ := ih (j - min j r) (by omega)
      obtain ⟨w,hw⟩ := seed _ (min_le_right j r)
      exact ⟨A.times z w, by rw [A.echo_times, order_mul, hz, hw,
        ← Nat.cast_add, Nat.sub_add_cancel (min_le_left ..)]⟩
  rw [← Finset.card_range (k*r+1)]
  apply FiberJets.many_orders (A.echo B (k*d)).range.subtype
  intro j hj
  obtain ⟨z,hz⟩ := aux j (Finset.mem_range_succ_iff.mp hj)
  exact ⟨⟨_,z,rfl⟩, hz⟩

variable (x : P.Point) (base : ∀ i j, v.abs (coeff j (P.term x i)) ≤ 1)

private lemma faith {d r : ℕ} (slope : d*P.deg < r + d)
    (seed : ∀ j ≤ r, ∃ z, (A.echo (raw x base A.nonarch) d z).order = j)
    (n : ℕ) :
    Function.Injective (A.echo (raw x base A.nonarch) n) := by
  by_contra hn
  let k := P.deg + n + 1
  have lo := LiftIndex.grows A x base hn (k*d)
  have hi := many A _ d r seed k (by unfold k; omega)
  have eq := (A.echo (raw x base A.nonarch) (k*d)).finrank_range_add_finrank_ker
  rw [finrank_pi] at eq
  have size := P.card_hMon_upper (k*d)
  rw [add_mul (k*d) 1, mul_assoc k, one_mul] at size
  have := Nat.mul_le_mul_left k slope
  rw [Nat.mul_succ, Nat.mul_add] at this
  unfold k at *
  omega

/-- Echo of a fixed characteristic-zero order. -/
lemma order_outside {j : ℕ} (hs : P.At n s)
    (he : (P.uExpansion x s).order = j) :
    ∀ᶠ v in outside, ∀ (A : Air v) (base : ∀ i l, v.abs (coeff l (P.term x i)) ≤ 1),
      (A.echo (raw x base A.nonarch) n (A.shade n s)).order = j := by
  rw [order_eq_nat] at he
  filter_upwards [outside.whole s, outside.abs_eq he.1] with v ws h A base
  rw [A.echo_shade _ hs ws]
  change (A.series (P.uExpansion x s)).order = _
  rw [order_eq_nat, A.cf]
  exact ⟨(A.unit h.le).mpr h, fun i hi ↦ by rw [A.cf, he.2 i hi, A.zero]⟩

lemma orders_outside (full : P.IsFull) {d j : ℕ} (hd : j+1+P.jetCost ≤ d*P.deg) :
    ∀ᶠ v in outside, ∀ (A : Air v) (base : ∀ i l, v.abs (coeff l (P.term x i)) ≤ 1),
      ∃ z, (A.echo (raw x base A.nonarch) d z).order = j := by
  obtain ⟨s,hs,e⟩ := full.interpolate d (Finsupp.single x (j+1))
    (by rw [Finsupp.sum_single_index rfl]; exact hd) (fun _ i ↦ if i = j then 1 else 0)
  have jet (i) (hi : i ≤ j) : coeff i (P.uExpansion x s) = (if i = j then 1 else 0) :=
    e x i (by simpa using Nat.lt_succ_of_le hi)
  have he : (P.uExpansion x s).order = j :=
    order_eq_nat.mpr ⟨by simp [jet _ le_rfl], fun i hi ↦ by rw [jet i hi.le, _root_.ite_eq_right hi.ne]⟩
  filter_upwards [order_outside x hs he] with v h A base
  exact ⟨_,h A base⟩

theorem power [P.IsArith] (full : P.IsFull) :
    ∀ᶠ v in outside, P.ProdLaw v := by
  obtain ⟨x⟩ := (inferInstance : Nonempty P.Point)
  obtain ⟨p,-,-,bound⟩ := P.exists_term_bound x
  let d := P.jetCost + 2
  let r := d * P.deg - (P.jetCost + 1)
  have lo : P.jetCost + 1 ≤ d * P.deg :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ P.deg_pos)
  have hr := Nat.sub_add_cancel lo
  change r + _ = _ at hr
  filter_upwards [outside.pole p, outside.nonarch,
    (Set.finite_Iic r).eventually_all.mpr (fun j (hj : j ≤ r) ↦
      orders_outside x full (d := d) (j := j) (by omega))] with v off na h
  have base : ∀ i j, v.abs (coeff j (P.term x i)) ≤ 1 :=
    fun i j ↦ by simpa [off] using bound v i j
  obtain ⟨A⟩ := Air.exists_of na
  exact A.prod_of_inj _ (faith A x base (d := d) (r := r) (by omega)
    (fun j hj ↦ h j hj A base))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Boot
