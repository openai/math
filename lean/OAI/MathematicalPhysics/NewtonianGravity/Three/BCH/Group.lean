module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Terms
public import Mathlib.Algebra.Lie.Nilpotent
import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Cover

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

noncomputable section

open LieModule (lowerCentralSeries)

public section

variable {k n : ℕ}

section

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- Nilpotency class is at most `k`. -/
abbrev ClassLE (L : Type*) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) : Prop :=
  lowerCentralSeries ℚ L L k = ⊥

theorem ClassLE.mono (hk : ClassLE L k) (h : k ≤ n) : ClassLE L n :=
  eq_bot_iff.mpr ((LieModule.antitone_lowerCentralSeries ℚ L L h).trans_eq hk)

theorem ClassLE.nil (hk : ClassLE L k) : LieRing.IsNilpotent L :=
  LieModule.IsNilpotent.mk L hk

theorem nest_mem (x : Fin (n + 1) → L) :
    nest (n + 1) x ∈ lowerCentralSeries ℚ L L n := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    rw [nest, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial (ih _)

theorem term_mem (xs : List L) (n : ℕ) :
    term (n + 1) xs ∈ lowerCentralSeries ℚ L L n :=
  sum_mem fun _ _ => (lowerCentralSeries ℚ L L n).smul_mem _ (nest_mem _)

theorem ClassLE.term_zero (hk : ClassLE L k) (hn : k < n) (xs : List L) :
    term n xs = 0 := by
  cases n with
  | zero => exact BCH.term_zero _
  | succ n =>
    have h := term_mem xs n
    rwa [hk.mono (Nat.le_of_lt_succ hn), LieSubmodule.mem_bot] at h

variable (L) [LieRing.IsNilpotent L]

/-- A sufficiently long truncation order. -/
def bound : ℕ := (LieModule.IsNilpotent.nilpotent ℚ L L).choose + 1

theorem bound_pos : 0 < bound L := Nat.zero_lt_succ _

theorem classLE_bound : ClassLE L (bound L) :=
  ClassLE.mono (LieModule.IsNilpotent.nilpotent ℚ L L).choose_spec (Nat.le_succ _)

end

/-! ### Relative depth

Fix a set `S` of Lie letters. `depth S k` consists of those `x` such that acting on `x` with any
`k` adjoints of letters gives zero. `Bound S k` says every letter is of depth ≤ k in this sense.
-/

section

open LieAlgebra Filter

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- Depth filtration relative to an alphabet. -/
def depth (S : Set L) : ℕ → Submodule ℚ L
  | 0 => ⊥
  | k + 1 => ⨅ a ∈ S, (depth S k).comap (ad ℚ L a)

/-- Local nilpotency bound on an alphabet. -/
@[expose] def Bound (S : Set L) (k : ℕ) : Prop := ∀ x ∈ S, x ∈ depth S k

/-- Local nilpotency hypothesis, formulated via length of nested brackets on each finite
alphabet. -/
class LocNil (L : Type*) [LieRing L] [LieAlgebra ℚ L] : Prop where
  exists_bound : ∀ S : Set L, S.Finite → ∃ k, Bound S k

variable {S : Set L} {x y : L}

theorem mem_depth_zero : x ∈ depth S 0 ↔ x = 0 := by
  rw [depth, Submodule.mem_bot]

theorem mem_depth_succ : x ∈ depth S (k + 1) ↔ ∀ a ∈ S, ⁅a, x⁆ ∈ depth S k := by
  rw [depth]
  simp only [Submodule.mem_iInf, Submodule.mem_comap, ad_apply]

theorem depth_mono (S : Set L) : Monotone (depth S) := by
  refine monotone_nat_of_le_succ fun i => ?_
  induction i with
  | zero => rw [depth]; exact bot_le
  | succ i ih =>
    intro x h
    exact mem_depth_succ.mpr fun a ha => ih (mem_depth_succ.mp h a ha)

theorem Bound.mono (hs : Bound S k) (h : k ≤ n) : Bound S n :=
  fun x hx => depth_mono _ h (hs x hx)

theorem ClassLE.toBound (hk : ClassLE L k) (S : Set L) : Bound S k := by
  suffices ∀ n m, m + n = k → ∀ x ∈ lowerCentralSeries ℚ L L m, x ∈ depth S n from
    fun x _ => this k 0 (zero_add k) x trivial
  intro n
  induction n with
  | zero =>
    rintro m rfl x hx
    rw [mem_depth_zero]
    rw [Nat.add_zero] at hk
    rwa [hk, LieSubmodule.mem_bot] at hx
  | succ n ih =>
    intro m h x hx
    refine mem_depth_succ.mpr fun a _ => ih (m + 1) (by omega) _ ?_
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hx

instance (priority := low) [LieRing.IsNilpotent L] : LocNil L where
  exists_bound S _ := ⟨_, (classLE_bound L).toBound S⟩

theorem eventually_bound [LocNil L] (hs : S.Finite) : ∀ᶠ k in atTop, Bound S k := by
  obtain ⟨k, hk⟩ := LocNil.exists_bound S hs
  exact (eventually_ge_atTop k).mono fun _ => hk.mono

/-- In brackets we can add weights. A Lie element has weight `n` if it has depth ≤ k+1-n
and acting by it reduces depths by at least n. This will let us truncate also in
calculations with non-right-nested brackets. -/
structure Weight (S : Set L) (k n : ℕ) (x : L) : Prop where
  mem : x ∈ depth S (k + 1 - n)
  act : ∀ {m y}, y ∈ depth S m → ⁅x, y⁆ ∈ depth S (m - n)

theorem Weight.eq_zero (h : Weight S k n x) (hn : k < n) : x = 0 :=
  mem_depth_zero.mp (Nat.sub_eq_zero_of_le hn ▸ h.mem)

theorem Bound.weight (hs : Bound S k) (hx : x ∈ S) : Weight S k 1 x where
  mem := hs x hx
  act := by
    rintro (_ | m) y hy
    · rw [mem_depth_zero.mp hy, lie_zero]
      exact zero_mem _
    · exact mem_depth_succ.mp hy x hx

theorem Weight.lie {m : ℕ} (hx : Weight S k n x) (hy : Weight S k m y) :
    Weight S k (n + m) ⁅x, y⁆ where
  mem := by rw [Nat.add_comm n, ← Nat.sub_sub]; exact hx.act hy.mem
  act := by
    intro i z hz
    rw [lie_lie]
    apply sub_mem
    · rw [Nat.add_comm n, ← Nat.sub_sub]; exact hx.act (hy.act hz)
    · rw [← Nat.sub_sub]; exact hy.act (hx.act hz)

theorem Weight.lie' {m : ℕ} (hx : Weight S k n x) (hy : Weight S k m y) :
    Weight S k (m + n) ⁅x, y⁆ :=
  Nat.add_comm n m ▸ hx.lie hy

theorem Bound.weight_nest (hs : Bound S k) (x : Fin (n + 1) → L) (hx : ∀ i, x i ∈ S) :
    Weight S k (n + 1) (nest (n + 1) x) := by
  induction n with
  | zero => exact hs.weight (hx 0)
  | succ n ih =>
    rw [nest]
    exact (hs.weight (hx _)).lie' (ih (Fin.tail x) (fun i => hx i.succ))

theorem Bound.term_zero (hs : Bound S k) (hn : k < n)
    {xs : List L} (hx : ∀ x ∈ xs, x ∈ S) : term n xs = 0 := by
  cases n with
  | zero => exact BCH.term_zero _
  | succ n =>
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hs.weight_nest (xs.get ∘ i) (fun _ => hx _ (List.get_mem _ _))).eq_zero hn, smul_zero]

theorem Bound.trunc_stable (hs : Bound S k) (hn : k ≤ n)
    {xs : List L} (hx : ∀ x ∈ xs, x ∈ S) : trunc n xs = trunc k xs := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [trunc_succ, hs.term_zero (Nat.lt_succ_iff.mpr hn) hx, add_zero, ih]

theorem Bound.ad_pow (hs : Bound S k) (hx : x ∈ S) (hy : y ∈ S) :
    (ad ℚ L x ^ k) y = 0 := by
  suffices ∀ n, Weight S k (n + 1) ((ad ℚ L x ^ n) y) from
    (this k).eq_zero (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact hs.weight hy
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (hs.weight hx).lie' ih

end

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

noncomputable section

open LieAlgebra Assoc

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {k : ℕ}

/-! ### Transfer with a nilpotency bound -/

namespace Cover

variable {R : Type*} [Ring R] [Algebra ℚ R]
  (C : Cover k L R) (s : Set L)

/-- Span of the relation `x ↔ put n x` for weight-n elements. -/
inductive Lift : L → R → Prop
  | base {n x} : 0 < n → Weight s k n x → Lift x (C.put n x)
  | zero : Lift 0 0
  | add {x y a b} : Lift x a → Lift y b → Lift (x + y) (a + b)
  | smul (q : ℚ) {x a} : Lift x a → Lift (q • x) (q • a)

namespace Lift

variable {C s} {x y : L} {a b : R}

theorem read (h : C.Lift s x a) : C.get 1 a = x := by
  induction h with
  | @base n x hn hw =>
    by_cases hk : n ≤ k
    · rw [C.get_put hn hk, Pi.one_apply, one_smul]
    · rw [hw.eq_zero (Nat.lt_of_not_ge hk), map_zero, map_zero]
  | zero => rw [map_zero]
  | add _ _ hx hy => rw [map_add, hx, hy]
  | smul _ _ hx => rw [map_smul, hx]

theorem neg (hx : C.Lift s x a) : C.Lift s (-x) (-a) := by simpa using hx.smul (-1)

theorem lie_base {n : ℕ} (hn : 0 < n) (hx : Weight s k n x) (hy : C.Lift s y b) :
    C.Lift s ⁅x, y⁆ ⁅C.put n x, b⁆ := by
  induction hy with
  | base hm hw => rw [lie_put]; exact .base (Nat.add_pos_left hn _) (hx.lie hw)
  | zero => rw [lie_zero, lie_zero]; exact .zero
  | add _ _ h h' => rw [lie_add, lie_add]; exact h.add h'
  | smul _ _ h => rw [lie_smul, lie_smul]; exact h.smul _

theorem lie (hx : C.Lift s x a) (hy : C.Lift s y b) : C.Lift s ⁅x, y⁆ ⁅a, b⁆ := by
  induction hx with
  | base hn hw => exact lie_base hn hw hy
  | zero => rw [zero_lie, zero_lie]; exact .zero
  | add _ _ h h' => rw [add_lie, add_lie]; exact h.add h'
  | smul _ _ h => rw [smul_lie, smul_lie]; exact h.smul _

theorem trunc_fn {n : ℕ} (x : Fin n → L) (a : Fin n → R)
    (h : ∀ i, C.Lift s (x i) (a i)) :
    C.Lift s (trunc k (List.ofFn x)) (trunc k (List.ofFn a)) :=
  trunc_rel _ zero add lie smul k h

theorem cut_ad (hx : C.Lift s x a) (hy : C.Lift s y b) (n : ℕ) :
    C.Lift s (cut n (ad ℚ L x) y) (cut n (ad ℚ R a) b) := by
  have hp (j : ℕ) : C.Lift s ((ad ℚ L x ^ j) y) ((ad ℚ R a ^ j) b) := by
    induction j with
    | zero => exact hy
    | succ j ih => rw [pow_succ', pow_succ']; exact hx.lie ih
  rw [cut_apply, cut_apply]
  induction n with
  | zero => rw [Finset.sum_range_zero, Finset.sum_range_zero]; exact .zero
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ih.add ((hp n).smul _)

end Lift

variable {s} (hs : Bound s k)
include hs

theorem lift_letter {x : L} (hx : x ∈ s) : C.Lift s x (C.put 1 x) :=
  .base Nat.zero_lt_one (hs.weight hx)

theorem lift_trunc {xs : List L} (hx : ∀ x ∈ xs, x ∈ s) :
    C.Lift s (trunc k xs) (trunc k (xs.map (C.put 1))) := by
  rw [← List.ofFn_get xs, List.map_ofFn]
  exact Lift.trunc_fn _ _ (fun i => C.lift_letter hs (hx _ (List.get_mem _ i)))

end Cover

open Cover

public theorem Bound.append {S : Set L} (hs : Bound S k) {xs ys : List L}
    (hx : ∀ x ∈ xs ++ ys, x ∈ S) :
    trunc k (xs ++ ys) = trunc k [trunc k xs, trunc k ys] := by
  obtain ⟨R, _, _, ⟨C⟩⟩ := exists_cover k L
  have h := C.lift_trunc hs hx
  have hm (zs : List L) : ∀ a ∈ zs.map (C.put 1), a ∈ space (C.put 1) 1 := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact letter_mem (C.put 1) x
  rw [List.map_append, C.wordsZero.append (hm xs) (hm ys)] at h
  have hx' := C.lift_trunc hs (xs := xs) (fun x g => hx _ (List.mem_append_left _ g))
  have hy' := C.lift_trunc hs (xs := ys) (fun x g => hx _ (List.mem_append_right _ g))
  refine h.read.symm.trans (Lift.read (C := C) (s := S) ?_)
  exact Lift.trunc_fn ![_, _] ![_, _] (fun i => by fin_cases i; exact hx'; exact hy')

public theorem Bound.conj {S : Set L} (hs : Bound S k) {x y : L}
    (hx : x ∈ S) (hy : y ∈ S) :
    trunc k [x, y, -x] = cut k (ad ℚ L x) y := by
  obtain ⟨R, _, _, ⟨C⟩⟩ := exists_cover k L
  have hx' := C.lift_letter hs hx
  have hy' := C.lift_letter hs hy
  have h : C.Lift S (trunc k [x, y, -x]) (trunc k [C.put 1 x, C.put 1 y, -C.put 1 x]) :=
    Lift.trunc_fn ![_, _, _] ![_, _, _] (fun i => by
      fin_cases i; exact hx'; exact hy'; exact hx'.neg)
  rw [C.wordsZero.conj (letter_mem _ x) (letter_mem _ y)] at h
  exact h.read.symm.trans (hx'.cut_ad hy' k).read

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

noncomputable section

open LieAlgebra Filter Finset

public section

variable {k n : ℕ}

section

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem trunc_append (hk : ClassLE L k) (xs ys : List L) :
    trunc k (xs ++ ys) = trunc k [trunc k xs, trunc k ys] :=
  (hk.toBound Set.univ).append (fun _ _ => trivial)

variable [LocNil L]

private theorem exists_full (xs : List L) : ∃ x, ∀ᶠ k in atTop, trunc k xs = x := by
  obtain ⟨k, hk⟩ := LocNil.exists_bound _ xs.finite_toSet
  exact ⟨trunc k xs, (eventually_ge_atTop k).mono fun _ hn =>
    hk.trunc_stable hn (fun _ h => h)⟩

/-- Stabilized truncation of BCH. -/
def full (xs : List L) : L := (exists_full xs).choose

theorem eventually_full (xs : List L) : ∀ᶠ k in atTop, trunc k xs = full xs :=
  (exists_full xs).choose_spec

theorem Bound.full_eq {S : Set L} (hs : Bound S k) {xs : List L}
    (hx : ∀ x ∈ xs, x ∈ S) : full xs = trunc k xs := by
  obtain ⟨_, hn, he⟩ := ((eventually_ge_atTop k).and (eventually_full xs)).exists
  exact he.symm.trans (hs.trunc_stable hn hx)

theorem full_eq (hk : ClassLE L k) (xs : List L) : full xs = trunc k xs :=
  (hk.toBound Set.univ).full_eq (fun _ _ => trivial)

theorem full_append (xs ys : List L) :
    full (xs ++ ys) = full [full xs, full ys] := by
  suffices ∀ᶠ _ : ℕ in atTop, full (xs ++ ys) = full [full xs, full ys] from this.exists.choose_spec
  filter_upwards [eventually_full (xs ++ ys), eventually_full xs, eventually_full ys,
    eventually_full [full xs, full ys], eventually_bound (xs ++ ys).finite_toSet]
    with k ha hx hy hb hs
  rw [← ha, ← hb, ← hx, ← hy]
  exact hs.append (fun _ h => h)

@[simp] theorem full_nil : full ([] : List L) = 0 := by
  obtain ⟨k, hk⟩ := (eventually_full ([] : List L)).exists
  rw [← hk, trunc_nil]

@[simp] theorem full_singleton (x : L) : full [x] = x := by
  obtain ⟨_, hk, he⟩ := ((eventually_gt_atTop 0).and (eventually_full [x])).exists
  exact he.symm.trans (trunc_singleton hk _)

theorem full_pair_of_comm {x y : L} (hc : ⁅x, y⁆ = 0) : full [x, y] = x + y := by
  obtain ⟨_, hk, he⟩ := ((eventually_gt_atTop 0).and (eventually_full [x, y])).exists
  exact he.symm.trans (trunc_pair_of_comm hk hc)

omit [LocNil L] in
theorem trunc_eq (hk : ClassLE L k) (hn : ClassLE L n) (xs : List L) :
    trunc k xs = trunc n xs := by
  have := hk.nil
  rw [← full_eq hk, full_eq hn]

end

/-! ### Group -/

/-- The BCH group in exponential coordinates. -/
@[ext] structure G (L : Type*) where
  /-- Inverse of `exp`. -/
  log : L

variable {L L' : Type*}

/-- Send Lie algebra element to BCH group. -/
@[expose] def exp (x : L) : G L := ⟨x⟩

@[simp] theorem log_exp (x : L) : (exp x).log = x := rfl

@[simp] theorem exp_log (g : G L) : exp g.log = g := rfl

theorem log_injective : Function.Injective (G.log (L := L)) := fun _ _ => G.ext

theorem exp_injective : Function.Injective (exp (L := L)) := fun _ _ => congrArg G.log

@[simp] theorem log_inj {g h : G L} : g.log = h.log ↔ g = h := log_injective.eq_iff

@[simp] theorem exp_inj {x y : L} : exp x = exp y ↔ x = y := exp_injective.eq_iff

variable [LieRing L] [LieAlgebra ℚ L]

section

variable [LocNil L]

instance : Group (G L) where
  one := exp 0
  mul g h := exp (full [g.log, h.log])
  inv g := exp (-g.log)
  mul_assoc g h j := log_injective (by
    have h₁ := full_append [g.log, h.log] [j.log]
    have h₂ := full_append [g.log] [h.log, j.log]
    rw [full_singleton] at h₁ h₂
    exact h₁.symm.trans h₂)
  one_mul g := log_injective
    ((full_pair_of_comm (zero_lie g.log)).trans (zero_add _))
  mul_one g := log_injective
    ((full_pair_of_comm (lie_zero g.log)).trans (add_zero _))
  inv_mul_cancel g := log_injective (by
    have h : ⁅-g.log, g.log⁆ = 0 := by rw [neg_lie, lie_self, neg_zero]
    exact (full_pair_of_comm h).trans (neg_add_cancel _))

@[simp] theorem log_one : (1 : G L).log = 0 := rfl

@[simp] theorem exp_zero : exp (0 : L) = 1 := rfl

@[simp] theorem log_inv (g : G L) : (g⁻¹).log = -g.log := rfl

@[simp] theorem exp_neg (x : L) : exp (-x) = (exp x)⁻¹ := rfl

theorem log_mul (hk : ClassLE L k) (g h : G L) :
    (g * h).log = trunc k [g.log, h.log] :=
  full_eq hk _

theorem exp_mul_exp (hk : ClassLE L k) (x y : L) :
    exp x * exp y = exp (trunc k [x, y]) :=
  log_injective (log_mul hk _ _)

theorem log_mul_full (g h : G L) : (g * h).log = full [g.log, h.log] := rfl

theorem log_prod_full (gs : List (G L)) : gs.prod.log = full (gs.map G.log) := by
  induction gs with
  | nil => exact full_nil.symm
  | cons g gs ih =>
    have h := full_append [g.log] (gs.map G.log)
    rw [full_singleton, ← ih] at h
    exact h.symm

theorem log_prod (hk : ClassLE L k) (gs : List (G L)) :
    gs.prod.log = trunc k (gs.map G.log) :=
  (log_prod_full gs).trans (full_eq hk _)

theorem exp_trunc (hk : ClassLE L k) (xs : List L) :
    exp (trunc k xs) = (xs.map exp).prod := by
  apply log_injective
  rw [log_prod hk, List.map_map, show G.log ∘ (exp (L := L)) = id from rfl, List.map_id, log_exp]

end

variable [LocNil L]

theorem log_mul_of_comm {g h : G L} (hc : ⁅g.log, h.log⁆ = 0) :
    (g * h).log = g.log + h.log :=
  full_pair_of_comm hc

theorem exp_add_of_comm {x y : L} (hc : ⁅x, y⁆ = 0) :
    exp (x + y) = exp x * exp y :=
  log_injective ((log_mul_of_comm (g := exp x) (h := exp y) hc).symm)

theorem commute {g h : G L} (hc : ⁅g.log, h.log⁆ = 0) : Commute g h := by
  apply log_injective
  have hc' : ⁅h.log, g.log⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
  rw [log_mul_of_comm hc, log_mul_of_comm hc', add_comm]

@[simp] theorem exp_nsmul (x : L) (n : ℕ) : exp (n • x) = exp x ^ n := by
  induction n with
  | zero => rw [zero_smul, exp_zero, pow_zero]
  | succ n ih =>
    rw [succ_nsmul, exp_add_of_comm, ih, pow_succ]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_lie, lie_self, smul_zero]

@[simp] theorem log_pow (g : G L) (n : ℕ) : (g ^ n).log = n • g.log :=
  exp_injective (exp_nsmul _ _).symm

@[simp] theorem exp_zsmul (x : L) (n : ℤ) : exp (n • x) = exp x ^ n := by
  cases n <;> simp

@[simp] theorem log_zpow (g : G L) (n : ℤ) : (g ^ n).log = n • g.log :=
  exp_injective (exp_zsmul _ _).symm

variable [LieRing L'] [LieAlgebra ℚ L'] [LocNil L']

theorem lieHom_full (f : L →ₗ⁅ℚ⁆ L') (xs : List L) :
    f (full xs) = full (xs.map f) := by
  obtain ⟨_, h₁, h₂⟩ := ((eventually_full xs).and (eventually_full (xs.map f))).exists
  rw [← h₁, ← h₂, lieHom_trunc]

/-- BCH group is functorial in Lie homomorphisms. -/
@[expose] def map (f : L →ₗ⁅ℚ⁆ L') : G L →* G L' where
  toFun g := exp (f g.log)
  map_one' := log_injective (map_zero f)
  map_mul' g h := log_injective (lieHom_full f [g.log, h.log])

@[simp] theorem log_map (f : L →ₗ⁅ℚ⁆ L') (g : G L) : (map f g).log = f g.log := rfl

@[simp] theorem map_exp (f : L →ₗ⁅ℚ⁆ L') (x : L) : map f (exp x) = exp (f x) := rfl

/-- BCH group equivalence of a Lie equivalence. -/
@[expose] def mapEquiv (f : L ≃ₗ⁅ℚ⁆ L') : G L ≃* G L' where
  toFun := map f.toLieHom
  invFun := map f.symm.toLieHom
  left_inv _ := log_injective (f.symm_apply_apply _)
  right_inv _ := log_injective (f.apply_symm_apply _)
  map_mul' := map_mul _

@[simp] theorem mapEquiv_apply (f : L ≃ₗ⁅ℚ⁆ L') (g : G L) :
    mapEquiv f g = map f g := rfl

theorem map_injective {f : L →ₗ⁅ℚ⁆ L'} (hf : Function.Injective f) :
    Function.Injective (map f) :=
  fun _ _ h => log_injective (hf (congrArg G.log h))

/-! ### Adjoint action -/

theorem eventually_ad_pow (x y : L) :
    ∀ᶠ k : ℕ in atTop, (ad ℚ L x ^ k) y = 0 := by
  filter_upwards [eventually_bound ((Set.finite_singleton y).insert x)] with _ h
  exact h.ad_pow (Set.mem_insert _ _) (by simp)

private def conj (g : G L) (x : L) : L := (g * exp x * g⁻¹).log

private theorem conj_one (x : L) : conj 1 x = x := by simp [conj]

private theorem conj_mul (g h : G L) (x : L) : conj (g * h) x = conj g (conj h x) := by
  simp only [conj, mul_inv_rev, exp_log, mul_assoc]

private theorem eventually_conj (g : G L) (x : L) :
    ∀ᶠ k in atTop, conj g x = cut k (ad ℚ L g.log) x := by
  have he : conj g x = full [g.log, x, -g.log] := by
    have h := log_prod_full [g, exp x, g⁻¹]
    rw [List.prod_cons, List.prod_cons, List.prod_singleton, ← mul_assoc] at h
    exact h
  filter_upwards [eventually_full [g.log, x, -g.log],
    eventually_bound ((Set.finite_singleton x).insert g.log)] with _ h hs
  rw [he, ← h]
  exact hs.conj (Set.mem_insert _ _) (by simp)

private theorem finConj (g : G L) : FinExp (ad ℚ L g.log) (conj g) :=
  fun x => ((eventually_ad_pow g.log x).and (eventually_conj g x)).exists

private def adj (g : G L) := (finConj g).linear

private def acoeff (x y : L) (i : ℕ) : L :=
  (i.factorial : ℚ)⁻¹ • (ad ℚ L x ^ i) y

private theorem adj_poly {x y : L} (hk : (ad ℚ L x ^ k) y = 0) (t : ℚ) :
    adj (exp (t • x)) y = ∑ i ∈ range k, t ^ i • acoeff x y i := by
  change conj _ _ = _
  have h := finConj (exp (t • x))
  rw [log_exp, map_smul] at h
  exact (h.eq (pow_zero_scaled t hk)).trans (cut_scale ..)

private theorem adj_lie (g : G L) (x y : L) :
    adj g ⁅x, y⁆ = ⁅adj g x, adj g y⁆ := by
  -- Take coefficient of t in Ad_g Ad_{exp(t x)} y = Ad_{exp(t Ad_g x)} Ad_g y.
  obtain ⟨k, hk, h1, h2⟩ := ((eventually_gt_atTop 1).and
    ((eventually_ad_pow x y).and (eventually_ad_pow (adj g x) (adj g y)))).exists
  suffices adj g (acoeff x y 1) = acoeff (adj g x) (adj g y) 1 by
    simpa [acoeff] using this
  refine interpolate (fun i => adj g (acoeff x y i)) _ (fun t => ?_) hk
  simp only [← map_smul, ← map_sum]
  rw [← adj_poly h1, ← adj_poly h2, ← map_smul]
  change conj _ (conj _ _) = conj (exp (conj _ _)) (conj _ _)
  rw [← conj_mul, ← conj_mul]
  simp only [conj, exp_log, inv_mul_cancel_right]

/-- Adjoint Lie algebra automorphism, conjugation in BCH coordinates. -/
def Ad (g : G L) : L ≃ₗ⁅ℚ⁆ L where
  __ := adj g
  map_lie' := adj_lie g _ _
  invFun := conj g⁻¹
  left_inv x := by
    change conj _ (conj _ _) = _
    rw [← conj_mul, inv_mul_cancel, conj_one]
  right_inv x := by
    change conj _ (conj _ _) = _
    rw [← conj_mul, mul_inv_cancel, conj_one]

theorem Ad_apply (g : G L) (x : L) : Ad g x = (g * exp x * g⁻¹).log := by rfl

theorem log_conj (g h : G L) : (g * h * g⁻¹).log = Ad g h.log := by rfl

theorem finExp_ad (g : G L) : FinExp (ad ℚ L g.log) (Ad g) := finConj g

@[simp] theorem Ad_one (x : L) : Ad 1 x = x := conj_one x

theorem Ad_mul (g h : G L) (x : L) : Ad (g * h) x = Ad g (Ad h x) := conj_mul g h x

theorem exp_Ad (g : G L) (x : L) : exp (Ad g x) = g * exp x * g⁻¹ := by rfl

theorem lieHom_Ad (f : L →ₗ⁅ℚ⁆ L') (g : G L) (x : L) :
    f (Ad g x) = Ad (map f g) (f x) := by
  rw [Ad_apply, ← log_map, map_mul, map_mul, map_exp, map_inv, Ad_apply]

/-! ### Cosets -/

theorem log_mul_rel (r : L → L' → Prop) (h0 : r 0 0)
    (ha : ∀ {x y x' y'}, r x x' → r y y' → r (x + y) (x' + y'))
    (hb : ∀ {x y x' y'}, r x x' → r y y' → r ⁅x, y⁆ ⁅x', y'⁆)
    (hs : ∀ (q : ℚ) {x x'}, r x x' → r (q • x) (q • x'))
    {g h : G L} {g' h' : G L'} (hg : r g.log g'.log) (hh : r h.log h'.log) :
    r (g * h).log (g' * h').log := by
  rw [log_mul_full, log_mul_full]
  obtain ⟨k, hx, hx'⟩ := ((eventually_full [g.log, h.log]).and
    (eventually_full [g'.log, h'.log])).exists
  rw [← hx, ← hx']
  exact trunc_rel r h0 ha hb hs k (x := ![g.log, h.log]) (x' := ![g'.log, h'.log])
    (fun i => by fin_cases i; exact hg; exact hh)

lemma log_mul_mem (K : LieSubalgebra ℚ L) {x y : G L} (hx : x.log ∈ K) (hy : y.log ∈ K) :
    (x * y).log ∈ K :=
  log_mul_rel (fun v (_ : L) => v ∈ K) K.zero_mem K.add_mem K.lie_mem
    (fun t => K.smul_mem t) (g' := x) (h' := y) hx hy

theorem log_mul_congr (K : LieSubalgebra ℚ L) {g h g' h' : G L}
    (hg' : g'.log ∈ K.normalizer) (hh' : h'.log ∈ K.normalizer)
    (hg : g.log - g'.log ∈ K) (hh : h.log - h'.log ∈ K) :
    (g * h).log - (g' * h').log ∈ K := by
  refine (log_mul_rel (fun x x' => x' ∈ K.normalizer ∧ x - x' ∈ K)
    (by simp) ?_ ?_ ?_ ⟨hg', hg⟩ ⟨hh', hh⟩).2
  · rintro x y x' y' ⟨hx', hx⟩ ⟨hy', hy⟩
    refine ⟨add_mem hx' hy', ?_⟩
    rw [add_sub_add_comm]
    exact add_mem hx hy
  · rintro x y x' y' ⟨hx', hx⟩ ⟨hy', hy⟩
    refine ⟨K.normalizer.lie_mem hx' hy', ?_⟩
    have hn : x ∈ K.normalizer :=
      sub_add_cancel x x' ▸ add_mem (K.le_normalizer hx) hx'
    rw [← sub_add_sub_cancel ⁅x, y⁆ ⁅x, y'⁆, ← lie_sub, ← sub_lie]
    refine add_mem ((K.mem_normalizer_iff _).mp hn _ hy) ?_
    rw [← lie_skew]
    exact neg_mem ((K.mem_normalizer_iff _).mp hy' _ hx)
  · rintro q x x' ⟨hx', hx⟩
    rw [← smul_sub]
    exact ⟨K.normalizer.smul_mem _ hx', K.smul_mem _ hx⟩

theorem log_coset (K : LieSubalgebra ℚ L) {g g' : G L} (hg : g.log ∈ K.normalizer) :
    (g' * g⁻¹).log ∈ K ↔ g'.log - g.log ∈ K := by
  constructor
  · intro h
    simpa only [inv_mul_cancel_right, one_mul] using
      log_mul_congr K (g' := 1) (g := g' * g⁻¹) (h := g) (by simp) hg (by simpa) (by simp)
  · intro h
    simpa only [mul_inv_cancel, log_one, sub_zero] using
      log_mul_congr K (h' := g⁻¹) (h := g⁻¹) hg (neg_mem hg) h (by simp)

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
