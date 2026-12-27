module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Girth.Design
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Net.Slopes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Same

/-!
# Restriction along a path
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Girth

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {p : Nat.Primes} {k : ℕ}
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

namespace Plan

variable (P : Plan p) (N : Net (V p) X)

/-- Path restriction, as syntax. -/
def script : (k : ℕ) → (hk : k ≤ (p : ℕ)) → Term (V p)
| 0, _ => 1
| k+1, hk => script k (Nat.le_of_succ_le hk) * .wr (link k hk) (P.width k) 0

/-- Path restriction along suffix. -/
def slot (k : ℕ) (hk : k ≤ (p : ℕ)) :=
  N.eval (P.script k hk)

lemma slot_zero : P.slot N 0 (Nat.zero_le _) = 1 := by
  simp [slot, script]

lemma slot_succ (hk : k < (p : ℕ)) :
    P.slot N (k+1) hk = P.slot N k hk.le * N.wr (link k hk) (P.width k) 0 := by
  simp [slot, script]

lemma slot_single (hk : 0 < (p : ℕ)) :
    P.slot N 1 hk = N.wr (link 0 hk) (P.width 0) 0 := by
  simpa [slot_zero] using P.slot_succ N hk

lemma filtered (hk : k ≤ (p : ℕ)) : N.Raises (P.slot N k hk) total 0 :=
  N.filtered_eval _

lemma level (h : N.Graded) (hk : k ≤ (p : ℕ)) : N.Level (P.slot N k hk) total :=
  h.level_eval _

/-! ## Saturation -/

/-- A matrix that factors through all links of the suffix. -/
def Saturated (k : ℕ) (Z : LM (V p) (End X)) : Prop :=
  ∀ (j : ℕ) (hj : j < (p : ℕ)), j < k → Z * N.wr (link j hj) (P.width j) 0 = Z

private lemma extend_absorb {A : Type*} [Semigroup A] {x y z : A}
    (h : x * z = x) (k : z * y * z = z * y) :
    x * y * z = x * y := by
  rw [← h, mul_assoc x z y, mul_assoc, k]

lemma saturated (hk : k ≤ (p : ℕ)) : P.Saturated N k (P.slot N k hk) := by
  induction k with
  | zero => intro j hj h; omega
  | succ k ih =>
    have kp : k < (p : ℕ) := hk
    intro j hj h
    rw [slot_succ _ _ kp]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact extend_absorb (ih kp.le j hj h)
        (N.leaf (e := link k kp) (links_away hj kp h) ..)
    · exact absorb_left _ (N.common ..)

variable {P N}

namespace Saturated

variable {Z : LM (V p) (End X)}

lemma mono (h : P.Saturated N k Z) {l} (hl : l ≤ k) : P.Saturated N l Z :=
  fun j hj jk => h j hj (jk.trans_le hl)

lemma mul_preserves (h : P.Saturated N k Z) {M} (hm : N.Preserves M) :
    P.Saturated N k (Z*M) :=
  fun j hj jk => extend_absorb (h j hj jk) (hm.eq ..)

lemma factors (h : P.Saturated N k Z) (hk : k ≤ (p : ℕ)) :
    Z * P.slot N k hk = Z := by
  induction k with
  | zero => rw [slot_zero, mul_one]
  | succ k ih =>
    have kp : k < (p : ℕ) := hk
    rw [slot_succ _ _ kp]
    exact absorb_mul (ih (h.mono (Nat.le_succ _)) kp.le) (h k kp (Nat.lt_succ_self _))

lemma first_link (h : P.Saturated N (k+1) Z) (hk : k < (p : ℕ)) :
    Z * N.wr (link k hk) (P.width k) 0 = Z :=
  h k hk (Nat.lt_succ_self _)

lemma tail (h : P.Saturated N (k+1) Z) (hk : k ≤ (p : ℕ)) :
    Z * P.slot N k hk = Z :=
  (h.mono (Nat.le_succ _)).factors hk

/-- Triangle factorization on a path. -/
lemma endpoint (h : P.Saturated N (k+1) Z) (hk : k < (p : ℕ)) :
    Z * N.wr (long k hk) (P.length k) 0 = Z := by
  induction k with
  | zero =>
    rw [long_zero, length_zero]
    exact h.first_link hk
  | succ k ih =>
    exact absorb
      (absorb_mul (ih (h.mono (Nat.le_succ _)) (shorter hk)) (h.first_link hk))
      (N.triangle (spans hk) (P.length_succ k).ge ..)

end Saturated

variable (P N)

/-! ## Output strips -/

lemma level_after (hk : k ≤ (p : ℕ)) {i : V p} (hi : k < i.val) :
    N.Level (P.slot N k hk) (ax i) := by
  induction k with
  | zero => rw [slot_zero]; exact N.level_one
  | succ k ih =>
    have kp : k < (p : ℕ) := hk
    rw [slot_succ _ _ kp]
    exact (ih kp.le (by omega)).mul (N.spec (away kp hi) _ _)

lemma leaf_support (hk : k ≤ (p : ℕ)) {i : V p} (hi : i ≠ 0) (ik : i.val ≤ k)
    (x : Series (V p) X) :
    ∀ᶠ v in N.supp ((P.slot N k hk).act x), v i ∈ Set.Ico 0 (P.width (i.val - 1)) := by
  induction k generalizing x with
  | zero => exact (hi (Fin.ext (Nat.eq_zero_of_le_zero ik))).elim
  | succ k ih =>
    have kp : k < (p : ℕ) := hk
    rw [slot_succ _ _ kp, LM.act_mul]
    rcases lt_or_eq_of_le ik with lt|eq
    · exact ih _ (by omega) _
    · obtain rfl : i = (link k kp).i := Fin.ext eq
      apply (P.level_after N kp.le (i := (link k kp).i) (Nat.lt_succ_self k)).slab
      simp only [eq, Nat.add_sub_cancel, ← mem_slab]
      rw [N.zone, ← LM.act_mul]
      have := N.range (link k kp) (P.width k) 0
      rw [zero_add] at this
      rw [this]

/-- Restriction on the whole path. -/
def route : LM (V p) (End X) := P.slot N (highest p + 1) (highest_lt p)

lemma route_filtered : N.Raises (P.route N) total 0 :=
  P.filtered N _

lemma route_level (h : N.Graded) : N.Level (P.route N) total :=
  P.level N h _

lemma route_output (t u) :
    N.cut (P.output t u) * (N.cut (slab total t u) * P.route N) =
      N.cut (slab total t u) * P.route N := by
  apply LM.act_ext
  intro x
  simp only [LM.act_mul]
  rw [← N.zone]
  simp only [mem_output, eventually_and, eventually_all]
  refine ⟨?_, fun i hi => N.ev_cut _ (P.leaf_support N (highest_lt p) hi
    ((Nat.le_of_lt_succ i.isLt).trans (highest_add p).ge) x)⟩
  exact (N.supp_cut ..).mono (fun _ => mem_slab.mp)

/-! ## Test -/

/-- On a total window, restriction is injective on the constrained inputs. -/
def Detects (a : V p → ℝ) (t u : ℝ) : Prop :=
  ∀ x : Series (V p) X,
    (∀ᶠ v in N.supp x, v ∈ P.input a t u) →
    (N.cut (slab total t u) * P.route N).act x = 0 → x = 0

/-- Test matrix as syntax in rewrites and cuts. -/
def test (a : V p → ℝ) (t u : ℝ) : Term (V p) :=
  .cut (slab total t u) * P.script (highest p + 1) (highest_lt p) * .cut (P.input a t u)

lemma eval_test (a t u) :
    N.eval (P.test a t u) =
      (N.cut (slab total t u) * P.route N) * N.cut (P.input a t u) := by
  simp [test, route, slot]

lemma detects_iff (a t u) :
    P.Detects N a t u ↔
      LinearMap.ker (N.eval (P.test a t u)).act ≤ LinearMap.ker (N.cut (P.input a t u)).act := by
  rw [eval_test]
  constructor
  · intro h x k
    exact h _ (N.supp_cut ..) (by rw [← LM.act_mul]; exact k)
  · intro h x hx k
    have e := N.zone.mp hx
    rw [← e]
    exact h (x := x) (by rw [LinearMap.mem_ker, LM.act_mul, e, k])

/-- In a graded net it suffices to check injectivity before
passing back to a window. -/
lemma detects_graded (h : N.Graded) (a t u)
    (inj : ∀ x : Series (V p) X,
      (∀ᶠ v in N.supp x, v ∈ P.input a t u) → (P.route N).act x = 0 → x = 0) :
    P.Detects N a t u := by
  intro x hx k
  have e : (N.cut (slab total t u)).act x = x :=
    N.zone.mp (hx.mono fun _ h => h.1)
  rw [← ((P.route_level N h).cut_slab ..).eq, LM.act_mul, e] at k
  exact inj x hx k

variable {P N}

/-- Injectivity test on filtration steps modulo higher steps. -/
lemma Detects.depth {a t u} (h : P.Detects N a t u)
    {x} (hx : N.Depth x t)
    (hc : ∀ᶠ v in N.supp x, total v < u → v ∈ P.constraints a)
    (hr : N.Depth ((P.route N).act x) u) :
    N.Depth x u := by
  have test : (N.cut (high total u)ᶜ).act x = 0 := by
    apply h
    · filter_upwards [N.supp_cut .., N.ev_cut _ hx.eventually, N.ev_cut _ hc]
        with v low hv hc
      have vu : total v < u := lt_of_not_ge low
      exact ⟨mem_slab.mpr ⟨hv, vu⟩, hc vu⟩
    · rw [LM.act_mul, ← N.outside, N.cut_compl, LM.act_sub, LM.act_one, map_sub]
      have k := hr.sub (((P.route_filtered N).depth (N.depth_cut x u)).mono (by simp))
      exact k.eventually.mono (fun _ hv hs => hv.not_gt (mem_slab.mp hs).2)
  rw [N.cut_compl, LM.act_sub, LM.act_one, sub_eq_zero] at test
  exact N.depth_iff.mpr test.symm

end Plan
end Girth
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
