module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Operations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-! # A coefficient-weight test

Like `EWeight` (see [the chain and summation rules](../P3/Vol/Operations.lean)), but at one fixed
damping profile. In particular the degree cost `ell n` needn't be
removable. We use the profile's subadditivity along the coefficient
paths in the same chain argument, and build systems so all the depth
propagation results continue to apply.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth

universe w w'

structure Damping where
  d : ℕ → ℝ
  zero : d 0 = 0
  subadd (m n : ℕ) : d (m+n) ≤ d m + d n

namespace Damping

def linear (c : ℝ) : Damping where
  d n := c * n
  zero := by simp
  subadd _ _ := by rw [Nat.cast_add, mul_add]

@[simp] theorem linear_d (c : ℝ) (n : ℕ) : (linear c).d n = c * n := rfl

variable (a : Damping)

theorem sum {I : Type*} (s : Finset I) (n : I → ℕ) :
    a.d (∑ i ∈ s, n i) ≤ ∑ i ∈ s, a.d (n i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [a.zero]
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (a.subadd ..).trans (add_le_add le_rfl ih)

theorem linear_majorant (n : ℕ) : a.d n ≤ a.d 1 * n := by
  simpa [mul_comm] using a.sum (Finset.range n) (fun _ => 1)

variable (C : Type*) [Category* C] [Preadditive C] [CostCat C]

abbrev sys : WSys.{w} (Formal C) Unit where
  Good {I} _ _ u _ w F := Weight (fun p : I × ℕ => |u p.1| + ell p.2)
    (fun p => w p.1 - a.d p.2) (fun p => F p.1 p.2)

variable {C} {I : Type*} {X Y : I → C}

/-- Damped coefficients weight test (abbreviation for `sys`'s `Good`). -/
abbrev Test (u w : I → ℝ) (F : ∀ i, Series (X i) (Y i)) : Prop :=
  (a.sys C).Good u (fun _ => ()) w F

variable {a} {u w : I → ℝ} {F : ∀ i, Series (X i) (Y i)}

namespace Test

theorem iff : a.Test u w F ↔ Weight (fun p : I × ℕ => |u p.1| + ell p.2)
    (fun p => w p.1 - a.d p.2) (fun p => F p.1 p.2) := .rfl

theorem weight (h : a.Test u w F) : Weight (fun p : I × ℕ => |u p.1| + ell p.2)
    (fun p => w p.1 - a.d p.2) (fun p => F p.1 p.2) := h

/-- Cross-universe. -/
theorem pull (h : a.Test u w F) {J : Type*} (e : J → I) :
    a.Test (fun j => u (e j)) (fun j => w (e j)) (fun j => F (e j)) :=
  h.weight.reindex (fun p : J × ℕ => (e p.1,p.2))

theorem of_le_slope {b : Damping} (h : a.Test u w F)
    (hb : ∀ n, b.d n ≤ a.d n) : b.Test u w F :=
  h.weight.of_le fun _ => sub_le_sub le_rfl (hb _)

theorem lower {b c : ℝ} (h : (linear c).Test u w F)
    (hbc : b ≤ c) : (linear b).Test u w F :=
  h.of_le_slope fun _ => mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg ..)

theorem of_entire (h : EWeight u w F) : a.Test u w F :=
  of_le_slope (a := linear (a.d 1)) (h (a.d 1)) a.linear_majorant

theorem const {f : ∀ i, X i ⟶ Y i} (h : Weight u w f) :
    a.Test u w (fun i => Formal.const (f i)) :=
  of_entire (.const h)

open Filter Topology in
theorem limit {J : I → Type*} {l : ∀ i, Filter (J i)} [∀ i, (l i).NeBot]
    {G : ∀ i, J i → Series (X i) (Y i)}
    (hg : a.Test (fun x : Sigma J => u x.1) (fun x => w x.1) (fun x => G x.1 x.2))
    (hf : ∀ i, Tendsto (G i) (l i) (𝓝 (F i))) :
    a.Test u w F :=
  ScaledWeight.limit (hg.weight.reindex (fun x : (i : I × ℕ) × J i.1 =>
    (⟨_,x.2⟩,x.1.2))) (fun _ => Formal.tendsto_iff.mp (hf _) _)

end Test

instance (a : Damping) : (a.sys.{w} C).Reindexes (a.sys.{w'} C) where
  reindex h e := Test.pull h e

private theorem pick {J : Type*} {v : J → ℝ} (h : a.Test u w F)
    (e : J → I) (d : J → ℕ) (hu : Poly v (fun j => u (e j)))
    (m : J → ℕ) (hm : Moderate v (fun j => m j)) (hd : ∀ j, d j ≤ m j) :
    Weight v (fun j => w (e j) - a.d (d j)) (fun j => F (e j) (d j)) := by
  have : Moderate v (fun j => d j) :=
    hm.of_le' fun j => by rw [Nat.abs_cast]; exact_mod_cast hd j
  exact (h.weight.reindex fun j => (e j, d j)).mono (hu.abs.add this.ell)

instance (a : Damping) : (a.sys.{w} C).Law where
  reindex h e := Test.pull h e
  mono h hu := (Test.weight h).mono (by growth_bound)
  relax h _ := h
  of_le_add h p hp hw := by
    refine (Test.weight h).of_le_add (p := fun i => p i.1) (by growth_bound) ?_
    intro i
    rw [sub_add_eq_add_sub]
    exact sub_le_sub (hw _) le_rfl
  glue {I} _ _ _ _ _ _ p ht hf := by
    refine ScaledWeight.cases (fun i => p i.1) ?_ ?_
    · exact (Test.weight ht).reindex
        (fun i : {i : I × ℕ // p i.1} => (⟨i.val.1,i.property⟩,i.val.2))
    · exact (Test.weight hf).reindex
        (fun i : {i : I × ℕ // ¬ p i.1} => (⟨i.val.1,i.property⟩,i.val.2))
  zero := ScaledWeight.zero
  id := Test.of_entire EWeight.id
  add h k := (Test.weight h).add (Test.weight k)
  neg h := (Test.weight h).neg
  comp {I} _ _ _ _ _ _ _ _ _ _ hf hg := by
    apply Test.iff.mpr
    simp only [Formal.comp_apply]
    let S := Σ p : I × ℕ, ↥(Finset.antidiagonal p.2)
    have e (p : S) := Finset.mem_antidiagonal.mp p.2.property
    refine ScaledWeight.finset_sum _ (by simp; growth_bound)
      (((pick hf (fun p : S => p.1.1) (fun p => p.2.val.1) (by growth_bound)
          (fun p => p.1.2) (by growth_bound) (fun p => (Nat.le_add_right ..).trans (e p).le)).comp
        (pick hg (fun p : S => p.1.1) (fun p => p.2.val.2) (by growth_bound)
          (fun p => p.1.2) (by growth_bound) (fun p => (Nat.le_add_left ..).trans (e p).le))).of_le ?_)
    intro p
    rw [sub_add_sub_comm]
    exact sub_le_sub le_rfl ((congrArg a.d (e p)).ge.trans (a.subadd ..))
  chain {I} _ n X _ w F hn h := by
    -- as EWeight.chain
    apply Test.iff.mpr
    simp only [Formal.chain_apply]
    let S := Σ p : I × ℕ, ↥(Finset.Nat.antidiagonalTuple (n p.1) p.2)
    have e (p : S) := Finset.Nat.mem_antidiagonalTuple.mp p.2.property
    refine ScaledWeight.finset_sum _
      (moderate_card_antidiagonalTuple (by growth_bound) (by growth_bound)) ?_
    refine (ScaledWeight.chain
      (Z := fun p : S => fun j => (X p.1.1 j).base)
      (F := fun p => fun j => F p.1.1 j (p.2.val j))
      (b := fun p => fun j => w p.1.1 j - a.d (p.2.val j))
      (by growth_bound) ?_).of_le ?_
    · refine pick h (fun x : Σ p : S, Fin (n p.1.1) => ⟨x.1.1.1,x.2⟩) (fun x => x.1.2.val x.2)
        (by growth_bound) (fun x => x.1.1.2) (by growth_bound) ?_
      exact fun x => (Finset.single_le_sum (f := x.1.2.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x.2)).trans (e x.1).le
    · intro p
      rw [Finset.sum_sub_distrib]
      exact sub_le_sub le_rfl ((congrArg a.d (e p)).ge.trans (a.sum ..))
  series {I} _ _ J u w _ F d fin card h := by
    obtain ⟨hs, hw⟩ := WSys.Law.series (S := weightSys C)
      (u := fun p : I × ℕ => |u p.1| + ell p.2)
      (w := fun p => w p.1 - a.d p.2) (r := fun _ => ())
      (F := fun p => fun j => F p.1 j p.2)
      (fun p => d p.1) (fun p => fin _)
      ((card.comp (fun x : (I × ℕ) × ℕ => (x.1.1,x.2))).mono (by growth_bound))
      ((((Test.weight h).reindex
        (fun x : Σ p : I × ℕ, J p.1 => (⟨x.1.1,x.2⟩,x.1.2))).mono
          (by growth_bound)).of_le (fun _ => (sub_right_comm ..).le))
    have hF (i) : Summable (F i) :=
      Formal.summable_iff.mpr fun n => hs (i,n)
    exact ⟨hF, hw.weight.congr fun _ => (Formal.tsum_apply (hF _) _).symm⟩

instance (a : Damping) (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    WSys.LawLinear 𝕜 (a.sys.{w} C) where
  smul h _ _ ha := ((Test.weight h).smul (fun i => ha i.1)).of_le
    (fun _ => by rw [← add_sub_assoc, add_comm])

instance (a : Damping) [HasTower C] [TowerCost C] : (a.sys.{w} C).Towers where
  proj X x u := Test.of_entire (WSys.Towers.proj (S := entireSys C) X x u)
  inj X x u := Test.of_entire (WSys.Towers.inj (S := entireSys C) X x u)

end Damping
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
