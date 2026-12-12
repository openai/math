import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
Switching two strands merges or splits permutation orbits. In the orbit label basis, the saddle
operators commute around each square and intertwine the dot operators.
-/

/-! ## Surgery on orbits -/

namespace OAI.Geometry.Skein.Khovanov

open Equiv Equiv.Perm Function
noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]

abbrev Orbit (p : Perm G) := Quotient (SameCycle.setoid p)

instance (p : Perm G) : Fintype (Orbit p) := Fintype.ofFinite _

instance (p : Perm G) : DecidableEq (Orbit p) := Classical.decEq _

def orbit (p : Perm G) := Quotient.mk (SameCycle.setoid p)

omit [DecidableEq G] [Fintype G] in
lemma on_cycle (p : Perm G) (u v : G) : orbit p u = orbit p v ↔ SameCycle p u v :=
  Quotient.eq (r := SameCycle.setoid p)

omit [DecidableEq G] [Fintype G] in
lemma orbit_surjective (p : Perm G) : Surjective (orbit p) := Quotient.exists_rep

variable {p q : Perm G} {u v x y : G}

omit [DecidableEq G] in
private lemma agrees {I : Type*} (f : G→I) (a : ∀ x, f (p x) = f x) (e : orbit p x = orbit p y) :
    f x = f y := by
  obtain ⟨n, _, rfl⟩ := SameCycle.exists_pow_eq' ((on_cycle p x y).1 e)

  suffices d : ∀ n : ℕ, f ((p^n) x) = f x from (d n).symm
  intro n; induction n with | zero => simp | succ n ih => simp only [pow_succ', Perm.mul_apply, a, ih]

omit [DecidableEq G] [Fintype G] in
omit [Fintype G] in
@[simp] lemma orbit_next (p : Perm G) (x : G) : orbit p (p x) = orbit p x :=
  (on_cycle ..).2 (.apply_left .rfl)

structure OrbitSurgery (p q : Perm G) (u v : G) : Prop where
  ne : u ≠ v
  swap_mul : Equiv.swap u v * p = q

namespace OrbitSurgery
variable (t : OrbitSurgery p q u v)
include t
omit [Fintype G] in
lemma swap_mul_reverse : Equiv.swap u v * q = p := by
  rw [← t.swap_mul, ← mul_assoc, swap_mul_self, one_mul]

omit [Fintype G] in
lemma symm : OrbitSurgery q p u v := ⟨t.ne, t.swap_mul_reverse⟩

omit t [DecidableEq G] [Fintype G] in
private lemma outside {p : Perm G} (u v : G) (n : ℕ) (h : ∀ s : ℕ, s < n → (p^s) u ≠ v)
    (r : (p^n) u = u) (i : 0 < n) : ∀ s : ℕ, (p^s) u ≠ v := by
  intro s; induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases e : s < n; exact h s e
    have o := ih (s-n) (by omega)
    change (p^s) u ≠ v
    have d : (p^s) u = (p^(s-n)) u := by
      calc
        _ = (p^(s-n+n)) u := by rw [Nat.sub_add_cancel]; omega
        _ = _ := by simp only [pow_add,mul_apply,r]
    rwa [d]

lemma sameOrbit_iff_not : orbit p u = orbit p v ↔ orbit q u ≠ orbit q v := by
  have H : ∃ n : ℕ, 0 < n ∧ ((p^n) u = u ∨ (p^n) u = v) := ⟨orderOf p, orderOf_pos p, by simp⟩
  let n := Nat.find H; have a := Nat.find_spec H; change 0 < n ∧ ((p^n) u = u ∨ (p^n) u = v) at a
  have k (m) (h : m < n) (w : 0 < m) : (p^m) u ≠ u ∧ (p^m) u ≠ v :=
    not_or.mp fun d => Nat.find_min H h ⟨w, d⟩
  have same (m) : m < n → (q^m) u = (p^m) u := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro h; rw [pow_succ', mul_apply, ih (by omega)]

      rw [← t.swap_mul, Perm.mul_apply, show p ((p^m) u) =
          (p^(m+1)) u by rw [pow_succ', Perm.mul_apply]]
      exact swap_apply_of_ne_of_ne (k _ h (by omega)).1 (k _ h (by omega)).2
  have w : (q^n) u = Equiv.swap u v ((p^n) u) := by
    have d : n=n-1+1 := by omega
    have T (p : Perm G) : (p^n) u = p ((p^(n-1)) u) :=
      (show (p^n) u = (p^(n-1+1)) u from congrArg (fun i : ℕ => (p^i) u) d).trans
        (by rw [pow_succ' p (n-1), Perm.mul_apply])
    rw [T, T, same (n-1) (by omega)]
    rw [← t.swap_mul, Perm.mul_apply]
  have unused_v (s) (h : s < n) : (p^s) u ≠ v := by
    by_cases d : s = 0; subst s; simpa using t.ne
    exact (k s h (by omega)).2
  unfold Ne; rw [on_cycle, on_cycle]
  rcases a.2 with r|r
  · rw [r, swap_apply_left] at w
    exact iff_of_false (fun y => by obtain ⟨s, _, m⟩ := y.exists_pow_eq'; exact outside u v n unused_v r a.1 s m)
      (fun u' => u' ((show (q^n) u = v from w) ▸ SameCycle.rfl.pow_right))
  rw [r, swap_apply_right] at w
  exact iff_of_true ((r ▸ SameCycle.rfl.pow_right))
    (fun h => by obtain ⟨s, _, m⟩ := h.exists_pow_eq'; exact outside u v n (fun s h => (same s h) ▸ unused_v s h) w a.1 s m)

lemma merging (m : orbit q u = orbit q v) (e : orbit p x = orbit p y) : orbit q x = orbit q y := by
  apply agrees _ _ e; intro z; rw [← t.swap_mul_reverse]; simp only [Perm.mul_apply]
  by_cases a : q z = u; rw [a, swap_apply_left, ← m]; rw [← a, orbit_next]
  by_cases b : q z = v; rw [b, swap_apply_right, m, ← b, orbit_next]; rw [swap_apply_of_ne_of_ne a b, orbit_next]

lemma cover {F : Type*} (c : Orbit p→ F) (e : c (orbit p u) = c (orbit p v))
    (h : orbit q x = orbit q y) :
    c (orbit p x) = c (orbit p y) := by
  apply agrees (fun x => c (orbit p x)) _ h; intro z; rw [← t.swap_mul, Perm.mul_apply]
  by_cases a : p z = u; rw [a, swap_apply_left, ← e, ← a, orbit_next]
  by_cases b : p z = v; rw [b, swap_apply_right, e, ← b, orbit_next]; rw [swap_apply_of_ne_of_ne a b, orbit_next]

end OrbitSurgery

/-- The merge orientation. Use also for splits by reversing. -/
structure OrbitMerge (p q : Perm G) (u v : G) : Prop extends OrbitSurgery p q u v where
  merged_orbits : orbit q u = orbit q v

namespace OrbitMerge
variable (w : OrbitMerge p q u v)

def orbitMap : Orbit p → Orbit q :=
  Quotient.lift (orbit q) (fun _x _y e => w.merging w.merged_orbits ((on_cycle ..).2 e))

@[simp] lemma orbitMap_orbit (x : G) : w.orbitMap (orbit p x) = orbit q x := rfl
include w
lemma orbits_ne : orbit p u ≠ orbit p v := fun h => (w.sameOrbit_iff_not.mp h) w.merged_orbits

lemma orbitMap_surjective : Surjective w.orbitMap := by
  intro x; obtain ⟨x, rfl⟩ := orbit_surjective q x; exact ⟨orbit p x, rfl⟩

lemma orbitMap_eq_imp (x y : Orbit p) (e : w.orbitMap x = w.orbitMap y) :
    update id (orbit p v) (orbit p u) x = update id (orbit p v) (orbit p u) y := by
  obtain ⟨x, rfl⟩ := orbit_surjective p x; obtain ⟨y, rfl⟩ := orbit_surjective p y
  exact w.cover (F := Orbit p) _ (by rw [update_of_ne w.orbits_ne, update_self]; rfl) e

lemma merged_fiber (x : Orbit p) : w.orbitMap x = orbit q u ↔ x = orbit p u ∨ x = orbit p v := by
  refine ⟨fun h => ?_, fun t => ?_⟩
  · by_cases r : x = orbit p v; exact Or.inr r
    have m := w.orbitMap_eq_imp x (orbit p v) (h.trans w.merged_orbits); rw [update_of_ne r, update_self] at m; exact Or.inl m
  rcases t with rfl|rfl; rfl; exact w.merged_orbits.symm
-- Equivalences for color splitting and summing.
abbrev Untouched (_w : OrbitMerge p q u v) := {c : Orbit p // c ≠ orbit p u ∧ c ≠ orbit p v}

instance (w : OrbitMerge p q u v) : Fintype w.Untouched :=
  inferInstanceAs (Fintype {_z : Orbit p // _})

def inputEquiv : Bool ⊕ w.Untouched ≃ Orbit p :=
  Equiv.ofBijective (Sum.elim (fun b => if b then orbit p u else orbit p v) (↑)) (by
    constructor
    · rintro (h|h) (k|k) m
      · cases h <;> cases k <;> simp_all [Ne.symm w.orbits_ne, w.orbits_ne]
      · cases h <;> simp only [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true] at m
        exact (k.prop.2 m.symm).elim
        exact (k.prop.1 m.symm).elim
      · cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true] at m
        exact (h.prop.2 m).elim; exact (h.prop.1 m).elim
      exact congrArg Sum.inr (Subtype.ext m)
    intro c; by_cases d : c = orbit p u; exact ⟨.inl true, d.symm⟩
    by_cases e : c = orbit p v; exact ⟨.inl false, e.symm⟩
    exact ⟨.inr ⟨c, d, e⟩, rfl⟩)

def outputEquiv : Unit ⊕ w.Untouched ≃ Orbit q := Equiv.ofBijective
  (Sum.elim (fun _ => orbit q u) (fun x => w.orbitMap x.val)) (by
    constructor
    · rintro (x|x) (y|y) e; rfl
      · exact (not_or.mpr y.prop ((w.merged_fiber y.val).mp e.symm)).elim
      · exact (not_or.mpr x.prop ((w.merged_fiber _).1 e)).elim
      apply congrArg Sum.inr; apply Subtype.ext
      have m := w.orbitMap_eq_imp _ _ e; rw [update_of_ne x.prop.2, update_of_ne y.prop.2] at m; exact m
    intro x; obtain ⟨c, rfl⟩ := w.orbitMap_surjective x
    by_cases m : w.orbitMap c = orbit q u; exact ⟨.inl (), m.symm⟩
    exact ⟨.inr ⟨c, not_or.mp (mt (w.merged_fiber c).mpr m)⟩, rfl⟩)

@[simp] lemma inputEquiv_inl (b : Bool) :
    w.inputEquiv (.inl b) = if b then orbit p u else orbit p v := rfl

@[simp] lemma inputEquiv_inr (x : w.Untouched) : w.inputEquiv (.inr x) = x.val := rfl

@[simp] lemma outputEquiv_inl (x : Unit) : w.outputEquiv (.inl x) = orbit q u := rfl

@[simp] lemma outputEquiv_inr (x : w.Untouched) : w.outputEquiv (.inr x) = w.orbitMap x.val := rfl

end OrbitMerge

end

end OAI.Geometry.Skein.Khovanov

namespace OAI.Geometry.Skein.Khovanov

open Function Equiv Equiv.Perm Matrix Finset
open scoped BigOperators Matrix
noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {p q : Perm G} {u v : G} (w : OrbitMerge p q u v)

def splitLabels (L M N : Type*) (e : L ⊕ M ≃ N) : (N→Bool) ≃ ((L→Bool) × (M→Bool)) :=
  (arrowCongr e.symm (Equiv.refl Bool)).trans (sumArrowEquivProdArrow L M Bool)

def unitVal : (Unit→ Bool) ≃ Bool where
  toFun f := f ()
  invFun r _ := r
  left_inv _f := rfl
  right_inv _ := rfl

def twoVals : (Bool→Bool) ≃ Bool × Bool where
  toFun f := (f true, f false)
  invFun p := fun b => if b then p.1 else p.2
  left_inv _ := by ext x; cases x <;> rfl
  right_inv x := rfl

abbrev BinaryLabels (ι : Type*) := ι → Bool

abbrev Label (p : Perm G) := BinaryLabels (Orbit p)

namespace OrbitMerge

def inputLabels : Label p ≃ (Bool×Bool) × BinaryLabels w.Untouched :=
  (splitLabels _ _ _ w.inputEquiv).trans (prodCongr twoVals (Equiv.refl _))

def outputLabels : Label q ≃ Bool × BinaryLabels w.Untouched :=
  (splitLabels _ _ _ w.outputEquiv).trans (prodCongr unitVal (Equiv.refl _))

@[simp] lemma inputLabels_fst (x : Label p) :
    (w.inputLabels x).1 = (x (orbit p u), x (orbit p v)) := rfl

@[simp] lemma outputLabels_fst (x : Label q) : (w.outputLabels x).1 = x (orbit q u) := rfl

@[simp] lemma inputLabels_snd (x : Label p) (i : w.Untouched) :
    (w.inputLabels x).2 i = x i.val := rfl

@[simp] lemma outputLabels_snd (x : Label q) (i : w.Untouched) :
    (w.outputLabels x).2 i = x (w.orbitMap i.val) := rfl

end OrbitMerge

abbrev Mx (A B : Type*) := Matrix A B ℂ

namespace Frobenius

variable (t : ℂ)

abbrev dotLabel := true

abbrev unitLabel := false

def δ {D : Type*} [DecidableEq D] (x y : D) : ℂ := if x = y then 1 else 0

def multiplication : Matrix Bool (Bool×Bool) ℂ := Matrix.of fun z (x,y) => match x,y with
  | false,false => δ z unitLabel
  | false,true | true,false => δ z dotLabel
  | true,true => t*δ z dotLabel

def comultiplication : Matrix (Bool×Bool) Bool ℂ := Matrix.of fun (x,y) z => match x,y with
  | false,false => -t*δ unitLabel z
  | false,true | true,false => δ unitLabel z
  | true,true => δ dotLabel z
/-- Work in e- = 1-X/t (index false) and e+ = X/t (index true). This is the inclusion matrix
from this basis to ordinary basis. -/
def basisChange : Mx Bool Bool := Matrix.of fun x y => match x,y with
  | false,false => 1
  | true,false => -t⁻¹
  | false,true => 0
  | true,true => t⁻¹

def basisInv : Mx Bool Bool := Matrix.of fun x y => match x,y with
  | false,true => 0
  | true,true => t
  | _,_ => 1

lemma basisChange_mul_inverse (e : t ≠ 0) : basisChange t * basisInv t = 1 := by
  ext i j; cases i <;> cases j <;> simp [basisChange, basisInv, Matrix.mul_apply, e]

/-- Scalar of Δ in deformed idempotent colors. -/
def eigenvalue (x : Bool) : ℂ := if x then t else -t

def diagonalMul : Matrix Bool (Bool×Bool) ℂ := Matrix.of fun z p => δ (z, z) p

def diagonalComul (t : ℂ) : Matrix (Bool×Bool) Bool ℂ :=
  Matrix.of fun p z => δ p (z, z)*eigenvalue t z

lemma id_multiplication (e : t ≠ 0) :
    multiplication t * kronecker (basisChange t) (basisChange t) = basisChange t * diagonalMul := by
  ext i ⟨x, y⟩; cases i <;> cases x <;> cases y <;>
    simp [Matrix.mul_apply, kronecker, basisChange, multiplication, diagonalMul,
        Fintype.sum_prod_type, δ, dotLabel, unitLabel]
  all_goals field_simp
  all_goals ring

lemma id_comultiplication (e : t ≠ 0) :
    comultiplication t * basisChange t = kronecker (basisChange t) (basisChange t) *
      diagonalComul t := by
  ext ⟨x, y⟩ z; cases x <;> cases y <;> cases z <;>
    simp [Matrix.mul_apply, kronecker, basisChange, comultiplication, diagonalComul, δ, eigenvalue,
        dotLabel, unitLabel]
  all_goals field_simp

end Frobenius

namespace OrbitLabels
open Frobenius
variable {A : Type*} [Fintype A] [DecidableEq A]

def tensor (A : Type*) [Fintype A] (m : Mx Bool Bool) : Mx (BinaryLabels A) (BinaryLabels A) :=
  Matrix.of fun x y => ∏ i : A, m (x i) (y i)

lemma product (m n : Mx Bool Bool) : tensor A m * tensor A n = tensor A (m*n) := by
  ext x y; unfold tensor; simp_rw [Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => m (x i) z * n z (y i))).symm

omit [DecidableEq A] in
lemma tensor_one : tensor A 1 = 1 := by
  ext x y
  simp only [tensor, of_apply, Matrix.one_apply, Fintype.prod_boole]
  split_ifs with v w w; exacts [rfl, (w (funext v)).elim, (v (congrFun w)).elim, rfl]

lemma tensor_input {m : Mx Bool Bool} : tensor (Orbit p) m =
    (kronecker (kronecker m m) (tensor w.Untouched m)).submatrix w.inputLabels w.inputLabels := by
  ext x y; unfold tensor; simp only [of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, kronecker, w.inputLabels_fst, w.inputLabels_snd]
  rw [← w.inputEquiv.prod_comp (fun i => m (x i) (y i)), Fintype.prod_sum_type, Fintype.prod_bool]; rfl

lemma tensor_output {m : Mx Bool Bool} : tensor (Orbit q) m =
    (kronecker m (tensor w.Untouched m)).submatrix w.outputLabels w.outputLabels := by
  ext x y; unfold tensor; simp only [of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, kronecker, w.outputLabels_fst, w.outputLabels_snd]
  rw [← w.outputEquiv.prod_comp (fun i => m (x i) (y i)), Fintype.prod_sum_type, Fintype.prod_unique]; rfl

variable (t : ℂ)

def merge : Mx (Label q) (Label p) :=
  (kronecker (multiplication t) (1 : Mx (BinaryLabels w.Untouched)
        (BinaryLabels w.Untouched))).submatrix w.outputLabels w.inputLabels

def split : Mx (Label p) (Label q) :=
  (kronecker (comultiplication t) (1 : Mx (BinaryLabels w.Untouched)
        (BinaryLabels w.Untouched))).submatrix w.inputLabels w.outputLabels

def diagonalMerge : Mx (Label q) (Label p) :=
  (kronecker diagonalMul (1 : Mx (BinaryLabels w.Untouched) (BinaryLabels w.Untouched))).submatrix
    w.outputLabels w.inputLabels

def diagonalSplit : Mx (Label p) (Label q) :=
  (kronecker (diagonalComul t) (1 : Mx (BinaryLabels w.Untouched)
        (BinaryLabels w.Untouched))).submatrix w.inputLabels w.outputLabels

def basisChange (p : Perm G) : Mx (Label p) (Label p) := tensor (Orbit p) (Frobenius.basisChange t)

lemma merge_basisChange (e : t ≠ 0) :
    merge w t * OrbitLabels.basisChange t p = OrbitLabels.basisChange t q*diagonalMerge w := by
  rw [OrbitLabels.basisChange, OrbitLabels.basisChange, merge, diagonalMerge, tensor_input w, tensor_output w, submatrix_mul_equiv, submatrix_mul_equiv]; simp only [kronecker, ← mul_kronecker_mul]; rw [one_mul, mul_one, ← id_multiplication t e]
  rfl

lemma split_basisChange (e : t ≠ 0) :
    split w t * OrbitLabels.basisChange t q = OrbitLabels.basisChange t p*diagonalSplit w t := by
  rw [OrbitLabels.basisChange, OrbitLabels.basisChange, split, diagonalSplit, tensor_output w, tensor_input w, submatrix_mul_equiv, submatrix_mul_equiv]; simp only [kronecker, ← mul_kronecker_mul]; rw [one_mul, mul_one, show _ = _ from id_comultiplication t e]
  rfl

omit [DecidableEq G] in
lemma cancel_basisChange {p : Perm G} {U : Type*} (e : t ≠ 0) {x y : Mx U (Label p)}
    (h : x * OrbitLabels.basisChange t p = y * OrbitLabels.basisChange t p) :
    x = y := by
  have d : OrbitLabels.basisChange t p * tensor (Orbit p) (basisInv t)=1 := by rw [OrbitLabels.basisChange,product,basisChange_mul_inverse t e,tensor_one]
  rw [← Matrix.mul_one x, ← Matrix.mul_one y, ← d, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

end OrbitLabels

end

end OAI.Geometry.Skein.Khovanov

/-! ## Commute adjacent saddles of the resolution -/

namespace OAI.Geometry.Skein.Khovanov

open Function Equiv Equiv.Perm Matrix Finset Filter
open scoped BigOperators Matrix _root_.Topology
noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {p q g d : Perm G} {u v x y : G}

/-- Color on every single arc. -/
def liftLabel (p : Perm G) (f : Label p) : G→ Bool := f ∘ orbit p

omit [Fintype G] [DecidableEq G] in
lemma liftLabel_separates (p : Perm G) : Injective (liftLabel p) :=
  (orbit_surjective p).injective_comp_right

namespace OrbitMerge
open Frobenius OrbitLabels
variable (w : OrbitMerge p q u v)
include w
lemma liftLabel_eq_iff (c : Label p) (e : Label q) :
    liftLabel p c = liftLabel q e ↔ c = e ∘ w.orbitMap :=
  ⟨fun h => liftLabel_separates p h, fun h => h.symm ▸ rfl⟩

lemma liftLabel_eq_iff_factors (c : Label p) (e : Label q) : liftLabel p c = liftLabel q e ↔
    (w.inputLabels c).1 = ((w.outputLabels e).1, (w.outputLabels e).1) ∧ (w.inputLabels c).2 =
      (w.outputLabels e).2 := by
  have i :
      ∀ x : Label q, w.inputLabels (x ∘ w.orbitMap) = (((w.outputLabels x).1, (w.outputLabels x).1),
          (w.outputLabels x).2) := fun x =>
    Prod.ext (Prod.ext rfl (congrArg x w.merged_orbits.symm)) rfl
  rw [w.liftLabel_eq_iff, ← w.inputLabels.injective.eq_iff, i]; exact Prod.ext_iff

lemma diagonalMerge_apply (c e) :
    diagonalMerge w e c = if liftLabel p c = liftLabel q e then 1 else 0 := by
  change δ (_, _) ((w.inputLabels c).1) * (1 : Mx (BinaryLabels w.Untouched)
      (BinaryLabels w.Untouched)) ((w.outputLabels e).2) ((w.inputLabels c).2) = _
  rw [Matrix.one_apply]; simp only [δ]
  split_ifs <;> simp only [mul_one, mul_zero]
  all_goals have i := w.liftLabel_eq_iff_factors c e; grind

lemma diagonalSplit_apply (c : Label q) (e : Label p) (τ : ℂ) :
    diagonalSplit w τ e c = if liftLabel p e = liftLabel q c then eigenvalue τ
      (liftLabel p e u) else 0 := by
  change (δ (w.inputLabels e).1 ((w.outputLabels c).1, (w.outputLabels c).1)* eigenvalue τ _) *
    (1 : Mx (BinaryLabels w.Untouched) (BinaryLabels w.Untouched)) ((w.inputLabels e).2)
    ((w.outputLabels c).2) = _
  rw [Matrix.one_apply]; simp only [δ]; have i := w.liftLabel_eq_iff_factors e c
  split_ifs <;> (first | (simp only [zero_mul, mul_zero]; done) | skip)
  all_goals try (rename_i r s t; rw [one_mul, mul_one]; exact (congrArg (eigenvalue τ) (congrFun t u).symm))
  all_goals grind

end OrbitMerge

namespace Frobenius

def countEq (x y : Bool) : ℕ := if x = y then 1 else 0

end Frobenius
namespace OrbitLabels
open Frobenius

def colorCount (p : Perm G) (c : Label p) (b : Bool) : ℕ := ∑ i, countEq (c i) b

lemma colorCount_merge (w : OrbitMerge p q u v) {c : Label p} {e : Label q}
    (h : liftLabel p c = liftLabel q e) (b) :
    colorCount p c b = colorCount q e b+countEq (liftLabel p c u) b := by
  rw [(w.liftLabel_eq_iff c e).mp h]; unfold colorCount
  rw [← w.outputEquiv.sum_comp (fun i => countEq (e i) b), ← w.inputEquiv.sum_comp
      (fun i => countEq ((e ∘ w.orbitMap) i) b)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, w.outputEquiv_inl,
      w.inputEquiv_inr, w.outputEquiv_inr, w.inputEquiv_inl, Bool.false_eq_true, ite_true,
      ite_false, Function.comp_apply, w.orbitMap_orbit, liftLabel, w.merged_orbits]
  omega

end OrbitLabels

namespace OrbitSurgery
open OrbitLabels Frobenius
variable (a : OrbitSurgery p q u v)

def saddle (τ : ℂ) := if h : orbit q u = orbit q v then merge (.mk a h) τ
  else split (v := v) (.mk a.symm (a.sameOrbit_iff_not.mpr h)) τ

def diagonalSaddle (τ : ℂ) :=
  if h : orbit q u = orbit q v then diagonalMerge (.mk a h) else diagonalSplit (v := v)
    (.mk a.symm (a.sameOrbit_iff_not.mpr h)) τ

lemma diagonalSaddle_eq (τ) (e : τ ≠ 0) :
    a.saddle τ * OrbitLabels.basisChange τ p = OrbitLabels.basisChange τ q *
      a.diagonalSaddle τ := by
  unfold saddle diagonalSaddle; split_ifs with h
  exacts [merge_basisChange _ _ e, split_basisChange _ _ e]

def splitCount (_ : OrbitSurgery p q u v) (f : G → Bool) (b : Bool) : ℕ :=
  if orbit p u = orbit p v then countEq (f u) b else 0

lemma diagonalSaddle_apply (c : Label p) (e : Label q) (τ) :
    a.diagonalSaddle τ e c = if liftLabel p c = liftLabel q e then τ^
      (a.splitCount (liftLabel p c) true) * (-τ)^(a.splitCount (liftLabel p c) false) else 0 := by
  unfold diagonalSaddle splitCount; split_ifs with h i j k y
  · exact (a.sameOrbit_iff_not.mp j h).elim
  · simp [OrbitMerge.diagonalMerge_apply, i]
  · exact (OrbitMerge.diagonalMerge_apply _ _ _).trans (ite_eq_right i)
  · rw [OrbitMerge.diagonalSplit_apply, ite_eq_left k.symm, ← k]; cases liftLabel p c u <;> simp [eigenvalue, countEq]
  · exact (y (a.sameOrbit_iff_not.mpr h)).elim
  exact (OrbitMerge.diagonalSplit_apply _ ..).trans (ite_eq_right (Ne.symm k))

include a in
lemma exists_matching_label_iff (f : Label p) :
    liftLabel p f u = liftLabel p f v ↔ ∃ s : Label q, liftLabel p f = liftLabel q s := by
  refine ⟨fun t => ⟨Quotient.lift (liftLabel p f) (fun x y e => a.cover f t ((on_cycle q x y).2 e)),
        rfl⟩, fun e => ?_⟩
  by_cases i : orbit p u = orbit p v; exact congrArg f i
  obtain ⟨s, t⟩ := e; rw [t]; exact congrArg s (of_not_not (by intro h; exact i (a.sameOrbit_iff_not.mpr h)))

lemma splitCount_eq {f : Label p} {r : Label q} (d : liftLabel p f = liftLabel q r) (i : Bool) :
    colorCount p f i+2*a.splitCount (liftLabel p f) i = colorCount q r i +
      countEq (liftLabel p f u) i := by
  unfold splitCount; split_ifs with r'
  · have h := colorCount_merge (OrbitMerge.mk a.symm r') d.symm i; rw [← d] at h; omega
  have hm : orbit q u = orbit q v := of_not_not fun y => r' (a.sameOrbit_iff_not.mpr y)
  have h := colorCount_merge (OrbitMerge.mk a hm) d i; omega

variable {s t : Perm G}

namespace SaddleComposition
variable (a : OrbitSurgery p q u v) (b : OrbitSurgery q s x y) {c : Label p} {d : Label s}
open Frobenius OrbitLabels

lemma comp_apply (w : Label q) (h : liftLabel p c = liftLabel q w)
    (i : liftLabel p c = liftLabel s d) (τ : ℂ) :
    (b.diagonalSaddle τ * a.diagonalSaddle τ) d c =
      τ^(a.splitCount (liftLabel p c) true+b.splitCount (liftLabel p c) true) *
      (-τ)^(a.splitCount (liftLabel p c) false+b.splitCount (liftLabel p c) false) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · rw [diagonalSaddle_apply, diagonalSaddle_apply, ite_eq_left h, ite_eq_left (h.symm.trans i), ← h, pow_add, pow_add]; ring
  · intro w' v r; rw [diagonalSaddle_apply a, ite_eq_right (fun h' => r (liftLabel_separates q (h'.symm.trans h))), mul_zero]
  intro y; exact (y (mem_univ _)).elim

lemma comp_eq_zero (n : ¬ (∃ w : Label q, liftLabel p c = liftLabel q w ∧ liftLabel p c =
        liftLabel s d)) (τ : ℂ) :
    (b.diagonalSaddle τ * a.diagonalSaddle τ) d c = 0 := by
  rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro w h; rw [diagonalSaddle_apply,diagonalSaddle_apply]; split_ifs with f g g <;> first | rw [mul_zero] | rw [zero_mul] | exact (n ⟨w,g,g.trans f⟩).elim

include b in
lemma color_permuted (C : OrbitSurgery p t x y) (h : ∃ w : Label q, liftLabel p c = liftLabel q w ∧
      liftLabel p c = liftLabel s d) :
    ∃ k : Label t, liftLabel p c = liftLabel t k ∧ liftLabel p c = liftLabel s d := by
  obtain ⟨w, i, j⟩ := h
  obtain ⟨u, e⟩ := (C.exists_matching_label_iff c).mp (by rw [i]; exact (b.exists_matching_label_iff w).2 ⟨_, i.symm.trans j⟩)
  exact ⟨u, e, j⟩

lemma diagonalSaddle_square (C : OrbitSurgery p t x y) (D : OrbitSurgery t s u v) (τ : ℂ) :
    b.diagonalSaddle τ * a.diagonalSaddle τ = D.diagonalSaddle τ * C.diagonalSaddle τ := by
  apply Matrix.ext; intro d c
  by_cases r : ∃ w : Label q, liftLabel p c = liftLabel q w ∧ liftLabel p c = liftLabel s d; swap
  · rw [comp_eq_zero a b r τ, comp_eq_zero C D (fun h => r (color_permuted D a h)) τ]
  obtain ⟨k, i, j⟩ := color_permuted b C r
  obtain ⟨w, h, j'⟩ := r
  have l m :
      a.splitCount (liftLabel p c) m + b.splitCount (liftLabel p c) m =
        C.splitCount (liftLabel p c) m + D.splitCount (liftLabel p c) m := by
    have H := b.splitCount_eq (h.symm.trans j) m; rw [← h] at H
    have f := D.splitCount_eq (i.symm.trans j) m; rw [← i] at f
    have u := C.splitCount_eq i m; have v := a.splitCount_eq h m; omega
  rw [comp_apply a b w h j, comp_apply C D k i j, l, l]

lemma square_of_ne_zero (C : OrbitSurgery p t x y) (D : OrbitSurgery t s u v) (τ : ℂ) (e : τ ≠ 0) :
    b.saddle τ * a.saddle τ = D.saddle τ * C.saddle τ := by
  apply cancel_basisChange τ e
  rw [Matrix.mul_assoc, diagonalSaddle_eq _ _ e, ← Matrix.mul_assoc, diagonalSaddle_eq _ _ e,
      Matrix.mul_assoc,
    Matrix.mul_assoc (D.saddle τ), diagonalSaddle_eq _ _ e, ← Matrix.mul_assoc _ _ (C.diagonalSaddle τ), diagonalSaddle_eq _ _ e, Matrix.mul_assoc, diagonalSaddle_square a b C D τ]

lemma continuous_merge (w : OrbitMerge p q u v) (x y) : Continuous (fun τ => merge w τ x y) :=
  (show ∀ (z : Bool) (p : Bool×Bool), Continuous (fun τ => multiplication τ z p) from
    by rintro z ⟨s,t⟩; cases z <;> cases s <;> cases t; all_goals first | exact continuous_const | exact continuous_id.mul continuous_const) (w.outputLabels x).1 (w.inputLabels y).1 |>.mul continuous_const

lemma continuous_split (w : OrbitMerge q p u v) (x y) : Continuous (fun τ => split w τ x y) :=
  (show ∀ z (p : Bool), Continuous (fun τ => comultiplication τ z p) from
    by rintro ⟨s,t⟩ z; cases s <;> cases t <;> cases z; all_goals first | exact continuous_const | exact continuous_id.neg.mul continuous_const) _ _ |>.mul continuous_const

lemma continuous_saddle (x y) : Continuous (fun τ => a.saddle τ x y) := by
  unfold saddle; by_cases i : orbit q u = orbit q v
  · simp only [dite_eq_left i]; exact continuous_merge _ x y
  simp only [dite_eq_right i]; exact continuous_split _ x y

lemma square (C : OrbitSurgery p t x y) (D : OrbitSurgery t s u v) :
    b.saddle 0*a.saddle 0 = D.saddle 0 * C.saddle 0 := by
  apply Matrix.ext; intro i j
  have L (k : Perm G) (A : ℂ → Mx (Label s) (Label k)) (B : ℂ → Mx (Label k) (Label p))
      (a : ∀ i j, Continuous (fun τ => A τ i j)) (b : ∀ i j, Continuous (fun τ => B τ i j)) : Continuous (fun τ => (A τ * B τ) i j) := by
    simp only [Matrix.mul_apply]; exact continuous_finsetSum _ fun x _ => (a ..).mul (b ..)
  let f := fun τ => (b.saddle τ * a.saddle τ) i j; let g := fun τ => (D.saddle τ * C.saddle τ) i j
  have v : Set.EqOn f g {0}ᶜ := fun x h => congrFun (congrFun (square_of_ne_zero a b C D x h) i) j
  exact v.closure (L q _ _ (continuous_saddle b) (continuous_saddle a)) (L t _ _ (continuous_saddle D) (continuous_saddle C)) (by rw [closure_compl_singleton (0 : ℂ)]; trivial)

end SaddleComposition
end OrbitSurgery

end

end OAI.Geometry.Skein.Khovanov

/-! Dot on a chosen arc trace. q-shift of both dot and differential terms. -/

namespace OAI.Geometry.Skein.Khovanov

open Function Equiv Equiv.Perm Matrix Finset Filter
open scoped BigOperators Matrix _root_.Topology
noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {p q : Perm G} {u v : G}
namespace Frobenius

/-- X at a mark. -/
def dot (τ : ℂ) : Mx Bool Bool := Matrix.of (fun i j => multiplication τ i (true, j))

def diagonalDot (τ : ℂ) : Mx Bool Bool := Matrix.diagonal (fun b : Bool => if b then τ else 0)

lemma dot_diagonalization (τ : ℂ) (v : τ ≠ 0) :
    dot τ * basisChange τ = basisChange τ * diagonalDot τ := by
  ext i j; cases i <;> cases j <;> rw [diagonalDot, mul_diagonal]; all_goals simp [dot, Matrix.mul_apply, basisChange,  multiplication, δ, dotLabel, v]

def quantumDegree (x : Bool) : ℤ := if x then 1 else -1

lemma multiplication_q (u v z) :
    multiplication 0 z (u, v) ≠ 0 → quantumDegree z = quantumDegree u+quantumDegree v+1 := by
  cases z <;> cases u <;> cases v <;> norm_num [multiplication, quantumDegree, δ, unitLabel, dotLabel]

lemma comultiplication_q (u v z) :
    comultiplication 0 (u, v) z ≠ 0 → quantumDegree u+quantumDegree v = quantumDegree z+1 := by
  cases z <;> cases u <;> cases v <;> norm_num [comultiplication, quantumDegree, δ, unitLabel, dotLabel]

lemma dot_bit (u v) : dot 0 u v = (if u = true ∧ v = false then 1 else 0) := by
  cases u <;> cases v <;> simp [dot, multiplication, δ, unitLabel, dotLabel]

lemma dot_q {u v} (h : dot 0 u v ≠ 0) : quantumDegree u = quantumDegree v+2 := by
  cases u <;> cases v <;> norm_num [dot_bit, quantumDegree] at *

end Frobenius
namespace OrbitLabels
open Frobenius

section Add
variable {A : Type*} [Fintype A] [DecidableEq A]

def tensorFamily (f : A→ Mx Bool Bool) : Mx (BinaryLabels A) (BinaryLabels A) :=
  Matrix.of fun c e => ∏ i : A, f i (c i) (e i)

omit [DecidableEq A] in
lemma tensorFamily_const (A : Type*) [Fintype A] (T : Mx Bool Bool) :
    tensorFamily (fun _ : A => T) = tensor A T := rfl

lemma tensorFamily_mul (f g : A→ Mx Bool Bool) :
    tensorFamily f * tensorFamily g = tensorFamily (fun x => f x * g x) := by
  ext x y; unfold tensorFamily; simp_rw [Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => f i (x i) z*g i z (y i))).symm

/-- Act by T in exactly one factor. -/
def singleFactor (i : A) (T : Mx Bool Bool) := tensorFamily (fun x => if x = i then T else 1)

lemma singleFactor_dg (f : Bool→ℂ) (i : A) :
    singleFactor i (Matrix.diagonal f) = Matrix.diagonal (fun s : BinaryLabels A => f (s i)) := by
  ext c d; by_cases e : c = d
  · subst d; rw [Matrix.diagonal_apply_eq]; unfold singleFactor tensorFamily; rw [of_apply, Fintype.prod_eq_single i (fun x h => by simp [h])]; simp

  rw [Matrix.diagonal_apply_ne _ (by exact e)]; have e' := mt funext_iff.mpr e
  obtain ⟨x, h⟩ := not_forall.mp e'
  unfold singleFactor tensorFamily; rw [of_apply, Finset.prod_eq_zero_iff]; refine ⟨x, mem_univ _, ?_⟩
  simp only; split_ifs <;> simp only [Matrix.one_apply, Matrix.diagonal_apply_ne _ h, ite_eq_right h]

lemma intertwine_tensor (i : A) (m n b : Mx Bool Bool) (u : m * b = b*n) :
    singleFactor i m * tensor A b = tensor A b*singleFactor i n := by
  rw [← tensorFamily_const, singleFactor, singleFactor, tensorFamily_mul, tensorFamily_mul]
  apply congrArg tensorFamily; funext x
  split_ifs <;> simp [u]

lemma singleFactor_apply (i : A) (T : Mx Bool Bool) (c d) :
    singleFactor i T c d = if ∀ j, j ≠ i → c j = d j then T (c i) (d i) else 0 := by
  unfold singleFactor tensorFamily; rw [of_apply]; split_ifs with h
  · rw [Fintype.prod_eq_single i]; simp; intro x e; simp only [ite_eq_right e]; exact (h x e) ▸ Matrix.one_apply_eq _
  push Not at h; obtain ⟨j, e, f⟩ := h; exact Finset.prod_eq_zero_iff.mpr ⟨_, mem_univ j, by simp [e, f]⟩

end Add

variable (p) in

def dot (k : G) (τ : ℂ) := singleFactor (orbit p k) (Frobenius.dot τ)

omit [DecidableEq G] in
lemma dot_τ (k : G) (τ : ℂ) (v : τ ≠ 0) :
    OrbitLabels.dot p k τ * OrbitLabels.basisChange τ p = OrbitLabels.basisChange τ p *
      Matrix.diagonal (fun s : Label p => if liftLabel p s k then τ else 0) := by
  have h := intertwine_tensor (orbit p k) _ _ _ (dot_diagonalization τ v); rw [diagonalDot, singleFactor_dg] at h; exact h

omit [DecidableEq G] in
lemma continuous_dot (k : G) (v z) : Continuous (fun τ => OrbitLabels.dot p k τ v z) := by
  unfold OrbitLabels.dot; simp_rw [singleFactor_apply]; split_ifs
  · have h : ∀ i j : Bool, Continuous (fun τ => Frobenius.dot τ i j) := by
      intro i j; cases i <;> cases j <;> first | exact continuous_const | exact continuous_id.mul continuous_const
    exact h _ _
  exact continuous_const

lemma dot_commute (a : OrbitSurgery p q u v) (k : G) (τ : ℂ) (e : τ ≠ 0) :
    OrbitLabels.dot q k τ*a.saddle τ = a.saddle τ*OrbitLabels.dot p k τ := by
  apply cancel_basisChange τ e
  let F (p : Perm G) := Matrix.diagonal (fun s : Label p => if liftLabel p s k then τ else 0)
  have f p :
      OrbitLabels.dot p k τ * OrbitLabels.basisChange τ p = OrbitLabels.basisChange τ p * F p :=
        dot_τ k τ e
  have g : F q*a.diagonalSaddle τ = a.diagonalSaddle τ*F p := by
    ext i j; simp only [F, diagonal_mul, mul_diagonal, a.diagonalSaddle_apply]; by_cases t : liftLabel p j = liftLabel q i; rw [← t]; simp [mul_comm];
    simp [t]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, f p, a.diagonalSaddle_eq τ e, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (F p), f q, a.diagonalSaddle_eq τ e, Matrix.mul_assoc, g,
      Matrix.mul_assoc]

lemma spot_saddle (a : OrbitSurgery p q u v) (k : G) :
    OrbitLabels.dot q k 0 * a.saddle 0 = a.saddle 0 * OrbitLabels.dot p k 0 := by
  apply Matrix.ext; intro i j
  let f τ := (OrbitLabels.dot q k τ*a.saddle τ) i j; let g τ := (a.saddle τ*OrbitLabels.dot p k τ) i j
  have v : Set.EqOn f g {0}ᶜ := fun x h => congrFun (congrFun (dot_commute a k x h) i) j
  refine v.closure ?_ ?_ (show (0 : ℂ) ∈ closure {0}ᶜ from ?_)
  · unfold f; simp only [Matrix.mul_apply]; apply continuous_finsetSum; intro x e; exact (continuous_dot k _ _).mul (OrbitSurgery.SaddleComposition.continuous_saddle a _ _)
  · unfold g; simp only [Matrix.mul_apply]; apply continuous_finsetSum; intro x e; exact (OrbitSurgery.SaddleComposition.continuous_saddle a _ _).mul (continuous_dot k _ _)
  rw [closure_compl_singleton (0 : ℂ)]; trivial

def degree (p : Perm G) (c : Label p) : ℤ := ∑ i, quantumDegree (c i)

lemma input_degree (w : OrbitMerge p q u v) (c : Label p) :
    degree p c = quantumDegree (w.inputLabels c).1.1+quantumDegree (w.inputLabels c).1.2+ ∑ i,
      quantumDegree ((w.inputLabels c).2 i) := by
  unfold degree; rw [← w.inputEquiv.sum_comp (fun i => quantumDegree (c i)), Fintype.sum_sum_type, Fintype.sum_bool]; rfl

lemma merged_degree (w : OrbitMerge p q u v) (c : Label q) :
    degree q c = quantumDegree (w.outputLabels c).1+∑ i, quantumDegree
      ((w.outputLabels c).2 i) := by
  unfold degree; rw [← w.outputEquiv.sum_comp (fun i => quantumDegree (c i)), Fintype.sum_sum_type, Fintype.sum_unique]; rfl

omit [DecidableEq G] in
lemma dot_q (k : G) (c d : Label p) (e : OrbitLabels.dot p k 0 c d ≠ 0) :
    degree p c = degree p d+2 := by
  unfold OrbitLabels.dot at e; rw [singleFactor_apply] at e; split_ifs at e with j; swap; exact (e rfl).elim
  have v := Frobenius.dot_q e
  let A (i : Orbit p) := quantumDegree (c i)-quantumDegree (d i)
  have h : degree p c-degree p d=∑ i, A i := (Finset.sum_sub_distrib ..).symm
  rw [Fintype.sum_eq_single (orbit p k) (fun x e => by simp [A, j x e])] at h
  unfold A at h
  omega

lemma eq_of_one_ne_zero {A : Type*} [DecidableEq A] (x y : A) :
    (1 : Matrix A A ℂ) x y ≠ 0 → x = y := by
  by_cases t : x = y <;> simp [t]

lemma merge_q (w : OrbitMerge p q u v) (c d) (h : merge w 0 d c ≠ 0) :
    degree q d = degree p c+1 := by
  change multiplication 0 (w.outputLabels d).1 ((w.inputLabels c).1) * (1 : Matrix _ _ ℂ)
    ((w.outputLabels d).2) ((w.inputLabels c).2) ≠ 0 at h
  rw [input_degree w, merged_degree w, eq_of_one_ne_zero _ _ (right_ne_zero_of_mul h)]; have i := multiplication_q (w.inputLabels c).1.1 (w.inputLabels c).1.2 (w.outputLabels d).1 (left_ne_zero_of_mul h); omega

lemma split_q (w : OrbitMerge q p u v) (c d) (h : split w 0 d c ≠ 0) :
    degree q d = degree p c+1 := by
  change comultiplication 0 (w.inputLabels d).1 ((w.outputLabels c).1)* (1 : Matrix _ _ ℂ)
    ((w.inputLabels d).2) ((w.outputLabels c).2) ≠ 0 at h
  rw [input_degree w, merged_degree w, eq_of_one_ne_zero _ _ (right_ne_zero_of_mul h)]
  have i := comultiplication_q (w.inputLabels d).1.1 (w.inputLabels d).1.2 (w.outputLabels c).1 (left_ne_zero_of_mul h); omega

lemma saddle_q (a : OrbitSurgery p q u v) (c d) (h : a.saddle 0 d c ≠ 0) :
    degree q d = degree p c+1 := by
  unfold OrbitSurgery.saddle at h; split_ifs at h; exacts [merge_q _ _ _ h, split_q _ _ _ h]

end OrbitLabels

end

end OAI.Geometry.Skein.Khovanov
