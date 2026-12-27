module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Algebra.MonoidAlgebra.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

/-- Integral Laurent polynomials. -/
abbrev LP (d : ℕ) := AddMonoidAlgebra ℤ (Fin d → ℤ)

variable {d : ℕ} {R S : Type*} [Ring R] [Ring S]

namespace LP

open AddMonoidAlgebra Multiplicative

def atom : Multiplicative (Fin d → ℤ) →* (LP d)ˣ :=
  (of _ _).toHomUnits

theorem val_atom (m : Fin d → ℤ) :
    (atom (ofAdd m) : LP d) = single m 1 := rfl

/-- Variable as unit. -/
def X (i : Fin d) : (LP d)ˣ := atom (ofAdd (Pi.single i 1))

theorem val_X (i : Fin d) : (X i : LP d) = single (Pi.single i 1) 1 := rfl

theorem X_zpow (i : Fin d) (a : ℤ) :
    X i ^ a = atom (ofAdd (Pi.single i a)) := by
  rw [X, ← map_zpow, ← ofAdd_zsmul]
  congr 2
  ext j
  by_cases hj : j = i <;> simp [hj]

theorem atom_prod (m : Fin d → ℤ) :
    atom (ofAdd m) = ∏ i, X i ^ m i := by
  simp_rw [X_zpow, ← map_prod, ← ofAdd_sum, Finset.univ_sum_single]

@[elab_as_elim]
theorem induction {motive : LP d → Prop} (p : LP d)
    (int : ∀ n : ℤ, motive n)
    (x : ∀ i : Fin d, motive (X i))
    (inv : ∀ i : Fin d, motive ↑((X i)⁻¹))
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (mul : ∀ p q, motive p → motive q → motive (p * q)) :
    motive p := by
  refine induction_on p (fun m => ?_) add (fun r a ha => ?_)
  · change motive (atom (ofAdd m))
    have one : motive 1 := by simpa using int 1
    have pow (x) (h : motive x) (n : ℕ) : motive (x ^ n) := by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ]; exact mul _ _ ih h
    rw [atom_prod]
    refine Finset.prod_induction _ (fun v : (LP d)ˣ => motive v.val)
      (fun _ _ => mul _ _) one (fun i _ => ?_)
    cases m i with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; exact pow _ (x i) _
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      exact pow _ (inv i) _
  · rw [zsmul_eq_mul]
    exact mul _ _ (int r) ha

theorem ext {f g : LP d →+* R}
    (h : ∀ i : Fin d, f (X i) = g (X i)) : f = g := by
  refine RingHom.ext fun p => ?_
  induction p using induction with
  | int n => simp
  | x i => exact h i
  | inv i =>
    have H : Units.map f.toMonoidHom (X i) = Units.map g.toMonoidHom (X i) := Units.ext (h i)
    exact congrArg (fun v : Rˣ => v⁻¹.val) H
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | mul _ _ hp hq => rw [map_mul, map_mul, hp, hq]

variable (u : Fin d → Rˣ) (hu : ∀ i j, Commute (u i) (u j))

def monoEval (hu : ∀ i j, Commute (u i) (u j)) :
    Multiplicative (Fin d → ℤ) →* Rˣ :=
  (MonoidHom.noncommPiCoprod (fun i => zpowersHom Rˣ (u i))
    (fun i j _ x y => (hu i j).zpow_zpow x.toAdd y.toAdd)).comp
      (MulEquiv.piMultiplicative _).toMonoidHom

def eval (hu : ∀ i j, Commute (u i) (u j)) : LP d →+* R :=
  liftNCRingHom (Int.castRingHom R) ((Units.coeHom _).comp (monoEval u hu))
    (fun n _ => Int.cast_commute n _)

theorem eval_single (m : Fin d → ℤ) (a : ℤ) :
    eval u hu (single m a) = (a : R) * monoEval u hu (ofAdd m) :=
  liftNCRingHom_single _ _ _ _ _

@[simp] theorem eval_X (i : Fin d) : eval u hu (X i) = u i := by
  rw [val_X, eval_single, Int.cast_one, one_mul, monoEval, MonoidHom.comp_apply]
  change (MonoidHom.noncommPiCoprod (fun i => zpowersHom Rˣ (u i)) _
    (Pi.mulSingle i (ofAdd (1 : ℤ)))).val = _
  rw [MonoidHom.noncommPiCoprod_mulSingle]
  change (u i ^ (1 : ℤ)).val = _
  rw [zpow_one]

@[simp] theorem eval_X_inv (i : Fin d) :
    eval u hu ↑((X i)⁻¹) = ↑((u i)⁻¹) := by
  have H : Units.map (eval u hu).toMonoidHom (X i) = u i := Units.ext (eval_X ..)
  exact congrArg (fun v : Rˣ => v⁻¹.val) H

end LP

structure Axis (R : Type*) [Ring R] where
  lane : Subring R
  u : Rˣ
  pos : (u : R) ∈ lane
  neg : (↑(u⁻¹) : R) ∈ lane
  e (j : ℕ) : Fin (2 ^ j) → Fin (2 ^ j) → R
  diag (j) : ∑ i, e j i i = 1
  mul (j i k l m) : e j i k * e j l m = if k = l then e j i m else 0
  mem (j i k) : e j i k ∈ lane
  step (j i k) : k.val = i.val + 1 → (u : R) * e j i i = e j k i

structure Desk (R : Type*) [Ring R] (d : ℕ) where
  col : Fin d → Axis R
  apart {i k} : i ≠ k → ∀ {x}, x ∈ (col i).lane → ∀ {y}, y ∈ (col k).lane → Commute x y

namespace Axis

variable (A : Axis R)

def map (f : R →+* S) : Axis S where
  lane := A.lane.map f
  u := Units.map f.toMonoidHom A.u
  pos := ⟨_, A.pos, rfl⟩
  neg := ⟨_, A.neg, rfl⟩
  e j i k := f (A.e j i k)
  diag j := by rw [← map_sum, A.diag, map_one]
  mul j i k l m := by rw [← map_mul, A.mul]; split <;> simp
  mem j i k := ⟨_, A.mem j i k, rfl⟩
  step j i k h := (map_mul f _ _).symm.trans (congrArg f (A.step j i k h))

@[simp] lemma map_e (f : R →+* S) (j i k) : (A.map f).e j i k = f (A.e j i k) := rfl

@[simp] lemma map_u (f : R →+* S) :
    (A.map f).u = Units.map f.toMonoidHom A.u := rfl

/-- All data within its own lane. -/
def restrict : Axis A.lane where
  lane := ⊤
  u := ⟨⟨_, A.pos⟩, ⟨_, A.neg⟩, Subtype.ext A.u.val_inv, Subtype.ext A.u.inv_val⟩
  pos := trivial
  neg := trivial
  e j i k := ⟨_, A.mem j i k⟩
  diag j := by apply Subtype.ext; simpa using A.diag j
  mul j i k l m := by apply Subtype.ext; simpa [apply_ite] using A.mul j i k l m
  mem _ _ _ := trivial
  step j i k h := Subtype.ext (A.step j i k h)

end Axis

namespace Desk

variable (D : Desk R d)

theorem comm (i k) : Commute (D.col i).u (D.col k).u := by
  obtain rfl | h := eq_or_ne i k
  · exact .refl _
  exact Units.ext (D.apart h (D.col i).pos (D.col k).pos)

def eval : LP d →+* R := LP.eval (fun i => (D.col i).u) D.comm

@[simp] lemma eval_X (i : Fin d) : D.eval (LP.X i) = (D.col i).u := LP.eval_X ..
@[simp] lemma eval_X_inv (i : Fin d) :
    D.eval ↑((LP.X i)⁻¹) = (D.col i).u⁻¹.val := LP.eval_X_inv ..

lemma eval_mem {s : Subring R} (h : ∀ i, (D.col i).lane ≤ s) (p) :
    D.eval p ∈ s := by
  induction p using LP.induction with
  | int n => simp
  | x i => simpa using h i (D.col i).pos
  | inv i => simpa using h i (D.col i).neg
  | add p q hp hq => simpa using s.add_mem hp hq
  | mul p q hp hq => simpa using s.mul_mem hp hq

def map (f : R →+* S) : Desk S d where
  col i := (D.col i).map f
  apart := by
    rintro i k h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (D.apart h hx hy).map f

@[simp] lemma map_col (f : R →+* S) (i) : (D.map f).col i = (D.col i).map f := rfl

@[simp] lemma map_eval (f : R →+* S) (p) : (D.map f).eval p = f (D.eval p) := by
  suffices (D.map f).eval = f.comp D.eval by exact DFunLike.congr_fun this p
  exact LP.ext (fun i => by simp)

def slice {n} (f : Fin n ↪ Fin d) : Desk R n where
  col i := D.col (f i)
  apart h := D.apart (f.injective.ne h)

@[simp] lemma slice_col {n} (f : Fin n ↪ Fin d) (i) :
    (D.slice f).col i = D.col (f i) := rfl

lemma slice_commute {n} (f : Fin n ↪ Fin d) {k} (hk : ∀ i, f i ≠ k)
    {x} (hx : x ∈ (D.col k).lane) (p) :
    Commute ((D.slice f).eval p) x := by
  induction p using LP.induction with
  | int n => simp
  | x i => simpa using D.apart (hk i) (D.col (f i)).pos hx
  | inv i => simpa using D.apart (hk i) (D.col (f i)).neg hx
  | add _ _ hp hq => simpa using hp.add_left hq
  | mul _ _ hp hq => simpa using hp.mul_left hq

end Desk

def Axis.desk (A : Axis R) : Desk R 1 where
  col _ := A
  apart h := (h (Subsingleton.elim ..)).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
