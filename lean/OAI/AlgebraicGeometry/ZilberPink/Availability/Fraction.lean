module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Rules
public import OAI.AlgebraicGeometry.ZilberPink.Availability.TransportIdentities
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DyadicCost

/-!
# Fractional operations

A bounded dyadic matrix yields push and pull between band objects:
use any numerator with standard integer denominator.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

variable {i j l : Type}
open ValuedLattice Matrix

def Numer (f : Matrix j i (★ℚ_[2])) (a : Matrix j i (★ℤ_[2])) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ a.map dyMap = n • f

lemma numer_dy (f : Matrix j i (★ℤ_[2])) : Numer (f.map dyMap) f :=
  ⟨1,one_ne_zero,(one_smul _ _).symm⟩

open scoped Classical in
def numerator (f : Matrix j i (★ℚ_[2])) : Matrix j i (★ℤ_[2]) :=
  Classical.epsilon (Numer f)

lemma numerator_spec [Finite i] [Finite j] {f : Matrix j i (★ℚ_[2])}
    (h : MaxEntry Limited f) : Numer f (numerator f) := by
  apply Classical.epsilon_spec
  choose d hd using fun ij : j × i => h ij.1 ij.2
  obtain ⟨n,t⟩ := (Set.finite_range d).bddAbove
  have c (r s) : abv (★ℝ) (f r s) ≤ ((2^n : ℕ) : ★ℝ) :=
    (le_abs_self _).trans ((hd (r,s)).trans (Nat.cast_le.mpr
      ((t (Set.mem_range_self _)).trans (Nat.lt_two_pow_self.le))))
  have g (r s) : abv (★ℝ) (((2^n : ℕ) • f) r s) ≤ 1 := by
    rw [Matrix.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      _root_.map_mul,map_pow,abv_qtNorm 2,TwoAdic.norm_two,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using c r s
  choose a ha using fun r s => TwoAdic.onto _ (g r s)
  exact ⟨of a, 2^n, by positivity, Matrix.ext ha⟩

lemma Numer.mul [Fintype j] {f : Matrix j i (★ℚ_[2])} {g : Matrix l j (★ℚ_[2])}
    {a b} (h : Numer g b) (k : Numer f a) : Numer (g*f) (b*a) := by
  obtain ⟨m,x,e⟩ := h; obtain ⟨n,y,d⟩ := k
  exact ⟨m*n,mul_ne_zero x y, by rw [Matrix.map_mul,e,d,Matrix.smul_mul,Matrix.mul_smul,smul_smul]⟩

variable {ρ : ★ℝ} {b : ValuedLattice ρ} {J : Band}
variable [FrameIx i] [FrameIx j] [FrameIx l]

lemma along_nat [Finite i] [DecidableEq i] {n : ℕ} (hn : n ≠ 0) (x : b.Obj (J.line i)) :
    Along (J.pMap (n • (1 : Matrix i i _))) x x := by
  let w : Matrix i i (★ℤ) := 1
  rw [← Matrix.map_one (algebraMap (★ℤ) (★ℤ_[2])) (map_zero _) (map_one _),
    ← show (n • w).map (algebraMap (★ℤ) (★ℤ_[2])) = n • w.map (algebraMap (★ℤ) (★ℤ_[2])) from
      Matrix.ext fun r s => map_nsmul (algebraMap (★ℤ) (★ℤ_[2])) n (w r s),
    Band.pMap_int]
  apply Along.self
  · clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,Band.zMap_add]
      exact ih.add (by rw [show w = 1 from rfl,Band.zMap_one,arr_id])
  · rw [← RealAPI.log_exp ρ, ← Nat.cast_smul_eq_nsmul (★ℤ)]
    refine Band.zMap_mass_scalar i b.huge.exp J _ (by exact_mod_cast hn) ?_
    rw [coeZR,map_natCast]
    exact (Limited.natCast n).abs.subpower b.huge.exp

/-- Fractional push; use on bounded matrices. -/
def qpush (f : Matrix j i (★ℚ_[2])) (x : b.Obj (J.line i)) :=
  push (J.pMap (numerator f)) x

def qpull (f : Matrix j i (★ℚ_[2])) (y : b.Obj (J.line j)) :=
  pull (J.pMap (numerator f)) y

lemma qgc (f : Matrix j i (★ℚ_[2])) :
    GaloisConnection (qpush (b:=b) (J:=J) f) (qpull f) := adj _

variable [Finite i] [Finite j]
variable {f : Matrix j i (★ℚ_[2])}

lemma push_nsmul (a : Matrix j i (★ℤ_[2])) {n : ℕ} (hn : n ≠ 0) (x : b.Obj (J.line i)) :
    push (J.pMap (n • a)) x = push (J.pMap a) x := by
  classical
  let := Fintype.ofFinite i
  rw [show n • a = a * (n • (1 : Matrix i i _)) by rw [Matrix.mul_smul,Matrix.mul_one],
    Band.pMap_mul,push_comp,(along_nat hn x).push]

lemma Numer.push {a} (h : Numer f a) (x : b.Obj (J.line i)) :
    qpush f x = ValuedLattice.push (J.pMap a) x := by
  have c : Numer f (numerator f) := Classical.epsilon_spec ⟨a,h⟩
  obtain ⟨m,r,g⟩ := h
  obtain ⟨n,t,d⟩ := c
  have e : m • numerator f = n • a := by
    ext l k
    apply (show Function.Injective dyMap from TwoAdic.injective)
    rw [Matrix.smul_apply,Matrix.smul_apply,map_nsmul,map_nsmul]
    change (m • (numerator f).map dyMap) l k = (n • a.map dyMap) l k
    rw [d,g,smul_comm]
  rw [qpush, ← push_nsmul _ r,e,push_nsmul _ t]

lemma Numer.pull {a} (h : Numer f a) (y : b.Obj (J.line j)) :
    qpull f y = ValuedLattice.pull (J.pMap a) y := by
  apply eq_of_forall_le_iff
  intro x
  rw [← qgc, h.push, ← adj]

end OAI.AlgebraicGeometry.ZilberPink.Availability
