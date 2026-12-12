/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.BoxIntegral.Basic
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Disk

/-!
# Existence and values entrywise
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {m n : Type} [Fintype m] [Fintype n]
variable {f : ℂ → Matrix m n ℂ} {x : Matrix m n ℂ}

lemma Reg.sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E} {a : ι → E}
    (h : ∀ i ∈ s, Reg (u i) (a i)) :
    Reg (fun z => ∑ i ∈ s, u i z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact Reg.const _
  | insert _ _ hne ih =>
    rw [Finset.forall_mem_insert] at h
    simp_rw [Finset.sum_insert hne]
    exact h.1.add (ih h.2)

lemma Reg.entry (h : Reg f x) (i : m) (j : n) :
    Reg (fun z => f z i j) (x i j) :=
  h.map ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _)

lemma Reg.mat (h : ∀ i j, Reg (fun z => f z i j) (x i j)) :
    Reg f x := by
  classical
  let e (i : m) (j : n) : Matrix m n ℂ := Matrix.single i j 1
  have d (y : Matrix m n ℂ) : ∑ i, ∑ j, y i j • e i j = y := by
    ext; simp [e, Matrix.sum_apply,Matrix.single, ite_and, mul_ite]
  simpa only [d] using Reg.sum (s := Finset.univ) (fun i _ =>
    Reg.sum (s := Finset.univ) (fun j _ => (h i j).smul (Reg.const (e i j))))

lemma Ext.mat (h : ∀ i j, Ext (fun z => f z i j)) :
    Ext f := by
  choose x hx using h
  exact ⟨Matrix.of x, Reg.mat hx⟩

lemma Ext.entry (h : Ext f) (i : m) (j : n) :
    Ext (fun z => f z i j) :=
  (h.choose_spec.entry _ _).ext

lemma Ext.const (x : E) : Ext (fun _ => x) := (Reg.const _).ext

lemma Ext.add {u v : ℂ → E} (hu : Ext u) (hv : Ext v) :
    Ext (fun z => u z + v z) := (hu.choose_spec.add hv.choose_spec).ext

lemma Ext.mul {R : Type} [NormedRing R] [NormedAlgebra ℂ R] {u v : ℂ → R}
    (hu : Ext u) (hv : Ext v) :
    Ext (fun z => u z * v z) := (hu.choose_spec.mul hv.choose_spec).ext

lemma Reg.pow {u : ℂ → ℂ} {v} (h : Reg u v) (k : ℕ) :
    Reg (fun z => u z ^ k) (v ^ k) :=
  h.map (analyticAt_id.pow _)

lemma Ext.zpow {k : ℤ} (hk : 0 ≤ k) : Ext (fun z => q z ^ k) := by
  lift k to ℕ using hk
  simp only [zpow_natCast]
  exact (Reg.param.pow _).ext

lemma Ext.scale {f : ℂ → E} (N : ℕ)
    (h : Ext (fun z => q z ^ N • f z)) (k : ℤ)
    (w : Soft imray Complex.im (fun z => q z ^ k • f z)) :
    Ext (fun z => q z ^ k • f z) := by
  obtain ⟨M,m⟩ := exists_nat_ge ((N : ℤ)-k)
  refine Ext.recover M ?_ (q_decay imray_le_high w)
  refine ((Ext.zpow (k := (M:ℤ)+k-N) (by omega)).smul h).cong (.of_forall fun z => ?_)
  dsimp only
  rw [smul_smul,smul_smul, ← zpow_natCast (q z) N, ← zpow_add₀ (q_ne z),
    sub_add_cancel,zpow_add₀ (q_ne z),zpow_natCast]
