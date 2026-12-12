/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.RingTheory.Kaehler.Basic
Copyright (c) 2020 Nicolò Cavalleri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolò Cavalleri, Andrew Yang
-/

module

import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
public import OAI.AlgebraicGeometry.ZilberPink.Period.Poly
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-!
# Presenting the connection

A polynomial one-form encoding the connection exists, adapted to the
de Rham grades.
Also, the condition for a presentation on each entry.
Uses Overlay and standard Kähler theory as in *Arithmetic estimates*.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open KaehlerDifferential

variable {H : Hall} {n i : Type} [Fintype n] [DecidableEq n] [Fintype i]
    {V : Panel 2 H n} {x : i → H.A} {ω : Form i n}

private def row (x : i → H.A) (p : i → MvPolynomial i H.E) : Ω[H.A⁄ℚ] :=
  ∑ k, MvPolynomial.aeval x (p k) • D ℚ H.A (x k)

omit [Fintype n] [DecidableEq n] in
private lemma row_hit {p : i → MvPolynomial i H.E} {r c : n}
    (h : ∀ k, complexify (p k) = ω k r c) (g : Plot H) :
    g.hit (row x p) = ω.atVec (H.eval (g.pt 0) ∘ x)
      (fun k => g.hit (D ℚ H.A (x k))) r c := by
  simp only [map_sum, Matrix.smul_apply, smul_eq_mul, map_apply,
    row, Form.atVec, Matrix.sum_apply, map_smulₛₗ, eval_aeval, h, mul_comm]

lemma Gives.conn (hg : Gives V x ω) (p : i → MvPolynomial i H.E) (r c)
    (hp : ∀ k, complexify (p k) = ω k r c) :
    (∑ k, MvPolynomial.aeval x (p k) • D ℚ H.A (x k)) = V.conn r c := by
  apply sub_eq_zero.mp
  apply Plot.detect
  intro g
  rw [map_sub, sub_eq_zero]
  exact (row_hit hp g).trans (congrArg (fun M => M r c) (hg g)).symm

lemma D_E (a : H.E) : D ℚ H.A (algebraMap H.E H.A a) = 0 := by
  apply Plot.detect
  intro g
  have := g.der (algebraMap H.E H.A a)
  have h (s) : H.eval s (algebraMap H.E H.A a) = a := (H.loc s).commutes a
  simp only [h] at this
  exact this.unique (hasDerivAt_const ..)

omit [Fintype i] in
lemma span_D (hx : Algebra.adjoin H.E (Set.range x) = ⊤) :
    Submodule.span H.A (Set.range (D ℚ H.A ∘ x)) = ⊤ := by
  apply top_unique
  rw [← span_range_derivation, Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  have : a ∈ Algebra.adjoin H.E (Set.range x) := hx ▸ trivial
  induction this using Algebra.adjoin_induction with
  | mem _ ha =>
    obtain ⟨k,rfl⟩ := ha
    exact Submodule.subset_span ⟨k,rfl⟩
  | algebraMap => rw [D_E]; exact zero_mem _
  | add _ _ _ _ h t => rw [map_add]; exact add_mem h t
  | mul _ _ _ _ h t =>
    rw [Derivation.leibniz]
    exact add_mem (SMulMemClass.smul_mem _ t) (SMulMemClass.smul_mem _ h)

open FlagInterpolation Filter

lemma conn_sparse {d : n → ℤ} (hv : V.Sound)
    (hF : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) (r c)
    (hc : d r < d c - 1) : V.conn r c = 0 := by
  apply Plot.detect
  intro g
  have der : HasDerivAt (fun z a => (V.P (g.pt z)).val a c)
      (fun a => ((V.P (g.pt 0)).val * V.conn.map g.hit) a c) 0 :=
    hasDerivAt_pi.mpr (fun a => hv.conn g a c)
  have hf (s : H.Mark) : (fun a => (V.P s).val a c) ∈ (V.fiber s).F (d c) := by
    rw [hF]
    refine ⟨Pi.single c 1, mem_std.mpr ?_, ?_⟩
    · intro i hi
      have : i ≠ c := ne_of_apply_ne d hi.ne
      simp [this]
    · simp; rfl
  have h := hv.griff g (d c) _ _ der (Eventually.of_forall fun _ => hf _)
  rw [hF] at h
  obtain ⟨u,hu,e⟩ := h
  change (V.P (g.pt 0)).val *ᵥ u = (V.P (g.pt 0)).val *ᵥ (fun a => g.hit (V.conn a c)) at e
  have eu : u = _ := mulVec_injective_of_isUnit (V.P _).isUnit e
  subst u
  exact mem_std.mp hu _ hc

lemma exists_form {d : n → ℤ} (hx : Algebra.adjoin H.E (Set.range x) = ⊤)
    (hv : V.Sound)
    (hF : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) :
    ∃ ω : Form i n, ω.over H.E ∧ Gives V x ω ∧ ω.adapted d := by
  have each (r c : n) : ∃ p, row x p = V.conn r c ∧ (d r < d c - 1 → p = 0) := by
    by_cases hc : d r < d c - 1
    · exact ⟨0, by simp [row, conn_sparse hv hF r c hc], fun _ => rfl⟩
    have : V.conn r c ∈ Submodule.span H.A (Set.range (D ℚ H.A ∘ x)) := by
      rw [span_D hx]
      trivial
    obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp this
    choose p hp using fun k => surj_aeval hx (f k)
    refine ⟨p, ?_, (hc · |>.elim)⟩
    simpa [row,hp] using hf
  choose p hp ha using each
  let ω : Form i n := fun k => .of fun r c => complexify (p r c k)
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro k r c m
    simp [ω, coeff_complexify]
  · intro g
    ext r c
    rw [map_apply, ← hp]
    exact row_hit (fun _ => rfl) g
  · intro k r c h
    simp [ω, ha r c h]

end OAI.AlgebraicGeometry.ZilberPink.Period
