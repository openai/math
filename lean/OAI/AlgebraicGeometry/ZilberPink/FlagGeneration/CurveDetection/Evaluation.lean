/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Algebra.Algebra.Rat
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yury Kudryashov
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine
public import Mathlib.FieldTheory.Separable
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# Evaluations on polynomial ring and coprimality
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {S T : Hall}

open Polynomial

def ev (s : S.Pt) (z : ℂ) : Polynomial S.A →+* ℂ :=
  (evalRingHom z).comp (mapRingHom s.toRingHom)

lemma ev_apply (s : S.Pt) (z : ℂ) (p) :
    ev s z p = (p.map s.toRingHom).eval z := rfl

lemma ev_C (s : S.Pt) (z : ℂ) (x) : ev s z (C x) = s x := by
  rw [ev_apply,map_C,eval_C]; rfl

lemma ev_X (s : S.Pt) (z : ℂ) : ev s z X = z := by rw [ev_apply,map_X,eval_X]

lemma ev_map (f : Hom T S) (s : T.Pt) z (p : Polynomial S.A) :
    ev s z (p.map f.ψ) = ev (f.pt s) z p := by
  rw [ev_apply,Polynomial.map_map]; rfl

lemma coprime_iff (p q : Polynomial S.A) :
    IsCoprime p q ↔ ∀ (s : S.Pt) z, ev s z p = 0 → ev s z q ≠ 0 := by
  constructor
  · intro h s z e
    have := h.map (ev s z)
    rw [e,isCoprime_zero_left] at this
    exact this.ne_zero
  · intro h
    refine Sol.coprime_of_forall (algebraMap S.E ℂ) fun t => ?_
    let s : S.Pt := ⟨t.toRingHom.comp C, t.commutes⟩
    have e : ev s (t X) = t.toRingHom :=
      Polynomial.ringHom_ext (fun _ => ev_C ..) (ev_X ..)
    change t.toRingHom p = 0 → t.toRingHom q ≠ 0
    rw [← e]; exact h _ _

lemma sep_iff (p : Polynomial S.A) :
    p.Separable ↔ ∀ (s : S.Pt) z, ev s z p = 0 → ev s z (derivative p) ≠ 0 :=
  coprime_iff ..

lemma sep_mul {p q : Polynomial S.A} (hp : p.Separable) (hq : q.Separable)
    (h : ∀ (s : S.Pt) z, ev s z p = 0 → ev s z q ≠ 0) :
    (p*q).Separable := hp.mul hq ((coprime_iff ..).mpr h)

lemma map_q {A B F : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (q : ℚ) :
    f (algebraMap ℚ A q) = algebraMap ℚ B q :=
  DFunLike.congr_fun (Subsingleton.elim ((RingHomClass.toRingHom f).comp (algebraMap ℚ A))
    (algebraMap ℚ B)) q

lemma cast_q {A F : Type} [Ring A] [Algebra ℚ A] [FunLike F A ℂ] [RingHomClass F A ℂ]
    (f : F) (q : ℚ) :
    f (algebraMap ℚ A q) = (q : ℂ) :=
  map_q ..

lemma map_unit_inv {A F : Type} [Monoid A] [FunLike F A ℂ] [MonoidHomClass F A ℂ]
    (f : F) {a : A} (h : IsUnit a) : f h.unit⁻¹.val = (f a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul,h.val_inv_mul,map_one])

lemma hall_ext {x y : S.A} (h : ∀ s : S.Pt, s x = s y) : x = y :=
  Sol.eq_of_forall _ h
