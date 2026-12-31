module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Basic.Real.Basic

/-!
Box volume conventions for Rect. Widths `Weight` at a given box, normalizations
`b` agreeing almost everywhere. `coeff I` formal multi-derivative of volume
on axes in `I` (at sufficiently high widths there).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

@[ext]
structure Weight where
  b : ℕ → ℝ
  w : ℕ → ℝ
  c : ℝ
  pos : ∀ i, 0 < b i
  fin : {i | w i ≠ b i}.Finite
  nn : 0 ≤ c

namespace Weight

variable (t : Weight)

def lift (d : ℕ →₀ ℝ) : Weight := {t with
  w := fun i => t.w i + d i
  fin := (t.fin.union d.support.finite_toSet).subset (by
    intro i h
    change t.w i + d i ≠ t.b i at h
    change t.w i ≠ t.b i ∨ i ∈ d.support
    by_cases q : d i = 0
    · left; rwa [q, add_zero] at h
    · exact Or.inr (Finsupp.mem_support_iff.mpr q)) }

theorem lift_w (d) (i) : (t.lift d).w i = t.w i + d i := rfl

theorem lift_zero : t.lift 0 = t := by
  refine Weight.ext rfl ?_ rfl
  funext i; rw [lift_w, Finsupp.zero_apply, add_zero]

theorem lift_lift (d e) : (t.lift d).lift e = t.lift (d + e) := by
  refine Weight.ext rfl ?_ rfl
  funext i; rw [lift_w, lift_w, lift_w, Finsupp.add_apply, add_assoc]

def factors (I : Finset ℕ) (i : ℕ) :=
  (if i ∈ I then (1 : ℝ) else max (t.w i) 0) / t.b i

def coeff (I : Finset ℕ) := t.c * ∏ᶠ i, t.factors I i

def vol := t.coeff ∅

theorem finite_factors (I : Finset ℕ) : (t.factors I).HasFiniteMulSupport :=
  (t.fin.union I.finite_toSet).subset (by
    intro i h
    change t.w i ≠ t.b i ∨ i ∈ I
    by_cases a : i ∈ I
    · exact Or.inr a
    left
    intro e
    apply h
    rw [factors, ite_eq_right a, e, max_eq_left (t.pos i).le, div_self (t.pos i).ne'])

theorem coeff_nn (I) : 0 ≤ t.coeff I := by
  refine mul_nonneg t.nn (finprod_nonneg fun i => div_nonneg ?_ (t.pos i).le)
  split
  · exact zero_le_one
  · exact le_max_right _ _

theorem coeff_congr {s : Weight} {I} (hc : t.c = s.c) (hb : t.b = s.b)
    (hw : ∀ i, i ∉ I → t.w i = s.w i) : t.coeff I = s.coeff I := by
  unfold coeff; rw [hc]; congr 1
  refine finprod_congr fun i => ?_
  rw [factors, factors, hb]
  split
  · rfl
  · rename_i h; rw [hw _ h]

theorem coeff_split {i : ℕ} {I : Finset ℕ} (hi : i ∉ I) :
    t.coeff I = max (t.w i) 0 * t.coeff (insert i I) := by
  let f (j : ℕ) := if j = i then max (t.w i) 0 else 1
  have fs : f.HasFiniteMulSupport := (Set.finite_singleton i).subset (by
    intro j h
    exact by_contra fun q => h (ite_eq_right q))
  have e (j) : t.factors I j = f j * t.factors (insert i I) j := by
    by_cases q : j = i
    · subst j
      rw [factors, ite_eq_right hi, factors, ite_eq_left (Finset.mem_insert_self ..), ← mul_div_assoc]
      simp only [f, ↓reduceIte, mul_one]
    · simp only [factors, Finset.mem_insert, f, q, false_or, ↓reduceIte, one_mul]
  rw [coeff, finprod_congr e, finprod_mul_distrib fs (t.finite_factors _),
    finprod_eq_single f i (fun _ h => ite_eq_right h), mul_left_comm]
  simp only [f, ↓reduceIte, coeff]

theorem vol_one (i) : t.vol = max (t.w i) 0 * t.coeff {i} :=
  t.coeff_split (Finset.notMem_empty _)

theorem vol_two {i j} (ne : i ≠ j) :
    t.vol = max (t.w i) 0 * max (t.w j) 0 * t.coeff {i,j} := by
  rw [vol_one t j, coeff_split t (mt Finset.mem_singleton.mp ne),
    mul_left_comm, ← mul_assoc]

end Weight

abbrev Box (P : Type*) [Zero P] := ℕ →₀ P

class Fuel (P : Type*) [AddCommGroup P] where
  mass : P →+ ℝ

export Fuel (mass)

variable {P : Type*} [AddCommGroup P] [Fuel P]

def drift : Box P →+ Box ℝ := Finsupp.mapRange.addMonoidHom mass

theorem drift_apply (B : Box P) (i) : drift B i = mass (B i) := rfl

def Weight.atBox (t : Weight) (B : Box P) := t.lift (drift B)

theorem Weight.atBox_w (t : Weight) (B : Box P) (i) :
    (t.atBox B).w i = t.w i + mass (B i) := rfl

theorem Weight.atBox_add (t : Weight) (B C : Box P) :
    t.atBox (B + C) = (t.atBox B).atBox C := by
  rw [atBox, atBox, atBox, map_add, lift_lift]

theorem Weight.atBox_zero (t : Weight) :
    t.atBox (0 : Box P) = t := by rw [atBox, map_zero, lift_zero]

theorem Weight.atBox_congr (t : Weight) {B C : Box P} {I}
    (h : ∀ i, i ∉ I → B i = C i) :
    (t.atBox B).coeff I = (t.atBox C).coeff I :=
  (t.atBox B).coeff_congr rfl rfl fun i hi => by rw [atBox_w, atBox_w, h i hi]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
