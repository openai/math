module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Cuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Reflection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSlice
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Analysis.Real.Cardinality

/-!
# Numerical profiles
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R S : Arith}

def mass (s : Side) {X : s.cat R} (U : Sb X) : ℝ :=
  match s with
  | .c => R.deg U.obj
  | .g => R.rank U.obj

theorem mass_map (m : Map R S) (s : Side) {X : s.cat R} (U : Sb X) :
    mass s ((s.functor m).toAF.sub U) = mass s U :=
  match s with
  | .c => m.deg_subC U
  | .g => m.rk_subG U

/-- Profile of a subobject over a countable sequence of others. -/
def prof (s : Side) {X : s.cat R} (U : ℕ → Sb X) (V : Sb X) :=
  (mass s V, fun n => mass s (U n ⊓ V))

theorem prof_map (m : Map R S) (s : Side) {X : s.cat R} (U : ℕ → Sb X) (V : Sb X) :
    prof s (fun n => (s.functor m).toAF.sub (U n)) ((s.functor m).toAF.sub V) =
      prof s U V := by
  simp only [prof, ← (side_exact m s).sub_inf, mass_map]

/-- Profile of a coherent subobject over generic cuts. -/
def record (A : R.Bundle) (U : ℕ → A.Cut) (V : Sb A.obj) :=
  (R.deg V.obj, prof .g U (A.fiber V))

theorem record_map (m : Map R S) (A : R.Bundle) (U : ℕ → A.Cut) (V : Sb A.obj) :
    record (m.bundle A) (fun n => m.g.sub (U n)) (m.c.sub V) = record A U V := by
  simp only [record, m.deg_subC, m.fiber_sub_eq]
  exact congrArg _ (prof_map m .g U _)

def CompleteProfiles (D : Set R.Token) : Prop :=
  ∀ (s : Side) (X : s.cat R), Token.obj s X ∈ D →
    ∀ (U : ℕ → Sb X), (∀ n, Has D s (U n)) →
      ∀ p, p ∈ range (prof s U) → ∃ V, Has D s V ∧ prof s U V = p

theorem profiles : ∀ᶠ D in test R, CompleteProfiles D := by
  apply test_of
  · unfold CompleteProfiles
    ec_reflect
    · exact has_ranges.seq
    · simp [mk_real]
    · exact has_reflect _
  · rintro D w s X hx U h _ ⟨V, rfl⟩
    exact w.seq_stable id X _
      (fun Y Z => ∃ V' : Sb Y, Has D s V' ∧ prof s Z V' = prof s U V)
      (w.stationary_obj.mp hx) U h _ (fun _ _ => HEq.rfl)
      fun i => ⟨_, w.gives i s V, prof_map _ s _ _⟩

def CompleteRecords (D : Set R.Token) : Prop :=
  ∀ (A : R.Bundle), A.token ∈ D →
    ∀ (U : ℕ → A.Cut), (∀ n, Has D .g (U n)) →
      ∀ p, p ∈ range (record A U) → ∃ V, Has D .c V ∧ record A U V = p

theorem records : ∀ᶠ D in test R, CompleteRecords D := by
  apply test_of
  · unfold CompleteRecords
    ec_reflect
    · exact Ranges.token Bundle.token_injective
    · exact (has_ranges (s := .g)).seq
    · simp [mk_real]
    · exact has_reflect _
  · rintro D w A ha U h _ ⟨V, rfl⟩
    exact w.seq_stable (s := .g) Bundle.gen A (fun i => (w.f i).bundle A)
      (fun B Z => ∃ V', Has D .c V' ∧ record B Z V' = record A U V)
      ((w.fixed ha).mono fun _ hi => Bundle.token_injective hi) U h _ (fun _ _ => HEq.rfl)
      fun i => ⟨_, w.gives i .c V, record_map (w.f i) _ _ _⟩

variable {m : Map S R} (inj : Injective m.token)
include inj

theorem CompleteProfiles.realize (h : CompleteProfiles (range m.token)) (s : Side)
    {X : s.cat S} (U : ℕ → Sb X) (V : Sb (s.functor m X)) :
    ∃ Z, prof s U Z = prof s (fun n => (s.functor m).toAF.sub (U n)) V := by
  obtain ⟨_, hv, pv⟩ := h s _ ⟨.obj s X, rfl⟩ _ (fun n => has_image m s (U n)) _
    (mem_range_self V)
  obtain ⟨Z, rfl⟩ := has_lift inj hv
  exact ⟨Z, (prof_map m s U Z).symm.trans pv⟩

theorem CompleteRecords.realize (h : CompleteRecords (range m.token)) (A : S.Bundle)
    (U : ℕ → A.Cut) (V : Sb (m.bundle A).obj) :
    ∃ Z, record A U Z = record (m.bundle A) (fun n => m.g.sub (U n)) V := by
  obtain ⟨_, hv, pv⟩ := h (m.bundle A) ⟨_, m.token_bundle A⟩ _
    (fun n => has_image m .g (U n)) _ (mem_range_self V)
  obtain ⟨Z, rfl⟩ := has_lift inj (s := .c) (X := A.obj) hv
  exact ⟨Z, (record_map m _ U Z).symm.trans pv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
