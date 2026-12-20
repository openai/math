module
public import OAI.NumberTheory.EllipticRank.LEX.Entropy
public import OAI.NumberTheory.EllipticRank.ANG.Core

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {I : Type} [Finite I]
variable {A : Type}

lemma agree_pi {A : I → Type} [∀ i, AddCommGroup (A i)] {f g : E.Ω → ∀ i, A i}
    (h : ∀ i, Agree (fun t => f t i) (fun t => g t i)) :
    Agree f g := fun R d => .pi fun i => h i R d

lemma agreed_at [AddCommGroup A] {f g : E.Ω → A} (h : Agree f g) (d) (τ : E.lex.Trace) :
    τ.May (tap g d) (tap f d) :=
  may fun _ j => (Realm.has_tap d).mpr (h.holds ((Realm.has_tap d).mp j))

section Finsum
variable {x : I → E.Ω → A}

lemma typed_fin [AddCommMonoid A] {k : Sector ι} (h : ∀ i, Typed k (x i)) :
    Typed k (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

lemma color_fin [AddCommMonoid A] (h : ∀ i, Colorful (x i)) :
    Colorful (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

lemma agree_fin [AddCommGroup A] {y : I → E.Ω → A} (h : ∀ i, Agree (x i) (y i)) :
    Agree (∑ᶠ i, x i) (∑ᶠ i, y i) := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

lemma holds_fin [AddCommMonoid A] {R : Realm E} {p : Temp ι} (h : ∀ i, R.Holds (x i) p) :
    R.Holds (∑ᶠ i, x i) p := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

end Finsum

variable {τ : E.lex.Trace} {X : Exact E.Ω}

lemma proj_live {m : ℕ} [NeZero m] {f : E.Ω → ZMod m} (k : Sector ι)
    (h : Colorful f) (l : τ.Live X f) :
    τ.Live X (proj k f) := by
  refine Knows.trans ?_ l
  refine Knows.mk' (fun _ b => Based.exact_iff.mpr (proj_on k h (Based.exact_iff.mp b))) fun d => ?_
  exact may fun _ j => (Realm.has_tap d).mpr (proj_holds k h ((Realm.has_tap d).mp j))

variable {F : Env} {σ : F.Trace} {Y : Exact F.Ω}

lemma live_zero [Zero A] : σ.Live Y (0 : F.Ω → A) :=
  .le (Test.exact_le.mpr fun _ _ _ => rfl)

lemma live_fin [AddCommMonoid A] {x : I → F.Ω → A} (l : ∀ i, σ.Live Y (x i)) :
    σ.Live Y (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_induction _ _ (fun _ _ h j => h.map₂ j (· + ·)) live_zero (fun i _ => l i)
