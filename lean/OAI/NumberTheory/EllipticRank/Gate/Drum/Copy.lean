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

/-- Can pay to increase tap depth at the given rate. -/
structure Cheap {F : Env} {A : Type} (f : F.Ω → A) (cap : ℝ) : Prop where
  climb (τ : F.Trace) {a b} : a ≤ b → τ.May (tap f b) (tap f a) ((b-a)*cap)

namespace Cheap
variable {F : Env} {A B : Type} {f : F.Ω → A} {cap : ℝ}

lemma unit (h : Cheap f cap) (τ : F.Trace) : τ.May (tap f 1) (tap f) cap := by
  simpa using h.climb τ zero_le_one

lemma H {τ : F.Trace} {X : Exact F.Ω}
    (h : Cheap f cap) (g : τ.Good X) (l : τ.Live X f) : τ.H X f ≤ cap :=
  g.H_cap l (by simpa using (h.unit τ).trans (l.may 0))

lemma mono (h : Cheap f cap) {p} (l : cap ≤ p) : Cheap f p :=
  ⟨fun τ _ _ e => (h.climb τ e).mono (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr e))⟩

lemma reflect {p : A → B} (hinj : Function.Injective p)
    (h : Cheap (p ∘ f) cap) : Cheap f cap where
  climb τ _ _ l :=
    ((h.climb τ l).up (Test.exact_le.mpr fun _ _ a => congrArg p (a.eq le_rfl))).down
      (Test.exact_le.mpr fun _ _ a => hinj (a.eq le_rfl))

variable {I : Type} {V : I → Type} {g : F.Ω → ∀ i, V i}

lemma pi' [Fintype I] {c : I → ℝ} (h : ∀ i, Cheap (fun x => g x i) (c i)) :
    Cheap g (∑ i, c i) where
  climb τ a b l := by
    rw [Finset.mul_sum]
    refine May.down (May.sum fun i _ => ((h i).climb τ l).up
      (Test.exact_le.mpr fun _ _ k => congrFun (k.eq le_rfl) i)) ?_
    exact Test.exact_le.mpr fun _ _ k => funext fun i =>
      k.eq (Test.le_total (fun j => tap (fun x => g x j) b) i)

lemma pi [Finite I] {c : I → ℝ} (h : ∀ i, Cheap (fun x => g x i) (c i)) :
    Cheap g (∑ᶠ i, c i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact pi' h

/-- Typed signals are cheap at the sector capacity rate. -/
lemma typed {x : E.Ω → A} [Finite A] {k : Sector ι} (h : Typed k x) :
    Cheap x (k.mass * Real.log (Nat.card A) * (E.D / E.Z)) where
  climb τ _ _ le := by
    refine May.cap τ ?_ le
    filter_upwards [h.hue] with c hc
    apply mul_le_mul_of_nonneg_right _ (div_pos E.D_pos E.Z_pos).le
    rw [Kit.ent_eq]
    refine hc.capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
    exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective)
