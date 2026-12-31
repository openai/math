module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar
public import Mathlib.Data.NNRat.Encodable

/-!
Diagonal persistence and weak completeness criterion for the raw model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

section
variable {f : ℕ → World D} {X : ℕ → Raw p Ls}

theorem diag_liveAt (h : ∀ᶠ i in atTop, (f i).LiveAt t (X i)) :
    ∀ᶠ g in D.diagonal, (diag g f).LiveAt t (splice g X) := by
  unfold LiveAt at *
  filter_upwards [diag_k f,eventually_slow h] with g he h
  rwa [he]

theorem diag_here (h : ∀ᶠ i in atTop, (f i).Here t (X i)) :
    ∀ᶠ g in D.diagonal, (diag g f).Here t (splice g X) := by
  unfold Here at *
  filter_upwards [diag_k f,eventually_slow h] with g he h
  rwa [he]

theorem diag_open (h : ∀ᶠ i in atTop, (f i).Open (X i)) :
    ∀ᶠ g in D.diagonal, (diag g f).Open (splice g X) := by
  unfold Open at *
  filter_upwards [diag_k f,eventually_slow h] with g he h
  rwa [he]

theorem diag_has_step (h : ∀ᶠ i in atTop, (f i).Has (D.step x (X i) b q)) :
    ∀ᶠ g in D.diagonal, (diag g f).Has (D.step x (splice g X) b q) :=
  diag_afford h

theorem diag_has_full (h : ∀ᶠ i in atTop, (f i).Has (D.full x (X i) b)) :
    ∀ᶠ g in D.diagonal, (diag g f).Has (D.full x (splice g X) b) :=
  diag_afford h

theorem diag_firm (h : ∀ᶠ i in atTop, (f i).Firm x (X i) b) :
    ∀ᶠ g in D.diagonal, (diag g f).Firm x (splice g X) b :=
  eventually_countable_forall.mpr fun q => diag_has_step (h.mono fun _ h => h q)

theorem eventually_lt {α : Type*} {F : Filter α} [CountableInterFilter F]
    {p : α → ℝ → Prop} {b : ℝ} (hm : ∀ x, Antitone (p x))
    (h : ∀ d, d < b → ∀ᶠ x in F, p x d) :
    ∀ᶠ x in F, ∀ d, d < b → p x d := by
  have : ∀ᶠ x in F, ∀ d, -b < d → p x (-d) :=
    eventually_gt (fun x _ _ h => hm x (neg_le_neg h))
      (fun _ hd => h _ (by linarith))
  filter_upwards [this] with x hx d hd
  simpa using hx _ (neg_lt_neg hd)

variable [Process] [Helpers]

theorem diag_read_of_lt (h : ∀ d, d < b → ∀ᶠ i in atTop, (f i).Read x (X i) d) :
    ∀ᶠ g in D.diagonal, (diag g f).Read x (splice g X) b := by
  refine eventually_lt (p := fun g => (diag g f).Firm x (splice g X))
    (fun _ _ _ he hv => hv.mono he) (fun d hd => diag_firm ?_)
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  exact (h a ha').mono fun _ hh => hh.firm ha

theorem diag_read (h : ∀ᶠ i in atTop, (f i).Read x (X i) b) :
    ∀ᶠ g in D.diagonal, (diag g f).Read x (splice g X) b :=
  diag_read_of_lt fun _ hd => h.mono fun _ h => h.mono hd.le

theorem diag_full_of_lt (h : ∀ d, d < b → ∀ᶠ i in atTop, (f i).Full x (X i) d) :
    ∀ᶠ g in D.diagonal, (diag g f).Full x (splice g X) b := by
  refine eventually_lt (fun _ _ _ he hv => hv.full_lower he) (fun d hd => diag_has_full ?_)
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  exact (h a ha').mono fun _ hh => hh _ ha

theorem diag_full (h : ∀ᶠ i in atTop, (f i).Full x (X i) b) :
    ∀ᶠ g in D.diagonal, (diag g f).Full x (splice g X) b :=
  diag_full_of_lt fun _ hd => h.mono fun _ h => h.mono hd.le

theorem diag_val_of_lt (h : ∀ d, d < b → ∀ᶠ i in atTop, (f i).Val t (X i) d) :
    ∀ᶠ g in D.diagonal, (diag g f).Val t (splice g X) b := by
  simp only [val_iff, eventually_and] at *
  obtain ⟨a,ha⟩ := exists_lt b
  exact ⟨diag_liveAt (h a ha).1,diag_full_of_lt fun d hd => (h d hd).2⟩

theorem diag_val (h : ∀ᶠ i in atTop, (f i).Val t (X i) b) :
    ∀ᶠ g in D.diagonal, (diag g f).Val t (splice g X) b :=
  diag_val_of_lt fun _ hd => h.mono fun _ h => ⟨h.live,h.read.mono hd.le⟩

end

theorem diagonal [Process] [Helpers] (x : ℕ → Raw p Ls) (b : ℝ)
    (hx : ∀ i, w.Val t (x i) b) (vf budget : ℕ → ℝ)
    (h : ∀ i j, i ≤ j →
      ∃ v, w.Cost v (budget i) ∧ v.Val t (x j - x i) (vf i)) :
    ∃ z, w.Val t z b ∧ ∀ i, ∃ v, w.Cost v (budget i) ∧ v.Val t (z - x i) (vf i) := by
  have base : ∀ᶠ g in D.diagonal, w.Val t (splice g x) b := by
    simpa only [diag_const] using diag_val (.of_forall hx)
  have ext : ∀ᶠ g in D.diagonal, ∀ i,
      ∃ v, w.Cost v (budget i) ∧ v.Val t (splice g x - x i) (vf i) := by
    refine eventually_countable_forall.mpr fun i => ?_
    choose! v hc hv using h i
    filter_upwards [diag_cost ((eventually_ge_atTop i).mono hc),
      diag_val ((eventually_ge_atTop i).mono hv)] with g hc hv
    rw [diag_const] at hc
    exact ⟨_,hc,hv⟩
  obtain ⟨g,hb,he⟩ := (base.and ext).exists
  exact ⟨_,hb,he⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
