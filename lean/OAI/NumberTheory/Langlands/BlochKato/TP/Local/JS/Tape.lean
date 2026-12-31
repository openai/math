module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Repeats.Repetition
import Mathlib.Tactic.Linarith

/-!
# Abstract window repetition for ranks

`Tape`: a system of finite modules on intervals with short exact
cut sequences and slide operators going between prefixes and suffixes
up to arbitrarily small depth errors. A `Signal` is a compatible
endomorphism family commuting with the slides. A joint reading is a
family of signals, e.g. the reads with scalar mask.

* JO: idempotent ranks are proportional to duration.
* JS: joint reading ranks admit error removal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open LinearMap
open Function (Injective Surjective)

structure Tape (E : Point) where
  V : ℝ → ℝ → Type
  [add : ∀ a b, AddCommGroup (V a b)]
  [moduleInst : ∀ a b, Module E.R (V a b)]
  finite {a b} (h : a ≤ b) : E.length (V a b) ≠ ⊤
  inc {a b c} (h : a ≤ b) (k : b ≤ c) : V b c →ₗ[E.R] V a c
  cut {a b c} (h : a ≤ b) (k : b ≤ c) : V a c →ₗ[E.R] V a b
  injective {a b c} (h : a ≤ b) (k : b ≤ c) : Injective (inc h k)
  surjective {a b c} (h : a ≤ b) (k : b ≤ c) : Surjective (cut h k)
  ses {a b c} (h : a ≤ b) (k : b ≤ c) : range (inc h k) = ker (cut h k)
  shift {a b} (h : a ≤ b) : Set (Module.End E.R (V a b))
  via_pre {a b c d} (h : a ≤ b) (k : b ≤ d) (u : a ≤ c) (v : c ≤ d) (lt : d-c < b-a) :
    ∃ s ∈ shift (h.trans k), range (inc u v) ≤ range s ∧ ker (cut h k) ≤ ker s
  via_post {a b c d} (h : a ≤ b) (k : b ≤ d) (u : a ≤ c) (v : c ≤ d) (lt : b-a < d-c) :
    ∃ s ∈ shift (h.trans k), range s ≤ range (inc u v) ∧ ker s ≤ ker (cut h k)

attribute [instance] Tape.add Tape.moduleInst

namespace Tape

variable {E : Point} {T : Tape E}

structure Signal (T : Tape E) where
  f {a b} (h : a ≤ b) : Module.End E.R (T.V a b)
  comm {a b} (h : a ≤ b) (s) : s ∈ T.shift h → Commute (f h) s
  past_inc {a b c} (h : a ≤ b) (k : b ≤ c) :
    f (h.trans k) ∘ₗ T.inc h k = T.inc h k ∘ₗ f k
  past_cut {a b c} (h : a ≤ b) (k : b ≤ c) :
    f h ∘ₗ T.cut h k = T.cut h k ∘ₗ f (h.trans k)

variable {ι : Type} (r : ι → T.Signal) {a b c d : ℝ}

/-- Joint reading column. -/
def joint (h : a ≤ b) : T.V a b →ₗ[E.R] (ι → T.V a b) :=
  pi (fun i => (r i).f h)

private lemma prefix_rank (h : a ≤ b) (k : b ≤ d) :
    E.rk (piMap (fun _ => T.cut h k) ∘ₗ joint r (h.trans k)) =
      E.rk (joint r h) := by
  rw [← E.rk_comp_surjective (joint r h) _ (T.surjective h k)]
  refine congrArg E.rk ?_
  ext x i
  exact congr($(((r i).past_cut h k).symm) x)

private lemma suffix_rank (u : a ≤ c) (v : c ≤ d) :
    E.rk (joint r (u.trans v) ∘ₗ T.inc u v) = E.rk (joint r v) := by
  let lift := piMap (fun _ : ι => T.inc u v)
  have inj : Injective lift := fun _ _ e =>
    funext fun i => T.injective u v (congrFun e i)
  rw [← E.rk_comp_injective lift (joint r v) inj]
  refine congrArg E.rk ?_
  ext x i
  exact congr($((r i).past_inc u v) x)

/-- Column with shift before/after. -/
private lemma shift_eq (h : a ≤ d) {s} (hs : s ∈ T.shift h) :
    joint r h ∘ₗ s = piMap (fun _ => s) ∘ₗ joint r h := by
  ext x i
  exact congr($((r i).comm h s hs) x)

private lemma pi_ker {A B C X : Type}
    [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
    [AddCommGroup C] [Module E.R C] [AddCommGroup X] [Module E.R X]
    {f : A →ₗ[E.R] B} {g : A →ₗ[E.R] C} (h : ker f ≤ ker g)
    (z : X →ₗ[E.R] (ι → A)) :
    ker (piMap (fun _ => f) ∘ₗ z) ≤ ker (piMap (fun _ => g) ∘ₗ z) :=
  fun _ hx => mem_ker.mpr (funext fun i =>
    mem_ker.mp (h (mem_ker.mpr (congrFun (mem_ker.mp hx) i))))

theorem repeats {f : ℝ → ℝ → ℝ}
    (defn : ∀ {a b} (h : a ≤ b), f a b = E.rk (joint r h)) :
    Repeats f where
  nonneg h := by rw [defn h]; exact E.rk_nonneg _
  superadd h k := by
    rw [defn h, defn k, defn (h.trans k), add_comm, ← prefix_rank r h k, ← suffix_rank r h k]
    refine E.rk_pair _ _ _ ?_ (T.finite (h.trans k))
    ext x i
    change T.cut h k (((r i).f (h.trans k) ∘ₗ _) x) = 0
    rw [(r i).past_inc]
    exact mem_ker.mp ((T.ses h k).le ⟨_,rfl⟩)
  pre h k u v lt := by
    -- Get suffix from prefix, via shift.
    obtain ⟨s,hs,i,j⟩ := T.via_pre h k u v lt
    rw [defn v, defn h, ← prefix_rank r h k, ← suffix_rank r u v]
    refine le_trans (b := E.rk (joint r (h.trans k) ∘ₗ s)) ?_ ?_
    · refine E.rk_le_of_range ?_ (T.finite (h.trans k))
      rw [range_comp, range_comp]
      exact Submodule.map_mono i
    · rw [shift_eq r _ hs]
      exact E.rk_le_of_ker (pi_ker j _) (T.finite (h.trans k))
  post h k u v lt := by
    obtain ⟨s,hs,i,j⟩ := T.via_post h k u v lt
    rw [defn h, defn v, ← prefix_rank r h k, ← suffix_rank r u v]
    refine le_trans (b := E.rk (joint r (h.trans k) ∘ₗ s)) ?_ ?_
    · rw [shift_eq r _ hs]
      exact E.rk_le_of_ker (pi_ker j _) (T.finite (h.trans k))
    · refine E.rk_le_of_range ?_ (T.finite v)
      rw [range_comp, range_comp]
      exact Submodule.map_mono i

def rank (a b : ℝ) : ℝ :=
  if h : a ≤ b then E.rk (joint r h) else 0

namespace Signal

variable (m : T.Signal)

/-- Rank of single signal, extended by zero. -/
def value (a b : ℝ) : ℝ :=
  if h : a ≤ b then E.rk (m.f h) else 0

def Idem : Prop :=
  ∀ {a b} (h : a ≤ b), m.f h * m.f h = m.f h

lemma slides (hm : m.Idem) : Slides m.value := by
  have defn {a b} (h : a ≤ b) :
      m.value a b = E.rk (joint (fun _ : Unit => m) h) := by
    rw [value, dite_eq_left h]
    refine E.rk_eq_of_ker ?_
    ext x
    rw [mem_ker, mem_ker]
    exact ⟨fun e => funext fun _ => e, fun e => congrFun e ()⟩
  apply (repeats (fun _ => m) defn).slides
  intro a b c h k
  simp only [value, dite_eq_left h, dite_eq_left k, dite_eq_left (h.trans k)]
  rw [add_comm]
  exact (E.rk_filtered_idem _ _ (T.injective h k) (T.surjective h k) (T.ses h k)
    (m.past_inc h k) (m.past_cut h k) (hm _) (T.finite (h.trans k))).symm

lemma linear (hm : m.Idem) (h : a ≤ b) :
    E.rk (m.f h) = (b-a) * E.rk (m.f zero_le_one) := by
  simpa [value, h] using (m.slides hm).linear h

end Signal

theorem remove (m : T.Signal) (hm : m.Idem)
    {A B : ℝ} (hA : 0 ≤ A)
    {a b : ℝ} (h : a ≤ b)
    (upper : ∃ C, ∀ u (k : u ≤ a),
      A * E.rk (joint r (k.trans h)) ≤ B * E.rk (m.f (k.trans h)) + C) :
    A * E.rk (joint r h) ≤ B * E.rk (m.f h) := by
  have hr : Repeats (rank r) := repeats r (fun h => dite_eq_left h)
  suffices A * rank r a b ≤ B * m.value a b by simpa [rank, Signal.value, h]
  obtain ⟨C,k⟩ := upper
  refine hr.remove (m.slides hm) hA h ⟨C,fun u hu => ?_⟩
  simpa [rank, Signal.value, hu.trans h] using k u hu

/-- Detect a signal mask by reaching the last unit of tail through
a test D. If a capacity inequality says D has too-small relative
rank, the whole mask has rank zero, at *all* durations. -/
theorem Signal.kill (m : T.Signal) (hm : m.Idem)
    {S : ℝ} (h : 0 ≤ S-1) (h' : S-1 ≤ S)
    (D : Module.End E.R (T.V 0 S))
    (reach : ∀ z, T.cut h h' z = 0 → m.f (h.trans h') z ∈ range D)
    {q cost : ℝ} (hq : 0 ≤ q) (lt : cost * S < q)
    (capacity : q * E.rk D ≤ cost * E.rk (m.f (h.trans h')))
    (hab : a ≤ b) :
    E.rk (m.f hab) = 0 := by
  have detect : E.rk (m.f h') ≤ E.rk D := by
    rw [← E.rk_comp_injective _ _ (T.injective h h'), ← m.past_inc h h']
    apply E.rk_le_of_range _ (T.finite (h.trans h'))
    rintro _ ⟨x,rfl⟩
    exact reach _ (mem_ker.mp ((T.ses h h').le ⟨_,rfl⟩))
  rw [m.linear hm, sub_zero] at capacity
  rw [m.linear hm, sub_sub_cancel, one_mul] at detect
  have zero : E.rk (m.f zero_le_one) ≤ 0 := by
    by_contra! pos
    have := (mul_le_mul_of_nonneg_left detect hq).trans capacity
    linarith only [this, mul_lt_mul_of_pos_right lt pos]
  rw [m.linear hm, le_antisymm zero (E.rk_nonneg _), mul_zero]

end Tape
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
