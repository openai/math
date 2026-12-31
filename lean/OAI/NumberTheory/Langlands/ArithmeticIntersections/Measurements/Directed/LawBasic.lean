module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-! Elementary lemmas using the price rules. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Tensor (Format)

variable {L K : Type}

section
variable {M : Type} [AddCommMonoid M] {r : L → Option K} {f : L → M} {k : K}

theorem eraseSum_zero (h : ∀ l, r l = some k → f l = 0) :
    eraseSum r f k = 0 := by
  classical
  unfold eraseSum
  have : (fun l => if r l = some k then f l else 0) = (fun _ => 0) := by
    funext l; split
    · exact h l ‹_›
    · rfl
  rw [this, finsum_zero]

theorem eraseSum_eq_single (l : L) (hl : r l = some k)
    (h : ∀ i, r i = some k → i ≠ l → f i = 0) :
    eraseSum r f k = f l := by
  classical
  unfold eraseSum
  rw [finsum_eq_single _ l, ite_eq_left hl]
  intro i hi
  split
  · exact h i ‹_› hi
  · rfl

@[simp] theorem eraseSum_id (f : L → M) : eraseSum some f = f :=
  funext fun l => eraseSum_eq_single l rfl fun _ h ne => (ne (Option.some.inj h)).elim

end

theorem Erasure.total {S : Type} {F : Format S L} {G : Format S K}
    {live : L → Prop} {q : L → K}
    (h : ∀ i j, live i → live j → ∀ x, F.eqAt x i j → G.eqAt x (q i) (q j)) :
    Erasure F G live (fun i => some (q i)) where
  drop := by simp
  localize := by
    intro i j hi hj k l hik hjl
    cases hik; cases hjl
    exact h i j hi hj

variable {C : Ac.{0}} [Tensor C] {A B A' B' : Ports C} {good : C → Prop}

theorem Runs.eraseSum [Finite L] {f : L → Mor A.obj B.obj}
    (h : ∀ i, Runs A B (f i)) (r : L → Option K) (k : K) :
    Runs A B (eraseSum r f k) := by
  classical
  apply finsum
  intro i
  split
  · exact h i
  · exact zero _ _

namespace Allowed

variable {S : Type} {F : Format S L} {G : Format S K} {s : L → ℝ} {t : K → ℝ}

theorem zero (a : A.Good good) (b : B.Good good) (hs : F.LocalSum s) :
    Allowed good A B F s 0 :=
  ⟨a, b, hs, fun _ => Runs.zero _ _⟩

theorem tensor {f g} (hf : Allowed good A B F s f) (hg : Allowed good A' B' G t g) :
    Allowed good (A ⊗ₚ A') (B ⊗ₚ B') (F.prod G)
      (fun i => s i.1 + t i.2) (fun i => f i.1 ⊗ₐ g i.2) :=
  ⟨hf.source.pair hg.source, hf.target.pair hg.target, hf.scores.prod hg.scores,
   fun _ => (hf.runs _).tensor (hg.runs _)⟩

theorem seq {D : Ports C} {f g} (hf : Allowed good A B F s f) (hg : Allowed good B D G t g) :
    Allowed good A D (F.prod G) (fun i => s i.1 + t i.2) (fun i => f i.1 ≫ₐ g i.2) :=
  ⟨hf.source, hg.target, hf.scores.prod hg.scores, fun _ => (hf.runs _).seq (hg.runs _)⟩

theorem rewire {f a b} (hf : Allowed good A B F s f) (ha : Rewire A' A a) (hb : Rewire B B' b) :
    Allowed good A' B' F s (fun i => a.hom ≫ₐ f i ≫ₐ b.hom) :=
  ⟨(ha.good_iff good).mpr hf.source, (hb.good_iff good).mp hf.target, hf.scores,
   fun i => (Runs.rewire ha).seq ((hf.runs i).seq (Runs.rewire hb))⟩

theorem trivial (S : Type) {f} (a : A.Good good) (b : B.Good good) (hf : Runs A B f) :
    Allowed good A B (Format.triv : Format S Unit) 0 (fun _ => f) :=
  ⟨a, b, .const _, fun _ => hf⟩

end Allowed

namespace Price.Law

variable {H : Type} [Zero H] {F : Format (H × ℝ) L} {G : Format (H × ℝ) K}
  {s : L → ℝ} {t : K → ℝ} {p : Price C H} (hp : p.Law good)
include hp

theorem good_obj (h : A.Good good) : good A.obj := by
  induction A using Ports.induction with
  | one => exact hp.good_unit
  | leaf => exact h ()
  | pair _ _ ih jh => exact hp.good_tensor (ih h.left) (jh h.right)

variable [Finite L] [Finite K]

theorem erase_le {f} (hf : Allowed good A B F s f)
    (r : L → Option K) (hr : Erasure F G (fun i => f i ≠ 0) r)
    (ht : G.LocalSum t) (hle : ∀ i, f i ≠ 0 → ∀ k, r i = some k → t k ≤ s i) :
    p.val A B G t (eraseSum r f) ≤ p.val A B F s f := by
  simpa using hp.erase hf r hr ht 0 (by simpa)

theorem relax {f} {G : Format (H × ℝ) L} {t : L → ℝ}
    (hf : Allowed good A B F s f) (ht : G.LocalSum t)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → ∀ x, F.eqAt x i j → G.eqAt x i j)
    (hle : ∀ i, f i ≠ 0 → t i ≤ s i) :
    p.val A B G t f ≤ p.val A B F s f := by
  simpa using hp.erase_le hf some (Erasure.total (q := id) h) ht (by simpa)

theorem pad {f} (hf : Allowed good A B F s f)
    (e : L → K) (he : Function.Injective e)
    (hg : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (ht : G.LocalSum t) (hs : ∀ i, t (e i) = s i)
    {g : K → Mor A.obj B.obj} (h : ∀ i, g (e i) = f i) (hz : ∀ k ∉ Set.range e, g k = 0) :
    p.val A B G t g = p.val A B F s f := by
  classical
  let r := fun i => some (e i)
  have hfwd : eraseSum r f = g := by
    funext k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      rw [h]
      exact eraseSum_eq_single i rfl fun _ h' ne => (ne (he (Option.some.inj h'))).elim
    · rw [hz _ hk]
      exact eraseSum_zero fun i h' => (hk ⟨i, Option.some.inj h'⟩).elim
  apply le_antisymm
  · rw [← hfwd]
    apply hp.erase_le hf r (Erasure.total fun i j _ _ x => (hg x i j).mpr) ht
    rintro i _ _ ⟨⟩
    exact le_of_eq (hs i)
  let d (k) := if hk : k ∈ Set.range e then some hk.choose else none
  have link (k i) : d k = some i ↔ k = e i := by
    by_cases hk : k ∈ Set.range e
    · simp only [d, dite_eq_left hk, Option.some.injEq]
      exact ⟨fun h => hk.choose_spec.symm.trans (congrArg e h),
        fun h => he (hk.choose_spec.trans h)⟩
    · simp only [d, dite_eq_right hk, reduceCtorEq]
      exact ⟨False.elim, fun h => hk ⟨i,h.symm⟩⟩
  have hd : Erasure G F (fun k => g k ≠ 0) d := by
    constructor
    · intro k nk eq
      have hk : k ∈ Set.range e := Classical.byContradiction fun h => nk (hz k h)
      rw [show d k = some hk.choose from (link _ _).mpr hk.choose_spec.symm] at eq
      cases eq
    · simp only [link]
      rintro _ _ _ _ i j rfl rfl x
      exact (hg x i j).mp
  have hb : eraseSum d g = f := by
    funext i
    rw [← h]
    exact eraseSum_eq_single _ ((link _ _).mpr rfl)
      fun _ h' ne => (ne ((link _ _).mp h')).elim
  rw [← hb]
  have ha : Allowed good A B G t g :=
    ⟨hf.source, hf.target, ht, by rw [← hfwd]; exact Runs.eraseSum hf.runs r⟩
  apply hp.erase_le ha d hd hf.scores
  simp only [link]
  rintro _ _ i rfl
  exact le_of_eq (hs i).symm

theorem reindex {f} (hf : Allowed good A B F s f)
    (e : L ≃ K) (hg : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (ht : ∀ i, t (e i) = s i) {g} (h : ∀ i, g (e i) = f i) :
    p.val A B G t g = p.val A B F s f := by
  have v : G.LocalSum t := by
    refine (hf.scores.comp e.symm (B := G) ?_).congr ?_
    · exact fun x => ⟨x, by simp [← hg]⟩
    · intro k; rw [← ht, e.apply_symm_apply]
  exact hp.pad hf e e.injective hg v ht h (fun k h => (h (e.surjective k)).elim)

end Price.Law
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
