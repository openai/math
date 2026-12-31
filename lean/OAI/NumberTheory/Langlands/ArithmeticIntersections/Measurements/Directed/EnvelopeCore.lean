module

public import OAI.NumberTheory.Langlands.Tensor.Format.IsBox.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic

/-!
# A core of the price rules

Shared by raw prices (ignore scores) and the partially constructed scored price.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

lemma Allowed.forget {good : C → Prop} {A B : Ports C} {S L : Type}
    {F : Format S L} {s f} (h : Allowed good A B F s f) :
    Allowed good A B F 0 f :=
  ⟨h.source, h.target, .const _, h.runs⟩

namespace Price

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
variable {A B : Ports C} {L K : Type}
  {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {s : L → ℝ} {t : K → ℝ}
  {f : L → Mor A.obj B.obj} {g : K → Mor A.obj B.obj}

structure BaseRules (p : Price C H) (good : C → Prop) : Prop where
  good_unit : good (tUnit C)
  good_tensor : ∀ {X Y}, good X → good Y → good (X ⊗ₒ Y)

  unit : p.scalar (aid (tUnit C)) = 0
  zero : ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L} {s}, A.Good good →
    B.Good good → F.LocalSum s → p.val A B F s 0 = ⊥

  tensor : ∀ {A B A' B'} {L K} [Finite L] [Finite K]
    {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {s t f g},
    Allowed good A B F s f → Allowed good A' B' G t g →
    p.val (A ⊗ₚ A') (B ⊗ₚ B') (F.prod G) (fun i => s i.1 + t i.2) (fun i => f i.1 ⊗ₐ g i.2) =
      p.val A B F s f + p.val A' B' G t g
  seq : ∀ {A B D} {L K} [Finite L] [Finite K]
    {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {s t f g},
    Allowed good A B F s f → Allowed good B D G t g →
    p.val A D (F.prod G) (fun i => s i.1 + t i.2) (fun i => f i.1 ≫ₐ g i.2)
      ≤ p.val A B F s f + p.val B D G t g

  rewire : ∀ {A A' B B'} {L} [Finite L] {F : Format (H × ℝ) L} {s f a b},
    Allowed good A B F s f → Rewire A' A a → Rewire B B' b →
    p.val A' B' F s (fun i => a.hom ≫ₐ f i ≫ₐ b.hom) = p.val A B F s f

  structural : ∀ {A B : Ports C} {t c} {L} [Finite L]
    (f : L → IsoA A.obj B.obj),
    A.Good good → B.Good good → A.At t c → B.At t c →
    (∀ i, StructuralIso (f i)) →
    p.val A B (.single (0, t)) 0 (fun i => (f i).hom) ≤ 0

  erase : ∀ {A B} {L K} [Finite L] [Finite K] {F : Format (H × ℝ) L} {s f},
    Allowed good A B F s f → ∀ {G : Format (H × ℝ) K} {t} (r : L → Option K),
    Erasure F G (fun i => f i ≠ 0) r → G.LocalSum t →
    (∀ i, f i ≠ 0 → ∀ k, r i = some k → t k ≤ s i) →
    p.val A B G t (eraseSum r f) ≤ p.val A B F s f

/-- Forget scores before pricing. -/
abbrev stripped (p : Price C H) : Price C H where
  val A B _ _ F _ f := p.val A B F 0 f
  width := p.width

lemma Raw.base (hp : p.Raw good) : p.stripped.BaseRules good where
  good_unit := hp.good_unit
  good_tensor := hp.good_tensor
  unit := hp.unit
  zero a b _ := hp.zero a b
  tensor hf hg := hp.tensor hf.forget hg.forget
  seq hf hg := hp.seq hf.forget hg.forget
  rewire hf ha hb := hp.rewire hf.forget ha hb
  structural := hp.structural
  erase hf _ _ r hr _ _ := hp.erase hf.forget r hr

namespace BaseRules

variable (hp : p.BaseRules good)
include hp

lemma good_obj (a : A.Good good) : good A.obj := by
  induction A using Ports.induction with
  | one => exact hp.good_unit
  | leaf => exact a ()
  | pair _ _ i j => exact hp.good_tensor (i a.left) (j a.right)

lemma good_pow (a : A.Good good) (r : Shape) : (A.pow r).Good good := by
  intro i
  rw [Ports.pow_wire]
  induction r with
  | one => exact hp.good_unit
  | leaf => exact a i
  | pair _ _ ih jh => exact hp.good_tensor (ih i) (jh i)

variable [Finite L] [Finite K]

/-- Restrict and relabel. `R i k` matches surviving entries. -/
lemma match_le (a : Allowed good A B F s f) (ht : G.LocalSum t) (R : L → K → Prop)
    (forward : ∀ i k k', R i k → R i k' → k = k')
    (back : ∀ i j k, R i k → R j k → i = j)
    (drop : ∀ i, f i ≠ 0 → (¬ ∃ k, R i k) →
      ∃ x, ∀ j, F.eqAt x i j → ¬ ∃ k, R j k)
    (loc : ∀ i j k l, R i k → R j l → ∀ x, F.eqAt x i j → G.eqAt x k l)
    (scores : ∀ i k, R i k → t k ≤ s i)
    (hit : ∀ i k, R i k → g k = f i)
    (miss : ∀ k, (¬ ∃ i, R i k) → g k = 0) :
    p.val A B G t g ≤ p.val A B F s f := by
  classical
  let r := fun i => if h : ∃ k, R i k then some h.choose else none
  have some' (i k) : r i = some k ↔ R i k := by
    unfold r
    split
    next h =>
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, forward _ _ _ h.choose_spec⟩
    next h => exact iff_of_false (by simp) fun hi => h ⟨_, hi⟩
  have none' (i) : r i = none ↔ ¬ ∃ k, R i k := by simp [r]
  have hr : Erasure F G (fun i => f i ≠ 0) r := by
    constructor
    · simp only [none']
      intro i hi h
      obtain ⟨x, hx⟩ := drop i hi h
      exact ⟨x, fun j _ => hx j⟩
    · simp only [some']
      exact fun i j _ _ => loc i j
  have hg : eraseSum r f = g := by
    funext k
    by_cases hk : ∃ i, R i k
    · obtain ⟨i, hi⟩ := hk
      rw [hit i k hi]
      exact eraseSum_eq_single i ((some' ..).mpr hi) fun _ hj hn =>
        (hn (back _ _ _ ((some' ..).mp hj) hi)).elim
    · rw [miss _ hk]
      exact eraseSum_zero fun _ hi => (hk ⟨_, (some' ..).mp hi⟩).elim
  rw [← hg]
  exact hp.erase a r hr ht fun _ _ _ hi => scores _ _ ((some' ..).mp hi)

/-- Read off a subarray. -/
lemma select (a : Allowed good A B F s f) (ht : G.LocalSum t)
    (e : K → L) (he : Function.Injective e)
    (drop : ∀ i, f i ≠ 0 → i ∉ Set.range e →
      ∃ x, ∀ k, ¬ F.eqAt x i (e k))
    (loc : ∀ x k l, F.eqAt x (e k) (e l) → G.eqAt x k l)
    (scores : ∀ k, t k ≤ s (e k)) :
    p.val A B G t (fun k => f (e k)) ≤ p.val A B F s f := by
  refine hp.match_le a ht (fun i k => e k = i)
    (fun _ _ _ h h' => he (h.trans h'.symm))
    (fun _ _ _ h h' => h.symm.trans h') ?_ ?_ ?_ (fun _ _ => congrArg f)
    (fun k h => (h ⟨_, rfl⟩).elim)
  · intro i hi h
    obtain ⟨x, hx⟩ := drop i hi h
    refine ⟨x, ?_⟩
    rintro _ h' ⟨k, rfl⟩
    exact hx k h'
  · rintro _ _ k l rfl rfl x
    exact loc x k l
  · rintro _ k rfl
    exact scores k

lemma pad (a : Allowed good A B F s f) (ht : G.LocalSum t)
    (e : L → K) (loc : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (score : ∀ i, t (e i) = s i)
    (hit : ∀ i, g (e i) = f i)
    (miss : ∀ k ∉ Set.range e, g k = 0) :
    p.val A B G t g = p.val A B F s f := by
  have he : Function.Injective e := fun _ _ h => F.sep fun x => (loc x ..).mp (by rw [h])
  apply le_antisymm
  · refine hp.match_le a ht (fun i k => e i = k)
      (fun _ _ _ h h' => h.symm.trans h')
      (fun _ _ _ h h' => he (h.trans h'.symm))
      (fun _ _ h => (h ⟨_, rfl⟩).elim) ?_ ?_ ?_ miss
    · rintro i j _ _ rfl rfl x
      exact (loc ..).mpr
    · rintro i _ rfl
      exact (score i).le
    · rintro i _ rfl
      exact hit i
  · have b : Allowed good A B G t g := by
      refine ⟨a.source, a.target, ht, fun k => ?_⟩
      by_cases h : k ∈ Set.range e
      · obtain ⟨i, rfl⟩ := h
        rw [hit]
        exact a.runs i
      · rw [miss k h]
        exact .zero _ _
    rw [← funext hit]
    exact hp.select b a.scores e he (fun k h hk => (h (miss k hk)).elim)
      (fun _ _ _ => (loc ..).mp) (fun i => (score i).ge)

lemma equiv (a : Allowed good A B F s f) (e : L ≃ K)
    (loc : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (score : ∀ i, t (e i) = s i) (hit : ∀ i, g (e i) = f i) :
    p.val A B G t g = p.val A B F s f := by
  refine hp.pad a ?_ e loc score hit fun k h => (h (e.surjective k)).elim
  refine (a.scores.comp e.symm (B := G) ?_).congr ?_
  · exact fun x => ⟨x, by simp [← loc]⟩
  · intro k
    rw [← score, e.apply_symm_apply]

lemma indicator (a : Allowed good A B F s f)
    {P : Set L} (hP : F.IsBox P) :
    p.val A B F s (P.indicator f) ≤ p.val A B F s f := by
  refine hp.match_le a a.scores (fun i j => i = j ∧ i ∈ P)
    (fun _ _ _ h h' => h.1.symm.trans h'.1)
    (fun _ _ _ h h' => h.1.trans h'.1.symm) ?_ ?_ ?_ ?_ ?_
  · intro i _ hi
    have hn : ¬ ∀ x, ∃ j ∈ P, F.eqAt x i j := fun h => hi ⟨i, rfl, hP i h⟩
    obtain ⟨x, hx⟩ := not_forall.mp hn
    refine ⟨x, ?_⟩
    rintro j hij ⟨_, _, hj⟩
    exact hx ⟨j, hj, hij⟩
  · rintro i j _ _ ⟨rfl, _⟩ ⟨rfl, _⟩ _
    exact id
  · rintro i _ ⟨rfl, _⟩
    exact le_rfl
  · rintro i _ ⟨rfl, hi⟩
    exact Set.indicator_of_mem hi _
  · exact fun i h => Set.indicator_of_notMem (fun hi => h ⟨i, rfl, hi⟩) _

end BaseRules
end Price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
