module

public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Pressure setup for the energy bound (SW E2/E3)

A single augmented objective satisfying `Family.Works` will be called
an office (and a package of data even without the Works proof).
In practice applied to a pair A,B for different mixtures of
the two axes of one energy experiment.

Here also the estimate for fluctuations under a set of commuting flips.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Lab EN

variable {K : LabelKit} {G : Geo K} {X Y Z : Lab K}

/-- Data of an augmented objective. -/
structure Office (G : Geo K) (X : Lab K) where
  f : Family G
  t : Test G
  ref : t.Refs X

namespace Office
variable (O : Office G X)

/-- The objective. -/
def obj : Concave (State G X) := O.f.aug O.t O.ref

/-- Law. -/
abbrev Works : Prop := O.f.Works O.t

/-- Passive extension of the objective. -/
def ghost (D : Lab K) : Office G (X.prod D) :=
  ⟨O.f, O.t, O.t.tens O.ref 0⟩

/-- Displacement bound. -/
def cost (e : Gate X X) : ℝ := O.t.error O.ref (O.t.push e O.ref)
end Office

/-- Pressure approximation. -/
structure Pressed (b : Concave (State G (Y.prod Z))) (s δ : ℝ)
    (m : State G Z) (y : State G Y) : Prop where
  mem : y ⊗ₑ m ∈ b.dom
  optimal {y' : State G Y} (hm : y' ⊗ₑ m ∈ b.dom) :
    b (y' ⊗ₑ m) - b (y ⊗ₑ m) ≤ s * (lon y' - lon y) + δ * dist y y'

/-- A factorization into commuting flips. -/
structure Flips {ι : Type} (e : Finset ι → Gate X X) : Prop where
  empty : e ∅ = .refl _
  inv (i) : (e {i}).trans (e {i}) = .refl _
  commute (s i) : (e s).trans (e {i}) = (e {i}).trans (e s)
  trans [DecidableEq ι] (s i) (hi : i ∉ s) : (e s).trans (e {i}) = e (insert i s)

/-- Sum of single-flip estimates along orbit; no extra displacement. -/
lemma Flips.orbit {ι : Type} {e : Finset ι → Gate X X} (hf : Flips e)
    (f : State G X → ℝ) (x : State G X) (c : ι → ℝ)
    (h : ∀ s i, let z := push (e s) x; let z' := push (e {i}) z
                f z - f z' ≤ c i * dist z z') (s) :
    f x - f (push (e s) x) ≤ ∑ i ∈ s, c i * dist x (push (e {i}) x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [hf.empty, push_refl, Finset.sum_empty, sub_self]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm, ← hf.trans _ _ hi, push_trans,
      ← sub_add_sub_cancel _ (f (push (e s) x))]
    refine add_le_add ih ((h s i).trans_eq ?_)
    rw [← push_trans, hf.commute, push_trans, dist_push]

namespace Office.Works

variable {O : Office G X} (h : O.Works)
include h

lemma ghost (D) : (O.ghost D).Works := h

lemma push_mem (e : Gate X X) {x} (hx : x ∈ O.obj.dom) : push e x ∈ O.obj.dom :=
  (h.law.map_push e hx).1

lemma cost_nonneg (e : Gate X X) : 0 ≤ O.cost e := h.testLaw.error_nonneg ..

/-- Fluctuation under a single flip. -/
lemma flip {e : Gate X X} (inv : e.trans e = .refl _)
    {a} (ha : O.cost e ≤ a) {x} (hx : x ∈ O.obj.dom) :
    O.obj x - O.obj (push e x) ≤ (a / 2) * dist x (push e x) := by
  have h₁ := h.aug_push e O.ref (h.push_mem e hx)
  rw [← push_trans, inv, push_refl] at h₁
  have h₂ := (le_of_abs_le (h.aug_lip O.ref (O.t.push e O.ref) x (push e x))).trans
    (mul_le_mul_of_nonneg_right ha dist_nonneg)
  rw [h₁, h.aug_push _ _ hx] at h₂
  unfold Office.obj
  linarith only [h₂]

lemma ghost_mem {x} (hx : x ∈ O.obj.dom) {z} (hz : z ∈ (O.f Z).dom) :
    x ⊗ₑ z ∈ (O.ghost Z).obj.dom :=
  (h.adds.dom ..).mpr ⟨hx, hz⟩

lemma ghost_value {x} (hx : x ∈ O.obj.dom) {z} (hz : z ∈ (O.f Z).dom) :
    (O.ghost (Z.prod Z)).obj (x ⊗ₑ z ⊗ₑ 0) = O.obj x + O.f Z z := by
  have he := h.aug_tens O.ref 0 hx (h.law.pad Z hz).1
  rw [h.aug_nil, h.adds.value hz (h.law.zero_mem _), h.law.zero, add_zero] at he
  exact he

lemma ghost_prox {τ : ℝ} (ht : 0 < τ) (x) (z : State G Z) :
    (O.ghost (Z.prod Z)).obj.prox τ (x ⊗ₑ z ⊗ₑ 0) =
      O.obj.prox τ x ⊗ₑ (O.f Z).prox τ z ⊗ₑ 0 := by
  have pad := h.prox_pad ht (0 : O.t.Refs Z) Z z
  rw [show O.t.tens (0 : O.t.Refs Z) (0 : O.t.Refs Z) = 0 by
    funext i; exact zero_tens_zero .., h.aug_nil Z] at pad
  exact (h.prox_tens ht O.ref 0 _ _).trans (congrArg (_ ⊗ₑ ·) pad)

/-- A proximal point begun flip-fixed is still nearly fixed. -/
lemma movement {e : Gate X X} {τ a} (ht : 0 < τ)
    (ha : O.cost e ≤ a) {x} (hx : push e x = x) :
    dist (O.obj.prox τ x) (push e (O.obj.prox τ x)) ≤ τ * a := by
  unfold Office.obj
  rw [← h.prox_push ht, hx]
  refine (h.dist_prox ht ..).trans ?_
  rw [dist_self, zero_add]
  exact mul_le_mul_of_nonneg_left ha ht.le

/-- Same, but in the ghost system, resetting the ghost after the step. -/
lemma displacement {τ a d : ℝ} (ht : 0 < τ)
    {e} (ha : (O.ghost (Z.prod Z)).cost e ≤ a)
    {z} (hz : (O.f Z).SlopeLe z d)
    {x : State G X} (hx : push e (x ⊗ₑ z ⊗ₑ 0) = x ⊗ₑ z ⊗ₑ 0) :
    let p := O.obj.prox τ x ⊗ₑ z ⊗ₑ (0 : State G Z)
    dist p (push e p) ≤ τ * (a + 2 * d) := by
  intro p
  let q := (O.ghost (Z.prod Z)).obj.prox τ (x ⊗ₑ z ⊗ₑ 0)
  have hd : dist p q ≤ d * τ := by
    unfold q p
    rw [h.ghost_prox ht, dist_tens_tens_left, dist_tens_tens_right]
    exact (div_le_iff₀ ht).mp (hz.speed_le ht)
  refine (dist_triangle4 p q (push e q) _).trans ?_
  rw [dist_push, dist_comm q p]
  exact (add_le_add (add_le_add hd ((h.ghost _).movement ht ha hx)) hd).trans_eq (by ring)

end Office.Works

/-- Decomposition of the marker exchange. -/
structure Swaps {ι : Type} [Fintype ι]
    (e : Finset ι → Gate ((Y.prod Z).prod (Z.prod Z)) ((Y.prod Z).prod (Z.prod Z)))
    (m : State G Z) : Prop extends Flips e where
  all : e Finset.univ = .shuffle ..
  fixes (i) (y : State G Y) :
    push (e {i}) ((y ⊗ₑ m) ⊗ₑ m ⊗ₑ 0) = (y ⊗ₑ m) ⊗ₑ m ⊗ₑ 0

namespace Swaps

variable {ι : Type} [Fintype ι]
  {e : Finset ι → Gate ((Y.prod Z).prod (Z.prod Z)) ((Y.prod Z).prod (Z.prod Z))}
  {m : State G Z} {A B : Office G (Y.prod Z)} {a b : ι → ℝ}

/-- Moving the references. Ghost displacement and its cost are controlled
by two (generally different) lists. -/
lemma move [Split G] (he : Swaps e m)
    (hA : A.Works) (hB : B.Works)
    (ha : ∀ i, (A.ghost (Z.prod Z)).cost (e {i}) ≤ a i)
    (hb : ∀ i, (B.ghost (Z.prod Z)).cost (e {i}) ≤ b i)
    {d} (hm : (A.f Z).SlopeLe m d) (hm' : m ∈ (B.f Z).dom)
    {τ : ℝ} (ht : 0 < τ) {y : State G Y}
    (hp : A.obj.prox τ (y ⊗ₑ m) ∈ B.obj.dom) :
    let p := A.obj.prox τ (y ⊗ₑ m)
    let z := (split p).1 ⊗ₑ m
    z ∈ B.obj.dom ∧
    B.obj p + B.f Z m - B.obj z ≤ τ * ∑ i, b i * (a i / 2 + d) := by
  intro p z
  let q := p ⊗ₑ m ⊗ₑ (0 : State G Z)
  let O := B.ghost (Z.prod Z)
  have hO : O.Works := hB.ghost _
  have hq : q ∈ O.obj.dom := hB.ghost_mem hp (hB.law.pad Z hm').1
  let r := push (e Finset.univ) q
  obtain ⟨hz,h⟩ : z ∈ B.obj.dom ∧ O.obj r ≤ B.obj z := by
    have hr : r ∈ O.obj.dom := hO.push_mem _ hq
    have heq : (split r).1 = z := by
      unfold r q
      rw [he.all, Split.grouped, split_tens]
    rw [← heq]
    obtain ⟨h₁,h₂,h⟩ := hB.aug_split B.ref 0 hr
    rw [hB.aug_nil] at h
    exact ⟨h₁, h.trans (add_le_of_nonpos_right (hB.law.nonpos h₂))⟩
  refine ⟨hz, ?_⟩
  rw [← hB.ghost_value hp hm']
  refine (sub_le_sub le_rfl h).trans ?_
  refine (he.orbit O.obj q (fun i => b i / 2) (fun s i =>
    hO.flip (he.inv i) (hb i) (hO.push_mem _ hq)) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : 0 ≤ b i := (hO.cost_nonneg _).trans (hb i)
  refine (mul_le_mul_of_nonneg_left
    (hA.displacement ht (ha i) hm (he.fixes i y)) (div_nonneg hi (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring

end Swaps

end OAI.NumberTheory.Langlands.BlochKato.SW
