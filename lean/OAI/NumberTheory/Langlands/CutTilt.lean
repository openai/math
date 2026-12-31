module

public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Tilting by cuts

A `CutTilt L` is a list of pairs (nonnegative coefficient, reference).
Its bonus function sums the rank-intersections with a cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped NNReal RankMetric

theorem supermodular_rk_inf {L : Type*} [Lattice L] [Ranked L] (a : L) :
    Supermodular (fun x => rk (x ⊓ a)) := by
  intro x y
  rw [← rk_sup_add_rk_inf]
  exact add_le_add (rk_mono (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)))
    (rk_mono (le_inf (inf_le_inf inf_le_left inf_le_left)
      (inf_le_left.trans inf_le_right)))

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Rank-intersection bonus degree. -/
def Degree.cut (a : L) : Degree L where
  toFun x := ↑(rk (x ⊓ a))
  bot := by simp
  top_ne_bot := EReal.coe_ne_bot _
  bounded := ⟨rk a, fun _ => EReal.coe_le_coe_iff.mpr (rk_mono inf_le_right)⟩
  supermod := fun x y => by
    rw [← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (supermodular_rk_inf a x y)
  usc := by
    let := Ranked.metricSpace L
    exact (continuous_coe_real_ereal.comp (continuous_rk.comp
      (continuous_id.inf continuous_const))).upperSemicontinuous

@[simp] theorem Degree.cut_apply (a x : L) : cut a x = ↑(rk (x ⊓ a)) := rfl

@[simp] theorem Degree.total_cut (a : L) : (cut a).total = rk a := by
  apply EReal.coe_eq_coe_iff.mp; simp

@[simp] theorem Degree.cut_bot : cut (⊥ : L) = 0 := by ext; simp
@[simp] theorem Degree.cut_top : cut (⊤ : L) = flat 1 := by ext; simp

end

/-- List of pairs (nonnegative coefficient, reference). -/
abbrev CutTilt (L : Type*) := List (ℝ≥0 × L)

namespace CutTilt

variable {L M N : Type*} (J K : CutTilt L)

/-- Replace each reference by its image. -/
def refMap (f : L → M) : CutTilt M := J.map fun p => (p.1, f p.2)

/-- All references satisfy the predicate. -/
def Uses (g : L → Prop) : Prop := ∀ p ∈ J, g p.2

@[simp] theorem refMap_nil (f : L → M) : refMap [] f = [] := rfl

@[simp] theorem refMap_cons (f : L → M) (p : ℝ≥0 × L) :
    refMap (p :: J) f = (p.1, f p.2) :: J.refMap f := rfl

@[simp] theorem refMap_append (f : L → M) :
    refMap (J ++ K) f = J.refMap f ++ K.refMap f :=
  List.map_append

@[simp] theorem refMap_id : J.refMap id = J := List.map_id J

theorem refMap_comp (f : M → N) (g : L → M) :
    J.refMap (f ∘ g) = (J.refMap g).refMap f :=
  by unfold refMap; rw [List.map_map]; rfl

@[simp] theorem uses_nil (g : L → Prop) : Uses [] g := by simp [Uses]

@[simp] theorem uses_cons (g : L → Prop) (p : ℝ≥0 × L) :
    Uses (p :: J) g ↔ g p.2 ∧ J.Uses g := by simp [Uses]

@[simp] theorem uses_append (g : L → Prop) :
    Uses (J ++ K) g ↔ J.Uses g ∧ K.Uses g := by
  simp only [Uses, List.mem_append, or_imp, forall_and]

theorem uses_refMap (f : L → M) (g : M → Prop) :
    (J.refMap f).Uses g ↔ J.Uses (g ∘ f) := by
  refine ⟨fun h p hp => h _ (List.mem_map_of_mem hp), fun h p hp => ?_⟩
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact h q hq

theorem Uses.mono {J : CutTilt L} {g g' : L → Prop}
    (h : J.Uses g) (hs : ∀ x, g x → g' x) : J.Uses g' :=
  fun p hp => hs _ (h p hp)

section

variable [Lattice L] [Ranked L]

/-- Tilt bonus at cut x. -/
def bonus (x : L) : ℝ := (J.map fun p => (p.1 : ℝ) * rk (x ⊓ p.2)).sum

@[simp] theorem bonus_nil (x : L) : bonus [] x = 0 := by simp [bonus]

@[simp] theorem bonus_cons (p : ℝ≥0 × L) (x : L) :
    bonus (p :: J) x = p.1 * rk (x ⊓ p.2) + J.bonus x := by simp [bonus]

@[simp] theorem bonus_append (x : L) :
    bonus (J ++ K) x = J.bonus x + K.bonus x := by simp [bonus]

theorem bonus_mono : Monotone J.bonus := by
  intro x y h
  induction J with
  | nil => rw [bonus_nil, bonus_nil]
  | cons p J ih =>
    rw [bonus_cons, bonus_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_right _ h))
      p.1.2) ih

end

variable [CompleteLattice L] [Ranked L] [CutOK L]

/-- Bonus as a degree. -/
def degree : Degree L := (J.map fun p => p.1 • Degree.cut p.2).sum

@[simp] theorem degree_nil : degree [] = (0 : Degree L) := by simp [degree]

@[simp] theorem degree_cons (p : ℝ≥0 × L) :
    degree (p :: J) = p.1 • Degree.cut p.2 + J.degree := by simp [degree]

@[simp] theorem degree_append :
    degree (J ++ K) = J.degree + K.degree := by simp [degree]

@[simp] theorem degree_apply (x : L) : J.degree x = ↑(J.bonus x) := by
  induction J with
  | nil => simp
  | cons _ _ ih =>
    rw [degree_cons, Degree.add_apply, Degree.smul_apply, Degree.cut_apply,
      ih, bonus_cons, EReal.coe_add, EReal.coe_mul]

@[simp] theorem total_degree : J.degree.total = J.bonus ⊤ := by
  apply EReal.coe_eq_coe_iff.mp
  rw [Degree.coe_total, degree_apply]

@[simp] theorem bonus_bot : J.bonus ⊥ = 0 := by
  apply EReal.coe_eq_coe_iff.mp
  rw [← degree_apply, Degree.bot, EReal.coe_zero]

theorem bonus_nonneg (x : L) : 0 ≤ J.bonus x :=
  J.bonus_bot.ge.trans (J.bonus_mono bot_le)

end CutTilt
end OAI.NumberTheory.Langlands
