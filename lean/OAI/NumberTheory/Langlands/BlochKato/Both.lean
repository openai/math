module

public import OAI.NumberTheory.Langlands.BlochKato.Grades
public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Combining tests in two axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN

variable {K : LabelKit} {G : Geo K} {A : Lab K} {D : Grades G}
variable {T U : Test G} {a b : ℝ}

namespace Test

def both (T U : Test G) (a b : ℝ) : Test G :=
  (T.scale a).append (U.scale b)

def bothRefs (T U : Test G) (a b : ℝ) (z : T.Refs A) (w : U.Refs A) : (T.both U a b).Refs A :=
  (T.scale a).concat (U.scale b) z w

theorem Law.both (h : T.Law) (k : U.Law) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (T.both U a b).Law where
  law
    | .inl i => h.law i
    | .inr i => k.law i
  nonneg
    | .inl i => mul_nonneg ha (h.nonneg i)
    | .inr i => mul_nonneg hb (k.nonneg i)

theorem Adds.both (h : T.Adds) (k : U.Adds) (a b) : (T.both U a b).Adds
  | .inl i => h i
  | .inr i => k i

theorem both_value (r : (T.both U a b).Refs A) (x) :
    (T.both U a b).value r x =
      a * T.value (fun i => r (.inl i)) x + b * U.value (fun i => r (.inr i)) x := by
  unfold value
  change ∑ _ : T.ι ⊕ U.ι, _ = _
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun _ _ => mul_assoc ..))
    (Finset.sum_congr rfl (fun _ _ => mul_assoc ..))

theorem bothRefs_value (T U : Test G) (a b) (z : T.Refs A) (w : U.Refs A) (x) :
    (T.both U a b).value (T.bothRefs U a b z w) x = a * T.value z x + b * U.value w x :=
  both_value ..

end Test

theorem Grades.mix_value (D : Grades G) (ha : 0 < a) (hb : 0 < b) (x : State G A) :
    D.mix a b A x = a * D.h A x + b * D.v A x :=
  (D A).mix_apply ha hb x

private theorem Grades.mix_mem {x : State G A} :
    x ∈ (D.mix a b A).dom ↔ x ∈ (D.h A).dom ∧ x ∈ (D.v A).dom := Iff.rfl

namespace Family

theorem Law.mix (h : D.h.Law) (k : D.v.Law) (ha : 0 < a) (hb : 0 < b) :
    (D.mix a b).Law where
  nonpos hx := by
    rw [D.mix_value ha hb]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (h.nonpos hx.1))
      (mul_nonpos_of_nonneg_of_nonpos hb.le (k.nonpos hx.2))
  anchor A t := by
    have p := h.anchor A t
    have q := k.anchor A t
    exact ⟨⟨p.1, q.1⟩, by rw [D.mix_value ha hb, p.2, q.2, mul_zero, mul_zero, add_zero]⟩
  map_push e _ hx := by
    have p := h.map_push e hx.1
    have q := k.map_push e hx.2
    exact ⟨⟨p.1, q.1⟩, by rw [D.mix_value ha hb, D.mix_value ha hb, p.2, q.2]⟩
  map_dilate hx hr := by
    have p := h.map_dilate hx.1 hr
    have q := k.map_dilate hx.2 hr
    exact ⟨⟨p.1, q.1⟩, by rw [D.mix_value ha hb, D.mix_value ha hb, p.2, q.2]; ring⟩
  pad B _ hx := by
    have p := h.pad B hx.1
    have q := k.pad B hx.2
    refine ⟨⟨p.1, q.1⟩, ?_⟩
    rw [D.mix_value ha hb, D.mix_value ha hb]
    exact add_le_add (mul_le_mul_of_nonneg_left p.2 ha.le) (mul_le_mul_of_nonneg_left q.2 hb.le)

theorem Adds.mix (h : D.h.Adds) (k : D.v.Adds) (ha : 0 < a) (hb : 0 < b) :
    (D.mix a b).Adds where
  dom x y := by
    simp only [Grades.mix_mem, h.dom, k.dom]
    exact and_and_and_comm
  value hx hy := by
    simp only [D.mix_value ha hb, h.value hx.1 hy.1, k.value hx.2 hy.2]
    ring

theorem Admits.mix (h : D.h.Admits T) (k : D.v.Admits U) (ha : 0 < a) (hb : 0 < b) :
    (D.mix a b).Admits (T.both U a b) := by
  intro B r
  refine ⟨((D.mix a b) B).concave.1, ?_⟩
  intro x hx y hy t ht ht'
  simp only [D.mix_value ha hb, Test.both_value]
  linear_combination
    a * (h (fun i => r (.inl i))).2 hx.1 hy.1 ht ht' +
    b * (k (fun i => r (.inr i))).2 hx.2 hy.2 ht ht'

theorem Admits.aug_both (h : D.h.Admits T) (k : D.v.Admits U) (hT : T.Law) (hU : U.Law)
    (ha : 0 < a) (hb : 0 < b) (r : (T.both U a b).Refs A) (x) :
    (D.mix a b).aug (T.both U a b) r x =
      a * D.h.aug T (fun i => r (.inl i)) x + b * D.v.aug U (fun i => r (.inr i)) x := by
  erw [(h.mix k ha hb).aug_apply (hT.both hU ha.le hb.le), D.mix_value ha hb,
    h.aug_apply hT, k.aug_apply hU, Test.both_value]
  ring

private theorem conc_ext {X : Type} [MetricSpace X] {f g : Concave X}
    (hd : f.dom = g.dom) (hv : ∀ x, f x = g x) : f = g := by
  cases f; cases g; exact Concave.mk.injEq .. |>.mpr ⟨hd, funext hv⟩

theorem Admits.aug_mix (h : D.h.Admits T) (k : D.v.Admits U) (hT : T.Law) (hU : U.Law)
    (ha : 0 < a) (hb : 0 < b) (z : T.Refs A) (w : U.Refs A) :
    (D.aug T U z w).mix a b = (D.mix a b).aug (T.both U a b) (T.bothRefs U a b z w) := by
  refine conc_ext rfl (fun x => ?_)
  rw [DegreePair.mix_apply _ ha hb, h.aug_both k hT hU ha hb]
  rfl

theorem Works.mix (h : D.h.Works T) (k : D.v.Works U) (ha : 0 < a) (hb : 0 < b) :
    (D.mix a b).Works (T.both U a b) where
  law := h.law.mix k.law ha hb
  adds := h.adds.mix k.adds ha hb
  testLaw := h.testLaw.both k.testLaw ha.le hb.le
  testAdds := h.testAdds.both k.testAdds a b
  admits := h.admits.mix k.admits ha hb
  projects := by
    intro A B z w
    dsimp only
    intro x hx
    have p := h.projects (fun i => z (.inl i)) (fun i => w (.inl i)) x hx.1
    have q := k.projects (fun i => z (.inr i)) (fun i => w (.inr i)) x hx.2
    refine ⟨⟨p.1, q.1⟩, ?_⟩
    simp only [h.admits.aug_both k.admits h.testLaw k.testLaw ha hb]
    exact add_le_add (mul_le_mul_of_nonneg_left p.2 ha.le) (mul_le_mul_of_nonneg_left q.2 hb.le)

theorem Works.aug_mix (h : D.h.Works T) (k : D.v.Works U)
    (ha : 0 < a) (hb : 0 < b) (z : T.Refs A) (w : U.Refs A) :
    (D.aug T U z w).mix a b = (D.mix a b).aug (T.both U a b) (T.bothRefs U a b z w) :=
  h.admits.aug_mix k.admits h.testLaw k.testLaw ha hb z w

end Family
end OAI.NumberTheory.Langlands.BlochKato
