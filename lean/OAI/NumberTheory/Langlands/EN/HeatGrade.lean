module

public import OAI.NumberTheory.Langlands.EN.JAction.Action
public import OAI.NumberTheory.Langlands.EN.Em.Lattice

/-!
# Grade closure of Jensen families

Grade is obtained by heating a piece; on a fixed emitter window
this is exact in finite time. Heating the whole label backwards
then restores the quotient grade.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K} {Ω : Type} {H : Submodule ℝ (Ω → ℝ)}
  {A L Q : ALab K}

/-- Emitters giving a family in the action. -/
def JAction.EmGood (j : JAction G H) (x : Ω → Em G A) : Prop :=
  j.good fun s ↦ (x s).state

class HeatGrade : Prop where
  warm {K : LabelKit} {G : Geo K} {Ω : Type} {H : Submodule ℝ (Ω → ℝ)}
      {A : Lab K} (j : JAction G H)
      {x : Ω → State G A} (hx : j.good x) (hl : (fun s ↦ lon (x s)) ∈ H)
      {t : Ω → ℝ} (ht : t ∈ H) :
    j.good (fun s ↦ EN.warm (x s) (t s))
  grade_diff {K : LabelKit} {G : Geo K} {Ω : Type} {H : Submodule ℝ (Ω → ℝ)}
      [EmCoreTheorem] [Control G] [Split G]
      {A : ALab K} (j : JAction G H)
      {x : Ω → Em G (A.prod A)} (hx : j.EmGood x) {t : ℝ} (ht : 0 ≤ t)
      (bx : ∀ s, x s ∈ Set.Icc 0 (Em.c G (A.prod A) t))
      (hq : (fun s ↦ rk ((x s).quot (.diff A))) ∈ H) :
    j.EmGood (fun s ↦ (x s).quot (.diff A)) ∧
    j.EmGood (fun s ↦ (x s).ker (.diff A))

namespace JAction

variable (j : JAction G H)

lemma push_iff {A B : Lab K} (e : A.Gate B) (x : Ω → State G A) :
    j.good (fun s ↦ EN.push e (x s)) ↔ j.good x :=
  ⟨fun h ↦ j.congr (j.push e.symm h) (fun s ↦ by simp), j.push e⟩

lemma em_congr {x y : Ω → Em G A} (hx : j.EmGood x) (h : ∀ s, x s = y s) :
    j.EmGood y := funext h ▸ hx

lemma em_const (x : Em G A) : j.EmGood (fun _ ↦ x) := j.const _

lemma pair_iff (x : Ω → Em G A) (y : Ω → Em G L) :
    j.EmGood (fun s ↦ (x s).pair (y s)) ↔ j.EmGood x ∧ j.EmGood y :=
  ⟨fun h ↦ ⟨j.left h, j.right h⟩, fun h ↦ j.tens h.1 h.2⟩

variable [HeatGrade]

lemma em_c (A : ALab K) {t : Ω → ℝ} (ht : t ∈ H) :
    j.EmGood (fun s ↦ Em.c G A (t s)) :=
  HeatGrade.warm j (j.zero A.lab) (j.const_mem _) ht

variable [EmCoreTheorem] [Control G] [Split G]

lemma em_shift {x : Ω → Em G A} (hx : j.EmGood x) (hl : (fun s ↦ rk (x s)) ∈ H)
    {t : Ω → ℝ} (ht : t ∈ H) :
    j.EmGood (fun s ↦ shift (x s) (t s)) :=
  HeatGrade.warm j hx hl ht

lemma inf_sup {x y : Ω → Em G A} (hx : j.EmGood x) (hy : j.EmGood y)
    {t : ℝ} (ht : 0 ≤ t)
    (bx : ∀ s, x s ∈ Set.Icc 0 (Em.c G A t))
    (by' : ∀ s, y s ∈ Set.Icc 0 (Em.c G A t))
    (hm : (fun s ↦ rk (x s ⊓ y s)) ∈ H) :
    j.EmGood (fun s ↦ x s ⊓ y s) ∧ j.EmGood (fun s ↦ x s ⊔ y s) := by
  refine HeatGrade.grade_diff j ((j.pair_iff x y).mpr ⟨hx,hy⟩) ht (fun s ↦ ⟨?_,?_⟩) hm
  · rw [← Em.pair_zero]
    exact Em.pair_mono (bx s).1 (by' s).1
  · rw [← Em.pair_c]
    exact Em.pair_mono (bx s).2 (by' s).2

end JAction

end OAI.NumberTheory.Langlands.EN
