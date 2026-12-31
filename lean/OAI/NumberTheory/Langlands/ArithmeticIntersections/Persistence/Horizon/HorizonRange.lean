module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-! # Regular states and evaluated states -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
open EN Arith

variable {K : LabelKit} {R : Arith} [HaveSys]
    {v : R.Place} {F : Regs K.groupoid R} (D : Horizon v F)

def Integrated {A} (x : v.system (F.row A)) : Prop :=
  x ∈ Set.range D.rep.app

def Evaluated {A} {ω : v.Eval} (x : ω.system (F.row A)) : Prop :=
  x ∈ Set.range (D.image ω).app

namespace Valid
variable {D} (h : D.Valid)
include h

lemma integrated (A) :
    {x : v.system (F.row A) | D.Integrated x} = closure {x | D.Regular x} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact mem_closure_image (D.rep.continuous A).continuousAt (h.good.dense_reg A x)
  · apply closure_minimal _ (D.rep.closed A)
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩

lemma evaluated (A) (ω : v.Eval) :
    {x : ω.system (F.row A) | D.Evaluated x} =
      closure ((fun y => v.sections.rep y ω) '' {y | D.Regular y}) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    apply closure_mono _ (mem_closure_image ((D.image ω).continuous A).continuousAt (h.good.dense_eval ω A x))
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,h.eval _ _ hy⟩
  · apply closure_minimal _ ((D.image ω).closed A)
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,(h.eval _ _ hx).symm⟩

lemma good_regular {A} {x : v.system (F.row A)} (hx : D.Regular x) :
    v.sections.Good x := by
  rcases hx with ⟨x,hx,rfl⟩
  exact h.sections _ hx

lemma regular_iff {A} (x : v.system (F.row A)) :
    D.Regular x ↔ D.Integrated x ∧
      ∃ M, ∀ᵐ ω ∂v.law, dist (v.sections.rep x ω) 0 ≤ M := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(h.regular _).mp hx⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,(h.regular _).mpr hx,rfl⟩

lemma closed_regular (A M) :
    IsClosed {x : v.system (F.row A) |
      D.Regular x ∧ ∀ ω, dist (v.sections.rep x ω) 0 ≤ M} := by
  convert (?_ : IsClosed
    (D.rep.app '' {x : State D.loc A | D.reg x ∧ ∀ ω, dist (D.eval ω x) 0 ≤ M})) using 1
  · have e (x : State D.loc A) (hx : D.reg x) (ω) :
        dist (v.sections.rep (D.rep x) ω) 0 = dist (D.eval ω x) 0 := by
      rw [h.eval _ _ hx, ← (D.image ω).map_zero A, (D.image ω).dist_eq]
      simp
    ext
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,b⟩
      exact ⟨x,⟨hx,fun ω => (e x hx ω) ▸ b ω⟩,rfl⟩
    · rintro ⟨x,⟨hx,b⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,fun ω => (e x hx ω).trans_le (b ω)⟩
  · have iso : Isometry (D.rep.app (A := A)) := by
      refine isometry_iff_dist_eq.mpr fun x y => ?_
      simp [D.rep.dist_eq]
    exact iso.isClosedEmbedding.isClosedMap _ (h.good.closed_box _ _)

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
