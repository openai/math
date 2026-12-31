module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts

/-!
# Comparison of aligned actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor] (r : Reversal R S) {X : R.N}

theorem starCut_isometry : Isometry (starCut r (X := X)) :=
  r.isometry_cut

theorem dist_starCut (p q : R.wires.pred X) : dist (starCut r p) (starCut r q) = dist p q :=
  (starCut_isometry r).dist_eq p q

theorem starCut_injective : Function.Injective (starCut r (X := X)) :=
  (starCut_isometry r).injective

theorem starCut_surjective : Function.Surjective (starCut r (X := X)) :=
  r.cut_surjective

variable {G : Type} [Group G] {r} {D : R.wires.SubRightAct G} {F : S.wires.SubRightAct G}

theorem Aligned.symm (h : Aligned r D F) : Aligned r.symm F D := ⟨h.2, h.1⟩

variable {K : Type} [Group K]

theorem Aligns.actor (h : Aligns r D F) (f : K →* G) :
    Aligns r (D.comp f) (F.comp f) where
  mem := h.mem
  eval g := h.eval (f g)

theorem Aligned.actor (h : Aligned r D F) (f : K →* G) :
    Aligned r (D.comp f) (F.comp f) := ⟨h.1.actor f, h.2.actor f⟩

theorem Aligns.fix_criterion (h : Aligns r D F) (s : Set G) (p : R.wires.pred X) :
    (F.fix s).mem (starCut r p) ↔ (D.fix s).mem p := by
  rw [F.mem_fix, D.mem_fix, h.mem]
  by_cases hp : D.sub.mem p
  · simp only [h.eval _ p hp, (starCut_injective r).eq_iff]
  · simp [hp]

variable {D' : R.wires.SubRightAct G} {F' : S.wires.SubRightAct G}

theorem Aligns.pulls_le (h : Aligns r D F) (h' : Aligns r D' F') (w : F ≤ F') :
    D ≤ D' := by
  have v : D.sub ≤ D'.sub :=
    fun _ p hp => (h'.mem p).mp (w.1 ((h.mem p).mpr hp))
  refine ⟨v, fun g _ p hp => starCut_injective r ?_⟩
  rw [← h.eval g p hp, ← h'.eval g p (v hp)]
  exact w.2 g ((h.mem p).mpr hp)

theorem Aligned.respects_le (h : Aligned r D F) (h' : Aligned r D' F') :
    D ≤ D' ↔ F ≤ F' :=
  ⟨h.2.pulls_le h'.2, h.1.pulls_le h'.1⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
