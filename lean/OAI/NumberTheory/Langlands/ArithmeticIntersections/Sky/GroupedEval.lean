module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.EN.Geo.Embed
import OAI.NumberTheory.Langlands.EN.EvalExtend

/-! # Grouping evaluated geometries -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN

variable {K : LabelKit} {R : Arith}
  (N : Sky K R) [N.Grouped] [N.Good]
  {A : Lab K} {v w : R.Place}

theorem exists_reg_res (hw : w.SectorOf v) {x : State (N.loc w) A} (hx : N.reg x) :
    ∃ y : State (N.loc v) A, N.reg y ∧ N.res w y = x := by
  classical
  obtain ⟨ι,f,hg,i,rfl⟩ := hw
  obtain ⟨y,hy⟩ := Grouped.exists_state hg (Function.update
    (fun i => (0 : State (N.loc (f i)) A)) i x)
  refine ⟨y, Grouped.reg_of_parts hg y (fun j => ?_), by simp [hy]⟩
  by_cases h : j = i
  · subst j; simpa [hy]
  · rw [hy, Function.update_of_ne h]
    exact (N.evalGood _).reg_zero A

/-- Evaluated restriction extends to an isometric isomorphism. -/
theorem exists_fiber_res (hw : w.SectorOf v) (ω : w.Eval) :
    ∃ e : (N.fiber (ω.expand v)).Embed (N.fiber ω),
      (∀ ⦃A⦄ {x : State (N.loc v) A}, N.reg x →
        e (N.eval (ω.expand v) x) = N.eval ω (N.res w x)) ∧
      (∀ {A} (x : State (N.fiber (ω.expand v)) A) t, e (warm x t) = warm (e x) t) ∧
      ∀ A, Function.Surjective (fun x : State (N.fiber (ω.expand v)) A => e x) := by
  have h := N.restricts hw
  have k := N.evalGood w
  obtain ⟨f,hf,he⟩ := (N.evalGood v).extend (ω.expand v) (N.fiber ω) 1 zero_le_one
    (fun x => N.eval ω (N.res w x))
    (fun _ _ _ hx hy => by rw [one_mul, h.eval ω hx hy])
    (fun A => by rw [h.zero, k.eval_zero])
    (fun e _ hx => by rw [h.push, k.eval_push ω e (h.reg hx)])
    (fun _ _ _ _ hx hy => by rw [h.tens, k.eval_tens ω (h.reg hx) (h.reg hy)])
    (fun t hx => by rw [h.warm, k.eval_warm ω t (h.reg hx)])
  let e : (N.fiber (ω.expand v)).Embed (N.fiber ω) :=
    ⟨f, hf.zero, hf.push, hf.tens, fun _ =>
      Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
        ((hf.dist_sq x y).trans (one_mul _))⟩
  refine ⟨e,@he,hf.warm, fun A x => ?_⟩
  refine closure_minimal ?_ (e.isometry A).isClosedEmbedding.isClosed_range (k.dense_eval ω A x)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := N.exists_reg_res hw hx
  exact ⟨_,he hy⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
