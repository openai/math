module

public import OAI.NumberTheory.BSD.C02.Rot.NA
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
public import OAI.NumberTheory.RankCircuits.Mean

/-! Boundedness of non-archimedean quotes. -/

public section
namespace OAI.NumberTheory.BSD.C02.Rot

open RankCircuits Transcendence.Tensor
open scoped Classical

lemma NA.bounded {X K : Type} [Finite X] [Field K]
    (v : AbsoluteValue K ℝ) (L : Layout Site X) (T) :
    Mean.Bounded (fun P : NA v => P.price.real L T) := by
  cases isEmpty_or_nonempty X
  · rw [show T = 0 from Subsingleton.elim _ _]
    simp only [ExtendedRiemannHypothesis.FlexPrice.real_zero]
    exact .const 0
  let := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x => v (T x))
    Finset.univ_nonempty
  let a := (ExtendedRiemannHypothesis.logBot (v (T x))).unbotD 0
  have b (P : NA v) := P.price.move L T id (fun _ => 0)
  have e (P : NA v) : P.price.real (Layout.atom 0 X) T = a := by
    rw [ExtendedRiemannHypothesis.FlexPrice.real, P.price.val_atom _ T x (fun y => hx y (Finset.mem_univ _))]
  simp only [Layout.map_id, Layout.map_const, NA.pair, e] at b
  have tri (u : ℝ) : |u| ≤ |u - a| + |a| := by simpa using abs_sub_le u a 0
  exact ⟨_, fun P => (tri _).trans (add_le_add (b P) le_rfl)⟩

end OAI.NumberTheory.BSD.C02.Rot
