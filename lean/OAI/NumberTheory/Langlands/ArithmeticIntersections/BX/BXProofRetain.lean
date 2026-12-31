module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Retain.Retain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Carry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch.Valid.Schedulable

/-! # Retain and finish proto-physical payloads -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

theorem retain [Selection.Theory] [Carry.Theory] [Digit.ShellAPI] : Retain where
  publish {B} _ _ {T u} P w := by
    obtain ⟨D, hd, M, hm, e⟩ := w.swatch.issue
    refine ⟨⟨_, u.atlas, D.sky, D.lift, M⟩, ⟨hd.lift, ?_, ?_⟩, e _⟩
    · change M.Valid Set.univ D.sky.gen.rate 1
      rwa [funext hd.rate]
    · intro v L
      exact (hd.rate _).trans (u.rate_atlas v L)
  carry r P w := by
    obtain ⟨Q, v, h, L⟩ := PhysProto.carry r (D := fun _ => Set.univ) (E := Set.univ)
      (fun _ hp => Filter.Eventually.of_forall fun _ => hp) (fun _ => Set.univ_nonempty)
      (P := P) (fun i => (w i).toReady) (.inl fun i => (w i).level)
    exact ⟨Q, ⟨v, h (fun i => (w i).level)⟩, fun p => L p (Set.mem_univ _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
