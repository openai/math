module

public import OAI.NumberTheory.Langlands.DG.ShapeCat
public import OAI.NumberTheory.Langlands.DG.Bar
import OAI.NumberTheory.Langlands.DG.Pad
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gloss

open _root_.CategoryTheory Limits
open scoped ZeroObject

variable {K L : Shape}

private theorem mono_probe (K : Shape) :
    ∃ (D : DGCat.{0}) (f : K ⟶ D.bar), Stable D ∧ (∀ x : D.Obj, IsZero x) ∧ f.Mono := by
  have := vec.stable_full vec.triCat.stable_zero
  obtain ⟨H,G,m,-,q,-⟩ := Pad.small (K := K) (D := vec.full IsZero) 0
  have := q.faithful
  refine ⟨_, H.ι.barMap,inferInstance, fun x => (IsZero.iff_id_eq_zero _).mpr ?_,m⟩
  exact G.h.map_injective ((Pad.zero_full _).eq_of_src ..)

/-- Mono (injective embedding) iff left orthogonality to terminal maps
from bars of directly contractible categories. -/
theorem mono_iff (r : K ⟶ L) :
    r.Mono ↔ ∀ (D : DGCat.{0}) [Stable D], (∀ x : D.Obj, IsZero x) →
      ∀ f : K ⟶ D.bar, ∃ g, r ≫ g = f := by
  constructor
  · intro m D _ h f
    have iso : IsIso (0 : (r.pull D).obj 0 ⟶ (f.pull D).obj D.eta) :=
      isIso_of_atV _ fun _ => (h _).isIso (h _) _
    obtain ⟨x,_,_,e,_⟩ := (r.pull_fib m D).lift_h _ iso
    exact ⟨x.barMap, (r.pull_barMap x).symm.trans (by rw [e,f.barMap_eta])⟩
  · intro h
    obtain ⟨D,f,_,d,j⟩ := mono_probe K
    obtain ⟨g,rfl⟩ := h D d f
    exact ⟨fun _ _ e => j.1 (congrArg g.obj e),fun _ _ _ _ e => j.2 _ _ (congrArg g.map e)⟩

end Gloss
end OAI.NumberTheory.Langlands.DG
