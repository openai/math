module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Shelf

/-!
# Ground-floor shelf; raw sensors and gates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Patchwork SG Filter

/-- The single drawer: sensors and all permutation gates. -/
abbrev Floor := Shelf Unit

namespace Floor

lemma allows (S T : Floor) (s) (e : S.flat s ≃ T.flat s) :
    (Shelf.specs Unit).allows S.dec T.dec s e := by
  intro d
  let φ (S : Floor) : S.flat s ≃ S.dec.drawer d s :=
    (S.dec.openAt s).trans ⟨fun x => x d, fun t _ => t, fun _ => rfl, fun _ => rfl⟩
  refine ⟨(φ S).symm.trans (e.trans (φ T)), fun x => ?_⟩
  exact congrArg (fun y => φ T (e y)) ((φ S).symm_apply_apply x).symm

lemma base_ok {D : Type} [Finite D] (S : Shelf D) :
    ∃ r, Shelf.HasSize S.flat r := by
  let := Fintype.ofFinite D
  refine ⟨∑ d, S.dec.size d, (tendsto_finsetSum _ fun d _ => S.dec.ok d).congr ?_⟩
  intro s
  rw [Nat.card_congr (S.dec.openAt s), Nat.card_pi, Nat.cast_prod,
    Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    Finset.sum_div]

variable {D : Type} [Finite D] {S T : Shelf D}

/-- Forget drawer structure. Strict on tensor and unit, up to definitional equality. -/
@[instance_reducible] def lot (S : Shelf D) : Floor :=
  ⟨S.flat, fun _ => S.flat, fun _ => base_ok S,
    fun _ => ⟨fun x _ => x, fun y => y (), fun _ => rfl, fun _ => rfl⟩⟩

lemma lot_tensor : lot (S ⋄₉ T) = lot S ⋄₉ lot T := rfl

def door (g : GA S T) : GA (lot S) (lot T) where
  germ := g.germ
  ok := by
    obtain ⟨g,p⟩ := g
    induction g using UFrame.Germ.ind
    rw [UFrame.pred_cls] at p
    exact (haze.pred_cls ..).mpr (p.mono (fun i ⟨e,_,t⟩ => ⟨e,allows (lot S) (lot T) i e, t⟩))

lemma cl_lot (e : cl S = cl T) : cl (lot S) = cl (lot T) :=
  GA.cl_eq (door (GA.link e))

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
