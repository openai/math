module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Shows
public import OAI.NumberTheory.BSD.C07.Rays.Together
public import OAI.NumberTheory.BSD.C07.Rays.DualEuler

/-!
Length formulas at a Point for displayed cuts,
including pushing from high to low width.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.BLex.Shows
open ShaFiniteness Stage Obj AC HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen ComplexOrder
open RankCircuits.EC (Geo)

variable {A : AC} [A.Tensor] {E : Geo} {J : Scope} [LexRedAPI]
variable {F : BLex (widthChart E J) A} {Q : A.Point → Prop}
variable {B : A.Bundle} {W : Width} {f : F.eval W ⟶ᵦ B} {X : F.gen.Cut} {U : B.DCut}
variable (h : F.Shows Q f X U) {P : A.Point}
include h

public lemma spec_dualEuler [EP.EulerAPI] (hp : Q P) :
    (F.specCut P X).dualEuler W = len U := by
  rw [LexMod.Cut.dualEuler_eval (F.good_red P h.ambient) (h.redGood hp),
    ← h.red_dmap hp, Iso.len_dmap]
  exact P.len_dspec _ _

private lemma redIso_act (P : A.Point) (V : Width) (s) :
    ((h.redIso P).hom ∘ₒ (F.red P).act V W s) ∘ₒ F.compareEval P V =
      P.map (f ∘ᵦ F.act V W s) := by
  have nat : (F.red P).act V W s ∘ₒ F.compareEval P V =
      (F.compareIso P h.ambient).hom ∘ₒ P.map (F.act V W s) :=
    (F.compare_map P _ _ _).symm
  rw [Obj.Hom.assoc, nat, ← Obj.Hom.assoc, Point.map_comp]
  congr 1
  change (P.map f ∘ₒ (F.compareIso P h.ambient).symm.hom) ∘ₒ _ = _
  simp [Obj.Hom.assoc, -compareIso_hom]

public lemma len_push [LexLength] (hp : Q P)
    {V} (hv : F.Good V) (le : V ≤ W)
    (b : Burst (P.obj (F.eval V)) (P.obj B) (RayKey E (W-V)))
    (hb : ∀ s, b.hom s = P.map (f ∘ᵦ F.act V W s.val)) :
    len (b.send (P.dspec B U)) = len (toDual ((F.specCut P X).eval V)) := by
  let c := ((F.red P).spread V W).post (h.redIso P).hom
  have hc : c.send (P.dspec B U) = toDual ((F.specCut P X).eval V) := by
    rw [Burst.post_send, h.red_dmap hp]
    exact LexMod.Cut.spread_eq _ hv.valid h.ambient.valid le rfl
  let e := F.compareIso P hv
  rw [← hc, ← e.len_dmap (c.send _), Burst.dmap_send _ b _ (Obj.id _)]
  · simp
  · intro s
    rw [hb]
    exact (h.redIso_act P V s.val).trans (by simp)

end OAI.NumberTheory.BSD.BLex.Shows
