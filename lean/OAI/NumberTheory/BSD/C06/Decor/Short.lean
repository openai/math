module

public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C06.Lex.WidthSite
import OAI.NumberTheory.BSD.C06.LexCut.Detect
import OAI.NumberTheory.BSD.C06.LexCut.QuotStrict
import OAI.NumberTheory.BSD.C03.Strict

/-!
# Raising an exactness comparison

For (exact) width section modules with (exact) arithmetic forms,
one can test short exactness by generic short exactness and mass balance
on width lines plus arithmetic surjectivity on a *single* one of them.
Indeed surjectivity propagates up by pencil sequences. Thus we get
short exactness on a cogenerating family, hence everywhere.
-/

open OAI.NumberTheory.ShaFiniteness Stage
open Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD
open AG

variable {A : AC}

private theorem bundle_short {X Y Z : A.Bundle} (f : X ⟶ᵦ Y) (g : Y ⟶ᵦ Z)
    (h : f.fiber.Short g.fiber)
    (m : X.mass + Z.mass = Y.mass) (p : Surjective g.obj) :
    f.obj.Short g.obj := by
  have hg := g.isStrict_of_surjective p
  refine (f.short_iff g).mpr ⟨f.isStrict_iff.mpr ?_,hg,h⟩
  rw [Obj.Hom.ker_eq_bot.mpr h.injective, X.price_bot, zero_add, h.exact.range]
  rw [hg.mass_eq, Obj.Hom.range_eq_top.mpr h.surjective, Z.price_top] at m
  exact add_right_cancel m

variable [stage.GradeAPI]
variable {E : Geo} {J : Scope} {W : Width}

section

variable {C : Stage} {G H : LexMod (widthChart E J) C}

private theorem propagate_step (g : G.Hom H) (e : H.Exact)
    (hg : Surjective (g.eval W)) {i : Axis} (hi : i ∈ J) :
    Surjective (g.eval (W + 2 • i.sq)) := by
  obtain ⟨V,rfl⟩ : ∃ V, W = V + 2 • i.sq := ⟨W - 2 • i.sq, (sub_add_cancel ..).symm⟩
  let U := widthTag E J
  let j : ↥J := ⟨i,hi⟩
  let p := (widthSetup E J).pen j
  let X := V + 2 • i.sq
  let Y := X + 2 • i.sq
  let a := tagStep E V j
  let b := tagStep E X j
  have h := H.short_pencilCol U p V X Y a b (e _)
  have k := (g.restrict U).naturality_pencilRow p X Y b
  intro y
  obtain ⟨⟨x,z⟩,rfl⟩ := h.surjective y
  obtain ⟨x,rfl⟩ := hg x
  obtain ⟨z,rfl⟩ := hg z
  exact ⟨_, DFunLike.congr_fun k (x,z)⟩

end

namespace BLex

variable [stage.SetupAPI]
variable {F G H : BLex (widthChart E J) A}

/-- Detect pointwise short exactness.
We needn't assume the middle module exact. -/
public theorem short_of_balance (f : F.Hom G) (g : G.Hom H)
    (hF : F.Exact) (hH : H.Exact)
    (h : ∀ V, GoodWidthIn J V → (f.gen.eval V).Short (g.gen.eval V))
    (m : ∀ V, GoodWidthIn J V → (F.eval V).mass + (H.eval V).mass = (G.eval V).mass)
    (hw : GoodWidthIn J W)
    (p : Surjective (g.eval W).obj)
    (U : (widthChart E J).Obj) :
    (f.app U).obj.Short (g.app U).obj := by
  let D := {V | GoodWidthIn J V ∧ Surjective (g.over.eval V)}
  have hd : IsGrid J D := {
    nonempty := ⟨W,hw,p⟩
    valid := fun _ hv => hv.1
    step := fun _ _ hv hi =>
      ⟨(IsGrid.all J).step hv.1 hi, propagate_step g.over hH.over hv.2 hi⟩
  }
  have k : LexMod.Short f.over g.over := by
    apply LexMod.Short.of_cogen (hd.cogen E)
    intro V
    exact bundle_short (f.eval V) (g.eval V) (h V V.property.1) (m V V.property.1) V.property.2
  exact k.app U (hF.over _)

end BLex
end OAI.NumberTheory.BSD
