module

public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Frame
public import OAI.NumberTheory.BSD.C12.Test.Subst
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen

import OAI.NumberTheory.BSD.C06.XP.Range
import OAI.NumberTheory.BSD.C06.XP.OneSlot

/-!
# Freezing the diagonal comparison

A pure-natural family on a split reel gives a Lex isomorphism upon
shrinking from total to marker axes. This in turn preserves quaternionic
probe H on the marker axes. Here we give
both the shrinking construction on a reel and the H consequence,
the latter assuming the isomorphism extension property `Reel.Extends`.
The extension itself is shown at the end using external-product theory.
-/

-- For performance of `Module Kalg` synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Casting.Reel
open ShaFiniteness Stage Obj RankCircuits.EC AG

variable {E : Geo} {C : Stage} [C.Tensor]
    {J T : Scope} {c : Reel J}
    {F : LexMod (widthChart E T) C} {G : LexMod (widthChart E J) C}
    {K : C.Obj}

variable [C.TensorFlat] [stage.GradeAPI]

namespace Compare

variable (e : c.Compare F G K) (h : J ⊆ T)

/-- The pointwise comparison, after shrinking F. -/
def plate (i : c.ι) : (F.shrink h).eval (c.w i) ≅ₒ (G.push K.tensRight).eval (c.w i) :=
  (F.shrinkEval h (c.valid i)).trans (e.iso i)

theorem plate_nat [EncodeAPI] (i j : c.ι) (s t : MarkVal)
    (hs : s ∈ marks E (c.v j - c.v i)) (ht : t ∈ marks E (c.h j - c.h i)) :
    (e.plate h j).hom ∘ₒ (F.shrink h).act _ _ (s*t) =
      (G.push K.tensRight).act _ _ (s*t) ∘ₒ (e.plate h i).hom := by
  have hsh :
      (F.shrinkEval h (c.valid j)).hom ∘ₒ (F.shrink h).act _ _ (s*t) =
        F.act _ _ (s*t) ∘ₒ (F.shrinkEval h (c.valid i)).hom :=
    Obj.Hom.ext (F.shrinkEval_act h (c.valid i) (c.valid j) (s*t))
  simp only [plate, Iso.trans_hom]
  rw [Hom.assoc, hsh, ← Hom.assoc, e.nat _ _ _ _ hs ht, Hom.assoc]
  rfl

end Compare

/-- Extension property at the reel, with a given spectator. -/
def Extends (c : Reel J) (E : Geo) (K : C.Obj) (h : J ⊆ T) : Prop :=
  ∀ ⦃F : LexMod (widthChart E T) C⦄ ⦃G : LexMod (widthChart E J) C⦄ (_ : c.Compare F G K),
    Nonempty ((F.shrink h).Iso (G.push K.tensRight))

namespace Compare

variable [Probes.API] [Probes.SubstAPI] [C.TensorVol]
    {P : Probes E C} {k : C.KLin Kalg} {W : Width}

/-- Transport H on marker axes. -/
theorem entry (e : c.Compare F G K) (rk : K.vol = 1)
    {h : J ⊆ T} (ext : c.Extends E K h) (hp : P.Good k)
    (linF : F.IsLinear k.toScalars) (gF : F.Good W)
    (linG : G.IsLinear k.toScalars) (gG : G.Good W) {i j} (hi : i ∈ J) (hj : j ∈ J) :
    (P.H F W).entry i j = (P.H G W).entry i j := by
  obtain ⟨a⟩ := ext e
  have reg : (F.shrink h).Regular k :=
    ⟨linF.pre ((WidthAffine.incl h).isLinear_pre E), (gF.shrink h gG.valid).hasGood⟩
  rw [← hp.H_shrink linF h gG.valid gF gG.valid hi hj, hp.api.H_iso a reg,
    hp.api.H_tensRight ⟨linG, gG.hasGood⟩, rk, one_smul]

end Compare
end OAI.NumberTheory.BSD.C13.Casting.Reel

end

/-!
## Extending pure-natural comparisons on a reel

After shrinking, source and target are on the same scope.
On the reel we have isomorphisms natural for pure actions.
They are then natural for all actions, thus extend to an isomorphism
of modules.
-/

public section
namespace OAI.NumberTheory.BSD.C13.Casting.Reel

open ShaFiniteness Stage AG RankCircuits.EC

variable [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI] [_root_.OAI.NumberTheory.BSD.LexCogenAPI]
  [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI] [_root_.OAI.NumberTheory.BSD.MarkAPI]

theorem extension {J T : Scope} (c : Reel J) (E : Geo)
    {C : Stage} [C.Tensor] [C.TensorFlat] (K : C.Obj) (h : J ⊆ T) :
    c.Extends E K h := by
  intro F G e
  refine ⟨LexMod.Iso.ofRange c.w c.grid (e.plate h) ?_⟩
  intro i j
  exact c.parts.natPure (c.left i) (c.right i) (c.left j) (c.right j)
    rfl rfl (e.plate_nat h i j)

end OAI.NumberTheory.BSD.C13.Casting.Reel

end
