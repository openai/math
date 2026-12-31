module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Holder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TurnTheorem
public import OAI.NumberTheory.Langlands.LabelCoeff

/-!
# Granted wages

The intended bearer class for a creator salary: take the label
weight to the one-slot vacuum, then act by the creation correspondence
of the mosaic for the given list. The latter operation lands on the
initial word of cyclic turn states; we transport along the word
identity at the sash stage.

No reliance on choosing turn states in the definition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Config

open LatticeModifications AG AG.Space

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    (g : Config F) (l : g.setup.Scope p)

/-- Thus the degree used by sash salaries, `g.clock.totalDim / 2`,
is exactly half the dimension. Applies in this configuration
using the stance of any scope l. -/
lemma sash_degree (a : Mosaic ((g.arcForm l).profile ()).word) :
    g.clock.totalDim = 2 * a.dim :=
  (g.holder_dim l).symm.trans a.wordDim_eq

include l in
lemma creator_degree : g.clock.totalDim = 2 * (g.d.mosaic g.setup.hn).dim :=
  ((g.holder_dim l).symm.trans (congrArg wordDim (g.sash_word l).symm)).trans
    (g.d.mosaic g.setup.hn).wordDim_eq

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale]

/-- From label weight to bearer class, by the creator. -/
def grant : l.Weight →ₗ[ℂ] g.HolderClass l :=
  let ρ := (l.setting Unit).wtRep
  MarkCH.transfer ρ (g.sash_word l) ∘ₗ
    MarkCH.act ρ ((g.d.mosaic g.setup.hn).create p.val l.ground.k) ∘ₗ
    MarkCH.std ρ ∘ₗ
    l.weightsUnit.toLinearEquiv.toLinearMap

lemma grant_apply (w : l.Weight) :
    g.grant l w =
      MarkCH.transfer (l.setting Unit).wtRep (g.sash_word l)
        (MarkCH.act _ ((g.d.mosaic g.setup.hn).create p.val l.ground.k)
          (MarkCH.std _ (l.weightsUnit w))) := rfl

private lemma shift_mosaic (w : l.Weight)
    {u v : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step g.n g.setup.Emb)} {a : Mosaic u} {b : Mosaic v}
    (e : u = v) (h : HEq b a) :
    MarkCH.transfer (l.setting Unit).wtRep e
        (MarkCH.act _ (a.create p.val l.ground.k) (MarkCH.std _ (l.weightsUnit w))) =
      MarkCH.act _ (b.create p.val l.ground.k) (MarkCH.std _ (l.weightsUnit w)) := by
  subst e
  rw [eq_of_heq h]
  rfl

/-- The granting formula can equally use a mosaic stated directly
on the word for the sash, provided this mosaic agrees. -/
lemma grant_mosaic {a : Mosaic ((g.arcForm l).profile ()).word}
    (h : HEq a (g.d.mosaic g.setup.hn)) (w : l.Weight) :
    g.grant l w =
      MarkCH.act (l.setting Unit).wtRep (a.create p.val l.ground.k)
        (MarkCH.std _ (l.weightsUnit w)) :=
  g.shift_mosaic l w (g.sash_word l) h

open Cyclic

variable [Crossing p.val l.ground.k g.n g.setup.Emb]

lemma grant_successful (w : l.Weight)
    {roots : g.setup.Emb → Fin g.n → ℂˣ}
    {t : TurnStates g.d roots (markedTurns (l.setting Unit).wtRep)}
    (s : Successful g.setup.hn (l.setting Unit).wtRep (l.weightsUnit w) t) :
    g.grant l w =
      MarkCH.transfer (l.setting Unit).wtRep (g.sash_word l)
        (t.state (g.d.initial l.perm) t.orbit.z) :=
  congrArg _ s.creation.symm

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
