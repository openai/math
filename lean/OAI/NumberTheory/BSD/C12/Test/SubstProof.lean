module
public import OAI.NumberTheory.BSD.C12.Test.DegreeSubst
public import OAI.NumberTheory.BSD.C12.Test.Ops
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
import OAI.NumberTheory.BSD.C06.XP.BinaryOps
import OAI.NumberTheory.BSD.C06.XP.Change
import OAI.NumberTheory.BSD.C06.XP.ChangeGood
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.Poly.EulerChange
import OAI.NumberTheory.BSD.C12.Test.DegreeVolume
import OAI.NumberTheory.BSD.C12.Test.RegularB
import OAI.NumberTheory.BSD.C12.Gram.Change
import OAI.NumberTheory.BSD.C12.Gram.Split

/-!
# Substitution and other operations

Probes: compatibility of extended polynomials with affine width
substitution. We extend the substitution blockwise by identity
on the probes, which is still good at some width for the external
product. Thus apply the Euler change-of-variables formula.

C12 Ops: collect external product operations.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes

open LexMod EP

variable [_root_.OAI.NumberTheory.BSD.LexMod.XPAPI]
  [_root_.OAI.NumberTheory.BSD.LexMod.XPStageAPI] [_root_.OAI.NumberTheory.BSD.LexCogenAPI]
  [_root_.OAI.NumberTheory.BSD.EP.EulerAPI] [_root_.OAI.NumberTheory.BSD.LexSiteAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.AG.stage.PDDAPI]
  [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI] [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI]

theorem box_change {E : Geo} {C : Stage} [C.Tensor]
    {s s' t u u' : Scope} (p : FParts₂ s t u) (q : FParts₂ s' t u')
    {c : WidthAffine s s'} {V}
    {F : LexMod (widthChart E s') C} {G : LexMod (widthChart E t) C}
    {H : LexMod (widthChart E u') C} {L : LexMod (widthChart E u) C}
    (x : IsBox₂ F G H) (y : IsBox₂ (F.change c) G L)
    (h : F.ChangeGood c V) (g : G.HasGood)
    {v} (hv : AdditiveInvariant v) :
    L.euler v = EP.pre (c.A + projW t) (EP.shift c.T • H.euler v) := by
  have r := c.isAdd_blockAdd (.id t) p q
  let z := (x.change r).congr (.refl _) G.changeIdIso (.refl _)
  obtain ⟨W,g⟩ := g
  rw [(y.compare z (p.boxDense E)).euler_eq hv,
    (x.changeGood r h g.changeGood_id).euler hv, r.A, r.T, WidthAffine.id_T, add_zero]
  rfl

public theorem substAPI [API] : SubstAPI where
  xp hp _ _ _ _ lin _ ch _ hT d d' := by
    have p := FParts₂.of_disjoint d
    have q := FParts₂.of_disjoint d'
    have m := hp.api.regular_many hT
    exact box_change p q ((ch.regular lin).isBox m q) ((ch.change_regular lin).isBox m p)
      ch m.hasGood .vol

public theorem degreeSubstAPI [DegreeAPI] : DegreeSubstAPI where
  dxp hp _ _ _ _ lin _ ch _ hT d d' := by
    have p := FParts₂.of_disjoint d
    have q := FParts₂.of_disjoint d'
    have m := hp.degree.regular_many hT
    exact box_change p q ((ch.regular lin).isBox m q).over ((ch.change_regular lin).isBox m p).over
      ch.over m.hasGood.over .degree

end OAI.NumberTheory.BSD.Probes


namespace OAI.NumberTheory.BSD.C12

open Probes
open BLex
open LexMod (XPAPI XPStageAPI XPUpgradeAPI)

variable [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.LexMod.XPAPI] [_root_.OAI.NumberTheory.BSD.LexMod.XPStageAPI]
  [_root_.OAI.NumberTheory.BSD.LexMod.XPUpgradeAPI] [_root_.OAI.NumberTheory.BSD.LexCogenAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI] [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.MarkAPI]

public theorem opsAPI : OpsAPI where
  ops _ _ _ _ _ := {
    can := fun p l r => l.canBox r p
    regular := fun x => x.regular
    good := fun x p _ _ l r => x.over.good p l.over r.over
    line := fun x p l r => x.line p l r
    line_change := fun h _ e => h.change _ e
    cmp := fun p x y => ⟨BLex.ofIso _ _ (Volume.cmp p x.over y.over).some⟩
    swap := fun x => ⟨XP₂.ofOver _ _ _ x.over.swap⟩
    assoc := Degree.assoc
    change := fun x _ _ _ e => ⟨XP₂.ofOver _ _ _ (x.over.change e)⟩
    id := fun F => ⟨F.changeIdIso⟩
    regular_shift := fun h => h.shift
  }

end OAI.NumberTheory.BSD.C12
