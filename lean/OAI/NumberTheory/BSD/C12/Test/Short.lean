module
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C06.LexCut.Short

/-! Volume form additivity on exact sequences and monotonicity on monos. -/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes
open EP

variable {E : Geo} {C : Stage} [C.Tensor] {s : Scope}
  {P : Probes E C} {k : C.KLin Kalg}
  {F G J : LexMod (widthChart E s) C}
  {p : F.Hom G} {q : G.Hom J}

/-- Extended polynomials add on short exact sequences. -/
structure ShortRules (P : Probes E C) (k : C.KLin Kalg) : Prop where
  xp {s : Scope} {F G J : LexMod (widthChart E s) C} {p : F.Hom G} {q : G.Hom J}
    (e : LexMod.Short p q) (hf : F.Regular k) (hg : G.Regular k) (hj : J.Regular k)
    {T} (hT : OK Set.univ s T) :
    P.xp k G T = P.xp k F T + P.xp k J T
  pos {s : Scope} {F G : LexMod (widthChart E s) C}
    (p : F.Hom G) (inj : ∀ U, Function.Injective (p.app U))
    (lin : G.IsLinear k.toScalars) {W} (hf : F.Good W) (hg : G.Good W) :
    (P.H G W - P.H F W).Pos

class ShortAPI : Prop where
  rules {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {P : Probes E C} {k : C.KLin Kalg} : P.Good k → P.ShortRules k

theorem Rules.H_short_of_xp (hp : P.Rules k)
    (hf : F.Regular k) (hg : G.Regular k) (hj : J.Regular k)
    (hx : ∀ {T}, OK Set.univ s T → P.xp k G T = P.xp k F T + P.xp k J T) :
    P.H G = P.H F + P.H J := by
  funext W
  exact (hp.reads hg W).uniq (((hp.reads hf W).add (hp.reads hj W)).congr fun _ d => by
    rw [Pi.add_apply, ← hp.xp_singleton hf d, ← hp.xp_singleton hg d,
      ← hp.xp_singleton hj d, hx (ok_singleton.mpr ⟨d,.univ _⟩)])

variable [C.TensorFlat] [C.TensorVol] [ShortAPI]

theorem Good.xp_short (hp : P.Good k)
    (e : LexMod.Short p q) (hf : F.Regular k) (hg : G.Regular k) (hj : J.Regular k)
    {T} (hT : OK Set.univ s T) : P.xp k G T = P.xp k F T + P.xp k J T :=
  (ShortAPI.rules hp).xp e hf hg hj hT

theorem Good.H_short [API] (hp : P.Good k)
    (e : LexMod.Short p q) (hf : F.Regular k) (hg : G.Regular k) (hj : J.Regular k) :
    P.H G = P.H F + P.H J :=
  hp.api.H_short_of_xp hf hg hj (hp.xp_short e hf hg hj)

theorem Good.H_pos_diff (hp : P.Good k)
    (p : F.Hom G) (inj : ∀ U, Function.Injective (p.app U))
    (lin : G.IsLinear k.toScalars) {W} (hf : F.Good W) (hg : G.Good W) :
    (P.H G W - P.H F W).Pos :=
  (ShortAPI.rules hp).pos p inj lin hf hg

end OAI.NumberTheory.BSD.Probes
