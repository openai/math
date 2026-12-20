module

public import OAI.NumberTheory.BSD.C12.Test.Short
public import OAI.NumberTheory.BSD.C06.LexCut.Euler
public import OAI.NumberTheory.BSD.C06.XP.BoxOK

import OAI.NumberTheory.BSD.C06.LexCut.Good
import OAI.NumberTheory.BSD.C06.XP.Short
import OAI.NumberTheory.BSD.C12.Test.Regular

/-!
# Additivity on short exact sequences

Appending an external factor (`many`) to a short exact sequence
of regular modules gives a short exact sequence with good widths.
Euler polynomials add. This licenses additivity of the H forms.
Apply especially to a mono of regular modules good at a width:
the cokernel is good there too, so the difference of forms has
the same positivity bound as a single good module.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Probes

open ShaFiniteness Stage RankCircuits.EC AG EP LexMod

variable [API] [EulerAPI]
  [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
  [XPStageAPI] [XPAPI]

section

variable {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
  {P : Probes E C} {k : C.KLin Kalg} (hp : P.Good k)

include hp

private theorem xp_add {s} {F G J : LexMod (widthChart E s) C}
    {p : F.Hom G} {q : G.Hom J}
    (e : Short p q) (hf : F.Regular k) (hg : G.Regular k) (hj : J.Regular k)
    {T} (hT : OK Set.univ s T) :
    P.xp k G T = P.xp k F T + P.xp k J T := by
  let part := FParts₂.of_disjoint hT.disj
  have hm := hp.api.regular_many hT.bunch
  let x := hf.isBox hm part
  let y := hg.isBox hm part
  let z := hj.isBox hm part
  exact (e.box_left part hf.hasGood (fun _ => Obj.flat _) x y z).volEuler
    (x.hasGood part hf.hasGood hm.hasGood)
    (z.hasGood part hj.hasGood hm.hasGood)

private theorem short_rules [LexSiteAPI] : P.ShortRules k where
  xp := xp_add hp
  pos p inj lin _ hf hg := by
    have e := p.short_range_of_hasGood inj hf.hasGood
    have hj := e.good hf hg
    have a := Regular.mk (lin.of_injective p inj) hf.hasGood
    have b := Regular.mk lin hg.hasGood
    have c := Regular.mk (e.isLinear lin) hj.hasGood
    rw [hp.api.H_short_of_xp a b c (xp_add hp e a b c),
      Pi.add_apply, add_sub_cancel_left]
    exact hp.api.H_pos (e.isLinear lin) hj

end

public theorem shortAPI [LexSiteAPI] : ShortAPI where
  rules hp := short_rules hp

end OAI.NumberTheory.BSD.Probes
