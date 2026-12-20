module

public import OAI.NumberTheory.BSD.C12.Test.Limit
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.C06.Lex.Site

import OAI.NumberTheory.BSD.C06.PLim.Box
import OAI.NumberTheory.BSD.C06.PLim.Euler
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Continuity of H at ultralimits

Append a fresh test on each side. Links extend to the external
products, hence their Euler polynomials converge since goodness holds
eventually at a fixed width (sum of the two good widths).
Apply continuity of quaternionic reading from fresh tests.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Probes

open ShaFiniteness Stage RankCircuits.EC Filter Topology
open AG EP LexMod

variable [API] [XPStageAPI] [XPAPI]
  [EulerAPI] [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI] [LexCogenAPI]

public theorem limitAPI : LimitAPI where
  tendsto_H := by
    intro ι C D _ _ _ _ _ _ _ P _ _ u K k E Q q s F f W l r lim hQ hq hF hf hg
    have gf := l.good_of_eventually lim hg
    refine tendsto_pi_nhds.mpr fun V => ?_
    apply (hq.api.reads ⟨hf,gf.hasGood⟩ V).tendsto
      (hg.mono fun i gi => (hQ i).api.reads ⟨hF i,gi.hasGood⟩ V)
    intro t d
    let part := FParts₂.of_disjoint d
    let X i := (part.canBox (K i) (hF i) ((hQ i).linear t)
      (fun _ => Obj.flat _) (fun _ => Obj.flat _)).isBox
    let x := (part.canBox k hf (hq.linear t)
      (fun _ => Obj.flat _) (fun _ => Obj.flat _)).isBox
    let b := l.box₂ (r t) part X x
    exact b.tendsto_volEuler_one lim (hg.mono fun i gi =>
      (X i).good part gi ((hQ i).good_diag t (show 0 < (1:ℚ) + 0 by norm_num)))

end OAI.NumberTheory.BSD.Probes
