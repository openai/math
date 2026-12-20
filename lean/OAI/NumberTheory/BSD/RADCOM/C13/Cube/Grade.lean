module
public import OAI.NumberTheory.BSD.RADCOM.C13.Axis
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Panel
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.JointService

/-!
# Conservation for cubes
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube

open Conservation Translation

/-- Joint cost property and single primary cone cost property
for a cube. -/
structure Stable {T : Tower} [T.CoreBridge] {D : Coh} [D.Coords]
    {Ps : GoodSet} [D.RRegular Ps] {G : QGroup} {n d : ℕ}
    (s : PhaseV T D Ps G) (M : Mix T D n) (J : Pen T D.C)
    (p : Fin d → Mix.Post n) (B : Box) (ta tw : ℚ)
    (A F : Pen T D.C) (g : HMat ℕ → D.G.Arr) : Prop where
  ready : JointReady (marks p) F ta tw B.nuLo
  single {τ e L X XF} :
    Safe B ta tw e L →
    From p J ta tw g X (seedCut s p B τ e L) →
    Lift A (refs M p) F X XF →
    Amp.Primary (marks p) F ta tw XF

open Mix

class Grade : Prop where
  stable
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
    [EvalTheory] {G : QGroup}
    (i : W.Strong D) [i.Coords] (Q : Tests T W.N)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy]
    (j : Fin n) (o : Renew.Output W D Ps G T)
    {d : ℕ} (v : PhaseV T W Ps G) (V : Vertical T D)
    (Q' : Tests T D.N) (s : PhaseV T D Ps G)
    (p : Fin d → Post n) (B : Box) (ta tw : ℚ)
    (A F : Pen T D.C) (g : HMat ℕ → D.G.Arr) :
    Axis i Q R K M j o (d := d) v V Q' s →
    PostsOK p j → 0 < ta → 0 < tw → 0 < B.h →
    Panel M (V.pen B B.mass) p ta tw A F →
    Relay s M o.J p B ta tw A g →
    Stable s M o.J p B ta tw A F g

end OAI.NumberTheory.BSD.RADCOM.C13.Cube
