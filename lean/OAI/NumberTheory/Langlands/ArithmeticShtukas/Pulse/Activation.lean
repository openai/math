module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.House
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Track
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LagAPI

/-!
# Tracked trajectories specialize at activated evaluations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse



open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj

variable {B : Base} {N : Sky finiteKit B.R} {E : GField}

structure Activation (H : House B N E) : Prop where
  bound {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Period ι} {j : Post E} {P : Track Λ j}
    {M : Lab finiteKit} {m : Msg ι Unit M} {x : State N.gen M}
    (hm : m.Valid) (tr : H.D.Tracks P m x)
    {R ε h : ℝ} (net : Netting Λ P.path R) (pe : m.Peels R ε h) (ep : 0 ≤ ε)
    {ω : (B.prime j.1).Eval} (hv : B.sector j.1 ω E.toLField = j.2.val)
    {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (e : Env j.1 ι) (eq : e.Λ = Λ) (b : Fr.Bounds e.g e.b P.path t)
    (c : cost m e.dest t (e.point (H.meter j.1 ω) P.path t) ≤ δ * t * H.w) :
    dist (N.fiberSun ω (dilate t x)) (played (H.meter j.1 ω) m Λ P.path t)
      ≤ leeway ι M ε δ * t * √H.w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
