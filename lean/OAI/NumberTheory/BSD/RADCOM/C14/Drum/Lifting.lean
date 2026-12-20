module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Early
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] (D : Drum W)

/-- Billed rate pairing. -/
def bill (B : Box) (G : ℝ → Strip W) (V : Strip W) : ℝ :=
  D.payRate B (fun s => V ⊓ G s)

/-- Requirements on tape comparison `x` for lifting at step size `d`. -/
structure Flood (F : ℝ → Thread W) (d : ℝ) (x : W.G.Back.NFlag) : Prop
    extends W.TestF (D.T d) x where
  plain {w} : d ≤ w → D.tape.last d w (D.early F w) ≤ x.cut (w - d)
  ink (B) {w} : d ≤ w → D.tape.last d w (D.early F w ⊔ D.ink B w) ≤
    x.cut (w - 2*d - B.mass)

/-- Requirements on nonnegative slot comparison `G`. -/
structure Lantern (B : Box) (F : ℝ → Thread W) (d : ℝ)
    (G : ℝ → Strip W) : Prop extends D.Graded B (D.full B) G where
  nn : G 0 = D.full B
  catchStep (i : ℕ) :
    let w := i * d
    (D.ev B w).comap (D.early F w) ≤ G (w - B.mass) w

/--
Posted flag on slots and target tape flag, related via a family `Q` of local masks
(arguments duration, tape width). At score `s` the posted slot flag `J` passes
modulo mask even a gate at score `e+s`. The target bonus raises tape scores on
mask by the slot mass.
-/
structure Posts (B : Box) (F : ℝ → Thread W) (d e : ℝ)
    (x target : W.G.Back.NFlag) (Q : ℝ → ℝ → W.C.Back.Cut)
    (J : ℝ → Strip W) : Prop extends D.Graded B (D.full B) J where
  nn : J 0 = D.full B
  leFlag (s) : J s ≤ F s B
  arrival {z s} (w) : 0 ≤ z → 0 ≤ s →
    D.arrival z B (J s) w (e+s) ≤ D.v.bar z (D.T w) (D.early F w) ⊔ Q z w
  put {z w} : 0 ≤ z → d ≤ w →
    let j := D.v.bredArr z (D.btape.put d w)
    let H := D.v.bar z (D.T w) (D.early F w)
    j.comap (H ⊔ Q z w) ≤ j.comap H ⊔ Q z d
  stepF : W.StepF (D.T d) target
  bright : target.cut 0 = (W.H (D.T d)).full
  bonus {z} (u) : 0 ≤ z →
    D.v.bar z (D.T d) (x.cut u) ⊔
      (D.v.bar z (D.T d) (x.cut (u - B.mass)) ⊓ Q z d) ≤
    D.v.bar z (D.T d) (target.cut u)

class LiftBound : Prop where
  bound {W : Coh} [W.Here] {D : Drum W} (h : D.Good) {B : Box}
    {F : ℝ → Thread W} (f : D.Bright F)
    {T d e : ℝ} (ht : 0 < T) (hd : 0 < d) (he : 0 ≤ e)
    (low : T ≤ B.lowDepth D.p e)
    {x target : W.G.Back.NFlag} {G J : ℝ → Strip W} {Q : ℝ → ℝ → W.C.Back.Cut}
    (light : D.Flood F d x) (lantern : D.Lantern B F d G)
    (posts : D.Posts B F d e x target Q J)
    {V : Strip W} (v : D.Stable B V) :
    D.ρ * D.v.liftPriceF T (D.T d) target ≤
      (2 / T) * (D.cost B V B.mass + D.bill B G V - D.bill B J V + d * D.rate B V) +
        D.ρ * (target.mean - D.mean F + 2*d) - len (V 0)

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
