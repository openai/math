module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone.SecondECalibration

-- internal

/-!
# Stabilization on a capped cylinder (V E4)

Two versions, both on the unit tube with linear waves supported
there. Both assume a periodic horizon with certificate, and
high-frequency decay.

* Stabilize a **linear wave equation** by cap channels.
* Stabilize a **linearization** by cap channels on the original
  nonlinear equation (and compensating local force).

For these APIs we retain some natural geometric/setup hypotheses
even though unused (see theorem docs).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Cyl

variable {P : ℝ} {h : Horizon} {kh : ℕ∞} {f : X 4 → ℝ} {μ : ℝ}

namespace Wave

set_option linter.unusedVariables false in -- internal
/-- Linear stabilization, exterior case, with feedback strictly in the cap.
As in the settings theorem below we take a periodic horizon;
here only periodicity of the certificate is used, not `hhp`. -/
theorem stabilize_cap {ι : Type} [Fintype ι] [DecidableEq ι] {g : GField}
    {L : LinearEq ι} {k : ℕ∞} (hk : 200 ≤ k) (hp : 0 < P)
    (hg : GoodSide k .outer g) (hh : IsHorizon kh .outer g univ h)
    (hc : Cert kh .outer g univ h f μ) (hk' : 1 ≤ kh)
    (hhp : Periodic h P) (hfp : Periodic f P)
    (hlp : Periodic L P) (hl : COn k L (Cyl.tube 1))
    (he : ∀ x ∈ Cyl.tube 1, L.prin x = wpOf (g x))
    (hd : UpperRate L 1 0) (a : ℝ) :
    ∃ b : LinearBlock ι, b.eqn = L ∧
      (∀ χ ∈ b.channels, tsupport χ.act ⊆ tailRoom a P h ∧
        tsupport χ.sensor ⊆ tailRoom a P h) ∧
      b.CylValid k .supp (ball 1) a (a + P) ∧
      b.Seam k (ball 1) a (a + P) ∧
      b.Stable 1 .supp (ball 1) a (a + P) := /-impl-/ by
  let e : Phone.Echo ι .outer := ⟨L, g, h, f, a, P, μ, kh, k,
    hl.lower hk, he, hg, hh, hc, hk', hp, hlp, hfp⟩
  exact e.plain hl hd

end Wave

namespace ER.Settings
open Wave

set_option linter.unusedVariables false in -- internal
/-- Stabilize a cap while preserving the frozen equation, by cap
channels and a corresponding reset of the local force.
`hn` is natural here (input frozen equation is then given by `s.base`),
but since we state preservation with target `s.base`, that assumption
is not used. -/
theorem Cap.stabilize {s : Settings} {a : ℝ} {g : TenF} {k : ℕ∞}
    (hs : s.Cap a P h) (hn : s.cap = []) (hk : 500 ≤ k) (hp : 0 < P)
    (hg : GoodSide 500 .outer (tensor g)) (hgp : Cyl.Periodic g P)
    (hh : IsHorizon kh .outer (tensor g) univ h)
    (hc : Cert kh .outer (tensor g) univ h f μ) (hk' : 1 ≤ kh)
    (hhp : Cyl.Periodic h P) (hfp : Cyl.Periodic f P)
    (hr : s.RegBase k (Cyl.tube 1))
    (hd : UpperRate (s.base.eWave g) 1 0) (hd' : UpperRate (s.base.eWave g) 10 0) :
    ∃ s' : Settings,
      s' = { s with f := s'.f, cap := s'.cap } ∧
      s'.Cap a P h ∧ s'.RegBase k (Cyl.tube 1) ∧
      (s'.repeated a P).freeze g = s.base ∧
      Dies ((s'.repeated a P).linF g) 30 .supp (ball 1) a (a + P) := /-impl-/ by
  let r : Phone.Site .outer :=
    ⟨a, P, hp, g, h, kh, f, μ, hg, hh, hc, hk', hgp, hhp, hfp, s, k, hk,
      hs.periodic, hs.scale, hr⟩
  exact r.cap hs ⟨hd, hd'⟩

end ER.Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
