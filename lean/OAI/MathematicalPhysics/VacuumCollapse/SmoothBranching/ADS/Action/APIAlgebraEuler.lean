module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIExterior

/-!
# Euler–Lagrange identities for the raw action

Bridge from the moment-divergence form of first variation to
kinetic adjoint form, before doubling and graph normalization.
See ADS `xlocal` §§1–2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix Filter
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

class EulerLagrangeAPI : Prop where
  Ed₃_moment {p : ESU} {a : ESU → Frm TAlg} {b : ESU → Two TAlg}
      (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    Ed₃ (fun x => moment (a x) (b x)) p =
      pair22 (connDiff a p) (b p) - w13 algPair (a p) (connDiff₂ b p)

  increment {p : ESU} {P u : ESU → Phase} {v : Phase}
      (hP : CmAt ESU 1 P p)
      (hu : CmAt ESU 1 u p)
      (h₀ : ∀ᶠ x in 𝓝 p, (P x).Good x)
      (h : ∀ᶠ x in 𝓝 p, (P x + u x).Good x)
      (hc : (P p).c = 0)
      (hv : Admissible p v) :
    increment p (P p) (u p) (connDiff (fun x => (u x).a) p) v 0 +
      w13 algPair v.a (connDiff₂ (fun x => (u x).b) p) =
        defect p (residual (P + u) p - residual P p) v

/-! ## Kinetic plane and its covariant derivatives

The coordinates themselves need only the tractor and slots, not a
phase. Useful also for state comparison and symplectic flux.
-/

open Generator

class PlaneAPI : Prop where
  pair (I : Tcr) {e} {m n : Two CEFE.Slot} (c d)
      (hm : map₂ Prod.snd m = kinetic e c)
      (hn : map₂ Prod.snd n = kinetic e d) :
    pair22 (bCoord I m) (pCoord I n) =
      pair22 (bCoord I n) (pCoord I m)
  Ed₂_pCoord {p : ESU} {I : ESU → Tcr} {m : ESU → Two CEFE.Slot}
      (hI : CmAt ESU 1 I p) (hm : CmAt ESU 1 m p)
      (U : Frm TAlg) (c)
      (h : map₂ Prod.snd (m p) = kinetic (legs U) c)
      (hp : par (I p) U (Ed I p) = 0) :
    Ed₂ (fun x => pCoord (I x) (m x)) p + w12 TAlg.br U (pCoord (I p) (m p)) =
      fun i => couple (I p) ((Ed₂ m p + w12 slotAct U (m p)) i)
  Ed₂_bCoord {p : ESU} {I : ESU → Tcr} {m : ESU → Two CEFE.Slot}
      (hI : CmAt ESU 1 I p) (hm : CmAt ESU 1 m p)
      (U : Frm TAlg) (c)
      (h : map₂ Prod.snd (m p) = kinetic (legs U) c)
      (hp : par (I p) U (Ed I p) = 0) :
    Ed₂ (fun x => bCoord (I x) (m x)) p + w12 TAlg.br U (bCoord (I p) (m p)) =
      fun i => bCouple (I p) ((Ed₂ m p + w12 slotAct U (m p)) i)
  Ed₂_conjugateB {p : ESU} {x : ESU → Split}
      (hx : CmAt ESU 1 x p)
      (hp : par (x p).I (x p).U (splitDeriv x p).dI = 0) :
    Ed₂ (fun y => conjugateB (x y)) p + w12 TAlg.br (x p).U (conjugateB (x p)) =
      AtI.defectB (x p).I ((x p).resDiv (splitDeriv x p) (-(x p).J))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
