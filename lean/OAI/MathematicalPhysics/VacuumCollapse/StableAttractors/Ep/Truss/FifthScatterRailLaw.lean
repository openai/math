module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterTruss
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitAccuracy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneInterfaceSpec

/-!
# Polarization law on installed duct segments

End segments (`Pad.EndLaw`), wire transmission (`Cable`) and continuation
to print (`RemoteLaw`).
Also bundles a convenient geometry context `Rigged`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss

set_option autoImplicit false

open Fifth ER
open scoped Matrix

/-- Inputs from cell setup and installed duct geometry. -/
class Rigged [Epoch] : Prop extends
    BeamOK, GoodDucts, GatePatches, GateInterfaces, TxAccurateAll where
  synced : ∃ T : ℋ ℝ, ∀ {a : ℋ Addr} (i : ℋ ℤ), Ev (a ∈ board.gates) →
    Ev ((sillAt a i).time = T + mark i)

def Stage.Lorenz (S : Stage) (h : Ten ℂ) : Prop :=
  Raw.symC (fun i => (invTen S.g i : ℂ)) (fun i => (S.p i : ℂ)) h = 0

/-- Transport carries Lorenz states and intertwines TT amplitudes therein. -/
def Relay.Polar (r : Relay) : Prop :=
  ∀ v, r.src.Lorenz v → r.dst.Lorenz (r.send v) ∧
    ∀ h, r.dst.read (r.send v) h = r.weight h * r.src.read v h

structure Stage.BasisOK (S : Stage) : Prop where
  norm : S.p ⬝ᵥ S.n = 1
  null : Raw.bil S.g S.n S.n = 0
  frame (i j : Fin 2) : Raw.bil S.g (S.e i) (S.e j) = if i = j then 1 else 0
  perp (i : Fin 2) : S.p ⬝ᵥ S.e i = 0
  orth (i : Fin 2) : Raw.bil S.g (S.e i) S.n = 0

variable [Epoch]

structure Adapted (S : ℋ Stage) (L : ℋ Label) (A : ℋ (Mat 4)) : Prop where
  /-- For incoming: a tensor in actual frame to plane input in ideal frame. -/
  enter : ∃ B : ℋ (Mat 4), K.Bd (-0.99) (A.inv - B) ∧
    Ev (∀ v, S.Lorenz v →
      Plane.Lorenz L (pullSymℂ B v) ∧
      Plane.read (Plane.axes L) (pullSymℂ B v) = S.read v)
  /-- For outgoing: from ideal plane residual to actual stage. -/
  leave : ∃ B : ℋ (Mat 4), K.Bd (-0.99) (A - B) ∧
    Ev (∀ v, Plane.Lorenz L v →
      S.Lorenz (pullSymℂ B v) ∧
      S.read (pullSymℂ B v) = Plane.read (Plane.axes L) v)

structure Relay.Passing (r : ℋ Relay) (loss : ℝ) : Prop where
  polar : Ev r.Polar
  send {d : ℝ} {v : ℋ (Ten ℂ)} : K.Bd d v → K.Bd (d + loss) (r.send v)

structure Pad.EndLaw (P : ℋ Pad) (d : ℋ Duct) : Prop where
  stage {t : ℋ ℝ} {y : ℋ (X 3)} :
    Duct.Here d (X.cons t y) → H.Bd (-0.997) (t - P.sill.time) → H.Bd (-0.997) y →
    Adapted (P.stage d t y) P.label (chart P.sill (d.emb (X.cons t y)))
  short {u v : ℋ ℝ} {y : ℋ (X 3)} :
    Duct.Here d (X.cons u y) → Duct.Here d (X.cons v y) →
    H.Bd (-0.997) (u - P.sill.time) → H.Bd (-0.997) (v - P.sill.time) → H.Bd (-0.997) y →
    Relay.Passing (P.short d u v y) 0 ∧
    H.Bd (-0.0001) ((P.short d u v y).weight - 1) ∧
    K.g.Sym ⊤ (fun x : ℝ × ℝ × X 3 => (P.short d x.1 x.2.1 x.2.2).weight) (u, v, y)
      (fun _ => H.val ^ (0.995 : ℝ)) 1

/-- Transmission through a whole wire. In normalization by center time duration. -/
structure Cable (p : ℋ Port) (j : ℋ ℤ) (y : ℋ (X 3)) : Prop where
  passing : Relay.Passing (long p j y) 0.000001
  weight : K.g.Sym ⊤ (fun y => (long p j y).weight) y
      (fun _ => H.val ^ (0.995 : ℝ)) 1
  coeff : H.Bd (-0.0001) ((long p j y).weight - (optic.tx p).coeff)
  read : K.g.Sym ⊤ (fun y => (long p j y).splitter.read) y
      (fun _ => H.val ^ (0.995 : ℝ)) 1
  mount : K.g.Sym ⊤ (fun y => (long p j y).splitter.mount) y
      (fun _ => H.val ^ (0.995 : ℝ)) (K.val ^ (0.000001 : ℝ))
  rep : K.g.Sym ⊤ (fun y => (long p j y).splitter.rep) y
      (fun _ => H.val ^ (0.995 : ℝ)) 1
  splits : Ev ((long p j y).Splits (long p j y).splitter)
  feeds : Ev (∀ u, (long p j y).dst.Lorenz ((long p j y).splitter.mount u))
  damps {v : ℋ (Ten ℂ)} : K.Bd 0.001 v →
    K.Bd (-1) ((long p j y).splitter.debris ((long p j y).send v))

/-- Unnormalized relay from birth seat to a print point. -/
def lengthen [Cur] (p : Port) (j : ℤ) (x : X 4) : Relay :=
  let d := duct p j
  let P := here p j
  let y := d.labels x
  relay d P.sill.time (d.time x) y (P.seat d y) (printStage p j x) 1

structure RemoteLaw (p : ℋ Port) (j : ℋ ℤ) (x : ℋ (X 4)) : Prop where
  e : K.g.Sym ⊤ (fun x => (printStage p j x).e) x (fun _ => K.val ^ z) 1
  n : K.g.Sym ⊤ (fun x => (printStage p j x).n) x (fun _ => K.val ^ z) 1
  basis : Ev (printStage p j x).BasisOK
  polar : Ev (lengthen p j x).Polar
  weight : ∃ c : ℋ ℂ, K.Mag 0 c ∧ Ev (∀ h, (lengthen p j x).weight h = c)

class RailLaw : Prop where
  here_pad {p : ℋ Port} (j : ℋ ℤ) :
    Ev (board.HasOut p) → Pad.EndLaw (here p j) (duct p j)
  there_pad {p : ℋ Port} (j : ℋ ℤ) :
    Ev (board.IsWire p) → Pad.EndLaw (there p j) (duct p j)
  wire {p : ℋ Port} (j : ℋ ℤ) (hp : Ev (board.IsWire p)) {y : ℋ (X 3)} :
    H.Bd (-0.998) y → Cable p j y
  print {p : ℋ Port} (j : ℋ ℤ) (hp : Ev (board.HasOut p))
      {x : ℋ (X 4)} (hx : Duct.Inside (duct p j) x)
      (hy : H.Bd (-1) ((duct p j).labels x))
      (ht : K.Mag 0 (Real.exp ((duct p j).time x - (here p j).sill.time))) :
    RemoteLaw p j x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss
