module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Terminal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchUpdate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API

/-!
# Sending the center solution

Horizontal step of the direct construction, ADc–ADj2 & ADl. Propagate
the experiment to the wall and obtain receipts: stress approximations
in the final marking, incoming rays (for the past), the horizon sheet and
wall deadline (for a fold). Also, in the past, reach the terminal slice
with charges matched.

These are separate piece constructions. E.g., a receipt asks about just one
propagation's target window. All receipts at one desk use **the same**
exterior and offsets. In this way we can go on to consume the receipts
in a common development.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Ultra ADS.Tangent
open scoped ContDiff Matrix.Norms.Elementwise

/-- Orient an exterior toward a send. The base orientation here is past. -/
def orient (p : Pol) (g : Rep) : Rep :=
  match p with
  | .past => g
  | .future => Canvas.rev g

/-- Use the final marking and future orientation of a piece. -/
def finish {M : Mfd 4} (W : Wall M) (p : Pol) (β : cyl → cyl) : Wall M :=
  let W' := match p with
    | .past => W.reverse
    | .future => W
  W'.remark β

/-- An updated exterior (past orientation), final marking, offsets. -/
structure Desk where
  y : Rep
  β : cyl → cyl
  o : Offset

section
variable [Request] [Design] [Moment]

/-- The waveform stamps are in a charted part of the solution, seen in
final marking and orientation. `k` controls regularity and tested derivatives,
`j` controls precision. -/
def PulseChart (T : Trial) (k j : ℕ) (d : Desk) (e : Entry) : Prop :=
  ∃ (W : Wall (flat 4)) (U K : Set (V 4)) (f : V 4 → e.p.M),
    W.Good (T.mode.order k) U ∧ K ⊆ U ∧ IsCompact K ∧
    W.Copy (finish e.p.W T.mode.pol d.β) (T.mode.order k) K f ∧
    MapsTo f K e.p.K ∧
    ∀ q ∈ T.target, Pulse (W.dom K) (W.stress U) m T.mode.pol (d.o T.mode.pol)
      (radiation T.b.news) k (tol j) q

/-- Receipt for one target. Data all the way to the wall are recorded at entry. -/
structure Receipt (T : Trial) (k j : ℕ) (s : Sample) (d : Desk) (e : Entry) : Prop where
  lands : T.Lands (T.mode.order k) s (orient T.mode.pol d.y) e
  pulse : PulseChart T k j d e
  rays : T.mode = .quiet →
    Ray.Lit e.p.W e.p.K e.e {x | rad x ≤ 1/5}
      (Ray.strip (d.β ∘ cylRev) (d.o .past) m (T.b.catchBound + 2))
  sheet : T.mode = .fold → ∃ δ,
    Ray.Land e.p.W e.p.K k (e.e ∘ Ray.shell) (-s.sec) d.β δ ∧
    Cd (sph 2) line k δ ∧
    ClockClose k (tol j) (moving m (d.o .future) δ) (fun θ => T.b.last θ.val)

/-- In the past, reaching the remote slice from this entry. -/
def Reaches (R : Scale) (T : Trial) (s : Sample) (d : Desk) : Prop :=
  ∃ e : Entry, T.Lands ∞ s d.y e ∧
    ∃ a : IData, Terminal (finish e.p.W .past d.β) (e.p.K \ e.p.E) a ∧
      R.Exact a ∧ R.Zone Request.k a

end

/-- How much AF regularity to require (in fold requests).
Assembled before requests, etc. -/
class SendBill where
  bill : ℕ → ℕ

/-- Base exterior and choice of ready desks. Post-diagonal. -/
class SetDesk where
  old : Hy Rep
  ready : (Hy Desk) → Prop

variable [Request] [Design] [Scene]

open SetDesk SendBill ScaleClock SweepTime

/-- Propagation and return results. Post-diagonal. -/
class Send [SetDesk] [SendBill] [ScaleClock] [SweepTime] : Prop where
  initial : Ev (∀ x : V 3, 20000 < rad x → rad x < wr →
    Canvas.Valid 1 ∞ old (m • tx 0 x))
  static : ∀ x : V 3, 20000 < rad x → TendsCAt ∞ uf
    (fun i => letI : UIdx := i; Canvas.phys m (Canvas.dilate m old)) (Static.iso 1) (tx 0 x)
  returnQuiet {T : Trial} {s : Hy Sample}
      (past : T.mode = .quiet)
      (hT : ∀ q, T.Valid q)
      (hs : ∀ q, T.AC q s old) :
    ∃ d : Hy Desk, ready d ∧ Ev (Reaches R T s d)
  move {d : Hy Desk} : ready d → Ev (Move old d.y)
  warp {d : Hy Desk} : ready d → Ev (∃ z, IsWarp d.β z)
  center {d : Hy Desk} : ready d → ∀ k : ℕ, Ev (∀ θ, |(d.β (0, θ)).1 - R.T| < tol k)
  fits {d : Hy Desk} : ready d → ∀ k : ℕ, Ev (Fits R O d.o k)
  fly {T : Trial} {s : Hy Sample} {d : Hy Desk} {q k : ℕ}
      (hk : 30 ≤ k)
      (hq : bill k ≤ q)
      (hT : T.Valid q)
      (hs : T.AC q s (orient T.mode.pol old))
      (hd : ready d)
      (j : ℕ) :
    Ev (∃ e, Receipt T k j s d e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
