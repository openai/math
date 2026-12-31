module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.PortControlPlayback
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Controller exchange

The exterior player is entitled to call the macro controller; he submits
a through-forcing and a phase offset at each seam. On receiving the
controller response he must deliver actual data verifying the incoming
phase at the seam.

The controller also makes use of interior players' provisional phase
messages in computing readings. Here the exterior player's obligation
`exchange` uses the interior receipt predicates directly, after seeing
these messages. We show how a broadcast with compatible phases fulfills
it.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Laser.Ray Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control

def probe (j : Bool) : ℂ := if j then -Complex.I else 1

namespace Key

variable (K : Key) {θ : Turf} (s : Show θ)

section

variable (song : Hy (Cx (Song θ))) (Z : Bool → Fin K.count → Hy Density)
  (ψ : Slot K → Hy PhaseFn)

def delivery (q : Slot K) : Delivery :=
  ⟨(song (probe q.2)).u.uncurry, Z q.2 q.1, ψ q⟩

/-- The delivered phase at a seam (on duty): announced offset plus
the long read of the played song minus the short read of its
through-wave. -/
def Pays (δ r : Hy ℝ) (a : Slot K → Hy Density) : Prop :=
  ∀ q, Ev (∀ l ∈ duty δ r, ψ q (K.seam q.1 .back l) =
    a q l + K.readLong s (song (probe q.2)) q.1 l -
      K.readShort q.1 (song (probe q.2)).u.uncurry l)

end

def exchange (δ r : Hy ℝ) (dev : Fin K.count → Hy Device) (h : Fin K.count → Hy ℝ) :
    Exchange K :=
  fun T f ψp post =>
    ∃ d, post d ∧ ∀ q, K.receipt q.1 δ r (dev q.1) (h q.1) T (f q) (ψp q) (d q)

lemma mediates (δ r : Hy ℝ) (dev : Fin K.count → Hy Device) (h : Fin K.count → Hy ℝ) :
    Mediates K (fun q => K.receipt q.1 δ r (dev q.1) (h q.1)) (K.exchange δ r dev h) :=
  fun _ _ _ _ _ _ _ h => h

lemma Visit.within (i : Fin K.count) {δ r : Hy ℝ} {T : ℝ}
    {F f w p : Hy MeanFn} {Z : Hy Density}
    (h : K.Visit i (15 * K.fleet.L) δ r F w p Z)
    (hT : K.Range T)
    (he : Ev (Set.EqOn F f (K.fleet.diamond i T))) :
    K.Visit i T δ r f w p Z :=
  { h with
    eqn := by
      filter_upwards [h.eqn, he] with _ h he x hx hx'
      rw [← he hx]
      exact h _ (K.fleet.diamond_mono _ hT.2.le hx) hx' }

variable [Tracks] {K s}

/-- A broadcast furnishes receipts at compatible phases. -/
lemma Broadcast.receipt
    {T} {δ r : Hy ℝ} {dev : Fin K.count → Hy Device} {z : Hy ℂ}
    {h : Fin K.count → Hy ℝ} {F y} {song : Hy (Cx (Song θ))} {p Z}
    {f : Slot K → Hy MeanFn} {ψp ψ : Slot K → Hy PhaseFn}
    {a : Slot K → Hy Density}
    (hb : K.Broadcast s δ r dev z h F y song p Z)
    (hT : K.Range T)
    (he : ∀ q, Ev (Set.EqOn (F (probe q.2)).uncurry (f q) (K.fleet.diamond q.1 T)))
    (hy : ∀ q, Ev (∀ l ∈ duty δ r,
      y q.2 q.1 l = a q l - ψp q (K.seam q.1 .back l)))
    (hpay : K.Pays s song ψ δ r a) :
    ∀ q, K.receipt q.1 δ r (dev q.1) (h q.1) T (f q) (ψp q) (K.delivery song Z ψ q) := by
  rintro ⟨i,j⟩
  have hv := (hb.channel j).visit i
  refine ⟨p j i, Visit.within K i hv hT (he (i,j)), ?_⟩
  let w : Hy MeanFn := (song (probe j)).u.uncurry
  filter_upwards [(hb.channel j).demand i, hv.edible, hv.pole.edible, hpay (i,j), hy (i,j)]
    with _ hd ew ep hp hy
  refine hd.congr fun l hl => ?_
  change y j i l + K.readLong s (song (probe j)) i l +
      K.readShort i (p j i) l =
    ψ (i,j) (K.seam i .back l) - ψp (i,j) (K.seam i .back l) + K.readShort i (w + p j i) l
  rw [hy l hl, hp l hl, readShort_add (w := w) (ew l hl) (ep l hl)]
  abel

end Key

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
