module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Key.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Key.PortControlPlayback

/-!
# Controller exchange

The exterior player is entitled to call the macro controller; he submits
a through-forcing and a phase offset at each seam. On receiving the
controller response he must deliver actual data verifying the incoming
phase at the seam.

The controller also makes use of interior players' provisional phase
messages in computing readings. Below, the interior players expect
`receipt`, the exterior expects `exchange` (parametric in *any*
admissible additional offsets). In the mediation we use the interior
messages to choose the additional offsets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK

set_option autoImplicit false

open Filter
open scoped Topology ContDiff

noncomputable section

open Ultra EAlg Ray Port Port.Control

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

variable [Tracks]

/-- Announce full forcing F extending the interior messages, and
offsets a. After any compatible broadcast, deliver the played through-waves
and densities and the incoming phases as promised. -/
def exchange (δ r : Hy ℝ) (dev : Fin K.count → Hy Device) (z : Hy ℂ) (h : Hy ℝ) :
    Exchange K :=
  fun T f post =>
    ∃ (F : Hy (Cx (Ground (Ten ℝ)))) (a : Slot K → Hy Density),
      K.Twined z F ∧
      (∀ q, Ev (Set.EqOn (F (probe q.2)).uncurry (f q) (K.fleet.diamond q.1 T))) ∧
      (∀ q, Offset K.ω.sub (a q)) ∧
      ∀ (y : Bool → Fin K.count → Hy Density) (song : Hy (Cx (Song θ))) p Z,
        (∀ j i, Offset K.ω.sub (y j i)) →
        K.Broadcast s δ r dev z h F y song p Z →
        ∃ ψ, K.Pays s song ψ δ r a ∧ post (K.delivery song Z ψ)

omit [Tracks] in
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

lemma mediates (c : K.Core)
    {δ r : Hy ℝ} {dev : Fin K.count → Hy Device} {z : Hy ℂ} {h : Hy ℝ}
    (b : K.Playback s δ r dev z h) :
    Mediates K (fun q => K.receipt q.1 δ r (dev q.1) h) (K.exchange s δ r dev z h) := by
  rintro T hT f ψp post _hF hp ⟨F,a,hF,he,ha,hnext⟩
  let y (j : Bool) (i : Fin K.count) : Hy Density :=
    a (i,j) - ψp (i,j) ∘ K.seam i .back
  have hy j i : Offset K.ω.sub (y j i) :=
    fun x hx => (ha (i,j) x hx).sub (c.offset hT (hp (i,j)) x hx)
  obtain ⟨song,p,Z,hb⟩ := b F hF y hy
  obtain ⟨ψ,hpay,hpost⟩ := hnext y _ _ _ hy hb
  refine ⟨_,hpost,?_⟩
  rintro ⟨i,j⟩
  have hv := (hb.channel j).visit i
  refine ⟨p j i, Visit.within K i hv hT (he (i,j)), ?_⟩
  let w : Hy MeanFn := (song (probe j)).u.uncurry
  filter_upwards [(hb.channel j).demand i, hv.edible, hv.pole.edible, hpay (i,j)]
    with _ hd ew ep hp
  refine hd.congr fun l hl => ?_
  change a (i,j) l - ψp (i,j) (K.seam i .back l) + K.readLong s (song (probe j)) i l +
      K.readShort i (p j i) l =
    ψ (i,j) (K.seam i .back l) - ψp (i,j) (K.seam i .back l) + K.readShort i (w + p j i) l
  rw [hp l hl, readShort_add (w := w) (ew l hl) (ep l hl)]
  abel

end Key

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK
