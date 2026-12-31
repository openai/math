module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Wheel

/-!
# Junction station normalization

Station, incoming Hamiltonian conditions. In particular the hard spectrum has a
pitch-local word witness. The chart rates for this input use comoving (site)
coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide

variable [Zoom] [Request] [Design] [Forecast]

structure Junction extends Stage where
  spine : Spine K
  ann : Ann K
  p : K
  book : Book

namespace Junction

variable (j : Junction)

def scene : Scene := ⟨j.toParams, j.spine, j.ann, j.ann.x j.p⟩

/-- In addition to these conditions we will require book validity. -/
structure Setup : Prop where
  stage : j.toStage.Valid
  axial : IntK j.axial
  scene : j.scene.Ready
  center : ExactPrice (j.fy j.w) j.scene.center
  interior : |j.p - j.spine.p₀| < j.spine.quiet / 2
  frame_eq : j.frame = j.spine.frame j.p j.α
  healthy : j.scene.HealthyAt j.p
  wheel (t : Team) : Wheel j.toStage j.book t

def region : Set (X4 × KV 3) :=
  {x | Price (j.ny (-j.v 230.35)) (x.1 2) ∧ ExactPrice 0 x.2}

def probe (x : X4 × KV 3) : Point := (pen j.spine j.p j.α x.1, x.2)

/-- Allowed t,z frequencies at the Penrose test position. -/
def Allowed (u : X4) (f : Freq) : Prop :=
  ∃ m : Ink j.book.Wave, m.card ≤ j.m.v 241.42 ∧ j.book.Local j.toStage m ∧
    ∃ i, IntK i ∧ Price (j.fy (-(30 * j.b'))) i ∧
    let c := j.book.charge m.word
    let l := j.frame.lab c
    let d := u 2 - j.ξ (u 3) * l.pitch
    f.2 = c.2 ∧ Price (j.fy 100) (f.1 - c.1 - i * j.fast) ∧
      (f.2 = 0 → m = 0) ∧
      (f.2 ≠ 0 → Price (j.ny (-0.5)) d ∧ (¬ Price 0 l.q → Price 0 d))

structure Input (t : Tempo) (H : Graph) : Prop where
  valid : t.Valid j.toParams
  conic : Plate.Conic H
  periodic : t.Periodic H
  support (z) : j.scene.On z → z.2 ≠ 0 → Hard H z →
    Price (j.ny (-j.v 230.31)) ((z.1 2 - j.p) / j.α)
  paid (x) : x ∈ j.region → Price j.scene.fund (H (j.probe x) - pil j.spine (j.probe x))
  lifts : LiftsOn (fun x => H (j.probe x)) j.region
  hol (d u n) : (j.site d u, n) ∈ j.region → Price 0 (u 2) →
    Hol (fun x => H (j.probe (j.site d x.1, x.2))) (disc (j.ny 1) u ×ˢ disc (j.ny 0.5) n)
  spectrum (x) : x ∈ j.region → ∀ f, t.Active H (j.probe x) f → j.Allowed x.1 f

/-- Goal, under additional book validity. -/
def Normalizes [Rule] : Prop :=
  j.Setup → ∀ t H, j.Input t H →
    ∃ H₁ H₂, Route j.scene t H H₁ ∧ Route j.scene t H₁ H₂ ∧ Gift j.scene t H₂

end Junction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
