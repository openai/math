module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Authentic

/-!
# Launch cues
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

/-! ## Reading a cell at a slot -/

namespace Jar

variable (j)

/-- A code earmarked for a cell (not necessarily active or usable).
Combining the lane test with spatial localization will identify
the cell uniquely; until then we can allow many. -/
structure Stamp (e : Code b.page K) (c : j.a.Cell) : Prop where
  ne : e.1 ≠ 0
  owned : e.1.Owned e.job
  lane : e.2 = j.a.lane c e.job • e.1
  works : j.a.works c e.job

structure Locator : Prop where
  lift : LiftsOn (Function.uncurry j.Stamp) {p | CartInt p.1}
  single ⦃c c' e q q'⦄ : j.Stamp e c → j.Stamp e c' → q ∈ Glass.patch → q' ∈ Glass.patch →
    j.a.screen c q = j.a.screen c' q' → c = c'
  anchor ⦃c job e⦄ : Anchor j c job e → j.Stamp e c ∧ e.job = job

end Jar

/-! ## Moving frames at launches -/

namespace Vignette

variable (v : Vignette j)

/-- Further estimates on the frames. -/
structure Emitters : Prop where
  lift : Pixelwise (Function.uncurry v.view) (fun f => LiftsOn f {p | CartInt p.2})
  price : Pixelwise (Function.uncurry v.view) (Raw.PriceOn (faces j) (-10^3*b.d))
  rotate (φ : Rotate.Map) : (∃ t z, φ.iso = .az t z) →
    ∀ ⦃X e⦄, (X,e) ∈ faces j → ∀ t,
      (v.view (φ.iso.pos X) (bif φ.star then -e else e)).emit
        (fun i => φ.scalar (t i)) = φ.mat ((v.view X e).emit t)

/-- Scanning the frames in broad poses and changing tags. -/
structure Scan (s : Show j) : Prop where
  pose (w) (k : Stem j.a) : Widths.Moderate w b s.x → b.blank ≤ w.time →
    ∀ ⦃d q⦄, j.Track w s.x k.c d q → s.Speaks (d 0) k →
      Pixelwise (fun t => v.view (d t).2.2 k.code) Arc
  probe (d k q) : s.Speaks d k → s.Open d.2.2 →
    ∃ p, Pixelwise p (Slow (j.toll q.hue q.tag)) ∧
      ∀ t ∈ Slow.domain (j.toll q.hue q.tag), s.Speaks d (k.shift q t) →
        v.view d.2.2 (k.shift q t).code = p t
  lit (f : Fuse b.page) : f.Ready s → f.Lit s v

end Vignette

/-! ## Launch cues -/

variable [Size] [Socket]

/-- Inputs to launch construction. -/
structure Cues (v : Vignette j) (w : ReelBox j) (d : Dock (Loft b)) : Prop where
  locator : j.Locator
  fanfare : j.Fanfare
  admission ⦃s : Show j⦄ : s.Sound → s.Admission
  proscenium : Proscenium d
  valid : w.Valid v
  calibrated : w.Calibrated d
  emitters : v.Emitters
  illuminated ⦃s : Show j⦄ : s.Valid → Illuminated d s
  scan ⦃s : Show j⦄ : s.Valid → v.Scan s
  party ⦃s : Show j⦄ : s.Valid → ∀ f : Fuse b.page, f.Ready s → (f.party s).Valid s

/-- The common launch. -/
structure Casts (v : Vignette j) (w : ReelBox j) (d : Dock (Loft b)) (seed : Rollout j) : Prop where
  hall ⦃s : Show j⦄ : s.Sound → s.Hall
  linear : IsLinearMap KC seed
  assembles ⦃s : Show j⦄ : s.Valid → seed.Assembles s
  debut ⦃s : Show j⦄ : s.Valid → ∀ ⦃F⦄, s.Contract F → w.Debut v d s F (seed F)
  fireworks ⦃s : Show j⦄ : s.Valid → Fireworks j s v seed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
