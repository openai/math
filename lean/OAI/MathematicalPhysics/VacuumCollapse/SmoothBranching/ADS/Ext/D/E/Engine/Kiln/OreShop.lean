module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter.BandSlowIgniter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnClaspPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream

/-!
# The transition payoff (F.D10)

For a resonant edge paying a pure G secular ticket, a leading expression
for the two TT tests: once the scalar launches, phase and the universal
matrix `banner` have been peeled away this is the pilot column (half of the
rank test).

All variables are passive here; in particular, the dependence of the
launches on the resonance markers is not used yet. The tint is white.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora G.Head G.Lyre Band Band.Pre
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book}

/-- Screen polarizations, after tilting the screen frame into the pen's gauge. -/
def compass (J : KMat 4 4) (L : K) (du : K4) (C : Fin 2 → K4) : KMat 2 2 :=
  let u := Jᵀ *ᵥ du
  let D i := L⁻¹ • (Jᵀ *ᵥ C i)
  let P := SW.pols fun i => D i - (D i 3 / u 3) • u
  Matrix.of fun i j => ![(P i 1 1 - P i 2 2) / 2, P i 1 2] j

/-- Universal two-test matrix for a spoke. Independent of mask harmonic. -/
def banner (σ : Skin b.page) (a : Atlas b) (c : a.Cell)
    (t : Target b.page) (k T : K) (p : KV 4) : KMat 2 2 :=
  let J := a.paneJac c p
  let L := a.paneUnit c
  let d := pin σ t.hue (b.ann.pocketChart p)
  let du := σ.kit.du t.hue d
  let A := σ.kit.amp t.hue d
  let C := σ.kit.cov t.hue d
  let κ := σ.b.reed (t.spoke k T 0) * (Jᵀ *ᵥ du) 3
  let n := a.freq (Node.root (.cut t))
  (-(n^3/(2*κ)) * A * (L^2/|J.det|)) • compass J L du C

abbrev bannerFee (b : Book) :=
  5*b.d + 3*((Rung.freq : ℝ)*b.d + b.i 16) - Roll.cane b.page b.f

namespace Ore

/-- One payment to a pure G harmonic. -/
structure Sun (o : Office b) where
  F : Batch o.a
  t : Target b.page
  e : Bool
  c : o.a.Cell
  k : K
  T : K
  z : K
  x : Chit b.page K

namespace Sun

variable {o : Office b} (s : Sun o)
abbrev ask := sun s.t s.e
abbrev key := leg s.c s.ask s.x
abbrev L (i) := s.F i (s.key i)
abbrev chip := (s.F.focus s.c s.ask s.x).fac o

structure Right : Prop where
  good : s.F.Good o.toJar Pre.age
  cut : s.F.Cut
  bound : ∃ q, Price q s.F
  order : Igniter.Order s.t s.k s.T s.z s.x
  int : CartInt s.x
  knot : s.k ≠ 0
  active (i) : s.L i ≠ 0
  white (i u) : s.L i u 1 = 0

/-- Scalar pulse transmitted. -/
def drop (v ξ : K) (p : KV 4) : KC :=
  KC.phase (o.a.bar s.c (.cut s.t) (s.x (0,.cash) * b.mz) ξ p -
    2*K.pi * o.g.pool s.t.pool * s.z) *
    ∏ i, s.L i (mark o.a s.c (s.ask.hit i) ξ p v) 0

def bright (σ : Skin b.page) (p : K4) : Fin 2 → K :=
  banner σ o.a s.c s.t s.k s.T p *ᵥ o.a.badge s.c s.ask.node none s.ask.edge 0

end Sun

structure Rates (σ : Skin b.page) (a : Atlas b) (c : a.Cell)
    (t : Target b.page) (k T : K) (p : KV 4) : Prop where
  price : Price (-bannerFee b - b.i 5) (banner σ a c t k T p)
  inv : Price (bannerFee b - b.i 5) (banner σ a c t k T p)⁻¹
  det : (banner σ a c t k T p).det ≠ 0
  du : ExactPrice (b.d + 2*b.f*G.Head.pitchFee b.page)
    (((a.paneJac c p)ᵀ *ᵥ σ.kit.du t.hue (pin σ t.hue (b.ann.pocketChart p))) 3)
  compass :
    let d := pin σ t.hue (b.ann.pocketChart p)
    ExactPrice 0 (compass (a.paneJac c p) (a.paneUnit c) (σ.kit.du t.hue d) (σ.kit.cov t.hue d)).det
  reed : σ.b.reed (t.spoke k T 0) ≠ 0

structure Shop (o : Office b) (σ : Skin b.page) : Prop where
  rates {c t k T z p} (works : o.a.works c (.cut t)) (knot : k ≠ 0)
    (range : o.g.Range b.f (t.spoke k T z))
    (win : p ∈ o.a.window c) (spot : p ∈ Spot o.toJar t.hue) :
    Rates σ o.a c t k T p
  sale (s : Sun o) (h : s.Right) {q : Part → ℝ} (price : ∀ i, Price (q i) (s.L i))
    (v) {p} (win : p ∈ o.a.window s.c) (spot : p ∈ Spot o.toJar s.t.hue) :
    Price ((∑ i, q i) - bannerFee b + b.i 11)
      (hear o.toJar σ s.chip.F s.t s.k s.T s.z v p -
        (∫ᶻ ξ, s.drop v ξ p ∂unitZ) • (KC.ofK ∘ s.bright σ p))

end Ore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
