module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady

/-!
# Fitting booking offices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {V : UFrame J}

namespace Pass

variable (p : Pass g W.T.K I)
variable (hq : p.v.d.p ∉ g.S₀)
variable (U : UFrame I)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (t : AlleyTerrain (W.scope p.v.d hq))
variable (L : Daylight g.setup) (c : County g W.T.K I)
variable (s : Sign) (fc : Col → g.clock.Color)
variable {W p hq U x t L c s fc}
variable (h : p.Books W hq U x t L c s fc)

variable [VelocityKit.{0}]
variable (Y : W.YearReady)
include Y

lemma year_theta (d : Donor W.T.K) (hd : d.p ∉ g.S₀) :
    (W.scope d hd).theta = g.frob d.F := by
  obtain ⟨_,k⟩ := Y.fleet
  exact k.located.theta ⟨d,hd⟩

lemma Hot.world_fitting
    (hq : p.v.d.p ∉ g.S₀) (e : p.Hot (slotPrice g L W.scope) U c x s fc) :
    Terrain.Fitting U x.shape (p.v.hover x (W.scope _ hq)).base :=
  e.fitting (year_theta Y ..)

lemma Hot.books (hq : p.v.d.p ∉ g.S₀) (e : p.Hot (slotPrice g L W.scope) U c x s fc) :
    ∃ t, p.Books W hq U x t L c s fc := by
  obtain ⟨t,a,b⟩ := (e.world_fitting Y hq).limit
  exact ⟨t,e,a,b⟩

include h

lemma Books.fitting :
    Terrain.Fitting U x.shape (p.v.hover x (W.scope _ hq)).base :=
  h.hot.world_fitting Y _

lemma Books.arrival :
    ∃ port : c.Port, Tendsto port.offset U.f (𝓝 p.d) ∧
      port.Arrives p.v.d (.id U) x (p.v.hover x (W.scope _ hq)).base :=
  h.hot.arrival (year_theta Y ..)

end Pass

namespace Glade

variable {U : UFrame I}

variable (a : Glade g W.T.K)
variable (S : Finset Nat.Primes) (r : Stage g.d.N)

variable (hq : a.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))
variable (L : Daylight g.setup)
variable (s : Sign) (fc : Col → g.clock.Color)
variable {W a S r hq x b k t L s fc}
variable (h : a.Books W S r hq x b k t L s fc)

lemma Hot.books (hq : a.d.p ∉ g.S₀) (e : a.Hot (slotPrice g L W.scope) S r U x s fc)
    (fresh : Lags.Fresh b k) :
    ∃ t, a.Books W S r hq x b k t L s fc := by
  obtain ⟨t,f,q⟩ := (e.fitting fresh (W.scope _ hq)).limit
  exact ⟨t,e,fresh,f,q⟩

include h

lemma Books.fitting :
    Terrain.Fitting V x.shape (probeTerrain (W.scope _ hq) x b k) :=
  h.hot.fitting h.fresh _

variable {wind : J → r.Packet → TimeGroup W.T.K}
variable {c : County g W.T.K J} {y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock J}

lemma Books.shadow
    (land : Landfall a x b k wind c y)
    (hot : (a.shadow k).Hot (slotPrice g L W.scope) V c y s fc) :
    (a.shadow k).Books W hq V y t L c s fc where
  hot := hot
  fits := land.shape ▸ h.fits
  climate := by
    have n := h.climate
    rw [land.shape, land.terrain] at n
    exact n

end Glade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
