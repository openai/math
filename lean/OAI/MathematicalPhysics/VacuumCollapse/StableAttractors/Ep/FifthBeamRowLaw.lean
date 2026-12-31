module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow

/-!
# Bare operations

The statements are at coarse price precision; for fundamentals more
precise bounds are proved using stationary phase and the transport analysis.
We give the morphism properties at launch; compose with the single-input
pass operation to use at receipt.

Across the laws:
* `small`: agreement with raw on disk where shrink unnecessary.
* `add`, `smul`, or `linear`: linearity, at arbitrary finite prices;
  `rapid` or `band`: continuity estimate.
* `flip`: conjugation-equivariance (also negate the tone).
* `sync`: up to epoch shift and subject to matching LF backgrounds
  through a macro cut time, get matching results through that time.
* `plot`: analytical dependence in the plot calculus.

Use `RowAPI` for theorems except for the in-cell law
(`ResponseLaw`), for which use `ResponseAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
public section

open Fifth
open Far (Row)

variable [Epoch]

@[expose] section

def Ripe (r : ℋ Row) (e b : ℝ) (u : ℋ (Addr → Profile)) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → K.Rapid (e-a) b (u i)

def rowSize (r : ℋ Row) : ℝ := stdPart (fun [Cur] => (r.n : ℝ))

/-- Law of a bare row (launch). -/
structure RowLaw (g : ℋ Gate) (ep : ℋ ℤ) (r : ℋ Row) (n : ℋ ℤ) (e : ℝ) : Prop where
  small {f : ℋ LF} (hf : BeamLF e f)
      {u : ℋ (Addr → Profile)} (hu : Ripe r e 20 u) :
    K.Similar
      ((Cell.gate g ep).give ((Cell.gate g ep).raw f (r.load n u)) r.out n)
      (rowOp f g ep r n u)

  rapid {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {u : ℋ (Addr → Profile)} (hu : Ripe r e b u) :
    K.Rapid (e-a) (rowSize r * b - 100) (rowOp f g ep r n u)

  add {f : ℋ LF} (hf : BeamLF e f)
      {i : ℋ Addr} (hi : Ev (i ∈ r.inputs))
      {b b' : ℝ} {u : ℋ (Addr → Profile)} (hu : Ripe r e b u)
      {v : ℋ Profile} (hv : K.Rapid (e-a) b' v) :
    K.Similar (rowOp f g ep r n (Function.update u i (u i + v)))
      (rowOp f g ep r n u + rowOp f g ep r n (Function.update u i v))

  smul {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {u : ℋ (Addr → Profile)} (hu : Ripe r e b u)
      {z : ℋ (Addr → ℂ)} (hz : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → K.Modt (z i)) :
    K.Similar (rowOp f g ep r n (fun i => z i • u i))
      ((∏ i ∈ r.inputs, z i) • rowOp f g ep r n u)

  flip {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {u : ℋ (Addr → Profile)} (hu : Ripe r e b u) :
    K.Similar (rowOp f g ep r (-n) (star u)) (star (rowOp f g ep r n u))

  sync {f f' : ℋ LF} (hf : BeamLF e f) (hf' : BeamLF e f')
      {b b' : ℝ} {u u' : ℋ (Addr → Profile)} (hu : Ripe r e b u) (hu' : Ripe r e b' u')
      {τ : RefTime} (ht : τ.has (mark ep))
      (he : τ.Agrees (Cell.view (Cell.gate g ep)) f f')
      (huu : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → K.Similar (u i) (u' i)) :
    K.Similar (rowOp f g ep r n u) (rowOp f' g (ep + τ.epochs) r n u')

  plot {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
      {b : ℝ} {u : ℋ (ℝ → Addr → Profile)}
      (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Ripe r e b (u t))
      (pf : (Cell.view (Cell.gate g ep)).Plot m f)
      (pu : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → K.Plots m (fun t => u t i)) :
    K.Plots m (fun t => rowOp (f t) g ep r n (u t))

/-- Linearity on rapid profiles at fixed cap. -/
structure ProfileLinear (d : ℝ) (L : ℋ (Profile → Profile)) : Prop where
  add {b b' : ℝ} {v w : ℋ Profile} (hv : K.Rapid d b v) (hw : K.Rapid d b' w) :
    K.Similar (L (v + w)) (L v + L w)
  smul {b : ℝ} {v : ℋ Profile} (hv : K.Rapid d b v)
      {z : ℋ ℂ} (hz : K.Modt z) :
    K.Similar (L (z • v)) (z • L v)

/-- Law of a relay gate, transmitting arbitrary monochromatic signal.
The residual dependence on other inputs is kept in full. -/
structure RelayLaw (g : ℋ Gate) (ep : ℋ ℤ) (r : ℋ Row)
    (i : ℋ Addr) (n : ℋ ℤ) (e : ℝ) : Prop where
  small {f : ℋ LF} (hf : BeamLF e f)
      {u : ℋ Feed} (hu : Fed (g.ins.erase i) e 20 u)
      {v : ℋ Profile} (hv : K.Rapid (e-a) 20 v) :
    K.Similar
      ((Cell.gate g ep).give ((Cell.gate g ep).raw f (r.signal i n u v)) r.out n)
      (relayOp f g ep r i n u v)

  rapid {f : ℋ LF} (hf : BeamLF e f)
      {u : ℋ Feed} (hu : Fed (g.ins.erase i) e 20 u)
      {b : ℝ} {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    K.Rapid (e-a) (b - 10) (relayOp f g ep r i n u v)

  linear {f : ℋ LF} (hf : BeamLF e f) {u : ℋ Feed} (hu : Fed (g.ins.erase i) e 20 u) :
    ProfileLinear (e-a) (relayOp f g ep r i n u)

  flip {f : ℋ LF} (hf : BeamLF e f)
      {u : ℋ Feed} (hu : Fed (g.ins.erase i) e 20 u)
      {b : ℝ} {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    K.Similar (relayOp f g ep r i (-n) (fun j => (u j).flip) (star v))
      (star (relayOp f g ep r i n u v))

  sync {f f' : ℋ LF} (hf : BeamLF e f) (hf' : BeamLF e f')
      {u u' : ℋ Feed} (hu : Fed (g.ins.erase i) e 20 u) (hu' : Fed (g.ins.erase i) e 20 u')
      {b b' : ℝ} {v v' : ℋ Profile} (hv : K.Rapid (e-a) b v) (hv' : K.Rapid (e-a) b' v')
      {τ : RefTime} (ht : τ.has (mark ep))
      (he : τ.Agrees (Cell.view (Cell.gate g ep)) f f')
      (huu : FedEq (g.ins.erase i) u u') (hvv : K.Similar v v') :
    K.Similar (relayOp f g ep r i n u v) (relayOp f' g (ep + τ.epochs) r i n u' v')

  plot {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
      {u : ℋ (ℝ → Feed)}
      (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Fed (g.ins.erase i) e 20 (u t))
      {b : ℝ} {v : ℋ (ℝ → Profile)}
      (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid (e-a) b (v t))
      (pf : (Cell.view (Cell.gate g ep)).Plot m f)
      (pu : FedPlots (g.ins.erase i) m u) (pv : K.Plots m v) :
    K.Plots m (fun t => relayOp (f t) g ep r i n (u t) (v t))

namespace Cell

/-- Law of the basic single-slot operation; use in particular for legOp. -/
structure PassLaw (c : ℋ Cell) (i : ℋ Addr) (n : ℋ ℤ) (e : ℝ) : Prop where
  small {f : ℋ LF} (hf : BeamLF e f)
      {v : ℋ Profile} (hv : K.Rapid (e-a) (20 + duration c) v) :
    K.Similar (c.give (c.raw f (pingFeed i n v)) i n) (c.pass f i n v)

  rapid {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    K.Rapid (e-a) (b - duration c - 5) (c.pass f i n v)

  linear {f : ℋ LF} (hf : BeamLF e f) : ProfileLinear (e-a) (c.pass f i n)

  flip {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    K.Similar (c.pass f i (-n) (star v)) (star (c.pass f i n v))

  sync {f f' : ℋ LF} (hf : BeamLF e f) (hf' : BeamLF e f')
      {b b' : ℝ} {v v' : ℋ Profile} (hv : K.Rapid (e-a) b v) (hv' : K.Rapid (e-a) b' v')
      {τ : RefTime} (ht : τ.has (mark c.outEp))
      (he : τ.Agrees (view c) f f')
      (hvv : K.Similar v v') :
    K.Similar (c.pass f i n v) ((c.shift τ.epochs).pass f' i n v')

  plot {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
      {b : ℝ} {v : ℋ (ℝ → Profile)}
      (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid (e-a) b (v t))
      (pf : (view c).Plot m f) (pv : K.Plots m v) :
    K.Plots m (fun t => c.pass (f t) i n (v t))

end Cell
end

namespace Cell

/-- Law of in-cell propagation. -/
structure ResponseLaw (c : ℋ Cell) (i : ℋ Addr) (n : ℋ ℤ) (e : ℝ) : Prop where
  small {f : ℋ LF} (hf : BeamLF e f)
      {v : ℋ Profile} (hv : K.Rapid (e-a) (20 + duration c) v) :
    (view c).Null (c.raw f (pingFeed i n v) (.harm (c.port i) n) - c.response f i n v)

  band {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    (view c).Band 0 e (5 + duration c - b) (c.response f i n v)

  add {f : ℋ LF} (hf : BeamLF e f)
      {b b' : ℝ} {v w : ℋ Profile} (hv : K.Rapid (e-a) b v) (hw : K.Rapid (e-a) b' w) :
    (view c).Null (c.response f i n (v+w) - (c.response f i n v + c.response f i n w))

  smul {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {v : ℋ Profile} (hv : K.Rapid (e-a) b v)
      {s : ℋ ℂ} (hs : K.Modt s) :
    (view c).Null (c.response f i n (s • v) - s • c.response f i n v)

  flip {f : ℋ LF} (hf : BeamLF e f)
      {b : ℝ} {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    (view c).Null (c.response f i (-n) (star v) - star (c.response f i n v))

  sync {f f' : ℋ LF} (hf : BeamLF e f) (hf' : BeamLF e f')
      {b b' : ℝ} {v v' : ℋ Profile} (hv : K.Rapid (e-a) b v) (hv' : K.Rapid (e-a) b' v')
      {τ : RefTime} (he : τ.Agrees (view c) f f')
      (hvv : τ.has (mark c.ep) → K.Similar v v') :
    τ.Agrees (view c) (c.response f i n v) ((c.shift τ.epochs).response f' i n v')

  plot {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
      {b : ℝ} {v : ℋ (ℝ → Profile)}
      (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid (e-a) b (v t))
      (pf : (view c).Plot m f) (pv : K.Plots m v) :
    (view c).Plot m (fun t => c.response (f t) i n (v t))

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
