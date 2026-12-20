module
public import OAI.NumberTheory.BSD.C11.G.Trial
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Ultra
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Tail

/-! # A deck of platforms and its limit -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G

open HeckeWeil.AR ShaFiniteness Stage Obj Paints MatrixDegree Plane Filter Topology

variable {ι : Type*} {u : Ultrafilter ι}
variable {β : Set.Ioc (0 : ℝ) 1} {flip : Bool}
variable {C : ι → Stage} [∀ i, (C i).Full] {B : Stage} [B.Full]
variable {t : Transport C B} [t.Exact] {h : t.Ultra u}
variable {V : ∀ i, (C i).Obj} {W Y : B.Obj}

/-- The part of a deck dealing with frames. -/
structure Carrier (h : t.Ultra u) (l : t.Link V W) (p : ∀ i, Platform β (V i))
    (D : PlaneDegree β W.Cut) (P : Present W Y) (flip : Bool) : Prop where
  limit : IsLimit (l.rLim h) (fun i => (p i).D) D
  vol : Tendsto (fun i => (p i).H.vol) u (𝓝 Y.vol)
  mark : ∀ a b, l.relCut (fun i => (p i).mark a b) (P.mark a b)
  cross : ∀ a b, l.relHom l (fun i => (p i).cross a b) (P.cross a b)
  accord : Accord flip P D

/-- The data giving the key moment transfer. -/
structure Deck (h : t.Ultra u) (l : t.Link V W) (p : ∀ i, Platform β (V i))
    (D : PlaneDegree β W.Cut) (P : Present W Y) (flip : Bool)
    (e : (twoInk β).Euler) : Prop extends Carrier h l p D P flip where
  ready : ∀ i, (p i).Ready flip
  middle : Tendsto (fun i => (p i).middle) u (𝓝 e)
  both : ∃ e', Tendsto (fun i => (p i).both) u (𝓝 e')
  bound : ∃ c, ∀ᶠ i in (u : Filter ι), (p i).pre.Bound c
  safe : Degree.Safe u (fun i => (p i).pre)

end OAI.NumberTheory.BSD.C11.G
