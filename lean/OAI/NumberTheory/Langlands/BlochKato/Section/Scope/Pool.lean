module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.RoomAction
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Sun

/-!
# Small hull input

The small-hull data and product hypothesis in S9/R2, using external
wire supports. Used together with the ordinary-prism result. We
formulate this with an *a priori* small side space embedded in the
full room. Require only the isometric tensor law in the subspace,
on disjoint supports; coherence will follow from this and unbounded
generators.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

open ArithmeticIntersections.Packet Mark

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W] (R : Scope L W)

/-- Generator and small hull data. -/
structure Pool where
  gen : Set (Score2 L)
  set : Set R.Room
  tensor : R.Room → R.Room → R.Room

namespace Pool

variable {R} [CutOK L]
variable [MulAction Sym W] [MulAction Circuit W]
variable (P : R.Pool)

/-- The small product condition. -/
structure TensorLaw : Prop where
  tensor_zero {p} : p ∈ P.set → P.tensor p 0 = p
  zero_tensor {q} : q ∈ P.set → P.tensor 0 q = q
  tensor_mem {s t} (hs : Local s) (ht : Local t) (hd : Disjoint s t)
      {p q} (hp : p ∈ P.set) (hq : q ∈ P.set)
      (hsp : Supports s p) (htq : Supports t q) :
    P.tensor p q ∈ P.set
  tensor_dist {s t} (hs : Local s) (ht : Local t) (hd : Disjoint s t)
      {p p' q q'} (hp : p ∈ P.set) (hp' : p' ∈ P.set) (hq : q ∈ P.set) (hq' : q' ∈ P.set)
      (hsp : Supports s p) (hsp' : Supports s p') (htq : Supports t q) (htq' : Supports t q') :
    dist (P.tensor p q) (P.tensor p' q') ^ 2 = dist p p'^2 + dist q q'^2

/-- Small-hull conditions (containment of the thermal lines is a separate
hypothesis). -/
structure Valid : Prop extends P.TensorLaw where
  mean_zero {x} : x ∈ P.gen → x.mean = 0
  sun_mem {x} : x ∈ P.gen → ∀ t, R.sun (x.scale t) ∈ P.set
  zero_mem : 0 ∈ P.set
  closed : IsClosed P.set
  convex : GeoConvex P.set
  hull {s : Set R.Room} (hz : (0 : R.Room) ∈ s)
      (h : ∀ x ∈ P.gen, ∀ t, R.sun (x.scale t) ∈ s)
      (hc : IsClosed s) (hv : GeoConvex s) :
    P.set ⊆ s
  symm (g : Sym) {p} (hp : p ∈ P.set) : g • p ∈ P.set
  gate (g : Circuit) {p} (hp : p ∈ P.set) : g • p ∈ P.set

end Pool

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
