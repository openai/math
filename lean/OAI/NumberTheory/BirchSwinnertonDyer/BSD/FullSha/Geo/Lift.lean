module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ArcBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 Filter

/-!
# Lifted packets

Internal interface within GeoAS. The theorem says (in stages for
large parameters): in an arithmetic category supporting all matrix
actions, a finite family of packets can be realized simultaneously
on a single neutral object of mass one. The static and path
matrices yield genuine rational isomorphisms there. Their costs,
local relations at test places, and the localization certificates
are also lifted.

The isomorphisms `V`, `G` below are in the direction of the
literal matrices (the inverse direction from the ferry, modulo
control and normalization). Accordingly some local relations
are stated for `G.inv`.

Independent of masks.
-/

open OAI.NumberTheory.BirchSwinnertonDyer
open P2.H _root_.CategoryTheory CategoryTheory

universe u

variable {k : Knob} {s : Stage k} {K : Level} {Y : Type} {b : BinGame s K Y}
variable {A : Arith.{u}} [Shifts A] {M : A.C}

abbrev Request.shift (q : Request b) (A : Arith) [Shifts A] : P2.H.Shift A :=
  A.shiftAt K (.finite q.v)

/-- A probe. `H` is the translation operator at a request. -/
structure Probe (b : BinGame s K Y) (M : A.C) where
  ι : Type
  [ft : Fintype ι]
  w : ι → ℝ
  blocks : Blocks ι (End M)
  low : Set ι
  swap : M ≅ M
  swaps :
    (blocks.sel low).coeHom ≫ swap.hom =
    swap.hom ≫ (blocks.sel lowᶜ).coeHom
  H : Request b → RIso M M
  valid (q : Request b) : (H q).Valid (q.shift A).zone
  velocity (q : Request b) (i j : ι) :
    ∃ t : ℝ, 0 ≤ t ∧ w j - w i ≤ s.arcRate * t / (8 * q.κ) + s.arcErr ∧
    (blocks.rat.p i * (H q).hom * blocks.rat.p j).debt
      (q.shift A).zone 0 (q.shift A t) = 0

attribute [instance] Probe.ft

namespace Probe

abbrev off (r : Probe b M) : SimpleScore (Cut M) := r.blocks.off r.w

abbrev first (r : Probe b M) : RHom M M := r.blocks.rat.sel r.low

structure Still (r : Probe b M) (f : RHom M M) : Prop where
  blocks (i) : Commute (r.blocks.rat.p i) f
  swap : Commute (RIso.map r.swap).hom f
  trans (q) : Commute (r.H q).hom f

/-- Inverse-path intertwining up to the given depth, on low output blocks. -/
def Knot (r : Probe b M) (q : Request b) (G G' : RIso M M) : Prop :=
  ∀ D, 0 < D → D ≤ 2*q.κ →
    (r.first * (r.H q).hom * G.inv).redEnd (q.shift A D) =
    (r.first * G'.inv * (r.H q).hom).redEnd (q.shift A D)

end Probe

variable [AddCommGroup Y] {d : Grain} {menu : Type}

structure Rig (p : Packet d b menu) (r : Probe b M) where
  sites : Blocks p.Site (End M)
  V : menu → RIso M M
  Active : RIso M M → Prop

namespace Rig

variable {p : Packet d b menu} {r : Probe b M}

structure Thread (a : Rig p r) (q : Request b) (z : menu) (G : RIso M M) : Prop where
  active : a.Active G
  valid : G.Valid (q.shift A).zone
  triangular : r.first * G.inv * r.first = r.first * G.inv
  cert :
    ∃ (R Z : RIso M M), Cert b d p.label a.sites r.off R 0 ∧
      (∀ i, Commute (a.sites.rat.p i) Z.hom) ∧
      (∀ i, Commute (r.blocks.rat.p i) Z.hom) ∧
      G * (a.V z)⁻¹ = Z * R * Z⁻¹

/-- Rank-small exception to a sitewise relation. -/
structure Exception (a : Rig p r) (v : FPlace K) (F E : RHom M M) : Prop where
  valid : E.Valid ⊤
  idem : E*E = E
  small : E.rank ≤ 4 * s.P ^ (-100 * d.x k)
  sites (i) : Commute (a.sites.rat.p i) E
  localEq (i) (D : ℝ) (pos : 0 < D) (le : D ≤ s.P) :
    ((1-E) * F * a.sites.rat.p i).redEnd (A.shiftAt K (.finite v) D) =
    (a.sites.rat.p i * ((1-E) * F)).redEnd (A.shiftAt K (.finite v) D)

structure Lifted (a : Rig p r) : Prop where
  still_sites (i) : r.Still (a.sites.rat.p i)
  still (z) : r.Still (a.V z).hom
  valid (z v) (hv : v ∈ b.test) :
    (a.V z).Valid (A.shiftAt K (.finite v)).zone
  pole (z) : (a.V z).hom.pole ⊤ ≤ d.fee s
  endpt {z e} : p.Endpt z e →
    Cert b d p.label a.sites r.off (a.V z * (a.V p.base)⁻¹) e
  walk {q z z'} : p.Walk q z z' →
    ∃ G G' : RIso M M, a.Thread q z G ∧ a.Thread q z' G' ∧ r.Knot q G G'
  skips {v z z'} : v ∈ b.test → p.Skips v z z' →
    ∃ E, a.Exception v ((a.V z).hom * (a.V z').inv) E

/-- A rational endomorphism external to a given rig (commutes with site
projections and static matrices). -/
structure Aside (a : Rig p r) (f : RHom M M) : Prop where
  sites (i) : Commute (a.sites.rat.p i) f
  static (z) : Commute (a.V z).hom f

/-- Compatibility, to be used pairwise in both directions: cross
commutation except path with path. -/
structure Across {d' : Grain} {menu' : Type} {p' : Packet d' b menu'}
    (a : Rig p r) (a' : Rig p' r) : Prop where
  sites (i) : a.Aside (a'.sites.rat.p i)
  static (z) : a.Aside (a'.V z).hom
  path {G} : a'.Active G → a.Aside G.hom

end Rig

/-- Lifting assertion at fixed parameters. -/
def Lifting (s : Stage k) : Prop :=
  ∀ (A : Arith.{u}) [Shifts A] (_ : BSD.H.Mat.World A)
    {K : Level} {Y : Type} [AddCommGroup Y] {b : BinGame s K Y}
    {J : Type} [Finite J] {grain : J → Grain} {menus : J → Type}
    (p : ∀ j, Packet (grain j) b (menus j)),
    ∃ (M : A.C) (r : Probe b M) (a : ∀ j, Rig (p j) r),
      Neutral M ∧ mass M = 1 ∧ (∀ j, (a j).Lifted) ∧
      Pairwise (fun i j => (a i).Across (a j))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
