module

public import OAI.NumberTheory.BSD.C02.Packet.Box
public import OAI.NumberTheory.BSD.C02.Packet.Library
public import OAI.NumberTheory.RankCircuits.DeskTheory.API

/-!
# Packet painting

Working in a pressure setup on our fixed scene. A wafer is a batch at
desk level; we use splitting and blocking of such batches. Paint is a
branch condition at desk level, expressed with spectral tag syntax.

For splitting into sectors, paint is required on cells shielded from
every *other* sector, plus confinement to this sector. This avoids a
cell subdivision argument: ultimately almost every point in this sector
has a whole neighborhood shielded from all the others.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open RankCircuits Spectrum DeskTheory
open scoped NumberField RealInnerProductSpace

abbrev Press (K : NF) := Setup K scene

variable {K : NF} {P : Press K} {L : Slot} {α : Type}

/-- A batch on a fixed lane set with entries in the box. -/
structure Wafer (P : Press K) (r : Request K) (L : Slot) where
  α : Type
  desk : Desk P α
  read : α → L → 𝓞 r.F
  inj : Function.Injective read
  mem (x l) : read x l ∈ r.brick

namespace Wafer
variable {r : Request K}

abbrev lane (w : Wafer P r L) (l : L) := fun x => w.read x l
def rate (w : Wafer P r L) := w.desk.e / Fintype.card L
def weight (w : Wafer P r L) := w.desk.ht / Fintype.card L
end Wafer

/-- Fixed frame. -/
abbrev flat : Frame scene :=
  { E := ℝ, apt := baseApt }

def Mark (r : Request K) (U : Set Plane) (x : Desk P α) (f : α → 𝓞 r.F) :=
  ∀ v : K.Pl, (x.world v).Tag flat U (r.color v) r.order f

structure InCell (r : Request K) (U : Set Plane) : Prop where
  cell : IsCell U
  span : PosBand U
  inside : ∃ t : Band, t.Inside r.band ∧ U ⊆ flat.slab t

def Dyed (r : Request K) (x : Desk P α) (f : α → 𝓞 r.F) :=
  ∀ {U}, InCell r U → Mark r U x f

/-- Half-plane starting estimate. Note the strict inequality on weight. -/
def Starting (P : Press K) (c : Constants) : Prop :=
  ∀ (r : Request K) (g : ℝ), 1 ≤ g → ∃ (L : Slot) (w : Wafer P r L),
    (∀ l, Dyed r w.desk (w.lane l)) ∧ r.yield 0 g ≤ w.rate ∧ w.weight < r.fee c g

def Sector.Shield (s : Sector) (U : Set Plane) :=
  ∃ n ∈ s.normals, ∀ q ∈ U, 0 ≤ ⟪n,q⟫

def Fenced (s : Sector) (x : Desk P α) {β : Type} (f : α → β) :=
  ∀ n ∈ s.normals, x.Confinement flat n f

structure Hue (j : Job K) (i : j.I) (x : Desk P α) (f : α → 𝓞 j.req.F) : Prop where
  fence : Fenced (j.sector i) x f
  mark {U} : InCell j.req U →
    (∀ k, k ≠ i → (j.sector k).Shield U) → Mark j.req U x f

end OAI.NumberTheory.BSD.C02.Packet
