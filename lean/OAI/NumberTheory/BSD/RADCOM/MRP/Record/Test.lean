module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
public import OAI.NumberTheory.BSD.RADCOM.MRP.Pack
import Mathlib.Order.Extension.Linear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

namespace Sheet.Weave
variable {C : Sheet} {J : Type} (V : C.Weave (J × Bool))

def pack : MRP.Pack C J :=
  ⟨fun i => V.obj {(i, false)}, fun j => V.obj {(j, true)}⟩

def pairSites (i j : J) : Finset (J × Bool) := {(i, false), (j, true)}

def pairMul (i j : J) : C.Arr :=
  V.mul {(i, false)} {(j, true)}

/-- Regroup by matched pairs. -/
def paired (π : Equiv.Perm J) : C.Weave J :=
  V.group fun i => pairSites i (π i)

variable [C.Tensor] [C.Rectangle] [Fintype J]

/-- Tensor product of cuts on matched pair objects. -/
def pairRect (π : Equiv.Perm J) (U : J → C.Cut) : C.Cut :=
  (V.paired π).rect (fun i => (V.pairMul i (π i)).map (U i)) Finset.univ

/-- Cylinder from one pair. -/
def pairCyl (i j : J) (U : C.Cut) : C.Cut :=
  let s := pairSites i j
  (V.mul s sᶜ).map ((V.pairMul i j).map U * (V.obj sᶜ).full)

end Sheet.Weave

namespace MRP

/-- The left and right layer choices. -/
@[ext] structure Record (J : Type) where
  l : J → Fin 3
  r : J → Fin 3

namespace Record
variable {J : Type}

def equiv : Record J ≃ ((J → Fin 3) × (J → Fin 3)) :=
  ⟨fun r => (r.l, r.r), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance [Fintype J] : Fintype (Record J) :=
  Fintype.ofEquiv _ equiv.symm

instance : Inhabited (Record J) := ⟨⟨0, 0⟩⟩

/-- Consistency with the matching π. -/
def Fits (r : Record J) (π : Equiv.Perm J) : Prop :=
  ∀ i, r.l i = r.r (π i)

def fit (π : Equiv.Perm J) (l : J → Fin 3) : Record J :=
  ⟨l, fun j => l (π.symm j)⟩

opaque orderChoice : { o : LinearOrder (Record J) //
    ∀ {r s : Record J}, r.l ≤ s.l → r.r ≤ s.r → o.le r s } :=
  ⟨LinearOrder.lift' (fun r => toLinearExtension (equiv r)) equiv.injective,
    fun {r s} hl hr => toLinearExtension.monotone (a := equiv r) (b := equiv s) ⟨hl, hr⟩⟩

/-- Use a fixed linear extension of the coordinatewise partial order. -/
instance : LinearOrder (Record J) := orderChoice.val

theorem le_of_le {r s : Record J} (hl : r.l ≤ s.l) (hr : r.r ≤ s.r) : r ≤ s :=
  orderChoice.prop hl hr

end Record

/-- Record test data. `K i j`, `T i j` are cuts on the pair object
`V.pack.obj i j`, when valid. -/
@[ext] structure Test (C : Sheet) (J : Type) where
  V : C.Weave (J × Bool)
  K : J → J → C.Cut
  T : J → J → C.Cut

namespace Test

variable {C : Sheet} {J : Type} (t : Test C J)

abbrev pack : Pack C J := t.V.pack

def Z [Fintype J] : C.Ob := t.V.obj Finset.univ

abbrev Live [C.Length] : Prop := t.pack.Live

def lo (i j : J) (b : Fin 3) : C.Cut :=
  if b = 0 then ⊥ else if b = 1 then t.K i j else t.T i j

variable [C.Tensor]

structure Valid : Prop where
  good : t.V.Good
  K_le : t.K ≤ t.T
  T_le : t.T ≤ t.pack.full

def hi (i j : J) (b : Fin 3) : C.Cut :=
  if b = 0 then t.K i j else if b = 1 then t.T i j else t.pack.full i j

def weight [C.Length] (i j : J) (b : Fin 3) : ℝ :=
  len (t.hi i j b) - len (t.lo i j b)

variable [Fintype J]

/-- Mass of site grade for this record and matching. -/
def mass [C.Length] (π : Equiv.Perm J) (r : Record J) : ℝ :=
  if r.Fits π then ∏ i, t.weight i (π i) (r.l i)
  else 0

variable [C.Rectangle]

/-- Approximation from above by intersections of crosses,
with the local factors depending only on that site. -/
structure Approx [C.Length] (m : ℕ) (δ : ℝ) : Prop where
  K : t.pack.Approx m δ t.K
  T : t.pack.Approx m δ t.T

variable (π : Equiv.Perm J)

def wingHi (l : J → Fin 3) : C.Cut :=
  t.V.pairRect π fun i => t.hi i (π i) (l i)

def wingLo (l : J → Fin 3) : C.Cut :=
  Finset.univ.sup fun j =>
    t.V.pairRect π fun i =>
      if i = j then t.lo i (π i) (l i) else t.hi i (π i) (l i)

def siteHi (r : Record J) : C.Cut :=
  if r.Fits π then t.wingHi π r.l else ⊥

def siteLo (r : Record J) : C.Cut :=
  if r.Fits π then t.wingLo π r.l else ⊥

end Test

end MRP
end OAI.NumberTheory.BSD.RADCOM
