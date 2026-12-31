module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Blade

/-!
# Receipt and invoice

The receipt is intended to exist before colors. It includes an actual
row in an auxiliary category (in application, a plain era slot or
something mapping to it), and a right meter. As part of the receipt,
for each y evaluation label, there is a functor to a room, with an
identification of the source signal with a product wire x⊗y,
and of the right meter with y. If we identify also the destination and
the arrows, we issue a formal invoice. The kit then takes these
invoices and produces the data of a blade after slot placement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} {x : K} {M A : Type}


structure Stamp (W : Stock K S) (x : K)
    (D : Type) [SmallCategory D] (Room : Type) [SmallCategory Room] [Preadditive Room]
    (meter src : D) where
  y : K
  fee : D ⥤ Room
  t : Tint W Room
  iy : t.obj y ≅ fee.obj meter
  iload : t.obj (x ⊗ₒ y) ≅ fee.obj src

structure Receipt (G : Sweep.Grid) (W : Stock K S) (x : K)
    (M : Type) (D : Type) [SmallCategory D]
    (Room : Type) [SmallCategory Room] [Preadditive Room] where
  meter : D
  src : D
  dst : D
  cash : M → (src ⟶ dst)
  stamp : Pixel G → Stamp W x D Room meter src

namespace Receipt

variable {G : Sweep.Grid} {D : Type} [SmallCategory D]
    {Room : Type} [SmallCategory Room] [Preadditive Room]
    (L : Receipt G W x M D Room)

abbrev Out := (B : D) × (L.meter ⟶ B)

structure Note (u : Pixel G) where
  dst : K
  cash : M → W.arr (x ⊗ₒ (L.stamp u).y) dst
  show_cash : (L.stamp u).t.Shows (L.stamp u).iload cash
    (fun m => (L.stamp u).fee.map (L.cash m))

@[instance_reducible]
def invoice (v : ∀ u, L.Note u) : Invoice G W x M L.Out where
  page u := ⟨(L.stamp u).y, (v u).dst, (v u).cash⟩
  tag u a _ r := (L.stamp u).t.Reads (L.stamp u).iy r ((L.stamp u).fee.map a.2)

variable {X Y : RatSlot} {f : ℝ} {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0}

/-- Main kit hypothesis for use with Camera. At a purchase, the
blade is offered for any attested notes. -/
def Bridges (R : Receiver Y) (tap : M → (E.S ⟶ E.S)) (F : Film E P h)
    (V : X.Act) : Prop :=
  ∀ pos : Cooled G X V, ∀ v : ∀ u, L.Note u, Blade R tap F pos (L.invoice v)
