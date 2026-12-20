module

public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

/-!
# Ultraproduct links

For `F : (UP U C).Map D`, a UP link `l` links an actual family of
objects (not just an ultraproduct label) to an object in D.
Use `l.Cut A B` for transport of a cut family A to B; similarly
`l.Arr m f g`. These predicates include hosting assumptions (all
eventual). Use `l.cut A` for the cut to which A transports,
with automatic restriction to the host.
-/

@[expose] public section
noncomputable section

open Filter
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Sheet.UP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}

structure UPLink (F : (UP U C).Map D) where
  src : ∀ i, (C i).Ob
  tgt : D.Ob
  fits : Fits U src
  dom : F.Dom (UP.ob U src)
  iso : D.Arr
  iso_on : iso :ₒ F.ob (UP.ob U src) ⟶ tgt
  isIso : iso.Iso

namespace UPLink

variable {F : (UP U C).Map D}

def toLink (l : F.UPLink) : F.Link :=
  ⟨_, _, l.dom, l.iso, l.iso_on, l.isIso⟩

def ofLink (l : F.Link) {X : ∀ i, (C i).Ob}
    (hx : Fits U X) (he : UP.ob U X = l.src) : F.UPLink :=
  ⟨X, l.tgt, hx, he ▸ l.dom, l.iso, he ▸ l.iso_on, l.isIso⟩

def arr (l m : F.UPLink) (f : ∀ i, (C i).Arr) : D.Arr :=
  m.iso ⊚ F.arr (UP.arr U f) ⊚ l.iso.inv

structure Arr (l m : F.UPLink) (f : ∀ i, (C i).Arr) (g : D.Arr) : Prop where
  host : ∀ᶠ i in (U : Filter ι), f i :ₒ l.src i ⟶ m.src i
  eq : l.arr m f = g

variable [F.PP]

def cut (l : F.UPLink) (A : ∀ i, (C i).Cut) : D.Cut :=
  l.toLink.cut (UP.cut U (fun i => A i ⊓ (l.src i).full))

structure Cut (l : F.UPLink) (A : ∀ i, (C i).Cut) (B : D.Cut) : Prop where
  host : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full
  eq : l.cut A = B

end UPLink

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
