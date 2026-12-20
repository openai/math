module

public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Input data for descent through a rank ultraproduct

An additive functor on bounded families, respecting the eventual
convention. Invert denominators to descend. In the abelian case
a typical sufficient condition is exactness + length preservation
into a target with strict length.

Symmetric tensor compatibility is optional additional input.
-/

@[expose] public section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} (U : Ultrafilter ι)
variable (C : ι → Sheet) [∀ i, (C i).Length] (D : Sheet)

structure PreFun where
  ob : (∀ i, (C i).Ob) → D.Ob
  arr : (∀ i, (C i).Arr) → D.Arr
  ob_congr {X Y} : Fits U X → (∀ᶠ i in (U : Filter ι), X i = Y i) → ob X = ob Y
  arr_congr {f g} : FitsArr U f → (∀ᶠ i in (U : Filter ι), f i = g i) → arr f = arr g
  arr_on {f} : FitsArr U f →
    arr f :ₒ ob (fun i => (f i).src) ⟶ ob (fun i => (f i).tgt)
  arr_id {X} : Fits U X → arr (fun i => (X i).id) = (ob X).id
  arr_add {f g} : FitsArr U f → FitsArr U g →
    (∀ᶠ i in (U : Filter ι), (f i).Par (g i)) →
    arr (fun i => f i + g i) = arr f + arr g
  arr_comp {g f} : FitsArr U g → FitsArr U f →
    (∀ᶠ i in (U : Filter ι), (f i).tgt = (g i).src) →
    arr (fun i => g i ⊚ f i) = arr g ⊚ arr f

variable {C D}

/-- Arrow becomes invertible in the rank limit. (Two defects.) -/
structure Denom (f : ∀ i, (C i).Arr) : Prop where
  fits : FitsArr U f
  ker : Tendsto (fun i => len (f i).ker) U (𝓝 0)
  coker : Tendsto (fun i => (f i).tgt.rk - len (f i).im) U (𝓝 0)

namespace PreFun

variable {U} (p : PreFun U C D)

/-- Basis of descent, write `[p.Inverts]`. -/
class Inverts : Prop where
  iso {f} : Denom U f → (p.arr f).Iso

/-- Preserves componentwise exactness. -/
class MidExact : Prop where
  mid {f g} : FitsArr U f → FitsArr U g →
    (∀ᶠ i in (U : Filter ι), Exact (f i) (g i)) → Exact (p.arr f) (p.arr g)

/-- Preserves componentwise short exact sequences. -/
class Short : Prop where
  short {f g} : FitsArr U f → FitsArr U g →
    (∀ᶠ i in (U : Filter ι), ShortExact (f i) (g i)) → ShortExact (p.arr f) (p.arr g)

class LengthPreserving [D.Length] : Prop where
  tendsto_rk {X} : Fits U X → Tendsto (fun i => (X i).rk) U (𝓝 (p.ob X).rk)

variable [∀ i, (C i).Tensor] [D.Tensor]

/-- Structure for symmetric tensor descent (with length hypotheses
on the source tensors). The split maps are between *families*; naturality
to go with length hypotheses already implies that they respect eventual equality. -/
class Sym where
  unit : D.Arr
  split : (∀ i, (C i).Ob) → (∀ i, (C i).Ob) → D.Arr
  unit_on : unit :ₒ p.ob (fun _ => 1) ⟶ 1
  split_on {X Y} : Fits U X → Fits U Y →
    split X Y :ₒ p.ob (fun i => X i * Y i) ⟶ p.ob X * p.ob Y
  unit_iso : unit.Iso
  split_iso {X Y} : Fits U X → Fits U Y → (split X Y).Iso
  split_one_mul {X} : Fits U X →
    unit * (p.ob X).id ⊚ split (fun _ => 1) X = (p.ob X).id
  split_mul_one {X} : Fits U X →
    (p.ob X).id * unit ⊚ split X (fun _ => 1) = (p.ob X).id
  split_assoc {X Y Z} : Fits U X → Fits U Y → Fits U Z →
    split X Y * (p.ob Z).id ⊚ split (fun i => X i * Y i) Z =
      (p.ob X).id * split Y Z ⊚ split X (fun i => Y i * Z i)
  natural {f g} : FitsArr U f → FitsArr U g →
    p.arr f * p.arr g ⊚ split (fun i => (f i).src) (fun i => (g i).src) =
      split (fun i => (f i).tgt) (fun i => (g i).tgt) ⊚ p.arr (fun i => f i * g i)
  swap {X Y} : Fits U X → Fits U Y →
    (p.ob X).swap (p.ob Y) ⊚ split X Y =
      split Y X ⊚ p.arr (fun i => (X i).swap (Y i))

def unit [p.Sym] : D.Arr := Sym.unit (p := p)
def split [p.Sym] (X Y : ∀ i, (C i).Ob) : D.Arr := Sym.split (p := p) X Y

end PreFun

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
