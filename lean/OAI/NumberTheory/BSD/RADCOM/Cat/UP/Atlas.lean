module

public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Defs

/-!
# Limits via locally defined links

Raw links `Bind X Y` and an additive exact transport on arrows. The
following files build a PP functor whose UP links are exactly these
links (assuming the evident torsor laws under target isomorphism).

Requiring a length-preserving exact transport keeps inversion checks
simple.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP
open Filter Topology

universe v
variable {ι : Type*} (U : Ultrafilter ι)
  (C : ι → Sheet) [∀ i, (C i).Length]
  (D : Sheet) [D.Length]

structure Atlas where
  Bind : (∀ i, (C i).Ob) → D.Ob → Type v
  Arr {X Y X' Y'} : Bind X Y → Bind X' Y' → (∀ i, (C i).Arr) → D.Arr → Prop
  source {X} : Fits U X → ∃ Y, Nonempty (Bind X Y)
  rk {X Y} (_ : Bind X Y) : Tendsto (fun i => (X i).rk) U (𝓝 Y.rk)
  host {X Y X' Y'} {a : Bind X Y} {b : Bind X' Y'} {f g} :
    Arr a b f g → ∀ᶠ i in U, f i :ₒ X i ⟶ X' i
  on {X Y X' Y'} {a : Bind X Y} {b : Bind X' Y'} {f g} : Arr a b f g → g :ₒ Y ⟶ Y'
  total {X Y X' Y'} (a : Bind X Y) (b : Bind X' Y') {f : ∀ i, (C i).Arr} :
    (∀ᶠ i in U, f i :ₒ X i ⟶ X' i) → ∃ g, Arr a b f g
  unique {X Y X' Y'} {a : Bind X Y} {b : Bind X' Y'} {f g g'} :
    Arr a b f g → Arr a b f g' → g = g'
  congr {X Y X' Y'} {a : Bind X Y} {b : Bind X' Y'} {f g f'} :
    Arr a b f g → (∀ᶠ i in U, f i = f' i) → Arr a b f' g
  id {X Y} (a : Bind X Y) : Arr a a (fun i => (X i).id) Y.id
  comp {X Y X' Y' X'' Y''} {a : Bind X Y} {b : Bind X' Y'} {c : Bind X'' Y''}
    {f g f' g'} : Arr b c f' g' → Arr a b f g → Arr a c (fun i => f' i ⊚ f i) (g' ⊚ g)
  add {X Y X' Y'} {a : Bind X Y} {b : Bind X' Y'} {f g f' g'} :
    Arr a b f g → Arr a b f' g' → Arr a b (fun i => f i + f' i) (g+g')
  exact_of {X Y X' Y' X'' Y''} {a : Bind X Y} {b : Bind X' Y'} {c : Bind X'' Y''}
    {f g f' g'} : Arr a b f g → Arr b c f' g' →
      (∀ᶠ i in U, Exact (f i) (f' i)) → Exact g g'

namespace Atlas

variable {U C D} (A : Atlas U C D)

class Torsor : Prop where
  ext {X Y} {a b : A.Bind X Y} : A.Arr a b (fun i => (X i).id) Y.id → a = b
  move {X Y} (a : A.Bind X Y) {X' : ∀ i, (C i).Ob} {Y'} {g : D.Arr} :
    (∀ᶠ i in U, X i = X' i) → (g :ₒ Y ⟶ Y') → g.Iso →
    ∃ b : A.Bind X' Y', A.Arr a b (fun i => (X i).id) g

variable {X X' : ∀ i, (C i).Ob} {Y Y' : D.Ob}
  (a : A.Bind X Y) (b : A.Bind X' Y')

include a in
theorem fits : Fits U X :=
  ⟨_, (A.rk a).eventually (ge_mem_nhds (lt_add_one _))⟩

def arr (f : ∀ i, (C i).Arr) : D.Arr :=
  @Classical.epsilon _ ⟨Y.id⟩ (A.Arr a b f)

theorem self {f : ∀ i, (C i).Arr} (h : ∀ᶠ i in U, f i :ₒ X i ⟶ X' i) :
    A.Arr a b f (A.arr a b f) :=
  Classical.epsilon_spec (A.total a b h)

end Atlas
end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
