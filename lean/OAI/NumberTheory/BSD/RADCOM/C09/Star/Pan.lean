module

public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR

/-- Returned limits, expressed as a relation.

`p.Rep T x X`: sequence of cuts `x` on `T` representing the cut `X` on
`p.ret` of `T`. -/
structure Pan (W : Coh) [W.Strict] (U : Ultrafilter ℕ) where
  ret : Strong W W
  Rep : W.G.Ob → (ℕ → W.G.Cut) → W.G.Cut → Prop
  const {T X} : X ≤ T.full → Rep T (fun _ => X) (ret.g.cut X)
  inf {T x X y Y} :
    Rep T x X → Rep T y Y → Rep T (fun i => x i ⊓ y i) (X ⊓ Y)
  sup {T x X y Y} :
    Rep T x X → Rep T y Y → Rep T (fun i => x i ⊔ y i) (X ⊔ Y)
  mul {T P x X y Y} :
    Rep T x X → Rep P y Y → Rep (T * P) (fun i => x i * y i) (X * Y)
  map {T P x X f} : (f :ₒ T ⟶ P) →
    Rep T x X → Rep P (fun i => f.map (x i)) ((ret.g.arr f).map X)
  comap {T P y Y f} : (f :ₒ T ⟶ P) →
    Rep P y Y → Rep T (fun i => f.comap (y i)) ((ret.g.arr f).comap Y)
  mono {T x X y Y} : Rep T x X → Rep T y Y → (∀ᶠ i in U, x i ≤ y i) → X ≤ Y
  le {T x X} : Rep T x X → X ≤ (ret.g.ob T).full
  len {T x X} : Rep T x X → Tendsto (fun i => len (x i)) U (𝓝 (len X))
  cheap {A x} : W.Neutral A → W.Cheap A U x → (∀ᶠ i in U, x i ≤ (W.η.ob A).full) →
    ∃ X, Rep (W.η.ob A) x X ∧ W.Clear (ret.c.ob A) X
  spect {A B} {n : ℕ} {d : ℕ → W.G.Cut} {k k' : ℕ → Fin n → W.G.Cut} {r}
      {D} {K K' : Fin n → W.G.Cut} {R} :
    W.Bundle A → W.Bundle B →
    Rep (W.η.ob A * W.η.ob B) d D →
    (∀ j, Rep (W.η.ob A) (fun i => k i j) (K j)) →
    (∀ j, Rep (W.η.ob A) (fun i => k' i j) (K' j)) →
    Tendsto r U (𝓝 R) →
    (∀ᶠ i in U, SpectBound (W.η.ob A) (W.η.ob B) (d i) (k i) (k' i) (r i)) →
    SpectBound (ret.g.ob (W.η.ob A)) (ret.g.ob (W.η.ob B)) D K K' R

namespace Pan

class Theory : Prop where
  exists_pan (W : Coh) [W.Core] [W.Monster] (U : Ultrafilter ℕ) [FreeUl U]
      {P : Strong W W → Prop} :
    (∀ᶠ f in W.near, P f) → ∃ p : Pan W U, P p.ret

variable {W : Coh} [W.Strict] {U : Ultrafilter ℕ} (p : Pan W U)
variable {T : W.G.Ob} {x y : ℕ → W.G.Cut} {X Y : W.G.Cut}

lemma fixed (h : X ≤ T.full) (e : p.ret.g.cut X = X) :
    p.Rep T (fun _ => X) X := by
  simpa only [e] using p.const h

lemma eq (hx : p.Rep T x X) (hy : p.Rep T y Y)
    (h : ∀ᶠ i in U, x i = y i) : X = Y :=
  le_antisymm (p.mono hx hy (h.mono fun _ e => e.le))
    (p.mono hy hx (h.mono fun _ e => e.ge))

lemma full (T : W.G.Ob) :
    p.Rep T (fun _ => T.full) (p.ret.g.ob T).full := by
  rw [← p.ret.g.cut_full (p.ret.g.dom_all T)]
  exact p.const le_rfl

lemma one : p.Rep 1 (fun _ => 1) 1 := by
  simpa only [p.ret.g.ob_one, Sheet.Rectangle.full_one] using p.full 1

lemma ten {ι : Type*} {T : ι → W.G.Ob} {x : ℕ → ι → W.G.Cut} {X : ι → W.G.Cut}
    (s : Finset ι) (h : ∀ j, p.Rep (T j) (fun i => x i j) (X j)) :
    p.Rep (s.ten T) (fun i => s.ten (x i)) (s.ten X) := by
  unfold Finset.ten
  induction s.toList with
  | nil => exact p.one
  | cons j l ih => simpa only [List.map_cons, List.prod_cons] using p.mul (h j) ih

end Pan
end OAI.NumberTheory.BSD.RADCOM.Coh
