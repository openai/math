module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Tail
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Crossing.DispatchChain

/-!
# Triangle including a horizontal transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {W' : Type} {q : Fuel}
variable {H : Gov g W L} {d : District g W I}
    {H' : Gov g W' L} {e : District g W' J}

namespace Tandem

variable {R : (I → g.clock.Color) → (J → g.clock.Color) → Prop}
    {n : ℕ} {x y z : Tandem g U V}
    {i k : H.Pad U} {j l : H'.Pad V} {t : Tempo U} {t' : Tempo V}

variable [Serre.Available.{0}] {D : Depot L} {b : U.Branch V}
    {s : Shift (H.years I) b (H'.years J)} {r : Face → ℝ}

open _root_.CategoryTheory

namespace Pact

variable {M : Type} {Z : UFrame M} {W'' : Type} {H'' : Gov g W'' L}
    {f : District g W'' M} {b' : V.Branch Z}
    {s' : Shift (H'.years J) b' (H''.years M)}
    {s'' : Shift (H.years I) (b.trans b') (H''.years M)}
    {R' : (J → g.clock.Color) → (M → g.clock.Color) → Prop}
    {R'' : (I → g.clock.Color) → (M → g.clock.Color) → Prop}
    {r' r'' : Face → ℝ} {t'' : Tempo Z}
variable [Theme.GrowLaw] [CableKit]
    (p : Pact D q d e n R s r)
    (p' : Pact D q e f n R' s' r')
    (p'' : Pact D q d f n R'' s'' r'')
include p p' p''

lemma triangle {y : Tandem g V Z} {z : M → Col → g.clock.Color}
    {k k' : H''.Pad Z} {w : Palette g.clock Z} {o : H''.Pad Z}
    (ch : s.Chains s' s'') (u : t.roll b ≤ t') (v : t'.roll b' ≤ t'')
    (a : Leg d e n R t t' x i j)
    (c : Leg e f n R' t' t'' y l k)
    (c' : Leg e f n R' t' t'' ⟨x.tgt, z⟩ j k')
    (a' : Leg d f n R'' t t'' ⟨x.src, z⟩ i k')
    (dest : H''.Here f n t'' w o) :
    x.tail D s e n i j y.src l ≫ y.tail D s' f n l k w o =
      tail ⟨x.src, z⟩ D s'' f n i k' w o := by
  have r : t.roll (b.trans b') ≤ t'' := by
    rw [← Tempo.roll_trans]
    exact (Tempo.roll_mono b' u).trans v
  have chain : x.go D s e i j ≫ go ⟨x.tgt, z⟩ D s' f j k' =
      go ⟨x.src, z⟩ D s'' f i k' :=
    (p.cross a.mated).chain (p'.cross c'.mated) ch p.law (a.ramp b)
      (c'.ramp b') c'.right.apt (a.roll u) (c'.roll v) (p''.delivers r a')
  have target := p'.retarget v c' c dest
  change H'.through D e n x.tgt y.src j l ≫ _ = _ at target
  rw [tail, Category.assoc, target, tail, ← Category.assoc, chain]

end Pact
end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas
