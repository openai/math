module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Labels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ScopeAction
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ReadsOrbit
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral

/-!
# Cyclic Satake for bounded spherical labels

Statement of the action (cyc:main) and orbit reading (cyc:orbit).
The realization part specifies the geometric meaning of the
intertwiner action without requiring a choice of generators
for all intertwiners.

Conventions:
* indexing: `l` a complete atlas, see `atlasExists` for existence
  under unramifiedness. The theorem works with any such indexing
  (need not even assume completeness given the rest of `Atlas`).
* `labels` and `coeffSpace` are bounded functions on a left
  quotient (`MGL.toAuto_eq`, `toAuto_mul`) with additional
  right invariance. Use b-level, p dividing no level.
* `theater`: marked cycles with these coefficients; `middle` is
  the middle graded piece (zero for nonintegral dimension) with
  rotation normalized as in cyc:rotation.
* `Coordinate`: universal coordinate ring; point maximally generic
  over itself. `O.point θ s` is the arrow tuple over the scheme
  fiber ring at s, the ring modulo differences of invariant
  functions from their values at s.
* `Intertwines`: D-map. `ops`: action of such maps (operators
  defined even for other matrices, behavior there immaterial).
* `States`: the T maps. Equivariant part (`States.onInv`)
  recovers MS formulation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open AG AG.Space LatticeModifications Step

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {n : ℕ}
  (l : Atlas F p n) (b : ℕ)
  [ChowBM (Base p)] [Biv (Space (Base p))] [Good (pt (Base p))]
  [MarkActionLaws p.val (Base p) n l.Emb]

abbrev theater := markArena (message l b)

variable [ChowPointAPI (Base p)]
  [CorrMatrix p.val (Base p) n l.Emb] [Crossing p.val (Base p) n l.Emb]

structure MainAction where
  nonneutral (A) : ¬ Neutral l.perm A → Subsingleton ((theater l b).middle.space A)
  label : labels n F b ≃ₗ[ℂ] (theater l b).middle.space []
  labeled (φ) : ∃ w, w.val = φ.val ∧ vacuum (message l b) w = label φ
  ops : ComplexOps (theater l b).middle

  -- Geometric realization of ops: extend complex linearly from ℚ.
  compatible : (theater l b).Compatible ops
  realization {A B : Word n l.Emb} (f : Mat A B ℚ) :
    Intertwines (qmap ℂ f) → ∃! α : Corr p.val (Base p) A B, Realizes α f
  span {A B : Word n l.Emb} (f : Mat A B ℂ) :
    Intertwines f →
    f ∈ Submodule.span ℂ (qmap ℂ '' {g | Intertwines (qmap ℂ g)})
  flip (A) (x y : Step n l.Emb) (B) :
    x.rank = 1 → y.rank = 1 →
    Intertwines (qmap ℂ (crossing A x y B)) ∧
    Realizes (Corr.cross p.val (Base p) A x y B) (crossing A x y B)

  coordinates : Nonempty (Coordinate n l.Emb)
  diagonal (roots : AbovePrime F p → Fin n → ℂˣ) :
    ∃ s, Diagonal l.perm s (roots ∘ l.above)

  states {φ} {roots} {s} (O : Coordinate n l.Emb) :
    Eigen φ roots →
    Diagonal l.perm s (roots ∘ l.above) →
    Nonempty (States ops.cycles (label φ) (O.point l.perm s))

-- Thus the orbit reading applies to these states, as a separate
-- theorem `States.readsOrbit` when `φ ≠ 0`.

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
