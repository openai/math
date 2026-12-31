module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.MarkArena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Arena.ArenaEigen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Seeds
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DetResult
public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Atlas

/-!
# Cyclic theorem at a prime

Statement of cyclic Satake action, with an arbitrary coefficient
representation and spherical eigenvector. Also statement of geometric
Hecke loops for arbitrary coefficients. Here all coefficients in `Type`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG AG.Space LatticeModifications MarkCH Step

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {p : Nat.Primes} (l : Atlas F p n)

section

variable {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : l.J →* Module.End ℂ W)

def Stable (φ : W) : Prop :=
  ∀ j, j ∈ J.unit _ _ _ _ → ρ j φ = φ

open Classical in
def hecke (v : AbovePrime F p) (r : ℕ) (φ : W) : W :=
  ∑ c : Satake.Cell n v.1.Comp r, ρ (l.rise (Pi.mulSingle v c.rep)) φ

structure Spherical (φ : W) (roots : AbovePrime F p → Fin n → ℂˣ) : Prop where
  stable : Stable l ρ φ
  eigen (v r) (hr : r ≤ n) :
    hecke l ρ v r φ =
      Satake.eigen n v.1.Comp (Finset.univ.val.map fun i => (roots v i : ℂ)) r • φ

end

variable [ChowBM (Base p)] [Biv (Space (Base p))] [Good (pt (Base p))]
  [MarkActionLaws p.val (Base p) n l.Emb]
  [CorrMatrix p.val (Base p) n l.Emb]

/-- Geometric loop calculation before imposing eigen conditions. -/
def GeometricLoops : Prop :=
  ∀ σ r A (t : Track r (cycleSet l.perm σ) true A),
    ∃ (α : Corr p.val (Base p) ([] : Word n l.Emb) (dual A ++ A))
      (β : Corr p.val (Base p) (relabel l.perm A ++ dual A) []),
      Realizes α (cup A) ∧ Realizes β (t.cap t.next) ∧
      ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : l.J →* Module.End ℂ W)
        (φ : W), Stable l ρ φ →
        act ρ β (MarkCH.rotate ρ (dual A) A (act ρ α (std ρ φ))) =
          std ρ (hecke l ρ (l.above σ) r φ)

variable [ChowPointAPI (Base p)]

/-- The cyclic Satake action.
* Realization of all intertwiners over ℚ (cf. `Images` API,
  `GenerationQ` for spanning over ℂ).
* Existence of compatible complexified action by intertwiners on cycles.
* States on the scheme fiber for any such action.

Any ordering of Satake roots can be used to obtain `Diagonal` and
thus specify the fiber (cf. `diagonal_exists`).
-/
structure CyclicAction : Prop where
  images : Images p.val (Base p) n l.Emb
  compatible {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : l.J →* Module.End ℂ W) :
    ∃ c, (markArena ρ).Compatible c
  generates {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : l.J →* Module.End ℂ W)
    {φ : W} {roots} {s} :
    Spherical l ρ φ roots → Diagonal l.perm s (roots ∘ l.above) →
      (markArena ρ).Generates (vacuum ρ φ) s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
