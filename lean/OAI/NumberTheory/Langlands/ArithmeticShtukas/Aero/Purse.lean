module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Test

/-!
# Purse budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Lab Supply
variable {I : Type} {U : UFrame I} {G : Galaxy g K}

variable (U G) in
/-- Cost in a plain vista (all paid stations). -/
structure Purse where
  due (q : Pole g K) (v : Vista g K) (x : Palette g.clock U) (z : x.shape → ℂ)
    (u : (q.orbit G).V) (L : ℝ) : Prop

namespace Purse

variable (f : Purse U G)

variable (q : Pole g K) (v : Vista g K) (x : Palette g.clock U) (z : x.shape → ℂ)

/-- Bound rules at a price. -/
structure Triangle : Prop where
  mono {u L M} : f.due q v x z u L → L ≤ M → f.due q v x z u M
  zero : f.due q v x z 0 0
  smul {u L} : f.due q v x z u L →
    ∀ a : ℂ, f.due q v x z (a • u) (‖a‖ * L)
  add {u w L M} : f.due q v x z u L → f.due q v x z w M →
    f.due q v x z (u+w) (L+M)

abbrev Pal (i : ℕ) := x.Pal i (v.plain.Color U)

abbrev Painted := Paints U (fun _ => v.r) x.toRamp

/-- Budget at the dilation of a face price. -/
def budget (p : ∀ A : Face, A → ℂ) : Budget G :=
  fun q v b u n L => f.due q v (b.palette U) ((n:ℝ) • p b.face) u L

def base (A : Face) := A.cone.base

/-- Purse laws. -/
structure Valid (i : ℕ) : Prop where
  triangle {q : Pole g K} {v : Vista g K} {x z} : v.Fresh q.d → Pal v x i → z ∈ x.shape.cone.tube →
    f.Triangle q v x z
  entry {q : Pole g K} {v : Vista g K} {x y col z w} :
    v.Fresh q.d → Pal v x i → Pal v y i → x ≤ y →
    Painted v y col → Invoice col z w →
    ∀ {u L}, 0 < L → (f.due q v x z u L ↔ f.due q v y w u L)
  change : ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧
    ∀ {q : Pole g K} {v : Vista g K} {x z w}, v.Fresh q.d → Pal v x i →
      z ∈ x.shape.cone.tube → w ∈ x.shape.cone.tube →
      x.shape.cone.FitsC (w-z) (s • im z) →
      ∀ {u L}, 0 < L → f.due q v x w u L → f.due q v x z u (C * L)
  raw (q : Pole g K) {b : Spark g} : b.Short → b.slot = i →
    ∃ L : ℝ, 0 < L ∧ ∀ k v, q.Site k v →
      (f.budget base).All q v (q.atLag k b) (q.z G k) (L / q.amp k v)

end Purse
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
