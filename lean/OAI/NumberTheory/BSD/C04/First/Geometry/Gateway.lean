module
public import OAI.NumberTheory.BSD.C04.First.Geometry.Chart
public import OAI.NumberTheory.BSD.C04.First.Geometry.Layout
public import OAI.NumberTheory.BSD.C04.First.Profiles.Labels
public import OAI.NumberTheory.BSD.C04.E.Jet

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open Filter BSD.C02 BSD.C04.First.Label

section
variable {ι : Type} [Fintype ι]

open Classical in
/-- Total wall thickness at a point. -/
def charge (walls : Finset (Wall ι)) (t : Wall ι → ℚ) (l : ℕ) (x : ι → Pt) : ℝ :=
  ∑ w ∈ walls, if Hit l w x then (t w : ℝ) else 0

/-- Pass all weighted proper prefix tests. -/
def Pass (E : Geo) (K : NF) {s : Scale} {X : Coord s} {a : ι → ℝ}
    (A : Layout X a) (β : ι → ℝ) (x : ι → Pt) (r : ℝ) {n : ℕ+}
    (v : X n → ℂ) : Prop :=
  ∀ j, ∑ i, β i * A.y n j i < r →
    ((A.jet E K x) n).mulVec v j = 0

end

section

variable (E : Geo) {g : GRW} (c : Chart (Fin g.g))
  (walls : Finset (Wall (Fin g.g))) (t : Wall (Fin g.g) → ℚ)

structure BridgeStep (l : ℕ) (K : NF) (β : Fin g.g → ℝ) (lo hi ε : ℝ)
    (n : ℕ+) (A : Matrix (g.coord K n) (c.coord K n) ℂ) : Prop where
  lower (x : Fin g.g → Pt) (hx : ∀ i, x i ∈ ShaFiniteness.Defined E K.field) (r : ℝ)
      (v : c.coord K n → ℂ) :
    Pass E K (c.layout K) β (c.act x) r v →
    Pass E K (g.layout K) β x
      (r + lo * charge walls t l x / (L l : ℝ)^2 - ε) (A.mulVec v)
  upper (y : Fin g.g → Pt) (hy : ∀ i, y i ∈ ShaFiniteness.Defined E K.field)
      (hlifts : ∀ x, c.act x = y → ∀ i, x i ∈ ShaFiniteness.Defined E K.field) (r : ℝ)
      (v : c.coord K n → ℂ) :
    (∀ x, c.act x = y →
      Pass E K (g.layout K) β x
        (r + hi * charge walls t l x / (L l : ℝ)^2 + ε) (A.mulVec v)) →
    Pass E K (c.layout K) β y r v

structure Bridge (C : ℝ) (l : ℕ) (K : NF) (A : Tbl (g.coord K) (c.coord K) ℂ) : Prop where
  price : A.Price K (C / (L l : ℝ)^2)
  inj : ∀ᶠ n in divF, Function.Injective (A n).mulVec
  steps (β : Fin g.g → ℝ) (hβ : c.M = 1 ∨ ∀ i j, β i = β j)
      (lo hi : ℝ) (hlo : 0 < lo) (hmin : ∀ i, lo ≤ β i)
      (hmax : ∀ i, β i ≤ hi) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in divF, BridgeStep E c walls t l K β lo hi ε n (A n)

end

class GeometryAPI : Prop where
  gateway (E : Geo) {g : GRW} (c : Chart (Fin g.g))
      (walls : Finset (Wall (Fin g.g))) (t : Wall (Fin g.g) → ℚ)
      (ht : ∀ w ∈ walls, 0 ≤ t w)
      (hA : c.A + ∑ w ∈ walls, t w • Herm.outer (w.col.vec ℚ) = (g.R : ℚ) • 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, ∃ K₀ : NF, ∀ K ≥ K₀, ∃ A, Bridge E c walls t C l K A

end OAI.NumberTheory.BSD.C04.First.GeoInj
