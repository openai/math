module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Four.Four
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Anchor


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.Filter Filter Topology Row
open BSD.P2.Count (Scale)
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] [Places F] {v : FPlace F}


open CategoryTheory MonoidalCategory H2
variable {m : Menu Tick} {σ : Scale} {s : Finset (FPlace F)} {X Y : m.rig (𝓞 F)}


/-- A family of generating rays, with a given price. -/
noncomputable def Gen (x : Trail σ s X) (p : ℝ) : Prop := by
  exact Families x p

namespace Gen

variable {x x' : Trail σ s X} {y : Trail σ s Y} {p q : ℝ}


theorem congr (h : Gen x p) (e : x.Agree x') : Gen x' p := by
  exact Families.congr h e

theorem mono (h : Gen x p) (e : p ≤ q) : Gen x q := by
  exact Families.mono h e

theorem tensor (h : Gen x p) (k : Gen y q) : Gen (x.tensor y) (p+q) := by
  exact Families.tensor h k

theorem sym (h : Gen x p) (e : X ≅ Y) : Gen (x.sym e) p := by
  exact Families.sym h e

theorem dil (h : Gen x p) {c : ℝ} (hc : 0 < c) : Gen (x.dil c) (c*p) := by
  exact Families.dil h hc

theorem tester (h : Tester x) : Gen x 0 := by
  exact Families.tester h

theorem straight (h : Gen x p) : x.Straight := by
  exact Families.straight h

theorem bounded (h : Gen x p) :
    ∃ C : ℝ, ∀ᶠ n in σ.f, ∀ v r, dist (x v ⟨n,r⟩ 1) 0 ≤ C := by
  exact Families.bounded h

theorem tight (h : Gen x p) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in σ.f, ∀ v r,
      dist (crop 0 C (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t) ≤ ε := by
  exact Families.tight h ht he

/-- Comparison against every tester. -/
theorem follows (h : Gen x p) (small : Slow X.shape) (k : Tester x') :
    Follows x x' p := by
  exact Families.follows h small k

/-- Four-column shear constructor. `d` permits an additional small change of basis.
The dual-coordinate hypothesis calls for a shear *into* the first block. -/
theorem four (σ : Scale) (s : Finset (FPlace F)) (X : m.rig (𝓞 F)) {D B : Shape Tick}
    (d : Coords X.shape (D+(B+D)) (𝓞 F))
    (e : Coords (D+(B+D)) (D+(B+D)) (𝓞 F))
    {b : ℝ} (hb : 0 ≤ b)
    (hd : d.Small)
    (dim : ∀ i, B.card i = 2 * D.card i)
    (lead : ∀ᶠ i in (tick σ).toFilter,
      ∃ a, Four.Lead (i.t * U σ i.toShot * b) (e.dual.mat i) a) :
    Gen (.basis σ s X (d.mul e) ((Score.const D 1).concat 0)) (b/4) := by
  exact Families.four σ s X d e hb hd dim lead

/-- Anchor constructor (a pair of full-letter recordings, up to cash).
The register cardinality does not depend on temperature. -/
theorem anchor {b : Wagon s X.shape} (fit : Fit x b)
    (size : ∀ a t t', X.shape.card ⟨a,t⟩ = X.shape.card ⟨a,t'⟩)
    (tape : ∀ r > (0:ℝ), ∀ v (i : Tick), ∃ c, b r v i =
      Factor.record 0 id *
        Factor.record (Base.place ((σ.k i.n * r) • (north:Base))) id *
        Factor.cash c) :
    Gen x 0 := by
  exact Families.anchor fit size tape

end Gen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
