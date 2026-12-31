module

public import OAI.AlgebraicGeometry.Langlands.Betti.Bt
public import OAI.AlgebraicGeometry.Langlands.Betti.An.Lux
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Encore

/-!
# Analytification comparison interface
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space QC

namespace Aurora

/-- Comprehension over a test. -/
abbrev test (X : Over (spec ℂ)) {Y : Spc} (v : Y ⟶ X.left) : Over (spec ℂ) :=
  Over.mk (v ≫ X.hom)

def via (X : Over (spec ℂ)) {Y : Spc} (v : Y ⟶ X.left) : test X v ⟶ X :=
  Over.homMk v rfl

def up (X : Over (spec ℂ)) {Y Z : Spc} (v : Y ⟶ X.left) (r : Z ⟶ Y) :
    test X (r ≫ v) ⟶ test X v :=
  via (test X v) r

end Aurora
open Aurora

/-- One-form potentials, in all frames, changing by dlog, with
curvature `ω = i dθ`. -/
structure Aurora (X : Over (spec ℂ)) (L : Line X.left) (ω : Form (An X)) where
  theta {Y : Spc} {v : Y ⟶ X.left} : Gm.Window L v → Form (An (test X v))
  grade {Y : Spc} {v : Y ⟶ X.left} (e : Gm.Window L v) :
    theta e ∈ Form.grade _ 1
  natural {Y Z : Spc} {v : Y ⟶ X.left} (e : Gm.Window L v) (r : Z ⟶ Y) :
    Form.pull (An.holo (up X v r)) (theta e) = theta (e.res r rfl)
  ratio {Y : Spc} {v : Y ⟶ X.left} (e e' : Gm.Window L v) :
    let u := An.beam (test X v) (e.factor e')
    u * (theta e' - theta e) = Form.d u
  diff {Y : Spc} {v : Y ⟶ X.left} (e : Gm.Window L v) :
    Form.pull (An.holo (via X v)) ω = Complex.I • Form.d (theta e)

/-- Comparison witness. -/
structure Spectra where
  c : DR.Chern ℂ
  encore : DR.Encore c
  f ⦃X : Over (spec ℂ)⦄ : SS X → (DR.alg X).Hom (Bt X)
  natural {X Y : Over (spec ℂ)} (h : SS X) (k : SS Y) (p : X ⟶ Y) (n a) :
    f h n (DR.pull DR.full p n a) = Bt.pull p n (f k n a)
  fil {X : Over (spec ℂ)} (h : SS X) {n p a} :
    a ∈ DR.Fil X n p → f h n a ∈ Bt.fil X n p
  curl {X : Over (spec ℂ)} (h : SS X) {L ω} (hw : Form.Cocycle 2 ω) (_ : Aurora X L ω) :
    Form.cls _ hw = (-Complex.I) • f h 2 (c X L.cls)

end OAI.AlgebraicGeometry.Langlands.Betti
