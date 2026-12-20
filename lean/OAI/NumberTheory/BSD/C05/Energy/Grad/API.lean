module

public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Stairs

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Paints
open MatrixDegree

class GradeTheory : Prop where
  graded {P : Paint} {L : Type 1} [RankLat L] {D : MatrixDegree P L} {e : P.Euler}
      {g : Grading L} {hg : D.GradingRegular g}
      (he : D.EI e) (hu : (D.graded hg).Usable) : (D.graded hg).EI e
  pair {P : Paint} {L : Type 1} [RankLat L] {D : MatrixDegree P L} {e : P.Euler}
      {g : Grading L} {hg : D.GradingRegular g}
      (he : D.EI e) (i : P.I) (x y : P.axis i → ℝ) :
    let X := P.probe i x
    let Y := P.probe i y
    let M := P.mix i x y
    let G := D.graded hg
    (G.view (X+Y)).Finite →
    ((G.view X).Finite ∧
      (G.view X).energy + e X Y + P.k i * D.squareMean g M ≤ (G.view (X+Y)).energy) ∧
    e X Y - D.cellCov g X Y + P.k i * D.squareMean g M ≤
      (G.view (X+Y)).energy - D.squareMean g (X+Y) / 2
  pi_shift {P : Paint} {ι : Type} [Fintype ι] {L : ι → Type 1} [∀ i, RankLat (L i)]
      {D : ∀ i, MatrixDegree P (L i)} {e : P.Euler}
      (he : (pi D).EI e) (s : ι → P.Swatch) :
    (pi (fun i => (D i).shift (s i))).EI (e + ∑ i, total (L i) •
      (P.price ((D i).mean + s i) - P.price (D i).mean))
  shift {P : Paint} {L : Type 1} [RankLat L] {D : MatrixDegree P L} {e : P.Euler}
      (he : D.EI e) (s : P.Swatch) :
    (D.shift s).EI (e + total L • (P.price (D.mean + s) - P.price D.mean))
  stairs {P : Paint} {L : Type 1} [RankLat L] {D : MatrixDegree P L} {e : P.Euler}
      {J : Type} [Fintype J] {extra : P.Extra J}
      (hs : D.Stairs e extra) (hc : D.Closed) (hf : D.Finite) (he : ∀ X Y, e X Y = e Y X) :
    D.EI e ∧ ∀ (g : Grading L) (hg : D.GradingRegular g), (D.graded hg).Usable →
      ∀ e' : P.Euler, D.Covered e extra g e' → (∀ X Y, e' X Y = e' Y X) → (D.graded hg).EI e'

namespace MatrixDegree

variable [GradeTheory] {P : Paint} {L : Type 1} [RankLat L] {D : MatrixDegree P L}
variable {e : P.Euler} {g : Grading L} {hg : D.GradingRegular g}

/-- Stability under grading, assuming the graded system has finite energy
at some positive definite test. -/
theorem EI.graded (he : D.EI e) (hu : (D.graded hg).Usable) : (D.graded hg).EI e :=
  GradeTheory.graded he hu

theorem EI.pair_gain_graded (he : D.EI e) (i : P.I) (x y : P.axis i → ℝ) :
    let X := P.probe i x
    let Y := P.probe i y
    let M := P.mix i x y
    let G := D.graded hg
    (G.view (X+Y)).Finite →
    (G.view X).Finite ∧
    (G.view X).energy + e X Y + P.k i * D.squareMean g M ≤ (G.view (X+Y)).energy :=
  fun h => (GradeTheory.pair he i x y h).1

theorem EI.pair_le_graded (he : D.EI e) (i : P.I) (x y : P.axis i → ℝ) :
    let X := P.probe i x
    let Y := P.probe i y
    let M := P.mix i x y
    let G := D.graded hg
    (G.view (X+Y)).Finite →
    e X Y - D.cellCov g X Y + P.k i * D.squareMean g M ≤
      (G.view (X+Y)).energy - D.squareMean g (X+Y) / 2 :=
  fun h => (GradeTheory.pair he i x y h).2

variable {ι : Type} [Fintype ι] {K : ι → Type 1} [∀ i, RankLat (K i)]
variable {E : ∀ i, MatrixDegree P (K i)}

/-- Stability under (arbitrary signed matrix) shifts on each factor.
Does not assume that the Euler form splits additively. -/
theorem EI.pi_shift (he : (pi E).EI e) (s : ι → P.Swatch) :
    (pi (fun i => (E i).shift (s i))).EI (e + ∑ i, total (K i) •
      (P.price ((E i).mean + s i) - P.price (E i).mean)) :=
  GradeTheory.pi_shift he s

theorem EI.shift (he : D.EI e) (s : P.Swatch) :
    (D.shift s).EI (e + total L • (P.price (D.mean + s) - P.price D.mean)) :=
  GradeTheory.shift he s

theorem EI.pi_center (he : (pi E).EI e) :
    (pi (fun i => (E i).center)).EI
      (e - ∑ i, total (K i) • P.price (E i).mean) := by
  simpa [MatrixDegree.center, sub_eq_add_neg]
    using he.pi_shift (fun i => -(E i).mean)

theorem EI.center (he : D.EI e) :
    D.center.EI (e - total L • P.price D.mean) := by
  simpa [MatrixDegree.center, sub_eq_add_neg] using he.shift (-D.mean)

variable {J : Type} [Fintype J] {extra : P.Extra J}

/-- Chain criterion, original system (can ignore any extra bonus). -/
theorem Stairs.ei (hs : D.Stairs e extra) (hc : D.Closed) (hf : D.Finite)
    (he : ∀ X Y, e X Y = e Y X) :
    D.EI e :=
  (GradeTheory.stairs hs hc hf he).1

/-- Chain criterion, upgraded Euler on usable gradings. -/
theorem Stairs.graded (hs : D.Stairs e extra) (hc : D.Closed) (hf : D.Finite)
    (he : ∀ X Y, e X Y = e Y X) (hu : (D.graded hg).Usable)
    {e' : P.Euler} (hcv : D.Covered e extra g e') (he' : ∀ X Y, e' X Y = e' Y X) :
    (D.graded hg).EI e' :=
  (GradeTheory.stairs hs hc hf he).2 g hg hu e' hcv he'

theorem BasicStairs.ei (hs : D.BasicStairs e) (hc : D.Closed) (hf : D.Finite)
    (he : ∀ X Y, e X Y = e Y X) :
    D.EI e :=
  Stairs.ei hs hc hf he

end MatrixDegree
end OAI.NumberTheory.BSD.Paints
