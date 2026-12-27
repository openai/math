module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Rigidity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy.Decode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open H Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace H

theorem gwidth_three [DecidableEq E] (x y z : E) :
    gwidth {x,y,z} = (dist x y + dist x z + dist y z) / 2 := by
  have neg : gwidth {-x,-y,-z} = gwidth {x,y,z} := by
    simpa using gwidth_image {x,y,z} (LinearIsometryEquiv.neg ℝ (E := E)).toLinearIsometry
  have h : gwidth {x,y,z} + gwidth {-x,-y,-z} + gwidth {x+y+z} =
      gwidth {x,y} + gwidth {x,z} + gwidth {y,z} := by
    have i (x : E) : Integrable (fun q => ⟪x,q⟫) (stdGaussian E) :=
      (innerSL ℝ x).integrable_comp IsGaussian.integrable_id
    simp [gwidth_eq]
    simp only [←mul_add]
    congr 1
    erw [←integral_add ((i x).sup ((i y).sup (i z)))
      ((i x).neg.sup ((i y).neg.sup (i z).neg)),
      ←integral_add (((i x).sup ((i y).sup (i z))).add
        ((i x).neg.sup ((i y).neg.sup (i z).neg))) (i _),
      ←integral_add ((i x).sup (i y)) ((i x).sup (i z)),
      ←integral_add (((i x).sup (i y)).add ((i x).sup (i z))) ((i y).sup (i z))]
    congr 1
    funext
    simp [inner_add_left]
    grind
  have single : gwidth {x+y+z} = 0 := by simpa using gwidth_pair (x+y+z) (x+y+z)
  rw [neg,single,gwidth_pair,gwidth_pair,gwidth_pair] at h
  linarith

end H


variable {P K : Type} [Field K]

theorem Flat.TF.width_image_eq [PseudoMetricSpace P] [DecidableEq P]
    {p : TF P K} (hp : p.Realizes) (hl : p.Large)
    {f : E → P} (hf : Isometry f) (s : Finset E) :
    p.width (s.image f) = gwidth s := by
  rw [←p.pull_width]
  apply TF.width_eq
  · intro x y; rw [TF.pull_dist,hp,hf.dist_eq]
  · exact hl

namespace H.Factor

variable {Λ I : Type} [Finite Λ]
    {A : Factor P K Λ} {p : TF P K} {f : Λ → I}

/-- Copying rule. -/
theorem price_copy [DecidableEq P] (hl : p.Large)
    (s t : Finset P) (hs : s.Nonempty)
    (h : ∀ x ∈ s, A.Holds x f) :
    (A * ∏ y ∈ t, record y f).price p ≤ A.price p +
      ↑((p.width (t ∪ s) - p.width s) * Real.log (Nat.card (Set.range f))) := by
  exact Copy.price_copy_impl hl s t hs h

theorem price_copy_one [DecidableEq P] (hl : p.Large)
    (s : Finset P) (hs : s.Nonempty)
    (h : ∀ x ∈ s, A.Holds x f) (y : P) :
    (A * record y f).price p ≤ A.price p +
      ↑((p.width (insert y s) - p.width s) * Real.log (Nat.card (Set.range f))) := by
  simpa using price_copy hl s {y} hs h

variable [PseudoMetricSpace P]

theorem Holds.price_copy {x : P} (h : A.Holds x f)
    (hp : p.Realizes) (hl : p.Large) (y : P) :
    (A * record y f).price p ≤ A.price p +
      ↑(dist x y * Real.log (Nat.card (Set.range f))) := by
  classical
  have := price_copy_one hl {x} (by simp) (A := A) (f := f) (by simpa) y
  simpa [p.width_pair,hp y x,dist_comm y x] using this

theorem price_move (hp : p.Realizes) (hl : p.Large)
    (A : Factor P K Λ) (f : Λ → I) (x y : P) :
    (A * record y f).price p ≤ (A * record x f).price p +
      (↑(dist x y * Real.log (Nat.card (Set.range f))) : EReal) := by
  refine (le_price_record p _ x f).trans ?_
  rw [mul_right_comm]
  exact ((holds_record x f).dvd (dvd_mul_left _ _)).price_copy hp hl y

theorem price_triangle (hp : p.Realizes) (hl : p.Large)
    {g : E → P} (hg : Isometry g) {x y : E}
    (hx : A.Holds (g x) f) (hy : A.Holds (g y) f) (z : E) :
    (A * record (g z) f).price p ≤ A.price p +
      ↑(((dist x z + dist y z - dist x y) / 2) * Real.log (Nat.card (Set.range f))) := by
  classical
  have := price_copy_one hl (Finset.image g {x,y}) (by simp) (A := A) (f := f)
    (by simp [hx,hy]) (g z)
  rw [←Finset.image_insert,p.width_image_eq hp hl hg,p.width_image_eq hp hl hg,
    gwidth_three,gwidth_pair,dist_comm z x,dist_comm z y] at this
  convert this using 4
  ring

theorem Holds.bdd_copy {x : P} (h : A.Holds x f) (hb : A.Bdd p)
    (hp : p.Realizes) (hl : p.Large) (y : P) :
    (A * record y f).Bdd p ∧
      (A * record y f).cost p - A.cost p ∈
        Set.Icc 0 (dist x y * Real.log (Nat.card (Set.range f))) :=
  hb.transfer (by simpa using le_price_record p A y f) (h.price_copy hp hl y)

theorem bdd_move (hp : p.Realizes) (hl : p.Large)
    {x : P} (h : (A * record x f).Bdd p) (y : P) :
    (A * record y f).Bdd p ∧
      |(A * record y f).cost p - (A * record x f).cost p|
        ≤ dist x y * Real.log (Nat.card (Set.range f)) := by
  rw [abs_le]
  refine h.transfer ?_ (price_move hp hl A f x y)
  calc
    _ ≤ _ := add_le_add_left (price_move hp hl A f y x) _
    _ = _ := by rw [dist_comm y x, add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]

end H.Factor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
