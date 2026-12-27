module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Systems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BettiConnection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

/-!
# The arch band in Betti coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti

open _root_.CategoryTheory CategoryTheory Limits Log P2 SharedCat Rebound P4


abbrev Tate := Primary.tate
abbrev star (X : Ribbon) (c : ℝ) := X.prim Tate c
abbrev sys (C : Context) (X : Ribbon) (c : ℝ) := (star X c).wide C
abbrev band (C : Context) (X : Ribbon) := (X.tag 1).arch C

variable {C : Context} {X Y : Ribbon} (hx : X.Valid C)

def color (c : ℝ) : (star X c).arch C ≅ band C X where
  hom := X.betaRow C Tate c ()
  inv := X.betaCol C Tate c ()
  hom_inv_id := by
    have := X.sum_betaRow_col hx Tate c
    change ∑ i : Unit, _ = _ at this
    simpa using this
  inv_hom_id := by rw [Ribbon.betaCol_row hx, ite_eq_left rfl]

lemma color_fits (c) : (color hx c).hom.Fits 1 := Ribbon.betaRow_fits hx Tate c ()

lemma inv_fits (c) : (color hx c).inv.Fits 1 := Ribbon.betaCol_fits hx Tate c ()

open Common

abbrev v : Place ℚ := .infinite ratInf

variable {c d : ℝ}

lemma signature (s : ℤˣ) : Tate.obj.signature s () () = (s : ℤ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [Coeff.signature_one]; rfl
  · rw [Coeff.signature_neg_one]; rfl

/-- The incidence is signed scalar in Betti coordinates. -/
lemma sign (hy : Y.Valid C)
    (h : Ribbon.Link C (star X c) (star Y d))
    (j : Ribbon.Link C (X.betti Tate.obj) (Y.betti Tate.obj))
    (k : Ribbon.Link C (X.tag 1) (Y.tag 1)) {s : ℤˣ}
    (hs : ∀ t g, Y.star.Positive t g →
      gaussChar (g X.star.root / g Y.star.root) = s) :
    (Ribbon.res C (star X c) (star Y d)).localMap v ≫ (color hy d).hom =
      (color hx c).hom ≫ ((s : ℤ) • (Ribbon.res C (X.tag 1) (Y.tag 1)).localMap v) := by
  rw [← cancel_epi (color hx c).inv, Iso.inv_hom_id_assoc, ← signature]
  exact Ribbon.betaCol_res_row_of_gauss h j k hs () ()

variable {a : Wide.Pole (Place ℚ)}

def record (ha : (sys C X c).High a) (k : ℝ) :
    (sys C X c).E a ⟶ (band C X).B (-a v) k :=
  (sys C X c).read v k ha le_rfl ≫
    (color hx c).hom.app ((color_fits hx c).refl _) ((color_fits hx c).refl _)

/-- Conditions on the cap and star for the finite test. `X` already
includes raising at the leaf. Hence the fat hypothesis. -/
structure Fit (C : Context) (X : Ribbon) (c : ℝ) (a : Wide.Pole (Place ℚ)) : Prop where
  valid : X.Valid C
  ref : X.base X.star.root = C.R.ref
  fat : X.Fat
  above : (sys C X c).ceil + X.bonus ≤ Wide.deg a

lemma Fit.high (h : Fit C X c a) : (sys C X c).High a :=
  (le_add_of_nonneg_right X.bonus_nonneg).trans h.above

structure Prophecy (hx : X.Valid C) (ha : (sys C X c).High a) (k : ℝ) where
  formula : Family ((band C X).B (-a v) k)
  pp : PP formula
  sound : formula = range (record hx ha k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti
