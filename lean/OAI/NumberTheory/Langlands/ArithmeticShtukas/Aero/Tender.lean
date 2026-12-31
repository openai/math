module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.ChargePull
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# Invoice exchange through isomorphic entries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]


open Lab Supply CategoryTheory DG StarPower

variable {A B : Face} {u : A.cone.Venue} {v : B.cone.Venue}
variable {f : u.C ⟶ v.C} [IsIso f]
variable {col : Col → g.clock.Color} {z : A → ℂ} {w : B → ℂ}

lemma swap_funds {χ M}
    (quotes : u.P.Quotes v.P f.obj z w 1)
    (h : IsCharge (C := v.C.triCat) χ) :
    u.Funds z M (f.pull χ) ↔ v.Funds w M χ := by
  constructor
  · intro given
    have against : v.P.Quotes u.P (inv f).obj w z 1 := by
      apply quotes.cancel_comp
      rw [IsIso.inv_hom_id,mul_one]
      exact .identity _ _
    have x := given.pull_quotes (F := inv f) against
    rwa [mul_one, h.inv_pull] at x
  · intro given
    have x := given.pull_quotes (F := f) quotes
    rwa [mul_one] at x

lemma Invoice.swap {χ M d}
    (bill : Invoice col z w)
    (passport : u.Passport v (A.route B) 1 f)
    (bench : v.P.Bench d) (nominal : v.P.Nominal (polar col B))
    (h : IsCharge (C := v.C.triCat) χ) :
    u.Funds z M (f.pull χ) ↔ v.Funds w M χ := by
  have dif : v.P.Quiet (w - A.route B z) := by
    rw [← rc_add_ic (w - _), map_sub re, bill.re_eq, sub_self, map_zero, zero_add]
    exact .ic_of_silent (nominal (by rw [map_sub, map_sub, bill.im_eq, sub_self]))
  apply swap_funds _ h
  let hz := A.cone.tube_subset_ctube bill.from_mem
  exact ((dif.redeems bench (passport.safe.maps_closed hz) bill.to_mem).quotes.mp
    (passport.quotes hz))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
