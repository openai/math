module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnWindows
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnBound
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SheetReturns
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SheetBound
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GaussianSubdisks
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.AnalyticGraphHeight

/-!
# Coarse returns via UnitWindow

Use *Arithmetic estimates*'s Gaussian cropping of the parameter disk.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period Nonstandard OAI.NumberTheory.Transcendence PeriodBounds

private theorem price_crop :
    ∀ᵂ M, ∀ {u d : ★ ℝ}, Huge u → Subpower u d → 0 ≤ d →
      Subpower u ☆(ReturnBounds.Crop.price d) := by
  eventually M =>
  intro u d hu hd hd0
  have f := soundLow hu
  have g := f.wide
  have b := (‡(limited_fixed Arith.imaginaryUnitHeightCost)).subpower hu
  have hp := g.add (g.ofNat 4) (g.add (f.mul (g.ofNat 2) hd (by positivity)) (g.ofNat 6))
  convert g.max (f.mul hp (f.mul hp (f.mul hp b (by positivity))
    (by positivity)) (by positivity)) hp using 1
  transfer
  simp only [ReturnBounds.Crop.price, Arith.coordinateHeightBound,Nat.cast_ofNat]

theorem pontoon :
    ∀ᵂ M, UnitWindow →
      ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {A : InternalSystem}, ReadyArea A →
      ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
        ☆(InArea A.X π j r x) → RootPay (.low u) r →
      ∀ {D : ★ (RootModel i.α A.X)} {q : ★ ℝ}, Subpower u q → ☆(Ticket D π j r x q) →
        ∃ C, Subpower u C ∧ 1 ≤ C ∧ ☆(D.Coarse π j r x C) := by
  eventually M =>
  intro beam i hi u hu A ready π j r x zone cost D q hq ticket
  have good := ready.good
  have gl := strongLow hu
  have g := gl.wide
  obtain ⟨z,hz,pz⟩ := ‡pays_area hi gl ready.safe zone cost
  have zone' : ☆(InArea A.X π j r z) := by transfer [zone,hz]; exact zone.repoint hz
  obtain ⟨d,hd,d1,lay⟩ := ‡lay gl hi ready.safe zone' cost pz
  have d0 := zero_le_one.trans d1
  have q1 : 1 ≤ q := by transfer [ticket]; exact ticket.one_le
  have std := ‡StdArity.params hi r
  obtain ⟨H,ρ,hH,-,pos,lim,pack⟩ := beam std
  have n := g.add (g.standard std) g.one
  have money := gl.mul hq (g.add
    (g.add (hH.subpower hu) ((‡(limited_fixed (Real.log 2))).subpower hu))
    (gl.mul n (‡price_crop hu hd d0) (by transfer; positivity))) (by positivity)
  have seats := gl.mul (lim.subpower hu) (gl.pow hq (by positivity) 2) (by positivity)
  refine ⟨_,g.max hd (g.max money seats),le_max_of_le_left d1,?_⟩
  transfer [good,hz,lay,ticket,pos,d0,pack]
  rw [area_eq hz] at lay
  obtain ⟨g,sheet,maps⟩ := lay
  have norm := sheet.norm Root.globe_center
  rw [sheet.center] at norm
  obtain ⟨a,t,ht,gauss,sub⟩ := ReturnBounds.Crop.inside d0
    (show ‖r.param z‖ ≤ _ from (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
      fun k => (norm_le_pi_norm z (r.idx k)).trans norm)
  refine ticket.coarse good sheet maps ht sub pos (gauss.reaches ht pack)
    (le_max_of_le_right (le_max_left ..)) ?_ (le_max_left ..)
  exact (inv_mul_le_iff₀ pos).mp (le_max_of_le_right (le_max_right ..))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
