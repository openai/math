module

public import OAI.NumberTheory.BSD.C02.Fixed.Plate
public import OAI.NumberTheory.BSD.C02.Contact.Monotone
public import OAI.NumberTheory.BSD.C02.Compare.Basecoat
public import OAI.NumberTheory.BSD.C02.Mark.Voucher
public import OAI.NumberTheory.BSD.C02.Fixed.Unimod
import OAI.NumberTheory.HeckeWeil.T.Score.Reindex

/-!
# Parked contractions and ordinary volume

At a sample tuned to the rational backdrop, take an integral unimodular tensor
and treat *all* legs as ordinary. Show its ordinary volume can be read from the
**wide** price (an input to the finite contact estimates).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.T Filter Topology
open ExtendedRiemannHypothesis (View)
variable {D : Catalog Arena2}

theorem Rack.Same.view {R : Rack D} {h : ℝ} (hs : R.Same h) :
    R.format.view = View.atom (vert h) R := by
  ext s x y
  rw [← Format.rel, Rack.format_rel, View.rel_atom]
  simp only [hs]
  exact ⟨fun e he => R.get_injective (funext fun i => e i he),
    fun e i he => congrArg (fun z => R.get z i) (e he)⟩

namespace Park

variable (P : Basecoat) {R : Rack D} (z : Park R)

/-- All-ordinary format. -/
private abbrev allFmt := z.fmt * R.format

private def imageQ (i : z.allFmt) : ℚ :=
  z.comb.toCT.coef (i.1.1, i.2) i.1.2

private theorem view_map (h : ℝ) (hs : R.Same h) :
    z.allFmt.view.map liftWide =
      ((View.atom (hub z.H) z.row).prod (View.atom 0 z.comb.col)).prod
        (View.atom (cloud 1 (wvert h)) R) := by
  change (((View.atom (wall z.H) z.row).prod
    (View.atom 0 z.comb.col)).prod R.format.view).map liftWide = _
  rw [hs.view]
  change (((View.atom (wall z.H) z.row).prod
    (View.atom 0 z.comb.col)).prod (View.atom (vert h) R)).map liftWide = _
  rw [View.map_prod, View.map_prod, View.map_atom, View.map_atom, View.map_atom,
    liftWide_wall, liftWide_zero, liftWide_vert]
  rfl

private theorem view_gen (h : ℝ) :
    (z.comb.toCT.gen (wvert h)).place 1 (hub z.H) =
      (View.atom (hub z.H) z.row).prod ((View.atom 0 z.comb.col).prod
        (View.atom (cloud 1 (wvert h)) R)) := by
  change (View.atom (hub z.H) z.row).prod
    (((View.atom 0 z.comb.col).prod (View.atom (wvert h) R)).map (cloud 1)) = _
  have h0 : cloud 1 0 = 0 := by simp [cloud]
  rw [View.map_prod, View.map_atom, View.map_atom, h0]

private theorem price (h : ℝ) (hs : R.Same h) :
    P.base.score z.allFmt.view z.allFmt.score z.imageQ =
    P.wide.hubPrice 1 (z.comb.toCT.gen (wvert h)) z.H := by
  rw [P.agree, z.view_map h hs, Price.hubPrice, z.view_gen]
  refine Price.sc_iso _ (Equiv.prodAssoc z.row z.comb.col R) ?_ ?_ (fun _ => rfl)
  · exact fun _ _ _ => and_assoc
  · intro i
    change 0 + z.comb.score i.1.2 + 0 = z.comb.score i.1.2
    rw [zero_add, add_zero]

universe u

private theorem cashTile {I : Type u} {K : Type} [Field K] [CharZero K]
    (C : Canvas I K) (i : I) :
    C.cashAt (z.tile I K) i = C.score i z.allFmt (fun t => (z.imageQ t : K)) := by
  apply congrArg (C.score i z.allFmt)
  funext t
  change (z.comb.mat _ _ : K) = (((z.comb.mat _ _ : ℤ) : ℚ) : K)
  rw [Rat.cast_intCast]

theorem orig_hubPrice (h : ℝ) (hs : R.Same h)
    {I : Type u} {K : Type} [Field K] [CharZero K]
    (C : Canvas I K) (hc : C.Tuned P.base) :
    (C.orig D).val (z.tile I K) =
      WithBot.map (Cost.real C.U) (P.wide.hubPrice 1 (z.comb.toCT.gen (wvert h)) z.H) := by
  change Cost.mkB C.U (C.cashAt (z.tile I K)) = _
  rw [funext (z.cashTile C), hc, z.price P h hs]

end Park

open Contact

private theorem coe_unbotD {x : WithBot ℝ} (h : x ≠ ⊥) :
    (↑(x.unbotD 0) : WithBot ℝ) = x := by
  lift x to ℝ using h
  rfl

theorem CT.orig_park [VolumeLimitAPI] [HubAPI]
    (P : Basecoat) (R : Rack D) (h : ℝ) (hs : R.Same h)
    {A : Slot} (x : CT A R.slot) (y : Comb ℤ (A*R.slot))
    (h₁ : x ≤ y.toCT) (h₂ : y.toCT ≤ x) :
    ∃ F : ℝ → ℝ, Tendsto F atTop (𝓝 (x.volume (wvert h) P.wide)) ∧
      ∀ {H : ℝ} (hH : 0 < H) {I : Type 1} {K : Type} [Field K] [CharZero K]
        (C : Canvas I K), C.Tuned P.base →
        let z : Park R := ⟨A,H,hH,y⟩
        (C.orig D).val (z.tile I K) = ↑(Cost.real C.U (z.rent + F H)) := by
  refine ⟨_, VolumeLimitAPI.hubPrice_limit x.toCard x.full _ _, ?_⟩
  intro H hH I K fld ch C hc z
  have e : P.wide.hubPrice 1 (z.comb.toCT.gen (wvert h)) z.H =
      P.wide.hubPrice 1 (x.gen (wvert h)) H := le_antisymm
      (HubAPI.mono (show y.toCT.toCard ≤ x.toCard from h₂) _ _ H)
      (HubAPI.mono (show x.toCard ≤ y.toCT.toCard from h₁) _ _ H)
  have hr : z.rent = H * Real.log (Fintype.card A) := rfl
  rw [hr, add_sub_cancel, z.orig_hubPrice P h hs C hc, e]
  rw [← WithBot.map_coe, coe_unbotD (VolumeLimitAPI.hubPrice_ne_bot x.toCard x.full _ _ H)]

end OAI.NumberTheory.BSD.C02
