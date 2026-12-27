module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Helm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Retreat

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Availability of the gauge

At the marked end (y), leg increase is free: this uses
the division theorem. Hence rise in the Tide cutoff at y is free;
the returning test gives liftability on every section at the requested
cutoff pair. We conclude an inverse with the indicated price.
-/

variable {C : Context} {W : WX C}

namespace Voyage.In
variable {v : Voyage W} (i : v.In)
    {N : W.α → ℝ} (nn : ∀ j, 0 ≤ N j)
    {a b c : Tide W.b.u}

include i nn

lemma free_leg (small : ExpLin W.b.u N)
    (l : b ≤ c) {w} (hw : W.Valid w) :
    UnitCut ((sea W N w).slot v.rim) (v.leg v.y l) := by
  let cash : Amount W.b.u := ⟨⟨_,((ExpLin.const _ C.divideRate).mul c.lin.exp).mul small⟩,
    fun j => mul_nonneg
      (mul_nonneg (zero_le_one.trans C.one_le_divideRate) (exp_nonneg _)) (nn j)⟩
  have k := WX.retreat v.light v.y b.lin c.lin l (v.band l).cut (fun _ => rfl)
    nn (sunpin cash) (fun _ => le_rfl)
  have e : v.root = v.y := i
  have u : UnitCut ((sky W w).slot v.rim) (pinCut v.y (sunpin cash)) :=
    e ▸ v.unit hw (white_sunpin _)
  exact (unit_sea N u).of_slides (k.slot ⟨w,v.rim⟩ hw)

lemma free_rise (small : ExpLin W.b.u N) (l : b ≤ c) :
    IsIso (dusk N (v.rise v.y b c v.rim)) :=
  wraps_up (v.wraps_dusk v.y l N) (i.free_leg nn small l (v.okY c))

lemma inverse {z} (h : (schedule C).Covers a N z) (b) :
    ∃ f : Oar N (v.X a) (v.Y b) v.rim (pinCut v.x z).val,
      f.InvertedBy (Sat.ofNat (i.helm N a b)) :=
  Liftable.invert
    (W.pm_shMist N (v.pm_source a)).toIsSheaf
    (W.pm_shMist N (v.flip.pm_target a)).toIsSheaf
    (W.pm_shMist N (v.pm_target b)).toIsSheaf
    (i.mono N a b)
    (i.raised nn h (fun _ => i.free_rise nn (h.expLin a.lin nn)))

end Voyage.In

section
variable {T A : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {X Y : Deck T A} {ps qs : List (Cut T)}

lemma pay_inverted {f : X.slot ps ⟶ Y.slot ps} {g : Y.slot qs ⟶ X.slot qs}
    {e : Press ps qs} (l : skim e f ≫ g = 𝟙 _) (r : g ≫ skim e f = 𝟙 _) (p) :
    (dip e (Sat.ofNat f)).InvertedBy (pay p g) := by
  change (dip e (pay 0 f)).InvertedBy _
  rw [dip_pay]
  exact ⟨add_nonneg (0 : Cut T).property p.property,
    by rw [pay_comp,l,pay_id], by rw [pay_comp,r,pay_id]⟩

end

namespace Coast
variable (c : Coast W)

lemma direction : c.voyage.In := rfl

abbrev helm (N) : c.Coming N :=
  Sat.ofNat (c.direction.helm N c.cutoff 0)

lemma prescription (N) ⦃p⦄ (h : Beacon c.q p) :
    (dip .more (c.helm N)).InvertedBy (c.signal N p) := by
  rw [c.pay_signal h]
  exact pay_inverted (c.direction.right N (c.good h))
    (c.direction.left N (c.good h)) _

lemma gauge {N} (nn : ∀ i, 0 ≤ N i) {z} (h : (schedule C).Covers c.q N z) :
    Nonempty (c.Gauge N z) :=
  let ⟨f,k⟩ := c.direction.inverse nn (a:=c.cutoff) h 0
  ⟨⟨f,c.helm N,k,c.prescription N⟩⟩

end Coast

@[expose] public section

lemma offers (C : Context) : ∃ t, Offers C t :=
  ⟨schedule C,fun _ c _ nn _ => c.gauge nn⟩

noncomputable def tariff (C : Context) : Tariff := (offers C).choose

lemma tariff_offers (C : Context) : Offers C (tariff C) := (offers C).choose_spec

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
