module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.PassCover
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The cost of divergence transit in the annulus

For prepaid badges on the annular short chords
(ADS `dann`, coverage; transit in `breact`).
Path velocities have price far better than the annual stipend.
Low-order derivatives of the nominal metric cost only this stipend
by secular drift; so even high powers of the burden are affordable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

open Silo.Warden
open Pass

class Burden [Request] [Design] [Forecast] [Block] : Prop where
  bound [Zoom] {s h V raw g w} (hc : Slip.Cut s) (hf : Foundation s h V raw)
    (ht : Taut w h V g) (he : ∀ v x, Healthy (g v x))
    {u : K4} (hu : Price (s.dialPrices.W / 3) u)
    (z : Cover.Z) :
    Cart.size u * Cover.burden (Function.uncurry g) z ^ 10 ≤ K.real 1

section
variable [Zoom] [ArcTheory] {f : Cloth K}

open EE.Spot

private theorem first {x} (hf : HolAt f x) (i) : dm f x i = difZ f x (Pi.single i 1) := by
  ext a b
  have h : HolAt (fun y j k => f y j k) x := hf
  exact (((h.hasDifZ (Pi.single i 1)).apply a).apply b).difZ

private theorem second (hf : ∀ y, HolAt f y) (x i j) :
    ddm f x i j = difZ (fun y => difZ f y (Pi.single j 1)) x (Pi.single i 1) := by
  unfold ddm
  simp only [first (hf _)]
  exact first ((hf x).holAt_difZ_const _) i

end

variable [Request] [Design] [Forecast] [Block]

omit [Block] in
private theorem margin [Zoom] {a : Slip} (hc : a.Cut) :
    20 * stipend a < a.dialPrices.W / 3 := by
  have h : stipend a ≤ a.x / (a.oldPage.v 245 : ℝ)^90 :=
    div_le_div_of_nonneg_left (by eprice [hc.rate, hc.old_pos]) (by eprice [])
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hc.page.le _)) _)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 20)).trans_lt ?_
  unfold Slip.dialPrices Dial.fees
  dsimp only
  split <;> eprice [hc.rate, hc.old_pos]

theorem makeBurden [DriftTheory] [ArcTheory] [GenericTheory] : Burden where
  bound {_} {s h V raw g w} hc hf ht he {u} hu z := by
    rcases z with ⟨v,x⟩
    have hol (y) : HolAt (g v) y :=
      ⟨_, (ht.width.hol (v,y)).comp (f := fun z => (v,z)) (.pair (.const _) .id)
        (by rw [disc_prod]; exact fun _ hy => ⟨mem_disc_self, hy⟩)⟩
    have e := (ht.jet hf.err_price hf.stipend_pos.le hf.venue
      (fun y => (hf.healthy y).price) (n := 1) (by decide) v x)
    have ee := (ht.jet hf.err_price hf.stipend_pos.le hf.venue
      (fun y => (hf.healthy y).price) (n := 2) (by decide) v x)
    have p (i : Fin 4) : Price 0 (Pi.single i 1 : K4) := by
      intro j
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    have span : -2 * stipend s ≤ 0 := by linarith only [hf.stipend_pos]
    have charge : Price (-2 * stipend s) (Cover.burden (Function.uncurry g) (v,x)) := by
      refine ((((Price.one.mono span).add (Cart.price_size.mpr ((he v x).price.mono span))).add
        (Cart.price_size.mpr ((he v x).inv_price.mono span))).add (Cart.price_size.mpr ?_)).add
        (Cart.price_size.mpr ?_)
      · change Price _ (EE.Spot.dm (g v) x)
        intro i
        rw [first (hol x)]
        have a := e (fun _ => Pi.single i 1) (fun _ => p i)
        simp only [iterZ_succ, iterZ_zero, Nat.cast_one] at a
        exact a.mono (by linarith only [hf.stipend_pos])
      · change Price _ (EE.Spot.ddm (g v) x)
        intro i j
        rw [second hol]
        have a := ee ![Pi.single i 1, Pi.single j 1]
          (by intro k; fin_cases k; exact p i; exact p j)
        simp only [iterZ_succ, iterZ_zero, Nat.cast_ofNat] at a
        exact a
    have b := (Cart.price_size.mpr hu).mul (charge.pow 10)
    rw [map_one]
    have a := b.high (show (0 : ℝ) < _ by linarith only [margin hc])
    simpa only [abs_one] using
      (le_abs_self _).trans (a.abs_lt ExactPrice.one.low).le

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeBurden

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
