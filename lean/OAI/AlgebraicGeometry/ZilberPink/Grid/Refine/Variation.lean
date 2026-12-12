module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.LocalBand
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Threshold
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

def radius := PairedDisks.joint_construction.choose
def changeFee := PairedDisks.smith.choose

@[implicit_reducible] def Plays [M : World] [Arith M] {e : ★ Engine} (x y : ShortPad e) :=
  x.Viable ∧ y.Viable ∧ Beat x y ∧ Beat y x ∧ (couple x y).Viable

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed.holds

open PairedDisks

theorem peal : ∀ᵂ M, ∀ {e : ★ Engine}, Huge (engineK e) →
    ∀ {x y z w : ShortPad e}, Plays x y → Plays z w →
      x.X y ≤ threshold → w.Y z ≤ threshold → ∀ K : Band,
        ∃ u v a b p, ∃ L : Band, ∃ h, Tuned radius x y 0 u ∧ Tuned radius z w 1 v ∧
          L.lo = K.lo - p ∧ L.hi = K.hi + p ∧ digitCost p ≤ 4 * r e ∧
          (u b).rd (picture x y h) ≤ radius ∧
          (v b).rd (picture z w h) ≤ radius ∧
          2 * wage K u v ≤ cost K (u a) (v a) + cost K (u b) (v b) + 1 ∧
          cost K (picture x y h) (picture z w h) ≤
            cost L (couple x y) (couple z w) + changeFee := by
  eventually M =>
  intro e g
  have r := ((Limited.natCast radius).lt g).le
  have n := ((Limited.natCast rate).lt g.sqrt).le
  transfer [r,n]
  simp only [Nat.cast_ofNat]
  rintro x y z w ⟨xv,yv,h,_,b⟩ ⟨zv,wv,k,j,c⟩ plus minus K

  have g : 0 < e.k := zero_lt_one.trans_le e.fuel.k_one
  have le : Real.exp (rate * e.k) ≤ velocity e := by
    rw [velocity,Real.exp_le_exp, show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.rpow_add g,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right n g.le
  obtain ⟨u,v,l,m,q⟩ := joint_construction.choose_spec e r x y z w ⟨xv.2,yv.2,_,h⟩ ⟨wv.2,zv.2,_,j⟩
    plus minus (Vec.MoreSpeed.atA.orbitMono h le) (Vec.MoreSpeed.atA.orbitMono k le)
  obtain ⟨s,t,p,a,low,gauss,f,d,bill⟩ := q K
  refine ⟨u,v,s,t,p,K.widen p,a,l,m,rfl,rfl,?_,f,d,bill,smith.choose_spec e _ _ K p a b c gauss⟩
  simpa [Real.log_pow] using Real.log_le_log (by positivity) low

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
