module

public import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Degree.Power
import OAI.NumberTheory.Transcendence.Arith.Place.Value

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice.Rig
open Cone

variable {A X S B : Type} [Field A] [Field B] {ι : S → Type}
variable (R : Rig A X ι)

lemma absorb_tap [Finite X] (L : PriceModel) :
    Body.view L R.tap + Body.tap L 0 id = Body.view L R.tap := by
  rw [Body.tap, ← Body.view_sup, sup_eq_left.mpr R.tap_zero.copy_le]

variable [∀ s, Fintype (ι s)]

lemma av_signal_lt (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S)
    {c : ℝ} (hc : 0 < c) (hz : ∀ i, p.av (z s i) < c) (x : X) :
    p.av (R.signal e z s x) < c := by
  refine Finset.sum_induction _ (fun y => p.av y < c)
    (fun _ _ h k => (p.ultra ..).trans_lt (max_lt h k)) (by rwa [map_zero]) ?_
  intro i _
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (p.av.nonneg _) ?_) (hz i)
  exact OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral p.ultra
    ((R.integral s i x).map e.toIntAlgHom)

variable [Finite X]

def leg (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (f : ℕ → ℝ) :
    Leg p.lab X :=
  Leg.series p.lab (R.signal e z s) f

variable [Fintype S]
variable (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (f : S → ℕ → ℝ)

def body : Body p.lab X :=
  Body.view p.lab R.tap + ∑ s, (R.leg p e z s (f s)).atSite (up (R.top s))

lemma sep_body : (R.body p e z f).Sep :=
  (Body.sep_view R.separates).add_right _

def charge : ℝ := (R.body p e z f).cost R.env

/-- The price without penalties. -/
def cost : ℝ := R.charge p e z 0

lemma cost_eq_power (h : ∀ s x, p.av (R.signal e z s x) ≤ 1) :
    R.cost p e z =
      (Body.view p.lab R.tap +
        ∑ s, (Leg.power p.lab (R.signal e z s)).atSite (up (R.top s))).cost R.env := by
  simp only [cost, charge, body, leg, Pi.zero_apply,
    Leg.series_zero_pen (L := p.lab) (h _)]

end OAI.NumberTheory.Beal.PowerPrice.Rig
