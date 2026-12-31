module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastNullAPISlotsDemod

/-!
# Slot fields through demodulation

This file gives the interface combining the slot forecasts with
the frame calculus. We obtain a simple rule: to read a filtered
field from an ordinary slot,

* use the coefficients of the wave part,
* apply the appropriate matrix (principal symbol at the ray label).

This lets us demodulate pairs including at neighboring bands, in
a common frame. Also, the input coefficients are nearly TT on
their spatial labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra RM Years Action Front
open scoped Matrix Real

/-- Raw wave coefficients, each sign's coefficients in the
corresponding component, with zero in the other. -/
def rawMail [Period] [RakePt] (p R tc : ℝ) (v : Wave) : Mail p R tc WaveIx :=
  fun t s j i => if i.1 = s then (rake p R tc).coeff v t (j,i) else 0

variable {I : Type}

namespace Turn

/-- Amplitudes for the filtered slot field. -/
def send [Period] [RakePt] [StagePt] [KitSym] (w : Turn) (p R tc : ℝ)
    (a : FSym RawIx I) (x : RunField) : Mail p R tc I :=
  carry (w.waveSym a) (rawMail p R tc (wavePart x))

end Turn

variable [Request] [Design] [Scene] [RakeData] [Stage] [KitSym] [Kit]

class ExposeAPI : Prop where
  demod {I : Type} [Fintype I] {x : Hy RunField} (hx : Modest x)
    {p q R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ)
    (near : Ev (q ∈ Set.Icc (p / 8) (8 * p)))
    {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)} (sel : Selector q O a) (w : Turn) :
    Demod p R tc (√p) (O (w.field x)) (w.send p R tc a x)

  demod_predict {I : Type} [Fintype I] {x : Hy RunField} (hx : Modest x)
    {p q R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ)
    (near : Ev (q ∈ Set.Icc (p / 8) (8 * p)))
    {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)} (sel : Selector q O a)
    {w : Turn} {g : Hy RawField} {A : Hy (COp WaveIx I)} {B : Hy (COp RawIx I)}
    (hp : Predict q x g w O a A B) :
    Demod p R tc (√p) (A (wavePart x)) (w.send p R tc a x)

  tt_err {x : Hy RunField} (hx : Modest x) {p R tc t : Hy ℝ} (h : RakeScale p R)
    (ht : Ev (t ∈ dWide R tc)) (s : Sense) :
    let b : HMail p R tc WaveIx := rawMail p R tc (wavePart x)
    √(∑ j, ‖singleTT s ((rake p R tc).freq t s j) *ᵥ b t s j - b t s j‖ ^ 2)
      ≲[faint] 1 / √(p * R)

namespace Modest
export ExposeAPI (demod demod_predict tt_err)
end Modest

omit [Kit] in
theorem Selector.send_onBand [Fintype I]
    {q : Hy ℝ} {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)} (sel : Selector q O a)
    (w : Turn) (p R tc : Hy ℝ) (x : Hy RunField) :
    Ev ((w.send p R tc a x).OnBand q) := by
  filter_upwards [sel.support] with _ h
  intro t _ s j hne
  apply h ((rake p R tc).site t s j)
  intro ha
  apply hne
  rw [Turn.send, carry, Turn.waveSym]
  cases w <;> simp [Turn.baseSym, ha]

omit [Kit] [KitSym] in
theorem Demod.snap_expanded [DemodAPI] [Fintype I] {p R tc A : Hy ℝ}
    {x : Hy (CField I)} {b : HMail p R tc I} (hx : Demod p R tc A x b)
    {J : Type} [Fintype J] {q r C : Hy ℝ} {O : Hy (COp I J)} {a : Hy (FSym I J)}
    (h : Snap .cyl faint C q r 128 1 O (expand q a))
    (hC : Ev (0 ≤ C)) (hq : Ev (1 ≤ q)) (hr : Ev (1 ≤ r)) (hrq : r ≲[faint] q)
    (hpq : p ≲[faint] q) :
    Demod p R tc ((1 + r * R) * C * A) (O x) (carry a b) := by
  apply (hx.snap h hC hq hr hrq hpq).congr (.of_forall rfl)
  filter_upwards [hq] with _ hq'
  simp only [expand, smul_inv_smul₀ (zero_lt_one.trans_le hq').ne']
  exact fun _ _ => rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
