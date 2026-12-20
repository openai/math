module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Pitch
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Realizer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

open Drift

abbrev Bars := HFin (QN 825)

/-- Signal code. -/
@[internal] def Pass : Obj := Bars ×ᵢ Fret

instance : HFinite Pass := by standardize; infer_instance

/-- Signal time. -/
@[internal] def bar (p : Pass) : ℕˢ :=
  ★[e := endTime](min p.1.val e)

/-- Signal shift in log(width²). -/
@[internal] def freq (p : Pass) : ℝˢ :=
  ★[a := U^960, x := toneHz (isnd (show Bars ×ᵢ Fret from p))](
    max (-a) (min a x))

theorem bar_bound (p : Pass) : bar p ≤ endTime := by standardize; exact min_le_right ..

@[scoped trop_trigger freq] theorem freq_bound (p : Pass) : |freq p| ≤ U^960 := by
  have nn : 0 ≤ U^960 := by trop
  standardize with nn; cash

theorem buyable {t : ℕˢ} (a : t ≤ endTime) {x : ℝˢ}
    (l : Locked x) (b : |x| ≤ U^960) :
    ∃ p, bar p = t ∧ freq p = x := by
  have n : t < QN 825 := by
    have e : Qbits 820 < QN 825 := by
      exact_mod_cast (show (Qbits 820:ℝˢ) < QN 825 by trop)
    exact (a.trans tick_rounds_bound).trans_lt e
  obtain ⟨i,e⟩ := l.fret (by trop)
  standardize with a n b e
  refine ⟨(⟨t,n⟩,i), min_eq_left a,?_⟩
  rw [e]; cash

instance : Nonempty Pass := by
  obtain ⟨p,_⟩ := buyable le_rfl Locked.zero (by trop)
  exact ⟨p⟩

/-- Encode (`buy_val`: works for times through `endTime` and mesh shifts within `U^960`). -/
@[internal] def buy (t : ℕˢ) (x : ℝˢ) : Pass :=
  ★[b := opack bar, f := opack freq, n := (inferInstance : Nonempty Pass)](
    letI := n; Classical.epsilon (fun p => b p=t ∧ f p=x))

theorem buy_val {t : ℕˢ} (a : t ≤ endTime) {x : ℝˢ}
    (l : Locked x) (b : |x| ≤ U^960) :
    bar (buy t x) = t ∧ freq (buy t x) = x := by
  have h := buyable a l b
  standardize with h
  exact Classical.epsilon_spec h

theorem card_pass : (hcard Pass : ℝˢ) = (QN 825:ℝˢ) * QN 805 := by
  standardize; simp

@[brief] theorem terse_pass : ∀ p : Pass, Terse p :=
  terse_card (by brief) (by trop [card_pass])

@[scoped brief] theorem terse_end : Terse endTime := terse_small_nat (by
  have : (endTime:ℝˢ) ≤ Qbits 820 := by exact_mod_cast tick_rounds_bound
  trop)

/-- A signal code on each lead wire. -/
abbrev Line : Obj := Marker ⟶ᵢ Pass

@[brief] theorem terse_line : ∀ x : Line, Terse x := by
  refine terse_info (by brief) ?_
  have : info Pass ≤ hcard Pass := by standardize; exact Real.log_le_self (by positivity)
  rw [Line,info_array]; trop [mark_volume,card_pass,info_nonneg Pass]
