module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scales
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Cutoff
import OAI.AlgebraicGeometry.ZilberPink.Grid.Transfer.Absolute
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Two-fins trick for clip/digit activity.
Length sum lemma adapted from PeriodBounds CuspComparison/Striker.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Clip
open OAI.NumberTheory.Transcendence.PeriodBounds

open StateSpace Rig LimitStates Filter Topology
open scoped Alphabet

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandStepComparison.holds

abbrev P (e : Engine) := ComplexState e.arena .unit Unit
abbrev R (e : Engine) := ComplexState e.arena ScaleCap Unit
def OK {A : Arena} {t : Therm} (x : ComplexState A t Unit) := x.Localized ∧ x.Maxwell

def half : Therm.unit.Span := ⟨1/2, by constructor <;> norm_num [Therm.unit]⟩

variable {e : Engine}
def leftFin (x : P e) : R e := (x.sliceHigh half).rebase ScaleCap
def rightFin (x : P e) : R e := (x.sliceLow half).rebase ScaleCap

lemma wh : ScaleCap.width = (Therm.unit.top half).width := by
  norm_num [Therm.width,ScaleCap,Therm.top,Therm.unit,half]

lemma wl : ScaleCap.width = (Therm.unit.bottom half).width := by
  norm_num [Therm.width,ScaleCap,Therm.bottom,Therm.unit,half]

lemma leftOK (x : P e) (h : OK x) : OK (leftFin x) :=
  ⟨localized_rebase wh.symm (localized_sliceHigh _ h.1),Maxwell.rebase (Maxwell.sliceHigh h.2 _) wh.symm⟩

lemma rightOK (x : P e) (h : OK x) : OK (rightFin x) :=
  ⟨localized_rebase wl.symm (localized_sliceLow _ h.1),Maxwell.rebase (Maxwell.sliceLow h.2 _) wl.symm⟩

lemma left_act (x : P e) {g : Matrix (Unit × Bool) (Unit × Bool) ℝ}
    (hg : g.det ≠ 0) : leftFin (x.act g) = (leftFin x).act g := by
  rw [leftFin,sliceHigh_act _ hg,rebase_act wh.symm hg]
  rfl

lemma left_conj (x : P e) : leftFin x.conj = (leftFin x).conj :=
  left_act x (conjMatrix_det_ne _)

private structure Inputs where
  e : Engine
  x : P e
  y : P e
  hx : OK x
  hy : OK y
  K : DigitBand (Unit × Bool)

private def cost (s : Inputs) :=
  max ((s.x.sliceLow half).length + (s.x.sliceHigh half).length - s.x.length)
  (max (((leftFin s.x).D (clip s.y)).toReal - (s.x.Ds (1/4) s.y).toReal)
   (max (((clip s.y).D (rightFin s.x)).toReal - (s.y.Ds (1/4) s.x).toReal)
    (Arena.D (s.x.restrict s.K) ((s.x.sliceHigh half).restrict s.K))))

private theorem cost_bound : ∃ c : ℕ, ∀ i, cost i ≤ c := by
  refine absolute_upper fun s g w => ?_
  let B : Batch ℕ := ⟨g,fun n => (s n).e.arena⟩
  let : B.VanishingBatch := {
    flare := fun n => inferInstanceAs (s n).e.arena.FlagInterpolation
    fold := fun n => inferInstanceAs (s n).e.arena.Fold
    weight := w
  }
  let x : ComplexBandFamily B .unit Unit := fun n => (s n).x
  let y : ComplexBandFamily B .unit Unit := fun n => (s n).y
  let K := fun n => (s n).K
  have hx : x.Good := ⟨.of_forall fun n => (s n).hx.1,.of_forall fun n => (s n).hx.2⟩
  have hy : y.Good := ⟨.of_forall fun n => (s n).hy.1,.of_forall fun n => (s n).hy.2⟩
  have lo := hx.shows.sliceLow half
  have hi := hx.shows.sliceHigh half
  have cup := (hy.shows.sliceHigh Rig.lower).sliceLow higher
  unfold cost
  rw [g.eval_max,g.eval_max,g.eval_max]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · rw [g.eval_sub,g.eval_add,sub_nonpos]
    apply le_of_eq
    change (x.sliceLow half).length + (x.sliceHigh half).length = x.length
    rw [lo.length,hi.length,hx.shows.length]
    obtain ⟨m,step,_⟩ := FullBand.exists_stepAt (B := B) (t := .unit) (I := Unit × Bool) 0
    have sum :
        ((x.obj.sliceLow half).length - (m.sliceLow half).length) +
        ((x.obj.sliceHigh half).length - (m.sliceHigh half).length) =
        x.obj.length - m.length := by
      rw [← B.below_eq, map_add, ← FullBand.full_length_sub, ← FullBand.full_length_sub,
        ← FullBand.full_length_sub, FullBand.full_sliceLow, FullBand.full_sliceLow,
        FullBand.full_sliceHigh, FullBand.full_sliceHigh, sub_add_sub_comm,
        Obj.valuation, Obj.valuation, add_sub_add_right_eq_sub]
    simpa [(step.sliceLow half).length,(step.sliceHigh half).length,step.length] using sum
  · rw [g.eval_sub,sub_nonpos]
    apply le_of_eq_of_le ((hi.rebase wh).D cup)
    apply le_of_le_of_eq _ (hx.shows.Dshift hy.shows (by norm_num : (0:ℝ) ≤ 1/4)).symm
    rw [← B.below_le]
    apply le_of_eq_of_le (FullBand.full_D _ _).symm
    apply le_of_le_of_eq _ (FullBand.full_Dshift x.obj y.obj (by norm_num : (0 : ℝ) ≤ 1/4))
    have top := (((x.obj.sliceHigh half).rebase ScaleCap).full_band).upper
    erw [FullBand.full_sliceLow, Obj.D_inf_right_of_le top, FullBand.full_sliceHigh,
      FullBand.full_rebase _ wh, FullBand.full_sliceHigh, Obj.shift_sup, Obj.shift_anchor]
    norm_num only [half,Rig.lower,ScaleCap,Therm.top]
    exact Obj.D_sup_right ..
  · rw [g.eval_sub,sub_nonpos]
    apply le_of_eq_of_le (cup.D (lo.rebase wl))
    apply le_of_le_of_eq _ (hy.shows.Dshift hx.shows (by norm_num : (0:ℝ) ≤ 1/4)).symm
    rw [← B.below_le]
    apply le_of_eq_of_le (FullBand.full_D _ _).symm
    apply le_of_le_of_eq _ (FullBand.full_Dshift y.obj x.obj (by norm_num : (0 : ℝ) ≤ 1/4))
    rw [Obj.D_shift_bounce]
    have bot := (((x.obj.sliceLow half).rebase ScaleCap).full_band).lower
    rw [FullBand.full_sliceLow,FullBand.full_sliceHigh]
    -- clip_low first
    rw [show (y.obj.full ⊔ Obj.anchor _ _ Rig.lower.val) ⊓ Obj.anchor _ _ higher.val =
      (y.obj.full ⊓ Obj.anchor _ _ higher.val) ⊔ Obj.anchor _ _ Rig.lower.val from
        Obj.clip_alt (by norm_num [Rig.lower,higher]) _]
    erw [Obj.D_sup_left_of_le bot,FullBand.full_rebase _ wl,FullBand.full_sliceLow,Obj.shift_inf,Obj.shift_anchor]
    norm_num only [half,higher,ScaleCap,Therm.bottom,Therm.unit]
    exact Obj.D_inf_right ..
  · apply le_of_eq_of_le ((hx.shows.restrict K).D_eq (hi.restrict K))
    apply le_of_eq
    rw [← Obj.le_def, ← Obj.deeper_le_deeper default, ← FullBand.window_fullIn, ← FullBand.window_fullIn]
    apply Obj.window_mono (B.deepIn_radial default K)
    rw [FullBand.fullIn_sliceHigh]
    exact le_sup_left

theorem sandwich : ∃ c : ℕ, ∀ (e : Engine) (x y : P e), OK x → OK y →
    (rightFin x).length + (leftFin x).length ≤ x.length + c ∧
    ((leftFin x).D (clip y)).toReal ≤ (x.Ds (1/4) y).toReal + c ∧
    ((clip y).D (rightFin x)).toReal ≤ (y.Ds (1/4) x).toReal + c := by
  obtain ⟨c,p⟩ := cost_bound
  refine ⟨c,fun e x y hx hy => ?_⟩
  have g := p ⟨e,x,y,hx,hy,radial 0⟩
  simp only [cost,max_le_iff,sub_le_iff_le_add'] at g
  rw [leftFin,rightFin,length_rebase wl.symm,length_rebase wh.symm]
  exact ⟨g.1,g.2.1,g.2.2.1⟩

theorem halfbound : ∃ c : ℕ, ∀ (e : Engine) (x : P e), OK x → ∀ (K : DigitBand (Unit × Bool)),
    Arena.D (x.restrict K) ((x.sliceHigh half).restrict K) ≤ c := by
  obtain ⟨c,p⟩ := cost_bound
  refine ⟨c,fun e x hx K => ?_⟩
  have g := p ⟨e,x,x,hx,hx,K⟩
  simp only [cost,max_le_iff] at g
  exact g.2.2.2

end OAI.AlgebraicGeometry.ZilberPink.Grid.Clip
