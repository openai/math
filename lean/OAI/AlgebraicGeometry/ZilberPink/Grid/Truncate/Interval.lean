module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Truncate.Endpoints
import OAI.AlgebraicGeometry.ZilberPink.Grid.Transfer.Absolute
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.BarycentricAverages
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ShiftBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Stem, the step reference at zero.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Clip
open OAI.NumberTheory.Transcendence.PeriodBounds

open StateSpace LimitStates Filter Topology Tuning
open scoped Alphabet
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandStepComparison.holds

def lamp (e : Engine) : P e := SweepEstimates.lantern e.arena .unit
def stem (e : Engine) : R e := leftFin (lamp e)
def stripe (e : Engine) (i : Bool) : R e := leftFin (beacon e i)

theorem lamp_close : ∃ b, ∀ e, (lamp e).Close b 1 := by
  obtain ⟨b,g⟩ := SweepEstimates.lantern_close .unit
  exact ⟨b,fun _ => g⟩

theorem lampOK (e) : OK (lamp e) := by
  obtain ⟨b,g⟩ := lamp_close
  exact ⟨(g e).localized,SweepEstimates.lantern_maxwell⟩

theorem stemOK (e) : OK (stem e) := leftOK _ (lampOK e)

theorem stem_close : ∃ b, ∀ e, (stem e).Close b 1 := by
  obtain ⟨a,g⟩ := lamp_close
  obtain ⟨b,h⟩ := slice_rate (ι := Unit × Bool) Therm.unit.width a
  exact ⟨b,fun e => close_rebase wh.symm (h le_rfl half (g e)).2.1⟩

private theorem prox (t : Therm) (a : Bond) : ∃ c : ℕ, ∀ (e : Engine) (x : ComplexState e.arena t Unit),
    x.Close a 1 → ∀ K, dist (x.restrict K) (K.step e.arena t 0) ≤ c := by
  obtain ⟨b,h⟩ := StateSpace.tail_bounds (ι := Unit × Bool) t.width a
  obtain ⟨c,hc⟩ := exists_nat_ge b
  refine ⟨c,fun e x hx K => (CuspComparison.dist_step ..).trans (le_trans ?_ hc)⟩
  obtain ⟨l,r⟩ := close_tails_zero hx
  exact (h le_rfl).2 l r

theorem lamp_step : ∃ c : ℕ, ∀ e K, dist ((lamp e).restrict K) (K.step e.arena .unit 0) ≤ c := by
  obtain ⟨b,h⟩ := lamp_close
  obtain ⟨c,p⟩ := prox .unit b
  exact ⟨c,fun e => p e _ (h e)⟩

theorem stem_step : ∃ c : ℕ, ∀ e K, dist ((stem e).restrict K) (K.step e.arena ScaleCap 0) ≤ c := by
  obtain ⟨b,h⟩ := stem_close
  obtain ⟨c,p⟩ := prox ScaleCap b
  exact ⟨c,fun e => p e _ (h e)⟩

theorem beaconOK (e i) : OK (beacon e i) := by
  obtain ⟨_,h⟩ := beacon_close
  exact ⟨(h e i).localized,beacon_maxwell e i⟩

theorem stripeOK (e i) : OK (stripe e i) := leftOK _ (beaconOK ..)

theorem stripe_false (e) : stripe e false = (stripe e true).conj :=
  left_conj _

private def cost (e : Engine) (K : DigitBand (Unit × Bool)) :=
  max ((stem e).D (stripe e true)).toReal
  (max ((stem e).D (stem e).conj).toReal
   (max |(stem e).length|
     |e.arena.length ((stem e).restrict K) - e.arena.length (K.step e.arena ScaleCap 0)|))

private theorem cost_bound :
    ∃ c : ℕ, ∀ s : Engine × DigitBand (Unit × Bool), cost s.1 s.2 ≤ c := by
  refine absolute_upper fun s g w => ?_
  let e n := (s n).1
  let K n := (s n).2
  let B : Batch ℕ := ⟨g,fun n => (e n).arena⟩
  let : B.VanishingBatch := {
    flare := fun n => inferInstanceAs (e n).arena.FlagInterpolation
    fold := fun n => inferInstanceAs (e n).arena.Fold
    weight := w
  }
  have good {t} (x : ComplexBandFamily B t Unit) (p : ∀ n, OK (x n)) : x.Good :=
    ⟨.of_forall fun n => (p n).1,.of_forall fun n => (p n).2⟩
  have step {t a} (x : ComplexBandFamily B t Unit) (h : x.Good) (p : ∀ n, (x n).Close a 1) : x.obj.StepAt 0 :=
    ⟨x,a,h.shows,.of_forall fun n => by
      obtain ⟨l,u⟩ := close_tails_zero (p n)
      exact ⟨l,u⟩⟩
  let k : ComplexBandFamily B ScaleCap Unit := fun n => stem (e n)
  have hk := good k (fun _ => stemOK _)
  obtain ⟨a,ck⟩ := stem_close
  have sk := step k hk (fun _ => ck _)
  unfold cost
  rw [g.eval_max,g.eval_max,g.eval_max]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · let x : ComplexBandFamily B .unit Unit := fun n => lamp (e n)
    let y : ComplexBandFamily B .unit Unit := fun n => beacon (e n) true
    have hx := good x (fun _ => lampOK _)
    have hy := good y (fun _ => beaconOK ..)
    obtain ⟨_,cx⟩ := lamp_close
    obtain ⟨b,cy⟩ := Theta.activation_close
    have xs := step x hx (fun _ => cx _)
    have ys : y.obj.HasTail .high 0 := ⟨y,b,hy.shows,.of_forall fun _ => (cy _).2⟩
    have le := xs.le_high ys (.of_forall fun _ => le_rfl)
    apply le_of_eq_of_le (((hx.shows.sliceHigh half).rebase wh).D ((hy.shows.sliceHigh half).rebase wh))
    apply le_of_eq
    rw [← FullBand.le_iff,← FullBand.full_le_full,FullBand.full_rebase _ wh,FullBand.full_rebase _ wh,
      FullBand.full_sliceHigh,FullBand.full_sliceHigh]
    exact Obj.shift_mono (sup_le_sup (FullBand.full_le_full.mpr le) le_rfl) le_rfl
  · let z : ComplexBandFamily B ScaleCap Unit := fun n => (k n).conj
    have hz := good z (fun n => ⟨(stemOK (e n)).1.conj, Maxwell.conj (stemOK (e n)).2⟩)
    obtain ⟨b,hb⟩ := StateSpace.conj_close (I := Unit) ScaleCap.width a
    have sz := step z hz (fun n => hb le_rfl (ck (e n)))
    exact le_of_eq ((hk.shows.D hz.shows).trans (FullBand.le_iff.mp (sk.uniq sz).le))
  · rw [g.eval_abs]
    change |k.length| ≤ 0
    simp [hk.shows.length,sk.length]
  · rw [g.eval_abs,g.eval_sub]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr
      ((hk.shows.restrict K).length_eq.trans (sk.restrict_length K))))

theorem foundational : ∃ c : ℕ, ∀ (e : Engine),
    ((stem e).D (stripe e true)).toReal ≤ c ∧
    ((stem e).D (stem e).conj).toReal ≤ c ∧
    |(stem e).length| ≤ c ∧
    ∀ K, |e.arena.length ((stem e).restrict K) - e.arena.length (K.step e.arena ScaleCap 0)| ≤ c := by
  obtain ⟨c,h⟩ := cost_bound
  simp only [cost,max_le_iff] at h
  refine ⟨c,fun e => ?_⟩
  obtain ⟨x,y,z,_⟩ := h (e,radial 0)
  exact ⟨x,y,z,fun K => (h (e,K)).2.2.2⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.Clip
