module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.WKB -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Through -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Peel and entry tests: basic API

This file contains the elementary properties (no propagation). The
only geometric input here is the inclusion Wpunct20 ⊆ work20; we take
it as hypothesis where needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Sat.Tactic VDom
open Fourth.WTest

/-! ## Clearance -/

section Halo
open scoped VPrice

variable {s t : ℋ (Set (X 4))} {x y : ℋ (X 4)}

theorem HaloFree.mono (h : HaloFree s x) (h' : Ev (t ⊆ s)) : HaloFree t x := /-impl-/ by
  obtain ⟨δ, hd, lo, away⟩ := h
  exact ⟨δ, hd, lo, (away.and h').mono fun h y hy => h.1 y (h.2 hy)⟩

theorem HaloFree.lo (h : HaloFree s x) (h' : Ev (y ∈ s)) : K.Lo 0 (dist x y) := /-impl-/ by
  obtain ⟨δ, hd, lo, away⟩ := h
  have le := (away.and h').mono fun h => h.1 _ h.2
  vdom [lo, hd, le]

theorem haloFree_iff :
    HaloFree s x ↔ ∀ y : ℋ (X 4), Ev (y ∈ s) → K.Lo 0 (dist x y) := /-impl-/ by
  refine ⟨fun h _ => h.lo, fun h => ?_⟩
  simp only [HaloFree, ← and_assoc]
  refine Fourth.Bad.Room.spill (fun δ => Ev (avoids s δ x)) (by sati) ?_
  intro δ _ tiny
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  vdom [h y hy, Fourth.Bad.Tiny.iff.mp tiny]

theorem HaloFree.move (h : HaloFree s x) (h' : ¬ K.Lo 0 (dist x y)) : HaloFree s y := /-impl-/ by
  refine haloFree_iff.mpr fun z hz => ?_
  vdom [h.lo hz, h']

variable [Epoch]

theorem Clear.axis (h : Clear x) : AxisClear x := /-impl-/
  HaloFree.mono h (.all Or.inl)

theorem Clear.rulings (h : Clear x) :
    HaloFree (rulingSet Region.interior.rulings) x := /-impl-/
  HaloFree.mono h (.all Or.inr)

theorem clear_iff :
    Clear x ↔ AxisClear x ∧ HaloFree (rulingSet Region.interior.rulings) x := /-impl-/ by
  refine ⟨fun h => ⟨h.axis, h.rulings⟩, fun h => haloFree_iff.mpr fun z hz => ?_⟩
  rcases Ev.or_iff.mp hz with hz | hz
  · exact HaloFree.lo h.1 hz
  · exact h.2.lo hz

theorem Clear.move (h : Clear x) (h' : ¬ K.Lo 0 (dist x y)) : Clear y := /-impl-/
  HaloFree.move h h'

theorem ClearIn.move (h : ClearIn x) (h' : ¬ K.Lo 0 (dist x y)) : ClearIn y := /-impl-/ by
  obtain ⟨hc, δ, hp, lo, ball⟩ := h
  have gap := Fourth.Bad.Room.div_const ⟨hp, lo⟩ (show (0 : ℝ) < 2 from zero_lt_two)
  refine ⟨hc.move h', δ / 2, gap.1, gap.2, ?_⟩
  have le : Ev (dist y x ≤ δ / 2) := by vdom [gap.1, gap.2, h']
  evt [le, ball]
  exact fun z hz => ball (by vprice only [hz, le])

theorem ClearIn.of_spot (h : ClearIn x) (h' : (spot x).has y) : ClearIn y := /-impl-/ by
  change Ev (y ∈ Metric.closedBall x (K.val ^ (-rate))) at h'
  exact h.move (by vdom [h', ampRate_pos])

end Halo

variable [Epoch]

theorem ClearIn.work {x : ℋ (X 4)} (h : ClearIn x) (hw : W20Inside) : (workV 20).has x := /-impl-/
  (h.mem.and hw).mono fun h => h.2 h.1

theorem ClearIn.spot_sub {x : ℋ (X 4)} (h : ClearIn x) (hw : W20Inside) :
    (spot x).Sub ((workV 20).restrict ClearIn) := /-impl-/
  fun _ hy => ⟨⟨(h.of_spot hy).work hw, h.of_spot hy⟩, .refl⟩

theorem ClearIn.spot_sub_work {x : ℋ (X 4)} (h : ClearIn x) (hw : W20Inside) :
    (spot x).Sub (workV 20) := /-impl-/
  (h.spot_sub hw).trans View.restrict_sub

/-! ## Support -/

section Located

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p q : (ℋ (X 4)) → Prop} {f g : ℋ (X 4 → F)}

theorem Located.mono (h : Located p f)
    (h' : ∀ x : ℋ (X 4), (workV 20).has x → p x → q x) : Located q f := /-impl-/
  View.Null.restrict h fun x hx => ⟨⟨hx.1, mt (h' x hx.1) hx.2⟩, .refl⟩

theorem Located.of_null (h : (workV 20).Null f) : Located p f := /-impl-/
  h.restrict View.restrict_sub

theorem Located.zero : Located p (0 : ℋ (X 4 → F)) := /-impl-/
  View.Null.zero

theorem Located.add (h : Located p f) (h' : Located p g) :
    Located p (fun z => f z + g z) := /-impl-/
  View.Null.add h h'

theorem Located.congr (h : Located p f) (h' : (workV 20).Null (g - f)) :
    Located p g := /-impl-/
  ((h'.restrict View.restrict_sub).add h).congr (.all (sub_add_cancel ..))

theorem Located.neg (h : Located p f) : Located p (fun z => -f z) := /-impl-/
  View.Null.neg h

theorem Located.smul (h : Located p f) {a : ℋ (X 4 → ℝ)} {r : ℝ}
    (h' : (workV 20).Cap r a) : Located p (fun z => a z • f z) := /-impl-/
  View.Null.smul_left h (h'.restrict fun _ hx => ⟨hx.1, .refl⟩)

/-- A common clearance for all derivative orders. -/
theorem Located.uniform {s : ℋ (Set (X 4))} (h : Located (HaloFree s) f) :
    ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Lo 0 δ ∧
      Located (fun x : ℋ (X 4) => Ev (avoids s δ x)) f := /-impl-/ by
  -- Each power-small clearance works. Since location at internal
  -- clearance is countably testable, spill.
  simp only [← and_assoc]
  refine Fourth.Bad.Room.spill (fun δ => Located (fun x => Ev (avoids s δ x)) f)
    (by unfold Located; sati) ?_
  intro δ _ tiny
  refine h.mono fun x _ hx =>
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  vdom [hx.lo hy, Fourth.Bad.Tiny.iff.mp tiny]

end Located

/-! ## Peeled fields and the no-entry hypothesis -/

variable {f g : ℋ (X 4 → ℝ)} {σ : ℋ ℝ} {d : ℝ}

theorem Peeled.of_null (hw : W20Inside) (h : (workV 20).Null f) : Peeled σ f := /-impl-/
  ⟨.of_null h, fun _ hx _ => .ofReal_null (h.restrict (hx.spot_sub_work hw))⟩

theorem Peeled.zero : Peeled σ 0 := /-impl-/
  ⟨.zero, fun _ _ _ => .ofReal_null .zero⟩

theorem Peeled.add (h : Peeled σ f) (h' : Peeled σ g) : Peeled σ (fun z => f z + g z) := /-impl-/ by
  refine ⟨h.loc.add h'.loc, fun x hx hn => ?_⟩
  simpa only [Complex.ofReal_add] using (h.span x hx hn).add (h'.span x hx hn)

theorem Peeled.neg (h : Peeled σ f) : Peeled σ (fun z => -f z) := /-impl-/ by
  refine ⟨h.loc.neg, fun x hx hn => ?_⟩
  simpa only [Complex.ofReal_neg] using (h.span x hx hn).neg

theorem Peeled.congr (h : Peeled σ f) (hw : W20Inside)
    (h' : (workV 20).Null (g - f)) : Peeled σ g := /-impl-/ by
  simpa only [Pi.sub_apply, sub_add_cancel] using (of_null (σ := σ) hw h').add h

theorem Peeled.mul (h : Peeled σ f) (hw : W20Inside)
    (h' : (workV 20).Cap rate g) : Peeled σ (fun z => f z * g z) := /-impl-/ by
  constructor
  · simpa only [smul_eq_mul, mul_comm] using h.loc.smul h'
  · exact fun x hx hn => (h.span x hx hn).ofReal_mul
      (h'.restrict (hx.spot_sub_work hw))

theorem Peeled.glue (hw : W20Inside) (h : ∀ x : ℋ (X 4), (workV 20).has x →
    ∃ g : ℋ (X 4 → ℝ), Peeled σ g ∧
      ((workV 20).restrict (spot x).has).Null (f - g)) :
    Peeled σ f := /-impl-/ by
  constructor
  · intro n b x hx
    obtain ⟨g, hg, err⟩ := h x hx.1
    simpa only [Pi.sub_apply, sub_add_cancel] using!
      (err n b x ⟨hx.1, spot_self _⟩).add (hg.loc n b x hx)
  · intro x hx hn
    obtain ⟨g, hg, err⟩ := h x (hx.work hw)
    have n : (spot x).Null (f - g) :=
      err.restrict fun y hy => ⟨⟨(hx.spot_sub_work hw y hy).1, hy⟩, .refl⟩
    apply (hg.span x hx hn).congr
    simpa only [Pi.sub_apply, Complex.ofReal_sub] using n.complex

theorem NoEntry.of_null (hw : W20Inside) (h : (workV 20).Null f) : NoEntry d f := /-impl-/
  fun _ hx _ _ => .ofReal_null (h.restrict (hx.spot_sub_work hw))

theorem NoEntry.zero : NoEntry d 0 := /-impl-/
  fun _ _ _ _ => .ofReal_null .zero

theorem NoEntry.add (h : NoEntry d f) (h' : NoEntry d g) : NoEntry d (fun z => f z + g z) := /-impl-/ by
  intro x hx φ hp
  simpa only [Complex.ofReal_add] using (h x hx φ hp).add (h' x hx φ hp)

theorem NoEntry.neg (h : NoEntry d f) : NoEntry d (fun z => -f z) := /-impl-/ by
  intro x hx φ hp
  simpa only [Complex.ofReal_neg] using (h x hx φ hp).neg

theorem NoEntry.congr (h : NoEntry d f) (hw : W20Inside)
    (h' : (workV 20).Null (g - f)) : NoEntry d g := /-impl-/ by
  simpa only [Pi.sub_apply, sub_add_cancel] using (of_null (d := d) hw h').add h

theorem NoEntry.mul (h : NoEntry d f) (hw : W20Inside)
    (h' : (workV 20).Cap rate g) : NoEntry d (fun z => f z * g z) := /-impl-/
  fun x hx φ hp => (h x hx φ hp).ofReal_mul (h'.restrict (hx.spot_sub_work hw))

theorem NoEntry.of_cap (hw : W20Inside)
    (hf : ((workV 20).restrict ClearIn).Cap rate f) : NoEntry d f := /-impl-/
  fun _ hx _ hp => hp.1.quiet_amp (hf.restrict (hx.spot_sub hw)).complex

theorem testPose_neg [Cur] (x : X 4) (φ : X 4 → ℝ) :
    testPose x (fun y => -φ y) = testPose x φ := /-impl-/ by
  have e : grad (fun y => -φ y) x = -grad φ x := funext fun i => pd_neg i
  simp only [testPose, e, Mat.mv_neg, Pi.neg_apply, Real.sign_neg, X.tail_neg,
    neg_smul, smul_neg, neg_neg]

theorem PeelWave.neg {x : ℋ (X 4)} (h : PeelWave d x f) :
    PeelWave d x (fun y => -f y) := /-impl-/
  ⟨h.1.neg, by simpa only [testPose_neg] using h.2⟩

theorem EntryWave.neg {x : ℋ (X 4)} (h : EntryWave d x f) :
    EntryWave d x (fun y => -f y) := /-impl-/
  ⟨h.1.neg, by simpa only [testPose_neg] using h.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
