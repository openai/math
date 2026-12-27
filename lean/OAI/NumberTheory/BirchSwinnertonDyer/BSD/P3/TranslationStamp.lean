module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary

/-!
# Jump in normalized coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open CategoryTheory Limits MeasureTheory Filter Set
open SharedCat SharedCat.QSlot P2 Common.Hodge

variable {p : Nat.Primes}

namespace Phase

def readRep (q : Phase p) : Qbar →+* Cp p :=
  (algebraMap (PadicAlgCl p) (Cp p)).comp
    ((ratPlace p).prolong.toRingHom.comp q.rep.g⁻¹.toRingHom)


theorem readRep_apply (q : Phase p) (x : Qbar) :
    q.readRep x = algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong (q.rep.g⁻¹ x)) := rfl

theorem norm_readRep (q : Phase p) (x : Qbar) :
    ‖q.readRep x‖ = q.place.val.abs x := by
  rw [readRep_apply, norm_algebraMap']
  simpa only [of_rep] using! (place_abs (p := p) q.rep x).symm

theorem measurableSet_readRep (x : Qbar) (s : Set (Cp p)) :
    MeasurableSet {q : Phase p | q.readRep x ∈ s} := by
  let v : Qbar → Cp p := fun a => algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong a)
  have h : IsOpen {g : GQ | v (g x) ∈ s} := (PhasePlace.isLocallyConstant_apply x) (v ⁻¹' s)
  exact h.measurableSet.preimage ((TimeType.continuous_g.measurable.comp measurable_rep).inv)

end Phase


variable {R R' : Type*} [Ring R] [Ring R']

namespace Marker.Ops

structure StampPhase (O : Ops Qbar R) (t : AInf p →+* R)
    (E : Events (Phase p) R) (n : ℕ) (d : Duration p) : Prop where
  killed : (p : R)^n = 0
  depth (a : TiltInt p) (s : Set (Phase p))
      (h : ∀ᵐ q, q ∈ s → ↑(d q / q.delta) ≤ Tilt.v a.val) :
    t (AInf.teich a) * E s = 0
  jump {u : Ori} {I J} {a : Qbar} {s : Set (Phase p)}
      {j : ℤ} {r : ℝ} {b z : TiltInt p}
      (ha : PInt p a) (hb : ∀ᵐ q, q ∈ s → q.readRep a = (TiltInt.sharp b : Cp p))
      (hz : TiltInt.sharp z = p)
      (hi : I ≤ u.span) (hj : J ≤ u.span)
      (h : ∀ᵐ q, q ∈ s → Leap n (d q / Phase.period p) I J r (Phase.wave p j q.time)) :
    O.Jump u a I J r (t ((AInf.phi ^ j) (AInf.teich b))) (t (jumpFactor n j z) * E s)


namespace StampPhase

variable {O : Ops Qbar R} {t : AInf p →+* R} {E : Events (Phase p) R} {n : ℕ} {d : Duration p}

theorem map (H : O.StampPhase t E n d) (φ : R →+* R') :
    (O.map φ).StampPhase (φ.comp t) (E.map φ) n d where
  killed := by simpa using congrArg φ H.killed
  depth a s h := by simp [← map_mul, H.depth a s h]
  jump ha hb hz hi hj h := by
    simpa only [RingHom.comp_apply, Events.map_apply, map_mul]
      using (H.jump ha hb hz hi hj h).map φ

theorem mono (H : O.StampPhase t E n d) {d' : Duration p} (hd : d ≤ d') :
    O.StampPhase t E n d' where
  killed := H.killed
  depth a s h := H.depth a s (by
    filter_upwards [Duration.le_iff.mp hd, h] with q hq h' hs
    exact le_trans (WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_right hq q.delta_pos.le)) (h' hs))
  jump ha hb hz hi hj h := H.jump ha hb hz hi hj (by
    filter_upwards [Duration.le_iff.mp hd, h] with q hq h' hs
    exact { h' hs with
      depth := (div_le_div_of_nonneg_right hq (Phase.period_pos p).le).trans (h' hs).depth })


end StampPhase
end Marker.Ops

open scoped Cut

/-- Duration cut of a constant valuation window. -/
def Duration.window (p : Nat.Primes) (d : NNReal) : Cut (Duration p) :=
  ⟨Duration.const p (d * Phase.period p), _root_.map_nonneg _
    (mul_nonneg d.coe_nonneg (Phase.period_pos p).le)⟩

variable {I J : Type} {S C : Type*} [Category* C] [Preadditive C] [HasCokernels C]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {n : ℕ} {X : Twist I (RefinedPole p) S ⥤ C}

theorem durationPin_window (p : Nat.Primes) (i : I) (d : NNReal) :
    durationPin (S := S) i (Duration.window p d) = window p i d := by
  apply Subtype.ext
  rw [coe_durationPin, coe_window, Pole.window_eq]
  exact congrArg _ (RefinedPole.ordinary_uniform p _).symm

theorem expPin_le_window (p : Nat.Primes) (i : I) (d : NNReal) :
    expPin (S := S) p i d ≤ window p i d := by
  rw [← durationPin_window, expPin_le_durationPin]
  exact Duration.exponent_le_const d.coe_nonneg


theorem live_expPin_iff {i : I} {qs} :
    Live X [expPin p i 1] qs ↔ Live X [window p i 1] qs := by
  constructor
  · intro h
    exact Live.single ((h _ List.mem_cons_self).mono (expPin_le_window ..))
  · intro h
    obtain ⟨k,hk⟩ := h _ List.mem_cons_self
    apply live_expPin X i (Duration.window p k)
    simpa [durationPin_window, ← map_nsmul] using hk

namespace PhaseActions

/-- Compatibility of the two normalizations. -/
structure Fits (A : PhaseActions p n X)
    (W : (i : I) → WindowActions p (TowerEnd X [window p i 1])) : Prop where
  stamp (i : I) (qs) (l : Live X [expPin p i 1] qs) (d : Cut (Duration p))
      (h : Killed (QSlot X qs) (durationPin i d)) :
    ((W i).marker.map (TowerEnd.slot qs (live_expPin_iff.mp l))).StampPhase
      ((TowerEnd.slot qs l).comp (A.scalar i))
      ((A.event i).map (TowerEnd.slot qs l)) n d.val
  act_comm (i j : I) (b k) : (A.act i b).Comm ((W j).eval k)
  joint_comm {J : Type} [Finite J] (a : J ↪ I) (j : I) (s k) : (A.joint a s).Comm ((W j).eval k)
  time (i : I) (B) (hB : MeasurableSet B) :
    A.event i (Phase.time ⁻¹' B) = TowerEnd.restrict (fun _ => live_expPin_iff.mp) ((W i).time B)
  place (i : I) (s : TopologicalSpace.Clopens (PhasePlace p)) :
    A.event i (Phase.place ⁻¹' s) = TowerEnd.restrict (fun _ => live_expPin_iff.mp) ((W i).place s)

end PhaseActions
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
