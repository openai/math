module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendOrderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLanding
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkSeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix

/-! # Printing beam contact geometry

The seat predicts print momenta and pairings;
this file is shared between Far.1 and Incident.EdgeAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo

set_option autoImplicit false

open scoped Dominance Est EvRW

open Fifth Topology Filter
open scoped Accelerate EstAuto

/-! Some common helpers first: unit frames (invertible with bounds),
and pairing stability. -/

structure IsFrame (S : Scale) {n : ℕ} (P : ℋ (Mat n)) : Prop where
  bd : S.Bd 0 P
  det : S.Lo 0 P.det

namespace IsFrame
open scoped BdRewrite

variable {n : ℕ} {P Q : ℋ (Mat n)} {S : Scale}

lemma ne (h : IsFrame S P) : Ev (P.det ≠ 0) := by dominance only [h.det]
lemma inv (h : IsFrame S P) : S.Bd 0 P.inv := h.bd.mat_inv₀ h.det

lemma near (h : IsFrame S P) (e : ¬ S.Lo 0 (Q - P)) : IsFrame S Q := by
  have b : S.Bd 0 Q := by dominance only [h.bd, e]
  obtain ⟨_, r, b'⟩ := Scale.not_lo_iff.mp e
  exact ⟨b, by dominance only [b.det_sub h.bd b', r, h.det]⟩

lemma near_inv (h : IsFrame S P) (e : ¬ S.Lo 0 (Q - P)) : ¬ S.Lo 0 (Q.inv - P.inv) := by
  have g := h.near e
  obtain ⟨_, r, b'⟩ := Scale.not_lo_iff.mp e
  dominance only [g.inv.mat_inv_sub h.inv g.ne h.ne b', r]

lemma ofAdm {P : ℋ (Mat (n + 1))} (h : S.g.Adm P) : IsFrame S P :=
  ⟨by dominance only [h.bd], Scale.Bd.det_lo (by dominance only [h.inv])
    (h.temporal.mono fun hp => hp.lorentz.det)⟩

lemma unpull {R : ℋ (Mat n)} (h : IsFrame S Q)
    (e : Ev (P.pull R = Q)) (hb : S.Bd 0 R) (hi : S.Bd 0 R.inv) :
    IsFrame S R ∧ IsFrame S P := by
  have d : S.Lo 0 (P.det * R.det ^ 2) := by
    simpa only [Mat.det_pull] using show S.Lo 0 (P.pull R).det from by evrw [e]; exact h.det
  have n : Ev (R.det ≠ 0) := by dominance only [d]
  refine ⟨⟨hb, hi.det_lo n⟩, ?_, by dominance only [d, hb.det₀]⟩
  have g : Ev (Q.pull R.inv = P) := by
    filter_upwards [e, n] with i he hn
    rw [← he, Mat.pull_inv_cancel _ hn]
  evrw [← g]
  unfold Mat.pull
  est [h.bd]

lemma one : IsFrame S (Mat.one n) :=
  ⟨by dominance, by simp only [Mat.det_one]; dominance⟩

lemma pairing {u v u' v' : ℋ (X n)}
    (h : IsFrame S P) (e : ¬ S.Lo 0 (Q - P))
    (a : S.Bd 0 u) (b : S.Bd 0 v) (c : ¬ S.Lo 0 (u' - u)) (d : ¬ S.Lo 0 (v' - v)) :
    S.Lo 0 (Q.inv.bil u' v') ↔ S.Lo 0 (P.inv.bil u v) := by
  have err : ¬ S.Lo 0 (Q.inv.bil u' v' - P.inv.bil u v) := by
    have r : S.Bd 0 (P.inv.mv v) := by est [h.inv]
    open scoped ActualSize in
      bdrew [h.near_inv e, c, d] only [a, b, c, h.inv, (h.near e).inv, r]
    simp only [sub_self]
    dominance only
  constructor <;> intro l <;> dominance only [l, err]

end IsFrame

variable [Epoch]

/-! Tilt scale is slower than K. Nominal stationary beam seat differential has
an ordinary bounded right inverse; two Lo readings along the print axis use
across-address and eikonal transversality respectively. -/

lemma rise : Scale.Lift tiltScale K := Scale.Lift.of_bd (fast_bd _)

lemma tiny {E : Type} [SeminormedAddCommGroup E] {x : ℋ E}
    (hx : ¬ K.Lo 0 x) : ¬ tiltScale.Lo 0 x :=
  mt rise.lo hx

def pressG : ℋ (Bool → Mat 4) := fun late => stationI (printAxis late)

/-- Momentum of a printing beam as designed in the nominal metric. -/
def nib : ℋ (Port → Bool → X 4) :=
  fun p late => Ray.cov (pressG late) 0 (inkOrder p)

structure Impression (p : ℋ Port) (late : ℋ Bool) : Prop where
  row : Ev (seatJac p late 2 = nib p late)
  size : tiltScale.Bd 0 (seatJac p late)
  onto : ∃ A : ℋ (Mat 4 3), tiltScale.Bd 0 A ∧ Ev ((seatJac p late).mm A = Mat.one 3)
  reads : tiltScale.Lo 0 ((seatJac p late).mm (jac station.orbit.phi (vertex late)) 0 0)
  cross : tiltScale.Lo 0 ((seatJac p late).mm (jac station.orbit.phi (vertex late)) 2 0)

/-- Common print geometry. -/
class Ink : Prop extends Photo, Landings, InkOrders where
  ink {p : ℋ Port} {late : ℋ Bool} : Ev (board.Prints p late) → Impression p late

omit [Epoch] in
lemma dot_time (v : X 4) : v ⬝ᵥ X.cons 1 0 = v 0 := by simp [X.dot_tail]

omit [Epoch] in
lemma ink_ready : Usually Ink := by
  filter_upwards [probeGeometry, landings, inkOrders,
    ink_seated, ink_norm, ink_good] with e _ _ _ ⟨c, ch, cs⟩ ⟨D, Dh⟩ ⟨C, Cp, Cs⟩
  refine ⟨fun {p late} hp => ?_⟩
  simp only [Ev.forall_iff, Ev.imp_iff, Ev.and_iff, Ev.exists_iff] at Dh cs
  obtain ⟨hb, A, ha, eq⟩ := Dh p late hp
  obtain ⟨-, row, reads⟩ := cs p late hp
  refine ⟨row, by dominance only [hb], ⟨A, by dominance only [ha], eq⟩, ?_, ?_⟩
  · unfold vertex
    dominance only [reads, ch]
  · have z : Ev (C⁻¹ * inkMin ≤
        |((seatJac p late).mm (jac station.orbit.phi (vertex late))) 2 0|) := by
      filter_upwards [row, hp, Cs, InkOrders.specs.range] with i h hi hc hr
      obtain ⟨hok, hmin, -⟩ := hr p ⟨late, hi⟩
      refine le_trans (mul_le_mul_of_nonneg_left hmin (by positivity)) ?_
      apply le_trans _ (neg_le_abs _)
      rw [le_neg, ← dot_time ((seatJac p late).mm _ 2)]
      have he := (hc.flight late hok).cross
      rw [← h] at he
      change ((seatJac p late).mm _).mv _ 2 ≤ _
      rwa [Mat.mm_mv]
    dominance only [z, Cp, inkMin_pos]

variable [Ink]
  {late : ℋ Bool} {p q : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)}

lemma pull_print (late : ℋ Bool) (i : ℋ ℤ) (x : ℋ (X 4)) :
    Ev ((ER.tensor g0 (fromPrint late i x)).pull (printJacobian late x) = print0 late x) := by
  filter_upwards [Photo.data] with _ h
  rw [← h.jac_from late i]
  exact congrFun (h.pull late i) x

lemma pixel (late : ℋ Bool) (hx : H.Bd (-0.8) x) : ClearPixel (print0 late) x :=
  (Photo.axis late x (by est)).1

lemma printAdm (S : Scale) (late : ℋ Bool) (hx : H.Bd (-0.8) x) : S.g.Adm (print0 late x) :=
  ⟨(pixel late hx).temporal.mono fun h => h.eventually_temporal.self_of_nhds,
    by dominance only [(pixel late hx).size]⟩

lemma lens_frame (late : ℋ Bool) (hx : H.Bd (-0.8) x) :
    IsFrame tiltScale (printJacobian late x) ∧
    IsFrame tiltScale (ER.tensor g0 (fromPrint late 0 x)) :=
  (IsFrame.ofAdm (printAdm _ late hx)).unpull (pull_print late 0 x)
    (by dominance only [(Photo.jac_reg late x).2.1])
    (by dominance +defeq only [(Photo.jac_reg late x).2.2])

lemma paper_metric (hx : H.Bd (-0.8) (x - fromPrint late i 0)) :
    ¬ K.Lo 0 (ER.tensor g0 x - pressG late) := Landings.metric _ _ _ hx

lemma press_frame (late : ℋ Bool) : IsFrame tiltScale (pressG late) := by
  apply (lens_frame late (.zero)).2.near
  apply tiny
  have h := paper_metric (late := late) (i := 0) (x := fromPrint late 0 0)
    (by simp only [sub_self]; exact .zero)
  intro g; apply h
  simpa using g.neg

lemma nib_bd (hp : Ev (board.Prints p late)) : tiltScale.Bd 0 (nib p late) := by
  evrw [← (Ink.ink hp).row]
  est [(Ink.ink hp).size]

lemma ink_cov (hp : Ev (board.Prints p late)) (hx : H.Bd (-0.8) (x - fromPrint late i 0)) :
    ¬ K.Lo 0 ((duct p i).cov x - nib p late) := by
  evrw [← (Ink.ink hp).row]
  exact (Landings.good i hp).cov hx

lemma ink_cross (hp : Ev (board.Prints p late)) (hq : Ev (board.Prints q late))
    (hne : Ev (p ≠ q)) (hx : H.Bd (-0.8) (x - fromPrint late i 0)) :
    tiltScale.Lo 0 ((ER.tensor g0 x).inv.bil ((duct p i).cov x) ((duct q i).cov x)) := by
  rw [(press_frame late).pairing (tiny (paper_metric hx)) (nib_bd hp) (nib_bd hq)
    (tiny (ink_cov hp hx)) (tiny (ink_cov hq hx))]
  exact InkOrders.specs.angle _ _ _ (hp.and (hq.and hne))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo
