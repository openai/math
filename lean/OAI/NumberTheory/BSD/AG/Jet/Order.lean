module

public import OAI.NumberTheory.BSD.AG.Jet.Map
public import OAI.NumberTheory.BSD.AG.Jet.Unary
public import OAI.NumberTheory.BSD.AG.Curve.Degree
public import OAI.NumberTheory.BSD.AG.Unary.CurveDefs

import OAI.NumberTheory.BSD.C04.B.Complete.Roots

/-!
# Comparing analytic order and geometric jets

Both orders detect ordinary vanishing by their first steps. To propagate,
start with a section f vanishing at P and divide geometrically by the
point section ζ. The quotient h need not live in a theta power, so use
auxiliaries a,b nonvanishing at P, giving

    f * (a * b) = (ζ * a) * (h * b)

in which each parenthesized expression is a section on a theta power.
Thus analytic order(f) is analytic order(h*b) plus analytic order(ζ*a).
A test f with analytic order one shows analytic order(ζ*a)=1;
then we induct on vanishing depth.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG

section
open RankCircuits RankCircuits.EC ShaFiniteness

variable {E : Geo} {m n : ℕ} {P : Pt} {f g : Pt → ℂ}

private theorem trace_order_mul {d e : ℤ} {z w : Z} {u v : Z → ℂ}
    (hu : E.T.Sec d z u) (hv : E.T.Sec e w v) (x : Z) :
    analyticOrderAt (E.T.trace (d+e) (z+w) (u*v) x) 0 =
    analyticOrderAt (E.T.trace d z u x) 0 + analyticOrderAt (E.T.trace e w v x) 0 := by
  rw [← analyticOrderAt_mul (hu.hol x).ana (hv.hol x).ana]
  exact congrArg (analyticOrderAt · 0) (E.T.trace_mul d e z w u v x)

private theorem raised (hf : f ∈ Sects E 1 m) :
    E.T.Sec m 0 (raiseS E 1 m f) := by
  simpa using mem_Sects.mp hf

public theorem unaryOrder_mul (hf : f ∈ Sects E 1 m) (hg : g ∈ Sects E 1 n) (P : Pt) :
    unaryOrder E (m+n) P (f*g) = unaryOrder E m P f + unaryOrder E n P g := by
  unfold unaryOrder
  rw [raiseS_mul, Nat.cast_add]
  simpa only [add_zero] using trace_order_mul (raised hf) (raised hg) P.up

end

namespace Jet
open Curve
open RankCircuits RankCircuits.EC ShaFiniteness

variable {E : Geo}

private def order (P : Pt) (n : ℕ) (s : Val (Curve.over E (Spec ℂ))) : ℕ∞ :=
  unaryOrder E n P (toSF E ℂ s)

variable [ToSFAPI] {m n : ℕ} {s t : Val (Curve.over E (Spec ℂ))}

private theorem order_zero (P : Pt) (hs : (n • θOver E (Spec ℂ)).Section s) :
    order P n s = 0 ↔ s (atPt (ofPt E P)) ≠ 0 :=
  unaryOrder_eq_zero (ToSFAPI.sect_spec hs)

private theorem order_mul (P : Pt)
    (hs : (m • θOver E (Spec ℂ)).Section s)
    (ht : (n • θOver E (Spec ℂ)).Section t) :
    order P (m+n) (s*t) = order P m s + order P n t := by
  unfold order
  rw [map_mul, unaryOrder_mul (ToSFAPI.sect_spec hs) (ToSFAPI.sect_spec ht)]

variable [CoordAPI] [DivisorAPI] [RRAPI]

private theorem recurrence (E : Geo) (P : Pt) :
    ∃ q : ℕ∞, q ≠ 0 ∧
      ∀ (n : ℕ) (s : Val (Curve.over E (Spec ℂ))),
        (n • θOver E (Spec ℂ)).Section s → s (atPt (ofPt E P)) = 0 →
        ∃ t, ((n+1) • θOver E (Spec ℂ)).Section t ∧
          order P n s = q + order P (n+1) t ∧
          ∀ k, Vanishes (ofPt E P) (k+1) s ↔ Vanishes (ofPt E P) k t := by
  let p := ofPt E P
  let L := θOver E (Spec ℂ)
  let D := pointLine (test p)
  have hz : D.Section (zeta p) :=
    (DivisorAPI.point (good_spec E ℂ) (test p)).isSection
  have hz0 : zeta p (atPt p) = 0 := by
    simp only [zeta_apply, fst_atPt, snd_atPt]
    rw [test_id, sub_self]
    simp
  have ha : 2 ≤ degree ((3:ℕ) • L - D) := by
    simp [L,D]
  have hb : 2 ≤ degree (D + L) := by
    simp [L,D]
  obtain ⟨a,ha,hau⟩ := RRAPI.generate ha (atPt p)
  obtain ⟨b,hb,hbu⟩ := RRAPI.generate hb (atPt p)
  have hr : ((3:ℕ) • L).Section (zeta p * a) := by
    simpa only [add_sub_cancel] using hz.mul ha
  refine ⟨order P 3 (zeta p * a), ?_, ?_⟩
  · rw [ne_eq, order_zero P hr, not_not, Val.mul_apply, hz0, zero_mul]
  have aux (m : ℕ) (u) (hu : (m • L - D).Section u) :
      ((m+1) • L).Section (u*b) := by
    simpa only [← add_assoc, sub_add_cancel, succ_nsmul] using hu.mul hb
  have ord0 : order P (3+1) (a*b) = 0 :=
    (order_zero P (aux 3 _ ha)).mpr (hau.mul hbu).ne_zero
  intro n s hs hs0
  obtain ⟨u,hu,e⟩ := divide_atPt p hs hs0
  change s = zeta p * u at e
  have ht := aux n _ hu
  refine ⟨_, ht, ?_, fun k => ?_⟩
  · have h := order_mul P hs (aux 3 _ ha)
    rw [ord0, add_zero] at h
    rw [← h, e, mul_mul_mul_comm, show n+(3+1) = 3+(n+1) by omega]
    exact order_mul P hr ht
  · rw [e, vanishes_zeta_mul, mul_comm]
    exact (vanishes_mul_iff hb hbu).symm

public theorem vanishes_iff_le_unaryOrder (hs : (n • θOver E (Spec ℂ)).Section s)
    (P : Pt) (k : ℕ) :
    Vanishes (ofPt E P) k s ↔ k ≤ unaryOrder E n P (toSF E ℂ s) := by
  change _ ↔ _ ≤ order P n s
  obtain ⟨q,hq,step⟩ := recurrence E P
  have hq1 : q = 1 := by
    obtain ⟨f,hf⟩ := exists_unaryOrder E P (le_refl (1+2))
    obtain ⟨r,hr,e⟩ := ToSFAPI.complex f.property
    have H : order P 3 r = 1 := by
      unfold order
      rw [e, hf, Nat.cast_one]
    have h0 : r (atPt (ofPt E P)) = 0 := not_not.mp fun hn =>
      one_ne_zero (H.symm.trans ((order_zero P hr).mpr hn))
    obtain ⟨t,_,h,_⟩ := step 3 r hr h0
    exact le_antisymm (H ▸ h.symm ▸ le_self_add) (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq))
  induction k generalizing n s with
  | zero => simp
  | succ k ih =>
    by_cases h0 : s (atPt (ofPt E P)) = 0
    · obtain ⟨t,ht,h,hv⟩ := step n s hs h0
      rw [hv, h, hq1, Nat.cast_succ, add_comm 1, ENat.add_le_add_iff_right (by simp)]
      exact ih ht
    · have hv : ¬ Vanishes (ofPt E P) (k+1) s := fun h =>
        h0 ((vanishes_one hs).mp (h.mono (by omega)))
      simp [hv, (order_zero P hs).mpr h0]

/-- Version over a local ring embedding into ℂ. -/
public theorem vanishes_iff_le_unaryOrder_map {R : LR}
    [Smooth E R] [Algebra R ℂ] (hinj : Function.Injective (algebraMap R ℂ))
    {s : Val (Curve.over E (Spec R))} (hs : (n • θOver E (Spec R)).Section s)
    {p : Curve E R} {P : Pt}
    (hp : (Curve E).map (algebraMap R ℂ) p = ofPt E P) (k : ℕ) :
    Vanishes p k s ↔ k ≤ unaryOrder E n P (toSF E R s) := by
  rw [← vanishes_baseMap_injective (S := LR.of ℂ) hs hinj, hp]
  apply vanishes_iff_le_unaryOrder
  have ht := hs.pull (baseMap E (algebraMap R ℂ))
  rw [Line.nsmul_pull] at ht
  exact ht

end Jet
end OAI.NumberTheory.BSD.AG
