module

public import OAI.NumberTheory.BSD.C07.Payload.Images
public import OAI.NumberTheory.BSD.C07.Payload.Rates

/-!
# Masked cone lengths

`LengthAPI` for singleton and many-pair cone: length of dual through is
the masked cone rate at fitted widths under the cap. This gives Euler
identities for widths along each paired marker; and first differences
in terms of cone moments for a singleton.
-/

public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
variable (W : Studio κ η Y Z' J) (D : Kit S E G κ)

namespace Studio

open MeasureTheory HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

/-- Masked length of a dual cut. More precisely we use the through
construction, which at a fitted width and on a picture agrees with
restricting the dual cut to the mask. -/
@[expose] def area (s : Set (Z G)) (X : (W.pair D).F.gen.Cut) (Θ : Width) : ℝ :=
  len (toDual ((W.through D s X).eval Θ))

structure RateLaw (s : Set (Z G)) : Prop where
  diag {a c} (hf : (W.pair D).Fit a c) (i j τ) {l e} (hl : W.B.band.upper ≤ l)
      (he : e ≤ (W.pair D).cap a c i j) :
    W.area D s ((W.pair D).diag i j τ l e) ((W.pair D).wt a c) =
      D.law.diagRate W.B s l e i j a c
  cone {a c} (hf : (W.pair D).Fit a c)
      {ι : Type} [Fintype ι] [Nonempty ι] {i : ι → κ} {j : ι → η}
      (hi : Function.Injective i) (hj : Function.Injective j)
      (τ) {l e} (hl : W.B.band.upper ≤ l)
      (he : ∀ t, e ≤ (W.pair D).cap a c (i t) (j t)) :
    W.area D s ((W.pair D).cone i j τ l e) ((W.pair D).wt a c) =
      D.law.coneRate W.B s l e i j a c
  meas : MeasurableSet s

end Studio

class LengthAPI : Prop where
  rates {S : ArithSys} {E : Geo} {G : PhaseGroup}
    {κ η : Type} [Finite κ] [Finite η] {Y Z' J : Scope}
    {W : Studio κ η Y Z' J} {D : Kit S E G κ} {K}
    (hw : W.Valid) (hD : D.Valid K) {s} (hs : MeasurableSet s) :
    W.RateLaw D s

alias Studio.Valid.rates := LengthAPI.rates

namespace Coupled.Fit

variable {E' cv ch} {C : Coupled S E E' cv ch κ η Y Z' J}
variable {a : κ → ℚ} {c : η → ℚ}

theorem exists_incr_y (hf : C.Fit a c) (y : Y) :
    ∃ b : κ → ℚ, C.Fit b c ∧ a ≤ b ∧ AxisStep (C.view.e y) a b ∧
      b (C.view.e y) = a (C.view.e y) + 1 ∧
      C.wt b c = C.wt a c + y.val.sq := by
  classical
  refine ⟨_, hf.update_y y (add_pos (hf.vert.pos (C.view.e y)) zero_lt_one),
    AxisStep.update.le_of_le ?_, .update, Function.update_self .., ?_⟩
  · rw [Function.update_self]
    exact le_add_of_nonneg_right zero_le_one
  rw [wt_update_y, add_sub_cancel_left, Axis.w, one_smul]

theorem exists_incr_z (hf : C.Fit a c) (j : η) :
    ∃ d : η → ℚ, C.Fit a d ∧ c ≤ d ∧ AxisStep j c d ∧
      d j = c j + 1 ∧ C.wt a d = C.wt a c + (C.z j).val.sq := by
  classical
  refine ⟨_, hf.update_z j (add_pos (hf.horiz j) zero_lt_one),
    AxisStep.update.le_of_le ?_, .update, Function.update_self .., ?_⟩
  · rw [Function.update_self]
    exact le_add_of_nonneg_right zero_le_one
  rw [wt_update_z, add_sub_cancel_left, Axis.w, one_smul]

end Coupled.Fit

namespace Studio.RateLaw

open MeasureTheory

variable {W D} {s : Set (Z G)} {a : κ → ℚ} {c : η → ℚ}
variable (r : W.RateLaw D s) (hf : (W.pair D).Fit a c)

include r hf

theorem incr_y (y : Y) (j τ) {l e} (hl : W.B.band.upper ≤ l)
    (he : e ≤ (W.pair D).cap a c (W.view.e y) j) :
    let R := W.area D s ((W.pair D).diag (W.view.e y) j τ l e)
    R ((W.pair D).wt a c + y.val.sq) - R ((W.pair D).wt a c) =
      widthMinor a (W.view.e y) * widthMinor c j *
        ∫ z in s, z.freq ∂(D.law.coneMoment W.B l e) := by
  obtain ⟨b,hb,g,p,q,w⟩ := hf.exists_incr_y y
  rw [← w]
  dsimp only
  rw [r.diag hb _ _ _ hl (he.trans (hf.cap_mono g le_rfl _ _)), r.diag hf _ _ _ hl he]
  exact D.law.diagRate_sub_left W.B l e r.meas (hf.vert.pos _) (hf.horiz j) p q

theorem incr_z (i j τ) {l e} (hl : W.B.band.upper ≤ l)
    (he : e ≤ (W.pair D).cap a c i j) :
    let R := W.area D s ((W.pair D).diag i j τ l e)
    R ((W.pair D).wt a c + (W.z j).val.sq) - R ((W.pair D).wt a c) =
      widthMinor a i * widthMinor c j * (D.law.coneMoment W.B l e).real s := by
  obtain ⟨d,hd,g,p,q,w⟩ := hf.exists_incr_z j
  change _ = _ + (W.z j).val.sq at w
  rw [← w]
  dsimp only
  rw [r.diag hd _ _ _ hl (he.trans (hf.cap_mono le_rfl g _ _)), r.diag hf _ _ _ hl he]
  exact D.law.diagRate_sub_right W.B l e r.meas (hf.vert.pos i) (hf.horiz j) p q

/-- Pairwise Euler identity for masked multi-pair length. -/
theorem cone_euler {ι : Type} [Fintype ι] {i : ι → κ} {j : ι → η}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (τ) {l e} (hl : W.B.band.upper ≤ l)
    (he : ∀ t, e ≤ (W.pair D).cap a c (i t) (j t))
    (k : ι) (y : Y) (hy : W.view.e y = i k) :
    let R := W.area D s ((W.pair D).cone i j τ l e)
    let Θ := (W.pair D).wt a c
    (a (i k) : ℝ) * (R (Θ + y.val.sq) - R Θ) +
      (c (j k) : ℝ) * (R (Θ + (W.z (j k)).val.sq) - R Θ) = R Θ := by
  have : Nonempty ι := ⟨k⟩
  obtain ⟨b,hb,g,p,q,w⟩ := hf.exists_incr_y y
  obtain ⟨d,hd,g',p',q',w'⟩ := hf.exists_incr_z (j k)
  change _ = _ + (W.z (j k)).val.sq at w'
  change (W.pair D).view.e y = _ at hy
  rw [hy] at p q
  dsimp only
  rw [← w, ← w', r.cone hf hi hj τ hl he,
    r.cone hb hi hj τ hl (fun t => (he t).trans (hf.cap_mono g le_rfl _ _)),
    r.cone hd hi hj τ hl (fun t => (he t).trans (hf.cap_mono le_rfl g' _ _))]
  exact D.law.coneRate_euler W.B s l e hi hj k hf.vert.pos hf.horiz p p' q q'

end Studio.RateLaw
end OAI.NumberTheory.BSD.C07
