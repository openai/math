module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Geometry of the slot: representatives

Compare real geometry (`Basic`) with that of `Slot`.
Includes the time scale for higher derivatives.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer
open AsymptoticField Slot Set
open scoped FastCol

variable [Scale]

theorem represents_emissionTimescale : Represents (fun i => (tempos i).T) emissionTimescale := by
  rw [show (fun i => (tempos i).T) = scalePower Ex.T by ext; exact (Real.rpow_one _).symm]
  exact represents_cpowN _

theorem represents_n : Represents (fun i => (tempos i).n) Nscl :=
  represents_cpowN _

theorem represents_n_rpow (a : ℝ) :
    Represents (fun i => (tempos i).n ^ a) (cpowN (Ex.N * a)) := by
  have hn (i) : 0 < (tempos i).n := zero_lt_one.trans (tempos i).one_lt_n
  simpa only [abs_of_pos (hn _), Nscl, crpow_cpowN] using
    represents_n.crpow (cpowN_pos _).ne' a

theorem represents_last : Represents (fun i => (tempos i).last) last :=
  (represents_n.pow 2).div ((represents_n.pow 2).sub Represents.one)
    (sub_pos.mpr (one_lt_pow₀ one_lt_Nscl (by decide))).ne'

theorem sm_phi : SMRep (fun i => (tempos i).phi) phi := by
  have h := (represents_n.pow 2).inv (pow_ne_zero _ Nscl_pos.ne')
  unfold Regime.phi phi
  simp only [div_eq_mul_inv]
  exact (SMRepOn.const Represents.one).add (SMRepOn.id.mul (.const h))

theorem sm_psi : SMRep (fun i => (tempos i).psi) psi :=
  (SMRepOn.id.sub (.const Represents.one)).mul (.const (represents_n.pow 2))

theorem represents_aStar : Represents (fun _ => aStar) (0.013 : 𝓡) :=
  Represents.ofScientific ..

theorem represents_issue : Represents (fun i => (tempos i).issue) (phi 0.013) :=
  sm_phi.repOn (Set.mem_univ _) represents_aStar

theorem represents_hStar : Represents (fun i => (tempos i).hStar) hStar :=
  ((represents_n.pow 2).mul represents_emissionTimescale).inv
    (mul_pos (pow_pos Nscl_pos _) emissionTimescale_pos).ne'

theorem represents_fine [Spec] :
    Represents (fun i => (tempos i).fine) (cpowN (-Spec.a)) :=
  represents_cpowN _

variable [p : Params]

theorem represents_P (j) : Represents (fun i => (tempos i).P j) (cpowN (p.B j)) :=
  represents_cpowN _

theorem represents_e (j) : Represents (fun i => (tempos i).e j) (TwoRegionControl.power j) :=
  represents_cpowN _

theorem represents_acc : Represents (fun i => (tempos i).acc) (cpowN (p.B 1000))⁻¹ :=
  (represents_P _).inv (cpowN_pos _).ne'

theorem represents_apTime : Represents (fun i => (tempos i).apTime) TwoRegionControl.apTime :=
  (represents_e _).inv (cpowN_pos _).ne'

theorem represents_tPlace : Represents (fun i => (tempos i).tPlace) TwoRegionControl.tPlace :=
  (((Represents.ofScientific ..).add represents_apTime).add represents_apTime).add represents_apTime

theorem represents_tBack : Represents (fun i => (tempos i).tBack) TwoRegionControl.tBack :=
  represents_tPlace.add represents_apTime

theorem represents_Rc : Represents (fun i => (tempos i).Rc) Rc :=
  represents_cpowN _

theorem represents_rStar : Represents (fun i => (tempos i).rStar) rStar :=
  represents_Rc.div represents_n Nscl_pos.ne'

theorem represents_readRad : Represents (fun i => (tempos i).readRad) readRad :=
  represents_cpowN _

theorem represents_rSide : Represents (fun i => (tempos i).rSide) TwoRegionControl.rSide :=
  represents_cpowN _

theorem represents_pSide : Represents (fun i => (tempos i).pSide)
    (CEu.ofVc TwoRegionControl.pSide) := by
  intro k
  by_cases h : k = 2
  · subst k
    simpa [CEu.ofVc, CEu.toVc, Regime.pSide, TwoRegionControl.pSide] using represents_rSide
  · simpa [CEu.ofVc, CEu.toVc, Regime.pSide,
      TwoRegionControl.pSide, h] using (Represents.zero (X := 𝓡))

theorem sm_ofSide :
    SMRep (fun i => (tempos i).ofSide) (fun x : CEu 3 => CEu.ofVc (TwoRegionControl.ofSide x.toVc)) :=
  (SMRepOn.const represents_pSide).add ((SMRepOn.const represents_rSide).smul .id)

theorem represents_vStar : Represents (fun i => (tempos i).vStar) vStar :=
  represents_rStar.div represents_hStar hStar_pos.ne'

theorem represents_boost : Represents (fun i => (tempos i).boost) (CEu.ofVc boost) :=
  (represents_vStar.mul (represents_cpowN Ex.U)).smul (SMRepOn.represents_unitVec 2)

theorem sm_center : SMRep (fun i => (tempos i).center) (fun s => CEu.ofVc (center s)) :=
  ((SMRepOn.const Represents.one).sub .id).smul (.const represents_boost)

theorem represents_onset : Represents (fun i => (tempos i).onset) onset :=
  Represents.one.sub ((Represents.ofScientific ..).mul
    ((represents_cpowN bg).div represents_vStar vStar_pos.ne'))

/-! ### Higher time derivative scale

Remaining-time scale, floored at the last-depth time unit.
Thus (with depth generic) an exact scale factor in passing to
the shorter history in the rate-envelope recursion.
-/

/-- The lag time in Col. -/
def lagC (s : 𝓡) := max (last - s) (Nscl ^ (2 * p.K 1090))⁻¹

lemma lag_represents {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) :
    Represents (fun i => (tempos i).lag (s i)) (lagC t) :=
  (represents_last.sub hs).max ((represents_n.pow _).inv (pow_ne_zero _ Nscl_pos.ne'))

private lemma as_beat (s) : lagC s = max (last - s) (beat (p.K 1090)) := by
  rw [lagC, pow_mul, ← inv_pow]
  rfl

variable {s : 𝓡}

omit [Params] in
private lemma at_most (hs : s ∈ Icc 0 last) (m : ℕ) :
    ‖max (last - s) (beat m)‖ ≤ 1 := by
  rcases max_choice (last - s) (beat m) with h | h <;> rw [h]
  · exact (AsymptoticField.norm_mono (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1)).trans_eq norm_last
  · exact norm_beat_le_one m

variable [FarApart]

private lemma envelope_cost (hs : s ∈ Icc 0 last) (m : ℕ) :
    ‖max (last - s) (beat m)‖ * envelope m s ≤ plateau := by
  induction m generalizing s with
  | zero =>
    rw [envelope_zero]
    exact (mul_le_of_le_one_left (rhoS_pos s).le (at_most hs _)).trans (rhoS_le s)
  | succ m ih =>
    rcases le_or_gt s kick with h | h
    · rw [envelope_before _ h]
      exact (mul_le_of_le_one_left (rhoS_pos s).le (at_most hs _)).trans (rhoS_le s)
    rw [envelope_after _ h, ← mul_assoc, ← norm_pow, ← norm_mul,
      max_mul_of_nonneg _ _ (sq_nonneg _), ← psi_sub_psi, psi_last,
      beat_succ, div_mul_cancel₀ _ (pow_ne_zero _ Nscl_pos.ne')]
    exact ih ⟨phi_le.mp (by rw [phi_zero]; exact (one_lt_kick.trans h).le),
      (psi_mono hs.2).trans_eq psi_last⟩

/-- Thus in extracting estimates in this time scale, even at the last
depth the remaining derivative cost has only early priority. -/
lemma lag_cost (hs : s ∈ Icc 0 last) {A} (hA : A ≤ Real.exp (p.B 200)) :
    ‖lagC s‖ * max A (rapid s) ≤ Real.exp (p.B 200) := by
  rw [as_beat, mul_max_of_nonneg _ _ (norm_nonneg _)]
  refine max_le ?_ ((envelope_cost hs _).trans (by trop []))
  exact (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le (at_most hs _))

end HarmonicTransfer.PhysicalTransfer

end

end OAI.MathematicalPhysics.NavierStokes
