module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewReading
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Reading the normalized tests

Instantaneous events and feedback for the two-history comparison.
For the donation and cut fee we probe the chord to a definite length;
this transfers the tiny *absolute* fees to tiny normalized fees.
For the sharp control test we can interpolate as for a single assay;
this requires the extra regularity on *changes* in the slot
measurements, not a higher regularity bound on chord defect.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade.Prober
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Meter

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar Chronicle Locking Set
open scoped Analysis.VectorCalculus.FastVector

section
variable [Scale] [w : Params]
variable {i a j : ℕ} {b : Mark} {x : R3}

/-! ## Linearity -/

lemma rise_read {f g} (hw : b.Width i) (hf : Safe f) (hg : Safe g) (σ : ℝ) :
    rise σ (b.read f) (b.read g) = b.read (rise σ f g) := by
  rw [rise, rise, (hg.sub hf).read_smul hw, hg.read_sub hw hf]

variable [Calendar]

lemma rise_probe [Separated w] [Funded i] {f g}
    (hf : Safe f) (hg : Safe g) (σ : ℝ) :
    rise σ (probe i a j f) (probe i a j g) = probe i a j (rise σ f g) := by
  rw [probe, probe, probe, rise_read gate_width hf.punch hg.punch]
  unfold punch
  split
  · rfl
  rw [rise_sub, rise_read hole_width hf hg]

/-! ## Fees at instantaneous events -/

def jump (j : ℕ) (x : R3) (f : Film) :=
  (f 0 (j + 1)).q x - (f 0 j).q x

variable [Almanac] [Markers] [Cinema] {g : GeoBudget} {d : Duet}

lemma paused (p : d.Pair i g) (hj : j < K i) (np : ¬ Positive i j) :
    d.dy 0 j x - d.dy 0 (j + 1) x =
    rise d.σ (jump j x d.c₀.film) (jump j x d.c₁.film) := by
  have h {c : Chronicle} (hc : c.Book i g) :
      c.y 0 j x - c.y 0 (j + 1) x = jump j x c.film := by
    rw [Chronicle.y, Chronicle.y, Spot.error, Spot.error, hc.pause (Nat.zero_le _) hj np]
    exact sub_sub_sub_cancel_left ..
  rw [Duet.dy, Duet.dy, rise_apply, rise_apply, ← rise_sub, h p.fst, h p.snd]

variable [sep : Separated w] [Funded i]

abbrev floorFee (i : ℕ) := Real.exp (-4 * yFund i)

lemma receipt {f₀ f₁} {σ} (bond : MovieBond i σ f₁ f₀)
    (hj : j < K i) (s : Finset Mark)
    (live : ∀ b ∈ s, Live i 0 j b)
    (fee : ∀ f : Film, Cinema.paid i f →
      ‖jump j x f - ∑ b ∈ s, edit i (f.raw 0 j) b x‖ ≤ receiptErr i) :
    ‖rise σ (jump j x f₀) (jump j x f₁) -
      ∑ b ∈ s, rise σ (edit i (f₀.raw 0 j) b x) (edit i (f₁.raw 0 j) b x)‖ ≤
    Score.cutFee i := by
  obtain ⟨L, P, f₂, len, scr⟩ := bond.probe (ε := floorFee i) (by bank []) (by bank [])
  let e (b : Mark) (f : Film) := edit i (f.raw 0 j) b x
  have aff : (∑ b ∈ s, rise σ (e b f₀) (e b f₁)) =
      rise L (∑ b ∈ s, e b f₀) (∑ b ∈ s, e b f₂) := by
    simp only [rise, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    let z := fun k => e b (Fork.triple f₀ f₁ f₂ k)
    have ha : bend P.t z = 0 :=
      congrFun ((scr.affine (Nat.zero_le _) hj).edits _ (live b hb)) x
    exact sub_eq_zero.mp ((len.rise_sub_rise z).trans (by rw [ha, smul_zero]))
  rw [aff]
  have mov := scr.movie (Nat.zero_le _)

  -- Short fee ≤ change in jump quotient plus long fee.
  rw [← sub_add_sub_cancel _ (rise L (jump j x f₀) (jump j x f₂)), ← rise_sub L]
  have short :
      ‖rise σ (jump j x f₀) (jump j x f₁) - rise L (jump j x f₀) (jump j x f₂)‖ ≤
      floorFee i * (high 949 i + high 949 i) :=
    (((mov.node hj).q.sub (mov.node hj.le).q).eval (mem_univ x)).rise_probe
      (len.map (jump j x)) (by bank [])
  refine (norm_add_le_of_le short
    (?_ : ‖_‖ ≤ L⁻¹ * (receiptErr i + receiptErr i))).trans ?_
  · rw [norm_rise _ _ _ len.long_pos.le]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_le_of_le (fee f₂ (scr.paid (.tip .snd))) (fee f₀ (scr.paid .base)))
      (inv_nonneg.mpr len.long_pos.le)
  · unfold receiptErr
    bank [len.floor, len.long_pos]

variable [Stamped i] [Snapshots i]
variable (p : d.Pair i g) (bond : MovieBond i d.σ d.c₁.film d.c₀.film)
include p

section

variable [Laid i] [Reserves i]

lemma rise_edit (hb : Live i 0 j b) :
    rise d.σ (edit i (d.c₀.film.raw 0 j) b) (edit i (d.c₁.film.raw 0 j) b) =
    b.read (d.dy 0 j) := by
  have h := p.fst.reading (Nat.zero_le _) hb.lt.le
  have k := p.snd.reading (Nat.zero_le _) hb.lt.le
  rw [h.correct (hb.port h), k.correct (hb.port k)]
  exact rise_read (hb.port h).width h.safe k.safe d.σ

include bond

theorem marked (hj : j < K i) :
    Score.Marked i j (d.dy 0 j) (d.dy 0 (j + 1)) where
  donation := by
    rintro rfl x _
    rw [norm_sub_rev, sub_right_comm, paused p hj (not_positive_dona i)]
    have live : ∀ b ∈ Markers.donors i, Live i 0 (dona i) b :=
      fun b hb => ⟨rfl, .inl ⟨rfl, hb⟩⟩
    rw [← Finset.sum_congr rfl (fun b hb => congrFun (rise_edit p (live b hb)) x)]
    exact receipt bond hj _ live fun _ hf => Snapshots.donation hf x
  cut := by
    rintro rfl x _
    rw [norm_sub_rev, paused p hj (not_positive_leave i)]
    simpa only [Finset.sum_empty, sub_zero] using
      receipt (x := x) bond hj ∅ (by simp) (fun _ hf => by
        rw [Finset.sum_empty, sub_zero]
        exact Snapshots.abandon hf x)
  assignment := by
    rintro rfl x _
    have live : Live i 0 (assign i) (assist i) := ⟨rfl, .inr ⟨rfl, rfl⟩⟩
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, paused p hj (not_positive_assign i),
      ← rise_edit p live, ← Snapshots.assign_jump p.fst.paid, ← Snapshots.assign_jump p.snd.paid]
    rfl

end

/-! ## Feedback the second time

Here we do need through-film prices (`settled`) and velocity
recovery (`recov`). For edit measurements we can interpolate.
For the vent measurement, high-order discrepancy prices are
already in the recovery.
-/

variable (settled : d.Settled i) (recov : d.Recovered i)
include bond settled

lemma edit_jet [Laid i] [Reserves i] (hb : Live i 0 j b) :
    JetBoundOn (m + 1) 1 1 (rise d.σ
      (edit i (d.c₀.film.raw 0 j) b) (edit i (d.c₁.film.raw 0 j) b)) univ
      (Real.exp (-(xFund i ^ (0.992 : ℝ)))) := by
  have ha := Nat.zero_le maxAge
  have hj := hb.lt.le
  have port := hb.port (p.fst.reading ha hj)
  rw [rise_edit p hb, p.dy_eq ha hj]
  refine jet_read_hit (d := .secant) (by decide) port.width port.band ?_ ?_ ?_
  · refine ((p.jet ha hj).curl zero_lt_one).weaken ?_
    rw [pdCost_unit]; push_cast; bank []
  · obtain ⟨_, _, _, len, scr⟩ := bond.probe le_rfl zero_le_one
    exact (((scr.movie ha).live hb).rise_fst len.toShort (by bank [])).weaken (by bank [])
  · rw [← p.dy_eq ha hj]
    exact settled ha hj

variable [Profile i]

omit bond settled in
lemma gust (ha : a ≤ maxAge) (hj : Positive i j) :
    let v := rise d.σ
      (vent i a j (d.c₀.film.raw a j)) (vent i a j (d.c₁.film.raw a j))
    (d.Recovered i → JetBoundOn (m + 1) 1 1 v univ (high 956.2 i)⁻¹) ∧
      (d.Settled i → Mature i a j → ∀ x, 0.75 ≤ Almanac.D i (time i a j) x →
        ‖curl v x‖ ≤ Score.deepCap .secant i) := by
  dsimp only
  by_cases late : ¬ a ≤ active
  · rw [inactive late, inactive late, rise, sub_zero, smul_zero]
    refine ⟨fun _ _ _ => JetBoundAt.zero.weaken (by bank []), fun _ _ x _ => ?_⟩
    rw [curl_op.zero, Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le
  have young := not_not.mp late
  have h := p.fst.reading ha hj.lt.le
  have k := p.snd.reading ha hj.lt.le
  have s := h.u_safe.sub (h.inner_safe hj)
  have t := k.u_safe.sub (k.inner_safe hj)
  rw [h.vent_eq hj young, k.vent_eq hj young]
  constructor
  · intro recovered
    rw [rise_probe s t]
    exact jet_probe (by decide) (recovered young hj)
  · intro through hm x hx
    rw [← rise_curl s.probe t.probe, rise_apply, h.probe_curl hj hm hx, k.probe_curl hj hm hx]
    exact (through ha hj.lt.le x).deep ha young hm hx

variable [Laid i] [Reserves i]
include recov

theorem step (ha : a ≤ maxAge) :
    CtrlStep i a j (d.σ / 2) (d.c₁.film.raw a j) (d.c₀.film.raw a j) where
  gust hj := by
    rw [← rise_scale d.σ _ _ bond.pos.ne']
    refine (((gust p ha hj).1 recov).const_smul d.σ).weaken ?_
    rw [Real.norm_of_nonneg bond.pos.le]
    bank [bond.pos]
  core hj hm x hx := by
    rw [← rise_scale d.σ _ _ bond.pos.ne', curl_op.const_smul_pi, Pi.smul_apply,
      norm_smul_of_nonneg bond.pos.le]
    exact (mul_le_mul_of_nonneg_left ((gust p ha hj).2 settled hm x hx)
      bond.pos.le).trans (by bank [bond.pos])
  edits b hb := by
    obtain rfl := hb.1
    rw [← rise_scale d.σ _ _ bond.pos.ne']
    refine ((edit_jet p bond settled hb).const_smul d.σ).weaken ?_
    rw [Real.norm_of_nonneg bond.pos.le, Score.xpow_eq, Score.xpow_eq]
    bank [bond.pos]

end

public theorem pack :
    WStep (HarmonicTransfer.FarApart Classic Moored Outfitted Recorded Profiled) (: MeterKit) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Classic.good, Moored.good, Outfitted.good, Recorded.good,
    Profiled.good, eventually_funded]
    with i _ _ _ _ _ _
  exact {
    marked p b _ hj := marked p b hj
    step p b s r _ ha _ := step p b s r ha
  }

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Meter
