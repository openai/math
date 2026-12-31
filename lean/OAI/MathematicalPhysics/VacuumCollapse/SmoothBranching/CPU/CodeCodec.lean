module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Cabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec

/-!
# Differential decoder

The decoder's output per printer, at an ending gate terminal.
Formula *linear* in the payload. More precisely the decoder supplies
coefficients for `diffRead` at each channel. Coefficients are allowed
to depend on a reader; when applied at runtime this is a local reading
stencil of the physical displacement field.

Cf Cp1, Cr.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Code Cal Spec Feas

/-- Arguments: stack, lane, write-terminal slot, ending-terminal slot,
reader, channel, polynomial index and derivative index. -/
class Codec where
  decode : Hy (ℤ → Lane → Fin 4 → Fin 4 → Fld → Chan → ℕ → ℕ → ℂ)

variable [Device]

def decoded [Codec] :
    Hy (ℤ → Lane → Fin 4 → Fin 4 → Fld → Spec1 → Signal) :=
  fun k l i j m g c =>
    diffRead (cal.yearOfStack k) g (Codec.decode k l i j m c)

def endingTerm [WriterMap] : Hy (ℤ → Lane → Fin 4 → Fin 4 → Terminal) :=
  fun k l i j => ⟨(jobWire k l i).src, j⟩

structure WeightOK [Scale] (z : Hy (Fld → ℂ)) (lead : Hy ℂ) : Prop where
  bound {m : Hy Fld} : ReadCost 0 m → ‖z m‖ ≲[sub] 1
  poly : ReadPoly z
  approx : ‖z 0 - lead‖ ≲[sub] hh ^ (0.8 * ι)

/-- Decoding coefficients are controlled; at zero reader the leading
term gives the standard embedding at the ending terminal. -/
class CodecOK [WriterMap] [Pilot] [Codec] : Prop where
  entry [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ (i j : Hy (Fin 4)) {c : Hy Chan}, Ev (c ∈ channels) →
    ∀ {a b : Hy ℕ}, Ev (a < cpOrder) → Ev (b < cpOrder) →
    WeightOK (fun m => Codec.decode k l i j m c a b)
      (if a = 0 ∧ b = 0 then tag (cal.ending k l) (endingTerm k l i j) c else 0)

/-- Computing the coefficients. -/
class CodecExec [Codec] : Prop where
  comp [Session] {W : Work} {k : Var ℤ} {bank : Hy Bool} {slot : Hy ℕ} :
    WriteHere W k bank slot →
    ∀ {l : Hy Lane}, Ev (l ∈ lanes laneN laneR) →
    ∀ (i j : Hy (Fin 4)) {m : Var Fld}, ReadExec .low W (cal.time (cal.write k)) m →
    ∀ {c : Hy Chan}, Ev (c ∈ channels) →
    ∀ {a b : Hy ℕ}, Ev (a < cpOrder) → Ev (b < cpOrder) →
    Comp (plan .low) W (Codec.decode k l i j m c a b)

/-- Decoding agrees through cost 10A on the solve with zero additive source. -/
class RunsCodec [WriterMap] [Codec] [Mailbox] [RunsModel] : Prop where
  agrees {n : Hy Fld} : ValidN n → ∀ [Scale] {k : Hy ℤ} {l : Hy Lane}, Job k l →
    ∀ i j : Hy (Fin 4),
    SignalOK (10 * (A : ℝ))
      (RunsModel.solve n 0 (cal.ending k l) (endingTerm k l i j) -
       decoded k l i j
        (writeRead (cal.h (cal.yearOfStack k)) (cal.time (readBeg k l))
          (cal.time (cal.write k)) n)
        (payload k l i j))

/-! ## Estimates for the differential expression -/

open Ultra.Budget

omit [Device] in
private lemma rapid_of_support {f : Spec1} {r : ℝ}
    (hf : Continuous f) (hs : ∀ q, r < |q-1| → f q = 0) : Rapid f where
  meas := hf.measurable
  decay n := by
    let g : ℝ → ℝ := fun q => ‖f q‖ * (1 + |q|)^n
    have hc : Continuous g := hf.norm.mul ((continuous_const.add continuous_id.abs).pow _)
    obtain ⟨b,hb⟩ := (isCompact_closedBall (1 : ℝ) r).bddAbove_image hc.continuousOn
    refine ⟨max b 0, fun q => ?_⟩
    rcases lt_or_ge r |q-1| with h|h
    · rw [hs q h, norm_zero, zero_mul]
      exact le_max_right ..
    exact le_max_of_le_left (hb ⟨q, by simpa [Real.dist_eq], rfl⟩)

section
open scoped Ultra.Grow Ultra.UPar
variable [Scale]
variable {y : Hy ℕ}

lemma band_of_support (hy : AliveYear y) {d : Hy ℝ} {f : Hy Spec1}
    (hc : Ev (Continuous f))
    (hs : Ev (∀ q, cal.h y ^ β < |q-1| → f q = 0))
    (hb : ∀ q : Hy ℝ, ‖f q‖ ≲[sub] hh ^ d) :
    Band d f where
  rapid := by
    filter_upwards [hc, hs] with _ hc hs using rapid_of_support hc hs
  bound := hb
  tails q off j _ := by
    have h : Ev (cal.h y ^ β < |q-1|) := by
      ugrow [hy.same_rpow (a := β) (by upar), level_le_sub,
        hy.ok.rpow_le (show Ev (e ≤ β) by upar), off]
    have z : Ev (‖f q‖ = 0) := by
      filter_upwards [h, hs] with _ h hs using norm_eq_zero.mpr (hs _ h)
    ugrow [z]

omit [Device] in
lemma norm_sum_bound {α : Type*} {E : Type*} [NormedAddCommGroup E]
    {s : Hy (Finset α)} {x : Hy (α → E)} {r : Hy ℝ}
    (hs : Std YY s.card)
    (h : ∀ i : Hy α, Ev (i ∈ s) → ‖x i‖ ≲[sub] r) :
    ‖∑ i ∈ s, x i‖ ≲[sub] r := by
  by_cases ne : Ev s.Nonempty
  · obtain ⟨i,e⟩ := ev_exists.mp (ne.mono fun he => s.exists_max_image (fun i => ‖x i‖) he)
    obtain ⟨hi,hmax⟩ := ev_and.mp e
    apply Bound.trans (Bound.of_le (.of_forall (norm_nonneg _)) ?_)
      (Bound.mul_left ((hs.map Nat.cast).level_bound.mono level_le_sub) (h i hi))
    filter_upwards [hmax] with _ hm
    exact (norm_sum_le ..).trans ((Finset.sum_le_sum hm).trans_eq (by simp))
  refine Bound.trans (Bound.of_ev_eq ?_) Bound.zero
  filter_upwards [ev_not.mpr ne] with _ h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, norm_zero]

namespace RequestOK
variable {g : Hy Spec1} (hg : RequestOK y g)
include hg

lemma band (hy : AliveYear y) : Band 0 g := by
  refine band_of_support hy (hg.1.mono fun h => h.continuous)
    (hg.2.1.mono fun h q => (h q).2) (fun q => ?_)
  simp only [Real.rpow_zero]
  exact .of_le (.of_forall (norm_nonneg _)) (hg.2.1.mono fun h => (h _).1)

lemma diffRead_continuous (c : Hy (ℕ → ℕ → ℂ)) :
    Ev (Continuous (diffRead y g c)) := by
  filter_upwards [hg.1] with _ h
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b hb =>
    .mul (.mul continuous_const ?_) (h.continuous_iteratedDeriv b ?_)
  · fun_prop
  exact_mod_cast (Finset.mem_range.mp hb).le

open Filter Topology in
lemma deriv_support :
    Ev (∀ q, cal.h y ^ β < |q-1| → ∀ b, iteratedDeriv b g q = 0) := by
  filter_upwards [hg.2.1] with _ h q hq b
  have h0 : g =ᶠ[𝓝 q] 0 :=
    (((continuous_id.sub continuous_const).abs).continuousAt.eventually
      (lt_mem_nhds hq)).mono fun z => (h z).2
  rw [h0.iteratedDeriv_eq]
  simp

lemma diffRead_support (c : Hy (ℕ → ℕ → ℂ)) :
    Ev (∀ q, cal.h y ^ β < |q-1| → diffRead y g c q = 0) := by
  filter_upwards [hg.deriv_support] with _ h q hq
  simp [diffRead, h q hq]

lemma diffRead_bound {r : Hy ℝ} {c : Hy (ℕ → ℕ → ℂ)}
    (hc : ∀ a b : Hy ℕ, Ev (a < cpOrder) → Ev (b < cpOrder) → ‖c a b‖ ≲[sub] r)
    (q : Hy ℝ) : ‖diffRead y g c q‖ ≲[sub] r := by
  by_cases outside : Ev (cal.h y ^ β < |q-1|)
  · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [outside, hg.diffRead_support c] with _ hq h
    rw [h q hq, norm_zero]
  have hs : Std YY (Finset.range cpOrder).card :=
    by upar
  refine norm_sum_bound hs fun a ha => norm_sum_bound hs fun b hb => ?_
  simp only [Finset.mem_range] at ha hb
  have ha' : |((q-1)/cal.h y ^ β)^a| ≲[sub] 1 := by
    refine Bound.of_le (.of_forall (abs_nonneg _)) ?_
    filter_upwards [ev_not.mpr outside] with _ hq
    rw [abs_pow, abs_div]
    have hp := Real.rpow_pos_of_pos (cal.h_pos y) β
    rw [abs_of_pos hp]
    exact pow_le_one₀ (div_nonneg (abs_nonneg _) hp.le)
      ((div_le_one hp).mpr (le_of_not_gt hq))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  ugrow [hc a b ha hb, ha', hg.2.2 b (hb.mono fun h => h.le) q]

lemma diffRead_band (hy : AliveYear y) {d : Hy ℝ} {c : Hy (ℕ → ℕ → ℂ)}
    (hc : ∀ a b : Hy ℕ, Ev (a < cpOrder) → Ev (b < cpOrder) → ‖c a b‖ ≲[sub] hh ^ d) :
    Band d (diffRead y g c) :=
  band_of_support hy (hg.diffRead_continuous _) (hg.diffRead_support _) (hg.diffRead_bound hc)

end RequestOK

omit [Scale] in
lemma diffRead_sub [UIdx] (y : ℕ) (g : Spec1) (c d : ℕ → ℕ → ℂ) :
    diffRead y g (c-d) = diffRead y g c - diffRead y g d := by
  ext q
  simp [diffRead, sub_mul, Finset.sum_sub_distrib]

omit [Scale] in
lemma diffRead_zero_only [UIdx] (y : ℕ) (g : Spec1) (z : ℂ) :
    diffRead y g (fun a b => if a = 0 ∧ b = 0 then z else 0) = z • g := by
  have h : 0 < cpOrder := giant_pos _
  funext q
  rw [diffRead, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr h)]
  · simp [ite_mul, h]
  · intro a _ ha
    simp [ha]

variable [WriterMap] [Pilot] [Codec] [CodecOK]

namespace Job
variable {k : Hy ℤ} {l : Hy Lane} (h : Job k l) (i j : Hy (Fin 4))
  {g : Hy Spec1} (hg : RequestOK (cal.yearOfStack k) g)
include h hg

lemma decoded_ok {m : Hy Fld} (hm : ReadCost 0 m) :
    SignalOK 0 (decoded k l i j m g) := fun _ hc =>
  hg.diffRead_band h.1 fun _ _ ha hb => by
    simp only [Real.rpow_zero]
    exact (CodecOK.entry h i j hc ha hb).bound hm

lemma decoded_lead : SignalOK (0.8 * ι)
    (decoded k l i j 0 g - embed (cal.ending k l) (endingTerm k l i j) g) := by
  intro c hc
  simp only [decoded, Pi.sub_apply, embed]
  conv =>
    arg 2
    ext
    rw [← diffRead_zero_only (cal.yearOfStack k), ← diffRead_sub]
  exact hg.diffRead_band h.1 fun _ _ ha hb => (CodecOK.entry h i j hc ha hb).approx

end Job
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
