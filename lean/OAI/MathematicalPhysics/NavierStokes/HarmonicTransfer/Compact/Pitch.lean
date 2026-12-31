module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedOnly
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Compact
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# The matching pitch

Match ℓ = m/ω on all pure resonance tubes at once.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Compact

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]
open TrigonometricField
attribute [-simp] norm_cpowN

/-! ### Outgoing beams

To avoid paying for large speed derivatives on outgoing beams, we choose
a `q`-velocity so that the free phase sees zero perturbation derivative:
with pitch ℓ, for axial and angular perturbation velocities `b` and `v`,

    qdot = (q/z) (b + q ℓ v),   ℓ ω = m.

Here pitch need only match the labels locally present in the wake. And
q/z needs cutoffs; we arrange for it to equal a logarithmic derivative,
giving an exact integrating factor in the resulting damped equation.
-/

/-- Specification of a pitch. -/
public structure PitchOk (p : TrigonometricField qBand.tile) : Prop where
  real : star p = p
  rate : TrigonometricField.Rate 1 (fun _ => ‖B‖) p
  d_bound : ‖p‖ ≤ ‖kd‖⁻¹
  k_bound {q} (hq : q ∈ qBand.dom) (h : ‖q - 1‖ < 1) : ‖p q‖ ≤ ‖K‖⁻¹
  twine (i) {q} (hq : q ∈ qBand.dom) (hr : ‖Label.k i * q - Label.ω i‖ < 1) :
    p q * Label.ω i = Label.m i

/-!
## Extension of pitch data

Given countably many resonance tubes (open balls in the speed variable), each
with radius above R, and bounded pitch data constant on each tube. We want a
global smooth pitch extending these constants, with the same bound, regular
at scale R. Smooth interpolation handles finitely many constraints on
slightly smaller tubes. Then use countable saturation on smooth representatives.
-/

namespace PitchExtension

open Metric

def Nice (f : 𝓡 → 𝓡) (R A : ℝ) : Prop :=
  Regular f ∧ ∀ x, JetBound {v | ‖v‖ ≤ R} f x A

variable {ι : Type*} {R A : ℝ}

/-- Countably many open-set equality constraints. -/
theorem saturate [Countable ι] {U : ι → Set 𝓡} (hU : ∀ i, OpenRep (U i))
    {val : ι → 𝓡} (hR : 0 < R) (hA : 0 < A)
    (h : ∀ s : Finset ι, ∃ f, Nice f R A ∧ ∀ i ∈ s, ∀ x ∈ U i, f x = val i) :
    ∃ f, Nice f R A ∧ ∀ i, ∀ x ∈ U i, f x = val i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact (h ∅).imp fun _ hf => ⟨hf.1, fun i => isEmptyElim i⟩
  | inr hi =>
    have fin (s : Finset ι) : ∃ f, Regular f ∧ ∀ i ∈ s,
        (∀ x, JetBound {v | ‖v‖ ≤ R} f x A) ∧ EqOn f (fun _ => val i) (U i) := by
      obtain ⟨f, hf, hv⟩ := h s
      exact ⟨f, hf.1, fun _ h => ⟨hf.2, fun x => hv _ h x⟩⟩
    obtain ⟨f, hr, hf⟩ := SMClosed.compact (fun _ => hA) (fun _ => hR)
      (fun i => SMClosed.eqOn (NearlyInternalOn.const (val i)) (hU i)) fin
    exact ⟨f, ⟨hr, (hf hi.some).1⟩, fun i _ hx => (hf i).2 hx⟩

theorem exists_cut (x : 𝓡) {r} (hR : 0 < R) (hr : R ≤ r) :
    ∃ f, Nice f R 1 ∧ Function.support f ⊆ closedBall x r ∧ ∀ y ∈ ball x r, f y = 1 := by
  let L : 𝓡 →L[𝓡] AsymptoticVector 1 := ContinuousLinearMap.single 𝓡 (fun _ : Fin 1 => 𝓡) 0
  have hL y : ‖L y‖ = ‖y‖ := Pi.norm_single _
  have dL y : dist (L y) (L x) = dist y x := by rw [dist_eq_norm, ← map_sub, hL, dist_eq_norm]
  obtain ⟨χ, hreg, hjet, hs, hv⟩ := exists_ballCut (L x) (hR.trans_le hr)
  refine ⟨fun y => χ (L y), ⟨hreg.after (RegularOn.id.clm L), fun y => ?_⟩, ?_, ?_⟩
  · apply (hjet _).comp_linear
    intro v hv
    exact (hL v).le.trans (le_trans hv hr)
  · intro y hy
    exact (dL y).symm.trans_le (hs hy)
  · intro y hy
    exact hv _ ((dL y).trans_lt hy)

theorem Nice.update {p f : 𝓡 → 𝓡} {v : 𝓡}
    (hf : Nice f R A) (hp : Nice p R 1) (hv : ‖v‖ ≤ A) :
    Nice (fun y => f y + p y * (v - f y)) R A := by
  refine ⟨hf.1.add (hp.1.mul ((RegularOn.const v).sub hf.1)), fun y => ?_⟩
  simpa only [one_mul, max_self] using
    (hf.2 y).add ((hp.2 y).mul (((JetBound.const v).mono hv).sub (hf.2 y)))

theorem finite_interp
    (hR : 0 < R) (hA : 0 < A)
    {c v : ι → 𝓡} {r : ι → ℝ}
    (hr : ∀ i, R ≤ r i)
    (hv : ∀ i, ‖v i‖ ≤ A)
    (he : ∀ i j x, dist x (c i) ≤ r i → dist x (c j) ≤ r j → v i = v j)
    (s : Finset ι) :
    ∃ f, Nice f R A ∧ ∀ i ∈ s, ∀ x ∈ ball (c i) (r i), f x = v i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Nice (fun _ => 0) R A :=
      ⟨RegularOn.const _, fun _ => (JetBound.const 0).mono ((norm_zero).trans_le hA.le)⟩
    exact ⟨_, h0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f, hf, h⟩ := ih
    obtain ⟨p, hp, hs, hp1⟩ := exists_cut (c i) hR (hr i)
    refine ⟨_, hf.update hp (hv i), fun j hj x hx => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hp1 x hx, one_mul, add_sub_cancel]
    rw [h j hj x hx]
    by_cases hz : p x = 0
    · rw [hz, zero_mul, add_zero]
    · rw [he i j x (hs hz) (mem_ball.mp hx).le, sub_self, mul_zero, add_zero]

/-- Smooth extension from a countable family of resonance tubes.
All radii and bounds sharp-norm quantities. -/
theorem exists_extension [Countable ι]
    (hR : 0 < R) (hA : 0 < A)
    (c v : ι → 𝓡) (r : ι → ℝ)
    (hr : ∀ i, R < r i)
    (hv : ∀ i, ‖v i‖ ≤ A)
    (he : ∀ i j x, ‖x - c i‖ < r i → ‖x - c j‖ < r j → v i = v j) :
    ∃ f, Regular f ∧ (∀ x, JetBound {w | ‖w‖ ≤ R} f x A) ∧
      ∀ i x, ‖x - c i‖ < r i → f x = v i := by
  let J := {p : ι × ℚ // R < p.2 ∧ (p.2 : ℝ) < r p.1}
  have h (k l : J) x (hk : dist x (c k.1.1) ≤ k.1.2) (hl : dist x (c l.1.1) ≤ l.1.2) :
      v k.1.1 = v l.1.1 := by
    rw [dist_eq_norm] at hk hl
    exact he _ _ x (hk.trans_lt k.2.2) (hl.trans_lt l.2.2)
  obtain ⟨f, hf, hv⟩ := saturate (fun _ => OpenRep.ball ..) hR hA
    (finite_interp hR hA (fun k : J => k.2.1.le) (fun _ => hv _) h)
  refine ⟨f, hf.1, hf.2, fun i x hx => ?_⟩
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (max_lt (hr i) hx)
  exact hv ⟨(i, q), (max_lt_iff.mp hq).1, hqr⟩ x
    (mem_ball.mpr (by rw [dist_eq_norm]; exact (max_lt_iff.mp hq).2))

end PitchExtension

/-! ## Matching each family -/

namespace Pitch

open Label

abbrev Q := TrigonometricField qBand.tile

variable {p : Q} {q : 𝓡} {i : Label}

/-- Resonance tube condition. -/
def Tube (i : Label) (q : 𝓡) : Prop := ‖k i * q - ω i‖ < 1

theorem one (hi : i.isK) (h : Tube i q) : ‖q - 1‖ < 1 :=
  hi.norm_sub_one_lt (lt_trans h (by tfast))

theorem two (hi : i.isD) (h : Tube i q) : ‖q - 2‖ < 1 :=
  hi.norm_sub_two_lt (lt_trans h (by tfast))

/-- Partial pitch for one of the two families, and vanishing
on the ball containing the other family. -/
structure Part (S : Label → Prop) (a : 𝓡) (M : ℝ) (p : Q) : Prop where
  real : star p = p
  rate : Rate 1 (fun _ => ‖B‖) p
  norm : ‖p‖ ≤ M⁻¹
  twist {i : Label} {q : 𝓡} : S i → q ∈ qBand.dom → Tube i q → p q * ω i = m i
  zero {q : 𝓡} : q ∈ qBand.dom → ‖q - a‖ < 1 → p q = 0

theorem exists_part (S : Label → Prop) (a : 𝓡) (M : ℝ)
    (hp : 0 < M) (hb : M < ‖B‖) (hw : ∀ i, S i → ‖ω i‖ = M)
    (away : ∀ i q, S i → Tube i q → ¬ ‖q - a‖ < 1) :
    ∃ p, Part S a M p := by
  have wn i hi := norm_pos_iff.mp ((hw i hi).symm ▸ hp : 0 < ‖ω i‖)
  have nl i hi : ¬ low i := fun h => wn i hi h.ω_eq
  have kn i hi : ‖k i‖ = M := (norm_ω_eq_norm_k (nl i hi)).symm.trans (hw i hi)
  have ball (i) (hi : S i) (q) : ‖q - ω i / k i‖ < M⁻¹ ↔ Tube i q := by
    have ne := norm_pos_iff.mp ((kn i hi).symm ▸ hp : 0 < ‖k i‖)
    rw [Tube, ← mul_div_cancel₀ (ω i) ne, mul_div_cancel_left₀ _ ne, ← mul_sub, norm_mul,
      kn i hi, ← lt_div_iff₀' hp, one_div]
  let c : Option {i // S i} → 𝓡 := fun o => Option.elim o a (fun j => ω j / k j)
  let v : Option {i // S i} → 𝓡 := fun o => Option.elim o 0 (fun j => m j / ω j)
  let r : Option {i // S i} → ℝ := fun o => Option.elim o 1 (fun _ => M⁻¹)
  obtain ⟨f, hf, hj, hv⟩ := PitchExtension.exists_extension
    (show 0 < ‖B‖⁻¹ by tfast) (inv_pos.mpr hp) c v r
    (by
      rintro (_ | i)
      · exact (by tfast : ‖B‖⁻¹ < 1)
      · exact inv_strictAnti₀ hp hb)
    (by
      rintro (_ | ⟨i, hi⟩)
      · exact norm_zero.trans_le (inv_nonneg.mpr hp.le)
      · change ‖(m i : 𝓡) / ω i‖ ≤ _
        trop [hw i hi, hp])
    (by
      rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) q h h'
      · rfl
      · exact (away j q hj ((ball j hj q).mp h') h).elim
      · exact (away i q hi ((ball i hi q).mp h) h').elim
      · exact (div_eq_div_iff (wn i hi) (wn j hj)).mpr (m_omega_eq (nl i hi) (nl j hj)
          ((ball i hi q).mp h) ((ball j hj q).mp h')))
  let p := build qBand.tile fun x => f x
  have eq q (hq : q ∈ qBand.dom) : p q = f q :=
    build_apply ⟨(hf.mono (subset_univ _)).ofReal, M⁻¹, fun x _ =>
      ((hj x).mono_set (fun _ h => le_trans h (by tfast : qBand.radius ≤ ‖B‖⁻¹))).ofReal⟩ hq
  have rate q (hq : q ∈ qBand.tile.dom) : RateAt 1 ‖B‖ p q M⁻¹ := by
    apply rateAt_of_jet hq (by tfast) ((hj q).ofReal.congr
      (Eventually.mono (qBand.tile.isOpen.mem_nhds hq) eq))
    intro s hs; simpa using hs
  refine ⟨p, ?_, ⟨_, rate⟩, norm_le (fun q hq => (rate q hq).val), ?_, ?_⟩
  · ext q hq; simp [eq _ hq]
  · intro i q hi hq ht
    have h : f q = (m i : 𝓡) / ω i := hv (some ⟨i, hi⟩) q ((ball i hi q).mpr ht)
    rw [eq q hq, ← map_mul, h, div_mul_cancel₀ _ (wn i hi), map_intCast]
  · intro q hq h
    rw [eq q hq, show f q = 0 from hv none q h, map_zero]

theorem exists_pitch : ∃ p, PitchOk p := by
  obtain ⟨p, hp⟩ := exists_part isK 2 ‖K‖ (by tfast) (by tfast)
    (fun _ h => h.norm_ω) (fun _ _ h t => not_lt.mpr (separate_one_two (one h t)))
  obtain ⟨g, hg⟩ := exists_part isD 1 ‖kd‖ (by tfast) (by tfast)
    (fun _ h => h.norm_ω) (fun _ _ h t b => (two h t).not_ge (separate_one_two b))
  have total : ‖p + g‖ ≤ ‖kd‖⁻¹ := by trop [hp.norm, hg.norm]
  refine ⟨p + g, by rw [star_add, hp.real, hg.real],
    hp.rate.add hg.rate, total, ?_, ?_⟩
  · intro q hq h
    rw [TrigonometricField.add_apply, hg.zero hq h, add_zero]
    exact (norm_apply_le ..).trans hp.norm
  · intro i q hq hr
    rw [TrigonometricField.add_apply]
    rcases cases i with h | h | h
    · rw [hg.zero hq (one h hr), add_zero, hp.twist h hq hr]
    · rw [hp.zero hq (two h hr), zero_add, hg.twist h hq hr]
    · rw [h.ω_eq, sub_zero, norm_mul, norm_of_mem_qBand hq, mul_one] at hr
      have e : i = 0 := by_contra fun n => hr.not_ge (one_le_norm_k n)
      simp [e]

end Pitch

public def pitchFn : TrigonometricField qBand.tile := Pitch.exists_pitch.choose

public theorem pitchOk : PitchOk pitchFn := Pitch.exists_pitch.choose_spec

@[expose] public section

def pitchFld : TrigonometricField qSlab := TrigonometricField.snd pitchFn

/-- Pitch packet, at label zero. -/
def pitch : Qpkt := Pack.single 0 pitchFld

end

public theorem PitchOk.bound {p} (h : PitchOk p) : ‖p‖ ≤ 1 :=
  h.d_bound.trans (by tfast)

open Label in
public theorem pitch_resonant (i) {q} (hq : q ∈ qBand.dom)
    (h : ‖Width.wide.κ i * q - ω i‖ ≤ 1) :
    ‖pitchFn q‖ * ‖ω i‖ ≤ 1 := by
  rcases cases i with hi | hi | hi
  · have d : ‖q - 1‖ < 1 := by
      apply hi.norm_sub_one_lt
      exact Width.wide.detuning_lt (by tfast) (norm_of_mem_qBand hq).le
        (h.trans_lt (by tfast))
    trop [hi.norm_ω, pitchOk.k_bound hq d]
  · trop [hi.norm_ω, (norm_apply_le pitchFn q).trans pitchOk.d_bound]
  · simp [hi.ω_eq]

/-! ## Calculus of stationary coefficients: pitch and speed -/

open ElasticDrive.Pad

theorem pitch_profile : Profile pitch (fun q => cre (pitchFn q)) :=
  Profile.of_snd pitchOk.real pitchOk.rate

public section

variable {w : Width}

theorem norm_pitch : ‖pitch‖ ≤ 1 := by
  rw [pitch, Pack.norm_single, pitchFld, norm_snd]
  exact pitchOk.bound

theorem star_pitch : star pitch = pitch := pitch_profile.real

theorem dy_pitch : Packet.pd ((0, 1), 0) pitch = 0 :=
  Pack.ext (pitch_profile.pd_zero rfl)

theorem compact_pitch : CompactSym w pitch :=
  pitch_profile.macro.compact pitch_profile.base.q

theorem norm_speed : ‖speed‖ = 1 :=
  le_antisymm Q_norm (calc
    1 = ‖speed * invSpeed‖ := by rw [speed_mul_inv, norm_one]
    _ ≤ ‖speed‖ := (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) inv_bound))

theorem star_speed : star speed = speed := profile_Q.real

theorem dt_speed : Packet.dt speed = 0 := profile_Q.dt
theorem dz_speed : Packet.dz speed = 0 := profile_Q.dz
theorem dy_speed : Packet.pd ((0, 1), 0) speed = 0 :=
  Pack.ext (profile_Q.pd_zero rfl)

theorem da_speed : Packet.da speed = 0 := by simp [speed, Packet.da_single]

theorem macro_speed : Packet.Macro w speed := profile_Q.macro

theorem compact_speed : CompactSym w speed := macro_speed.compact profile_Q.base.q

theorem dq_speed : dq speed = 1 := by
  change Packet.pd eQ (Pack.single 0 speedFld) = Pack.single 0 1
  rw [Packet.pd_single, pd_speed, snd_eQ, map_one]

end
end HarmonicTransfer.Compact

end

end OAI.MathematicalPhysics.NavierStokes
