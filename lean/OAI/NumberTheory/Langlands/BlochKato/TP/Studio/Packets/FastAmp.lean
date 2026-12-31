module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Fast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.HasEnergy.Energy
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding

/-!
# Amplification with extra-fast templates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Filter Multiplicative
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Packets

/-- Tail estimate at the strongest fixed weight from faster decay. -/
private theorem tail_est (p : Seam G) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j, ∃ C, Across (cone (4+A)) j p.bal C) (j : ℕ) :
    ∃ C : ℝ, ∀ T, (p.trim T - p).weight j ≤ exp (-A*T) * C := by
  obtain ⟨C, hC⟩ := h j
  refine ⟨2^j * (2*Window.bill j * C) + C, fun T => ?_⟩
  let f := p.trim T - p
  apply Seam.weight_le
  intro g
  have ht : JetBound (cone (4+A)) j (traceAt g (p.trim T).bal)
      (2^j * (2*Window.bill j * C)) := by
    erw [Seam.trim, Seam.bal_chop]
    exact (Window.lamp_bound T j).cut (hC g)
  have hf : JetBound (cone (4+A)) j (traceAt g f.bal)
      (2^j * (2*Window.bill j * C) + C) := by
    unfold f
    rw [map_sub, map_sub]
    exact ht.sub (hC g)
  refine hf.on_support _ (cone_cont _) (cone_cont _) (fun x hx => ?_)
  have hx' : T ≤ |x| := by
    by_contra! hh
    apply hx
    change f.bal (ofAdd x, g) = 0
    unfold f
    rw [Seam.bal_apply, Seam.sub_apply, p.trim_eq hh.le, sub_self, mul_zero]
  unfold cone
  linarith [mul_nonneg hA (sub_nonneg.mpr hx')]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {P : Packets G} {e : Seam G → ℝ}

private theorem approx (h : P.Fast) {A : ℝ} (hA : 0 ≤ A) (k : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℕ → ℝ, ∀ᶠ T in atTop,
      ∃ p q : Seam G, p.Level (coarse G) ∧ 0 ≤ p ∧ p.flip = p ∧ p.mass = 1 ∧
        p.InBox T ∧ (∀ j, p.weight j ≤ B j) ∧
        q.Level (coarse G) ∧ p-q ∈ P.null ∧ D * q.weight k ≤ exp (-A*T) := by
  obtain ⟨f, fn, hf, hL, symm, hjet⟩ := h (4+(A+1)) (by linarith)
  obtain ⟨C, hC⟩ := tail_est f (show 0 ≤ A+1 by linarith) hjet k
  have hm := Seam.mass_pos hf
  let r := (f.mass/2)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨fun j => r * (Seam.tariff j * f.weight j), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (f.mass_trim_tendsto.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).eventually
      (eventually_gt_nhds (half_lt_self hm)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (D*r*exp (A+1)*C))]
    with T ht high far
  let t := f.trim (T-1)
  have high' : f.mass/2 < t.mass := high
  let a := t.mass⁻¹
  have tm : 0 < t.mass := (half_pos hm).trans high'
  have ha : 0 ≤ a := by unfold a; positivity
  have ar : a ≤ r := inv_anti₀ (half_pos hm) high'.le
  have tl := hL.trim (T-1)
  have ht' := sub_nonneg.mpr ht
  have scale (p : Seam G) (j : ℕ) : (a • p).weight j ≤ r * p.weight j := by
    apply le_trans (p.weight_smul_le a j)
    rw [abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right ar (p.weight_nonneg j)
  refine ⟨a • t, a • (t-f), tl.smul _, smul_nonneg ha (Seam.trim_nonneg hf.le ht'),
    ?_, ?_, ?_, ?_, (tl.sub hL).smul _, ?_, ?_⟩
  · rw [map_smul, Seam.flip_trim, symm]
  · rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ tm.ne'
  · intro z hz
    exact (f.trim_box ht' z (right_ne_zero_of_mul hz)).trans (by linarith)
  · exact fun j => (scale _ _).trans (mul_le_mul_of_nonneg_left (f.weight_trim ..) hr)
  · rw [← smul_sub, sub_sub_cancel]
    exact P.null.smul_mem _ fn
  · refine le_trans (mul_le_mul_of_nonneg_left ((scale _ _).trans
      (mul_le_mul_of_nonneg_left (hC _) hr)) hD) ?_
    calc
      D * (r * (exp (-(A+1)*(T-1)) * C)) =
          (D*r*exp (A+1)*C) * exp (-(A+1)*T) := by
            rw [show -(A+1)*(T-1) = A+1 + -(A+1)*T by ring, Real.exp_add]; ring
      _ ≤ exp T * exp (-(A+1)*T) := mul_le_mul_of_nonneg_right far (Real.exp_pos _).le
      _ = exp (-A*T) := by rw [← Real.exp_add]; ring_nf

theorem Fast.amp (h : P.Fast) (he : P.HasEnergy e) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℕ → ℝ, ∀ᶠ T in atTop,
      ∃ p : Seam G, p.Level (coarse G) ∧ 0 ≤ p ∧ p.flip = p ∧ p.mass = 1 ∧ p.InBox T ∧
        (∀ j, p.weight j ≤ B j) ∧
        P.Allows p (exp (-A*T)) (exp (-A*T)) ∧ e p ≤ exp (-A*T)^2 := by
  obtain ⟨k, C, hC, H⟩ := P.quantitative (coarse G)
  obtain ⟨E, hE, eb⟩ := he.bound (coarse G)
  let D := max C (E+1)
  have hD : 0 ≤ D := hC.trans (le_max_left ..)
  obtain ⟨B, hB⟩ := approx h hA (k+1) D hD
  refine ⟨B, hB.mono ?_⟩
  rintro T ⟨p, q, pl, hp, symm, hm, box, weights, ql, hn, small⟩
  refine ⟨p, pl, hp, symm, hm, box, weights, ?_⟩
  have ha : (1:ℝ)/4 ≤ 4 := by norm_num
  have est (j : ℕ) (hj : j ≤ k+1) (F : ℝ) (hf : F ≤ D) :
      F * q.size (1/4) j ≤ exp (-A*T) :=
    (mul_le_mul hf (q.size_mono ha le_rfl hj) (q.size_nonneg ha j) hD).trans small
  constructor
  · have good := H _ le_rfl q ql
    rw [div_one, one_pow, one_mul] at good
    have tiny := est k (by omega) C (le_max_left ..)
    exact (good.change hn).mono tiny tiny
  · rw [he.congr hn]
    have tiny := est 1 (by omega) (E+1) (le_max_right ..)
    apply le_trans (eb q ql)
    apply le_trans _ (pow_le_pow_left₀ (mul_nonneg (by linarith) (q.size_nonneg ha 1)) tiny 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
