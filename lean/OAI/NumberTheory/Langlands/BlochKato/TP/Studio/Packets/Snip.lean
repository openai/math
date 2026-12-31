module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tiny
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTrim

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open Real (exp log)
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : ℕ → Type}

namespace Packets

variable (P : Packets K)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma envelope (p : Seam K) {T : ℝ} (h : 0 ≤ T) :
    p - p.trim T ≤ p.weight 0 • P.tail T ∧ p.trim T - p ≤ p.weight 0 • P.tail T := by
  have c (z) : |p z - p.trim T z| ≤ p.weight 0 * P.tail T z := by
    rcases le_total |z.1.toAdd| T with l|l
    · rw [p.trim_eq l,sub_self,abs_zero]
      exact mul_nonneg (p.weight_nonneg 0) (P.tail_nonneg T z)
    · rw [Seam.trim_apply, ← one_sub_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (Window.lamp_le_one ..))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (Window.lamp_nonneg h _))).trans
        (P.abs_le_tail _ l)
  refine ⟨fun z => ?_,fun z => ?_⟩ <;>
    rw [Seam.sub_apply, Seam.smul_apply]
  · exact (le_abs_self _).trans (c z)
  · exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact c z)

private lemma cost (p : Seam K) {T r : ℝ} (h : 0 ≤ T) (hr : 0 < r)
    (l : 2 * p.weight 0 * P.veil.weight 0 * r ≤ exp T) :
    (p.weight 0 • P.tail T).mass ≤ r⁻¹ ∧ (p.weight 0 • P.tail T).flip.mass ≤ r⁻¹ := by
  have k {x y : ℝ} (hx : x ≤ 2 * exp (-(7/2*T)) * y) (hy : y ≤ P.veil.weight 0) :
      p.weight 0 * x ≤ r⁻¹ := by
    have a := hx.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left a (p.weight_nonneg 0))
    rw [Real.exp_neg, show ∀ w v u : ℝ, w * (2 * u⁻¹ * v) = 2*w*v / u from
      fun _ _ _ => by rw [div_eq_mul_inv]; ring, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) hr, one_mul]
    exact l.trans (Real.exp_le_exp.mpr (by linarith))
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact ⟨k (P.tail_masses h).1 ((le_abs_self _).trans (P.veil.abs_mass_le 0)),
    k (P.tail_masses h).2 ((le_abs_self _).trans (P.veil.abs_flip_mass_le 0))⟩

/-- Arbitrarily cheap short approximation with both-sided null error guard. If p effective,
the approximation is an effective subpiece. -/
lemma snip (p : HS I K) (r : HB I) :
    ∃ v ∈ P.hnull I, ∃ q : HS I K,
      0 ≤ v ∧ HS.mass v ≤ r.recip ∧ HS.mass (turn v) ≤ r.recip ∧
      q.Short ∧ p - v ≤ q ∧ q ≤ p + v ∧ (0 ≤ p → 0 ≤ q ∧ q ≤ p) := by
  let D : RowSeq I ℝ := fun n i =>
    max (2 * (reps p n i).weight 0 * P.veil.weight 0 * max (reps r n i) 1) 1
  have qD : RowQP D := ((((RowQP.const _).mul (p.fit.weight 0)).mul (.const _)).mul
    (r.qp.max .one)).max .one
  let T : RowSeq I ℝ := fun n i => log (D n i)
  have hT (n i) : 0 ≤ T n i := Real.log_nonneg (le_max_right ..)
  have eT (n i) : exp (T n i) = D n i :=
    Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right ..))
  have ht := HT.draw_mk T (qD.congr (Eventually.of_forall fun n i => by
    rw [abs_of_nonneg (hT n i), eT]))
  have hv : SeamFit (fun n i => P.tail (T n i)) := by
    refine ⟨fun j => (RowQP.const (2 * P.veil.weight j)).of_abs_le ?_,
      _, Eventually.of_forall (fun _ _ => P.tail_level _)⟩
    refine Eventually.of_forall fun n i => ?_
    rw [abs_of_nonneg (Seam.weight_nonneg ..)]
    exact P.tail_weight (hT n i) j
  have hq : SeamFit (fun n i => (reps p n i).trim (T n i)) := by
    obtain ⟨U,hU⟩ := p.fit.level
    refine ⟨fun j => ((RowQP.const (Seam.tariff j)).mul (p.fit.weight j)).of_abs_le ?_,
      U,hU.mono fun _ h i => (h i).trim _⟩
    refine Eventually.of_forall fun n i => ?_
    rw [abs_of_nonneg (Seam.weight_nonneg ..)]
    exact Seam.weight_trim ..
  have dv := ((draw p).weight 0).smul (HS.draw_mk _ hv)
  have dq := HS.draw_mk _ hq
  have k (n i) := cost P (reps p n i) (hT n i)
    (lt_of_lt_of_le zero_lt_one (le_max_right (reps r n i) 1))
    (by rw [eT]; exact le_max_left ..)
  refine ⟨reel dv, ?_, reel dq, ?_, ?_, ?_, ?_, ?_, ?_, fun hp => ⟨?_,?_⟩⟩
  · ultra with n i
    exact P.null.smul_mem _ (P.tail_mem _)
  · ultra with n i
    intro z; rw [Seam.smul_apply]
    exact mul_nonneg (Seam.weight_nonneg ..) (P.tail_nonneg _ z)
  · ultra with n i; exact (k n i).1
  · ultra with n i; exact (k n i).2
  · apply HS.InBox.short (t := reel ht + HT.const I 1)
    ultra with n i
    exact Seam.trim_box _ (hT n i)
  · ultra with n i
    exact sub_le_comm.mp (envelope P _ (hT n i)).1
  · ultra with n i
    exact sub_le_iff_le_add'.mp (envelope P _ (hT n i)).2
  · ultra [hp] with n hp i
    exact Seam.trim_nonneg (hp i) (hT n i)
  · ultra [hp] with n hp i
    exact Seam.trim_le (hp i) _

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
