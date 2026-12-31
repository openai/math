module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.ColumnSchedule
public import OAI.Analysis.AsymptoticField.ISum
public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase

/-!
# Clock and mesh arithmetic

Used throughout; `extrapolate` in particular for the residue computation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-! ## Slow list -/

namespace Scroll

def weight (i) := twig.weight (twig.count.right i)

lemma sign_abs (i) : |sign i| = 1 := by unfold sign side; split <;> simp
lemma sign_norm (i) : ‖sign i‖ = 1 := by unfold sign side; split <;> simp

lemma ni_sign : NearlyInternalOn sign clocks.idx :=
  (signs.ni_left twig.count).ite_int_eq (.const _)
    (fun _ hi => (signs.decode twig.count hi).1.1)
    (fun _ _ => zero_mem _) (.const _) (.const _)

private lemma slot : MapsTo twig.count.right clocks.idx twig.count.idx :=
  fun _ hi => (signs.decode twig.count hi).2

lemma ni_weight : NearlyInternalOn weight clocks.idx :=
  twig.weightNI.comp (signs.ni_right twig.count) slot

lemma ni_node : NearlyInternalOn node clocks.idx :=
  twig.nodeNI.comp (signs.ni_right twig.count) slot

variable {i j k : 𝓡}

lemma node_pos (hi : i ∈ clocks.idx) : 0 < node i :=
  lt_of_lt_of_le (by norm_num) (twig.node_mem _ (slot hi)).1

lemma node_norm (hi : i ∈ clocks.idx) : ‖node i‖ = 1 :=
  Quad.norm_sample_eq (twig.node_mem _ (slot hi))

lemma weight_norm (hi : i ∈ clocks.idx) : ‖weight i‖ ≤ 1 :=
  twig.norm_weight _ (slot hi)

private def key (j k) := j * twig.count.n + k

private lemma key_mem (hj : j ∈ signs.idx) (hk : k ∈ twig.count.idx) :
    key j k ∈ clocks.idx :=
  mem_irange_mul_add twig.count.int hj hk

private lemma key_values (hj : j ∈ signs.idx) (hk : k ∈ twig.count.idx) :
    sign (key j k) = side j ∧ node (key j k) = twig.node k ∧
      weight (key j k) = twig.weight k :=
  let ⟨h, h'⟩ := iquot_irem_mul_add _ hj.1 hk
  ⟨congrArg side h, congrArg _ h', congrArg _ h'⟩

lemma rate (r : Scroll) (i) : r.beats.rate i = sign i * (r.l / node i) := rfl

private lemma last : signs.last = 1 := show (2 : 𝓡) - 1 = 1 by norm_num

lemma opposite (r : Scroll) :
    ∃ i ∈ r.beats.keys, ∃ j ∈ r.beats.keys, r.beats.rate j = -r.beats.rate i := by
  have hk := twig.count.zero_idx
  have hj : 1 ∈ signs.idx := last ▸ signs.last_mem
  have hi := signs.zero_idx
  refine ⟨_, key_mem hi hk, _, key_mem hj hk, ?_⟩
  obtain ⟨si, ni, -⟩ := key_values hi hk
  obtain ⟨sj, nj, -⟩ := key_values hj hk
  rw [rate, rate, si, sj, ni, nj]
  simp [side]

private lemma pair (f : 𝓡 → 𝓡) : isum 0 1 f = f 0 + f 1 := by
  classical
  rw [isum_eq_finite (s := {0, 1})]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl)
    · exact ⟨cInt.zero_mem, le_rfl, zero_le_one⟩
    · exact ⟨cInt.one_mem, zero_le_one, le_rfl⟩
  · rintro i ⟨hi, hx, hy⟩ hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have e := (cInt_succ_le_iff cInt.zero_mem hi).mpr (hx.lt_of_ne (Ne.symm hn.1))
    rw [zero_add] at e
    exact (hn.2 (hy.antisymm e)).elim

variable {r : Scroll}

/-- Convert a sum over slow clocks back to the two extrapolations. -/
lemma extrapolate {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f r.beats.keys) {g : 𝓡 → 𝓡 → 𝓡}
    (he : ∀ i ∈ r.beats.keys, f i = weight i * g (sign i) (node i)) :
    isum 0 r.beats.last f = twig.apply (g 1) + twig.apply (g (-1)) := by
  rw [show r.beats.last = signs.n * twig.count.n - 1 from rfl]
  refine (isum_blocks signs.int twig.count.int signs.pos.le twig.count.pos.le hf).trans
    ((isum_congr (g := fun j => twig.apply (g (side j))) (fun j hj =>
      isum_congr (fun k hk => ?_))).trans ?_)
  · change f (key j k) = twig.weight k * g (side j) (twig.node k)
    obtain ⟨s, n, w⟩ := key_values hj hk
    rw [he _ (key_mem hj hk), s, n, w]
  · change isum 0 signs.last _ = _
    rw [last, pair]
    simp [side]

end Scroll

open Scroll in
lemma ni_slowBeats (l) : NearlyInternalOn (slowBeats l).rate (slowBeats l).keys :=
  ni_sign.mul ((NearlyInternalOn.const _).div ni_node (fun _ hi => (node_pos hi).ne'))

open Scroll in
lemma norm_slowBeats {l i} (hi : i ∈ (slowBeats l).keys) :
    ‖(slowBeats l).rate i‖ = ‖l‖ := by
  change ‖sign i * (l / node i)‖ = _
  rw [norm_mul, norm_div, sign_norm, node_norm hi, one_mul, div_one]

open Scroll in
lemma slow_last (l) :
    0 ≤ (slowBeats l).last ∧ (slowBeats l).last ∈ cInt ∧ ‖(slowBeats l).last‖ ≤ 1 := by
  refine ⟨clocks.last_mem.2.1, clocks.last_mem.1,
    (norm_mono clocks.last_mem.2.1 (clocks.lt clocks.last_mem).le).trans ?_⟩
  change ‖2 * twig.count.n‖ ≤ 1
  rw [norm_mul, twig.norm_count, norm_ofNat_col, one_mul]

/-! ## Fast list -/

theorem slowing : SmallLag clogN⁻¹ := by
  refine ⟨inv_pos.mpr clogN_pos, fun r hr => ?_, by rw [norm_inv, norm_clogN, inv_one]⟩
  rw [mul_one, add_comm, ← lt_sub_iff_add_lt, ← fixed_one, ← fixed_sub]
  rw [inv_lt_comm₀ clogN_pos (by
    rw [← fixed_zero]; exact fixed_lt.mpr (sub_pos.mpr hr)), ← fixed_inv]
  exact fixed_lt_clogN _

lemma SmallLag.norm_add {κ} (h : SmallLag κ) : ‖1 + κ‖ = 1 :=
  le_antisymm ((IsUltrametricDist.norm_add_le_max ..).trans (max_le norm_one.le h.2.2.le))
    (norm_one.symm.trans_le (norm_mono zero_le_one (le_add_of_nonneg_right h.1.le)))

lemma ni_fastBeats (l κ) : NearlyInternalOn (fastBeats l κ).rate (fastBeats l κ).keys :=
  (NearlyInternalOn.ite_int_eq .id (.const _) (fun _ hi => hi.1) (fun _ _ => cInt.zero_mem) (.const _)
    (NearlyInternalOn.ite_int_eq .id (.const _) (fun _ hi => hi.1.1) (fun _ _ => cInt.one_mem)
      (.const _) (.const _))).mul (.const _)

lemma norm_fastBeats (l) {κ} (h : SmallLag κ) (i) :
    ‖(fastBeats l κ).rate i‖ = ‖l‖ := by
  simp only [fastBeats, fastCoeff]
  split_ifs <;> simp [norm_mul, h.norm_add]

lemma abs_fastBeats (l) {κ} (h : SmallLag κ) (i) :
    |(fastBeats l κ).rate i| ≤ |l| := by
  simp only [fastBeats, fastCoeff]
  split_ifs
  · rw [one_mul]
  · rw [abs_mul, abs_inv]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (inv_le_one_of_one_le₀ ((le_add_of_nonneg_right h.1.le).trans (le_abs_self _)))
  · rw [neg_one_mul, abs_neg]

/-! ## Mesh -/

namespace Mesh

private lemma ni_inv {S : Set 𝓡} (h : ∀ i ∈ S, i ∈ cInt) :
    NearlyInternalOn (fun i => i⁻¹) S := by
  have hn : NearlyInternalOn (fun i => if i = 0 then 0 else i⁻¹) S :=
    NearlyInternalOn.ite_int_eq .id (.const _) h (fun _ _ => cInt.zero_mem) (.const _)
      (NearlyInternalOn.id.inv (fun _ hi => hi.2))
  exact hn.congr (fun i _ => by by_cases hi : i = 0 <;> simp [hi])

lemma ni_slope (m : Mesh) : NearlyInternalOn m.slope m.keys := by
  unfold slope
  cases m.bend with
  | none => exact NearlyInternalOn.id.mul (.const _)
  | some ε =>
    simp only [mul_inv]
    exact (NearlyInternalOn.const _).sub ((ni_inv (fun _ hi => hi.1)).mul (.const _))

lemma ni_width (m : Mesh) : NearlyInternalOn m.width m.keys := by
  unfold width
  cases m.bend with
  | none => exact NearlyInternalOn.const _
  | some ε =>
    simp only [div_eq_mul_inv, ← inv_pow, mul_inv]
    exact (NearlyInternalOn.const _).mul (((ni_inv (fun _ hi => hi.1)).mul (.const _)).pow 2)

end Mesh

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
