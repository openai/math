module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Stake.PaverPlan
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Angular paving: billing and prices

Finish the angular layout for Paper III §RO (`paves` below).
After the geometry and address logic of `PaverPlan`, verify pricing,
smoothness, and mass by factoring over the latches.

* Square mass fixes are slot-wide (not dependent on tag): each
  factor uses a fresh tick, reserving the marker for the stripe.
  No density approximation or errors enter this computation.
* A larger-than-ordinary set of test directions lets us also
  certify variation from the same jet estimates. Each phase
  fits by the slot schedule. In particular the fine stripe
  (down to pocket scale) fits by the margin on marker angles.
* For assembly in `Weave`, the masks also come with joint NI
  over seat indices in each patch.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.CoupledStages.Reserve.Stake

open PressureFeedback NonlinearStack PolarPhase Analysis.AsymptoticField Set ApertureScript
open Material (Farm)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {l : Reserve.Layout} {i k : ES} {c : Seat}

section Estimate

/-! ## Square mass of the stripe product

At non-marker slots: up to valuation-unit factors (all non-marker blink squares
and the swell square), the mass is the marker stripe square cost.
For the swell lower bound, use that it is linear near zero.
-/

lemma use_swell {x} (hx : x ∈ Icc (1 / 256) (1 / 128)) :
    swell (1 / 8) x = x := by
  have e : EqOn (pulse (1 / 8)) (fun _ => 1) (uIcc 0 x) := by
    rw [uIcc_of_le (by tiny_linarith [hx.1])]
    intro t ht
    exact pulse_one short ((abs_cbar_le 1 t).trans
      (by rw [abs_of_nonneg ht.1]; tiny_linarith [ht.2, hx.2]))
  rw [swell, intervalIntegral_congr e, intervalIntegral_const]
  simp

lemma swell_lo : 1 / 256 * (1 / 256) ^ 2 ≤ coeff (swell (1 / 8)) := by
  nth_rw 1 [show (1 / 256 : 𝓡) = 1 / 128 - 1 / 256 by tiny_linarith]
  refine (((swell_pattern short).reg.ni.pow 2).mono (subset_univ _)).intervalIntegral_rect
    (fun _ _ => sq_nonneg _) (by tiny_linarith) (by tiny_linarith) (by tiny_linarith)
    fun t ht => ?_
  rw [use_swell ht]
  exact pow_le_pow_left₀ (by positivity) ht.1 _

lemma coeff_le {f w} (hf : Pattern w f 1) : ‖coeff f‖ ≤ 1 := by
  refine (norm_intervalIntegral_le (A := 1)
    ((hf.reg.ni.pow 2).mono (subset_univ _)) ?_).trans (by simp)
  intro t _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf.jet t).norm

lemma swell_norm : ‖coeff (swell (1 / 8))‖ = 1 :=
  le_antisymm (coeff_le (swell_pattern short)) (by
    trop [norm_mono (by positivity) swell_lo])

lemma norm_shrink (i : ES) : ‖shrink i‖ = 1 := by
  unfold shrink
  simp only [norm_mul, norm_pow, norm_div, norm_one, norm_ofNat_col, div_one, one_pow, mul_one]

variable [p : Params] (h : l.Valid)
include h

lemma wide_norm (i : ES) : 1 ≤ ‖l.width i‖ := by
  simpa using norm_mono zero_le_one (wide (i := i) h)

section
variable [Separated p]

lemma span_norm (i) : (pr 331 * ‖l.width i‖)⁻¹ ≤ ‖span l i 0‖ := by
  have hr : (pr 330)⁻¹ ≤ ‖radius l i‖ := by
    rw [radius, norm_mul, norm_shrink, one_mul, norm_gap (total h).le]
    unfold pool
    trop [(h.tags false).2.2, (h.tags true).2.2]
  rw [span, ite_eq_left rfl]
  split
  · trop [hr, wide_norm h i]
  rw [pocket, norm_mul, norm_div, norm_gap (zero_le_one.trans (wide h))]
  trop [hr, wide_norm h i]

lemma mass_good (i) :
    0 < mass l i ∧ ‖mass l i‖ ≤ 1 ∧ (pr 331 * ‖l.width i‖)⁻¹ ≤ ‖mass l i‖ := by
  let b k := coeff (blink (span l i k) 0)
  have sp k : 0 < span l i k / 4 := by tiny_linarith [(span_mem h i k).1]
  have bm k : span l i k / 4 ≤ b k := blink_mass (span_mem h i k) (by decide)
  have bu k : ‖b k‖ ≤ 1 := coeff_le (blink_pattern (span_mem h i k) (by decide))
  have bl k : ‖span l i k‖ ≤ ‖b k‖ := by
    simpa only [norm_div, norm_ofNat_col, div_one] using norm_mono (sp k).le (bm k)
  constructor
  · exact mul_pos (Finset.prod_pos (fun k _ => (sp k).trans_le (bm k)))
      (lt_of_lt_of_le (by positivity) swell_lo)
  rw [mass, norm_mul, swell_norm, mul_one, norm_prod]
  have others k (hk : k ≠ 0) : ‖b k‖ = 1 := by
    refine le_antisymm (bu k) (le_trans ?_ (bl k))
    rw [span, ite_eq_right hk, norm_shrink]
  by_cases hz : 0 ∈ latches i
  · rw [Finset.prod_eq_single_of_mem _ hz (fun k _ => others k)]
    exact ⟨bu 0, (span_norm h i).trans (bl 0)⟩
  rw [Finset.prod_eq_one (fun k hk => others k (ne_of_mem_of_not_mem hk hz))]
  exact ⟨le_rfl, by trop [wide_norm h i]⟩

end

/-! ## Square mass really is this product

Each new factor in the product uses a tick in its own slot. -/

omit p h in
lemma stable [Material.Farm] (s) (x : AsymptoticVector3) {θ θ'} (ha : l.Agree i c θ θ') :
    screen l i c s (x, θ) = screen l i c s (x, θ') :=
  congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by
    obtain ⟨hki, hk⟩ := mem_latches.mp hk
    rw [factor, factor, ha k hki hk])

lemma skips (hc : c ∈ l.seats i) {s : Finset ES} (hs : s ⊆ latches i) (hk : k ∉ s)
    (θ : K → 𝓡) (t) :
    ∏ j ∈ s, factor l i c j 0 (θ + Pi.single (tick k) t) =
      ∏ j ∈ s, factor l i c j 0 θ := by
  refine Finset.prod_congr rfl ?_
  intro j hj
  obtain ⟨hji, hj'⟩ := mem_latches.mp (hs hj)
  have ne : EP.slot (tick k) ≠ embE j :=
    fun e => (ne_of_mem_of_not_mem hj hk).symm (Fin.ext (congrArg (@Fin.val 17) e))
  rw [factor, factor, dotProduct_add, dotProduct_single, h.slot _ _ (h.prior hc hji hj') _ ne,
    zero_mul, add_zero]

section
lemma count (hc : c ∈ l.seats i) {s : Finset ES} (hs : s ⊆ latches i) :
    Isle.Weight (fun θ => (∏ j ∈ s, factor l i c j 0 θ) ^ 2)
      (∏ j ∈ s, coeff (blink (span l i j) 0)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_pow]
    exact Isle.Weight.const 1
  | @insert k s hn ih =>
    obtain ⟨hk, hs⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨hki, hk⟩ := mem_latches.mp hk
    simp only [Finset.prod_insert hn, mul_comm _ (∏ _ ∈ s, _)]
    exact (blink_pattern (span_mem h i k) (Nat.zero_le _)).weight_mul
      (ih hs) (tick k) (skips h hc hs hn) (h.tick k _ (h.prior hc hki hk)) (move l i c k)

lemma weight [Material.Farm] (hc : c ∈ l.seats i) {x} (hx : x ∈ yard 6.01) :
    Isle.Weight (fun θ => (tile l i c).shape (x, θ) ^ 2) (mass l i) := by
  have w := (swell_pattern short).weight_mul (count h hc (s := latches i) (by rfl))
    (tick i) (skips h hc (by rfl) (by simp)) (h.tick _ _ hc) 0
  simpa only [mass, coeff, tile, screen, land_one hx, one_mul, sub_zero] using w

end

lemma sound [Material.Farm] (hc : c ∈ l.seats i) (z) :
    Banner.Sound (fun t => (tile l i c).shape (z + t • Banner.e (tick i)))
      (peak l i c z) := by
  refine ((swell_sound short _).scale _).congr fun t => ?_
  have e : z + t • Banner.e (tick i) = (z.1, z.2 + Pi.single (tick i) t) := by
    apply Prod.ext <;> simp [Banner.e, ← Pi.single_smul]
  rw [e]
  simp only [tile, screen]
  rw [dotProduct_add, dotProduct_single, h.tick _ _ hc, one_mul, skips h hc (by rfl) (by simp)]

/-! ## Plate

Use a working banner with the directions enlarged by a
factor of price `pr 366` at latch slots. Foil estimates here
will give both the requested ordinary-direction estimates
and the variation bound via MVT.
-/

omit h
variable [Separated p] {b : Banner K 16}

def gain (i : ES) := if latch i then unitAt 366 else 1

def plate (i : ES) : Banner K 16 where
  W := univ
  slot := EP.slot
  dx := (gain i)⁻¹ • EP.plan.dx
  da := (gain i)⁻¹ • EP.plan.da
  ell := 0
  theta := 0
  grad := 0
  core := univ
  gate := fun _ _ => ∅

lemma cost (i) : 1 ≤ ‖gain i‖ ∧ ‖gain i‖ ≤ pr 366 := by
  unfold gain
  split <;> constructor <;> trop

variable {n : Node 16} {f : Knurl K}

lemma dirs (hu : EP.plan.Uses b) (v) :
    v ∈ (plate i).dirs ↔ ‖b.cap v‖ ≤ ‖gain i‖ := by
  have e : (plate i).cap v = (gain i)⁻¹ • b.cap v := by
    simp only [Banner.cap, plate, hu.dx, hu.da, smul_mul_assoc]; rfl
  change ‖(plate i).cap v‖ ≤ 1 ↔ _
  rw [e, norm_smul, norm_inv, inv_mul_le_iff₀ (zero_lt_one.trans_le (cost i).1), mul_one]

lemma descend (hu : EP.plan.Uses b) (hf : (plate i).Foil n f 1) :
    b.Foil n f 1 :=
  ⟨hf.reg.mono (fun _ _ => ⟨trivial, trivial⟩),
    fun z _ => (hf.jet z ⟨trivial, trivial⟩).mono_set
      (fun v hv => (dirs hu v).mpr (le_trans hv (cost i).1)),
    fun k z _ => hf.loops k z ⟨trivial, trivial⟩,
    fun x _ θ θ' hx => hf.early x trivial θ θ' (by rw [hu.slot] at hx; exact hx)⟩

lemma variation (hu : EP.plan.Uses b) (hf : (plate i).Foil n f 1) (hi : latch i)
    {z z' : Z}
    (hx : ‖b.dx * (z'.1 - z.1)‖ < 1)
    (ha : ‖b.da * (z'.2 - z.2)‖ < 1) :
    ‖f z - f z'‖ ≤ (pr 366)⁻¹ := by
  have hn : gain i ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (cost i).1)
  have mv : gain i • (z' - z) ∈ (plate i).dirs := by
    rw [dirs hu, Banner.cap, Prod.norm_def, max_le_iff, Prod.smul_fst, Prod.smul_snd,
      mul_smul_comm, mul_smul_comm, norm_smul, norm_smul]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) hx.le,
      mul_le_of_le_one_right (norm_nonneg _) ha.le⟩
  have reg : Regular f := hf.reg.mono (fun _ _ => ⟨trivial, trivial⟩)
  rw [norm_sub_rev, ← add_sub_cancel z z']
  exact reg.ni.segment_le reg.diff (fun _ _ => trivial) fun _ _ =>
    ((hf.jet _ ⟨trivial, trivial⟩).dirDerivWithin_of_smul_mem hn mv).norm.trans
      (by rw [gain, ite_eq_left hi, unitAt, norm_cpowN, one_div])

lemma spatial_plate {v} (hv : v ∈ (plate i).xdirs) : ‖v‖ ≤ Real.exp (-p.B 281) := by
  refine (pi_norm_le_iff_of_nonneg (by trop)).mpr fun j => ?_
  have hu : ‖(gain i)⁻¹ * spatial 407 412 j * v j‖ ≤ 1 :=
    (norm_le_pi_norm ((plate i).dx * v) j).trans hv
  rw [norm_mul, norm_mul, norm_spatial] at hu
  split at hu <;> trop [hu, cost i]

/-! ## Angular prices -/

include h

omit [Separated p] in
lemma mark (hc : c ∈ l.seats k) {P : ℝ} (hp : 0 ≤ P)
    (bound : ‖l.mode k c‖ * P ≤ ‖gain i‖⁻¹ * pr (E.row k).da) :
    (plate i).TickMark (tick k) (l.mode k c) P := by
  refine ⟨h.tick _ _ hc, h.integer _ _ hc, h.slot _ _ hc, fun j => ?_⟩
  by_cases hj : EP.slot j = embE k
  · have rate : ‖EP.plan.da j‖ = pr (E.row k).da := by
      cases j with
      | inl j =>
        have : E.slot j = k := Fin.ext (congrArg (@Fin.val 17) hj)
        rw [← this]
        exact norm_cpowN _
      | inr j =>
        have : 11 + (PolarPhase.P.slot j).val = k.val := congrArg Fin.val hj
        omega
    change _ ≤ ‖(gain i)⁻¹ * EP.plan.da j‖
    rw [norm_mul, norm_inv, rate]
    exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) hp).trans bound
  rw [h.slot _ _ hc _ hj, norm_zero, zero_mul]
  exact norm_nonneg _

lemma current (hc : c ∈ l.seats i) {g} (hg : Pattern ‖(1 / 8 : 𝓡)‖ g 1) :
    (plate i).Foil (embE i).succ (fun z => g (l.mode i c ⬝ᵥ z.2)) 1 := by
  rw [norm_div, norm_one, norm_ofNat_col, div_one] at hg
  refine (mark h hc zero_le_one ?_).phase hg (Nat.lt_succ_self _)
  by_cases hi : latch i
  · trop [(h.price _ _ hc).2 hi, cost i, (E.rungs i).1]
  rw [gain, ite_eq_right hi, norm_one, inv_one, one_mul, mul_one]
  exact (h.price _ _ hc).1.le

lemma prior_factor (hc : c ∈ l.seats i) (hn : (embE i).castSucc ≤ n)
    {s} (hs : s ≤ 64) (hki : k < i) (hk : latch k) :
    (plate i).Foil n (fun z => factor l i c k s z.2) 1 := by
  have hc' := h.prior hc hki hk
  have pos := span_mem h i k
  have hp := inv_pos.mpr (norm_pos_iff.mpr pos.1.ne')
  refine (mark h hc' hp.le ?_).subtract hp (by rw [inv_inv]; exact blink_pattern pos hs)
    (lt_of_lt_of_le hki hn) _
  have hm := (h.price _ _ hc').2 hk
  by_cases eq : k = 0
  · subst k
    change _ ≤ _ * pr 398.8
    trop [hm, cost i, h.width i, span_norm h i, wide_norm h i]
  rw [span, ite_eq_right eq, norm_shrink]
  trop [hm, cost i, (E.rungs k).1]

/-! ## Foil costs -/

omit h
variable [Material.Farm] [YardLaws]

lemma tidy_land (s) : (plate i).Foil n (fun z => land i s z.1) 1 := by
  refine Banner.Foil.spatial (g := land i s) ((regular_hem _).after ((RegularOn.const _).mul
    (YardLaws.bands.marker.reg.sub (.const _)))) fun x _ => ?_
  unfold land
  refine (jet_hem ..).comp_ball (((JetBound.const _).mul
    (((YardLaws.jet x).mono_set (fun _ hv => spatial_plate hv)).sub (.const _))).mono ?_)
  rw [← fixed_ofScientific (𝕜 := ℝ), norm_ofNat_col, one_mul]
  exact max_le le_rfl (norm_fixed_le _)

include h

lemma tidy (hc : c ∈ l.seats i) {s} (hs : s ≤ 64) (hn : (embE i).castSucc ≤ n) :
    (plate i).Foil n (screen l i c s) 1 := by
  have mul (f g : Knurl K) (hf : (plate i).Foil n f 1) (hg : (plate i).Foil n g 1) :=
    (hf.mul hg).mono (one_mul 1).le
  refine mul _ _ (tidy_land _) (prod_pi (fun g => (plate i).Foil n g 1)
    (fun k z => factor l i c k s z.2) mul ((Banner.Foil.const 1).mono norm_one.le) ?_)
  intro k hk
  exact prior_factor h hc hn hs (mem_latches.mp hk).1 (mem_latches.mp hk).2

end Estimate

/-! ## Joint smooth-envelope inputs

The mask itself is near-internal jointly in tag/job indices
within a patch: moving a factor just needs NI of the earlier
mode along prior seats (and of the address center).
-/

abbrev Area := (𝓡 × 𝓡) × Z

lemma move_ni (s : Bool) (k : ES) (S : Set Area) :
    NearlyInternalOn (fun q => move l i (s, q.1) k) S := by
  have hp : NearlyInternalOn (fun q => peg l (s, q.1)) S := by
    simp only [peg, tag]
    apply (regular_mark _).ni.after
    change NearlyInternalOn (fun q => (if s then l.tags false else 0) + q.1.1) S
    fun_prop
  simp only [move, center]
  split
  · split
    · exact hp
    · exact (hp.add (.const _)).add
        ((NearlyInternalOn.const _).mul ((regular_mark _).ni.after (by unfold job; fun_prop)))
  · exact .const _

lemma angle_ni {S : Set Area} {m : Area → K → 𝓡} (h : NearlyInternalOn m S) :
    NearlyInternalOn (fun q => m q ⬝ᵥ q.2.2) S := by unfold dotProduct; fun_prop

variable [p : Params] [Separated p] [Material.Farm] [YardLaws] (h : l.Valid)
include h

lemma screen_joint (T i) {r} (hr : r ≤ 64) :
    (l.table i).Joint T (fun c => screen l i c r) := by
  intro s
  unfold screen
  apply NearlyInternalOn.mul
  · exact (tidy_land (i := i) (n := 0) r).reg.ni.comp NearlyInternalOn.id.snd
      (fun _ _ => ⟨trivial, trivial⟩)
  refine prod_pi (fun f => NearlyInternalOn f (l.patch i s ×ˢ T)) (s := latches i)
    (fun k q => factor l i (s, q.1) k r q.2.2)
    (fun _ _ hf hg => hf.mul hg) (.const _) ?_
  intro k hk
  obtain ⟨hki, hk⟩ := mem_latches.mp hk
  refine (blink_pattern (span_mem h _ _) hr).reg.ni.after
    ((angle_ni (m := fun q => l.mode k (prior k (s, q.1))) ?_).sub (move_ni ..))
  by_cases he : k = 0
  · simp only [prior, he, ↓reduceIte]
    exact .const _
  simp only [prior, he, ↓reduceIte]
  refine (h.ni k s).comp (f := fun q : Area => (q.1.1, 0)) (by fun_prop) ?_
  intro q hq
  have hc := h.prior (show (s, q.1) ∈ l.seats i from hq.1) hki hk
  simp only [prior, he, ↓reduceIte] at hc
  exact hc

lemma shape_joint (T i) : (l.table i).Joint T (fun c => (tile l i c).shape) :=
  fun s => (screen_joint h T i (Nat.zero_le _) s).mul
    ((swell_pattern short).reg.ni.after
      (angle_ni ((h.ni i s).comp NearlyInternalOn.id.fst (fun _ hx => hx.1))))

/-! ## Putting the plan into effect -/

public theorem paves : l.Paves (plan l) := by
  have lvl (j : Fin 6) : j.val + 1 ≤ 64 := (show j.val + 1 ≤ 6 from j.isLt).trans (by decide)
  refine ⟨?_, mass_good h, shape_joint h, fun T i j => screen_joint h T i (lvl j)⟩
  intro b hu i c hc
  have inner := tidy h hc (Nat.zero_le _) (show _ ≤ (embE i).succ from Nat.le_succ _)
  have f := fold (l := l) (i := i) (c := c)
  refine
    { mask := fun j => descend hu (tidy h hc (lvl j) le_rfl)
      stable := fun _ _ _ _ => stable _ _
      nest := fun z j k hjk => (f z).higher (Nat.succ_lt_succ hjk) k.isLt
      shore := fun _ => shore (l := l) (i := i) (c := c)
      disjoint := fun _ ha _ hc' => disjoint h hc ha hc'
      laminar := fun _ ha _ => laminar h hc ha
      weak := fun _ ha _ hki hw _ hc' => weak h hc ha hki hw hc'
      shape := descend hu ((inner.mul (current h hc (swell_pattern short))).mono (one_mul 1).le)
      shape_stable := fun x _ _ ha he =>
        congrArg₂ (· * ·) (stable 0 x ha) (congrArg (swell _) he)
      active := fun z ne => (f z).higher (show 0 < 1 by decide) (by decide)
        (left_ne_zero_of_mul ne)
      slope := ?_
      variation := ?_
      sound := sound h hc
      weight := fun _ => weight h hc }
  · intro z
    change |peak l i c z| ≤ 1
    have g := (f z).bound 0 (by decide)
    rw [peak, abs_mul, abs_of_nonneg g.1]
    exact ProductBound.le_one g.2 (abs_nonneg _) (pulse_bound ..)
  · exact fun hi _ _ =>
      variation hu ((inner.mul (current h hc (pulse_pattern short))).mono (one_mul 1).le) hi

end PressureFeedback.CoupledStages.Reserve.Stake

end

end OAI.MathematicalPhysics.NavierStokes
