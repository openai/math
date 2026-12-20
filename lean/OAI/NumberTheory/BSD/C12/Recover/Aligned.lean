module

public import OAI.NumberTheory.BSD.C11.H.Dimension.RotFrame
public import OAI.NumberTheory.BSD.C12.Recover.Scores
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C12.Recover
open C11
open scoped Quaternion Topology

variable {a : ℕ}

abbrev Col (a : ℕ) := Fin (4*a)

/-- Output type of the joint label after splitting the rotation. -/
abbrev Snapshot (a : ℕ) := Roster a × Rot a

/-- Aligned roster. -/
def aligned (x : Snapshot a) : Roster a :=
  fun i => x.2 (x.1 i)

@[fun_prop] lemma continuous_aligned : Continuous (aligned (a := a)) := by
  unfold aligned
  fun_prop

/-- Observable data on pair of snapshots. -/
def photo (p : Snapshot a × Snapshot a) : Photo a :=
  (p.1.1, p.2.1, p.1.2⁻¹ * p.2.2)

@[fun_prop] lemma continuous_photo : Continuous (photo (a := a)) := by
  unfold photo
  fun_prop

lemma aligned_indep (x : Snapshot a) (h : LinearIndependent ℝ x.1) :
    LinearIndependent ℝ (aligned x) :=
  h.map' x.2.iso.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr x.2.iso.injective)

def sent (z : ℍ) (y : Roster a) : (Col a → ℝ) →ₗ[ℝ] Multi a :=
  (Multi.action.flip z).comp (Fintype.linearCombination ℝ y)

lemma sent_apply (z : ℍ) (y : Roster a) (t) :
    sent z y t = (∑ i, t i • y i) ⬝ᵣ z := rfl

lemma sent_rvec (z : ℍ) (y : Roster a) (t) :
    sent z y (rvec t) = Roster.eval z t y := by
  simp [sent_apply, Roster.eval, rvec_apply, Int.cast_smul_eq_zsmul]

lemma sent_bijective {z : ℍ} (hz : z ≠ 0) {y : Roster a} (hy : LinearIndependent ℝ y) :
    Function.Bijective (sent z y) := by
  have hd : Module.finrank ℝ (Col a → ℝ) = Module.finrank ℝ (Multi a) := by
    rw [Module.finrank_fintype_fun_eq_card, Multi.finrank, Fintype.card_fin]
  have hi : Function.Injective (sent z y) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro t ht
    rw [sent_apply, ← norm_eq_zero, Multi.norm_rsmul, mul_eq_zero,
      norm_eq_zero, norm_eq_zero] at ht
    exact funext (Fintype.linearIndependent_iff.mp hy t (ht.resolve_right hz))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

lemma continuous_sent (z : ℍ) (t) : Continuous fun y : Roster a => sent z y t := by
  simp_rw [sent_apply]
  fun_prop

lemma continuous_roster (z : ℍ) (t) : Continuous (Roster.eval (a := a) z t) := by
  simpa only [sent_rvec] using continuous_sent (a := a) z (rvec t)

/-- Aligned evaluation. -/
def anchor (z : ℍ) (x : Snapshot a) : (Col a → ℝ) →ₗ[ℝ] Multi a :=
  sent z (aligned x)

lemma continuous_anchor (z : ℍ) (t) : Continuous fun x : Snapshot a => anchor z x t :=
  (continuous_sent z t).comp continuous_aligned

lemma continuous_couple_anchor (z z' : ℍ) (t) :
    Continuous fun p : Snapshot a × Snapshot a => couple (anchor z p.1) (anchor z' p.2) t :=
  ((continuous_anchor z _).comp continuous_fst).add
    ((continuous_anchor z' _).comp continuous_snd)

lemma anchor_single (z : ℍ) (x : Snapshot a) (i) :
    anchor z x (rvec (Pi.single i 1)) = aligned x i ⬝ᵣ z := by
  rw [anchor, sent_rvec]
  simp [Roster.eval, Pi.single_apply, ite_smul]

lemma anchor_smul (c : ℝ) (z : ℍ) (x : Snapshot a) (t) :
    anchor (c • z) x t = c • anchor z x t :=
  Multi.rsmul_smul ..

lemma anchor_rotate (z : ℍ) (x : Snapshot a) (t) :
    anchor z x t = x.2 (sent z x.1 t) := by
  simp [anchor, sent_apply, map_sum, aligned, map_smul]

lemma norm_anchor (z : ℍ) (x : Snapshot a) (t) :
    ‖anchor z x t‖ = ‖sent z x.1 t‖ := by rw [anchor_rotate]; exact x.2.iso.norm_map _

lemma norm_anchor_rvec (z : ℍ) (x : Snapshot a) (t) :
    ‖anchor z x (rvec t)‖ = ‖Roster.eval z t x.1‖ := by rw [norm_anchor, sent_rvec]

lemma anchor_bijective {z : ℍ} (hz : z ≠ 0) {x : Snapshot a}
    (hx : LinearIndependent ℝ x.1) :
    Function.Bijective (anchor z x) :=
  sent_bijective hz (aligned_indep _ hx)

/-- Observable linear evaluation. -/
def stereo (z z' : ℍ) (y : Photo a) : (Col a ⊕ Col a → ℝ) →ₗ[ℝ] Multi a :=
  couple (sent z y.1)
    (y.2.2.iso.toLinearEquiv.toLinearMap.comp (sent z' y.2.1))

lemma stereo_apply (z z' : ℍ) (y : Photo a) (t) :
    stereo z z' y t =
      sent z y.1 (t ∘ Sum.inl) + y.2.2 (sent z' y.2.1 (t ∘ Sum.inr)) := rfl

lemma stereo_rvec (z z' : ℍ) (y : Photo a) (t) :
    stereo z z' y (rvec t) = Photo.eval z z' (t ∘ Sum.inl) (t ∘ Sum.inr) y := by
  unfold Photo.eval
  rw [← sent_rvec, ← sent_rvec]
  rfl

lemma continuous_stereo (z z' : ℍ) (t) :
    Continuous fun y : Photo a => stereo z z' y t := by
  simp_rw [stereo_apply, sent_apply]
  fun_prop

lemma continuous_photo_eval (z z' : ℍ) (t t') :
    Continuous (Photo.eval (a := a) z z' t t') := by
  unfold Photo.eval
  simp_rw [← sent_rvec, sent_apply]
  fun_prop

lemma stereo_rotate (z z' : ℍ) (p : Snapshot a × Snapshot a) (t) :
    couple (anchor z p.1) (anchor z' p.2) t =
      p.1.2 (stereo z z' (photo p) t) := by
  simp [stereo_apply, couple_apply, anchor_rotate, photo, map_add]

lemma norm_couple_anchor (z z' : ℍ) (p : Snapshot a × Snapshot a) (t) :
    ‖couple (anchor z p.1) (anchor z' p.2) t‖ =
      ‖stereo z z' (photo p) t‖ := by
  rw [stereo_rotate]
  exact p.1.2.iso.norm_map _

lemma norm_couple_anchor_rvec (z z' : ℍ) (p : Snapshot a × Snapshot a) (t) :
    ‖couple (anchor z p.1) (anchor z' p.2) (rvec t)‖ =
      ‖Photo.eval z z' (t ∘ Sum.inl) (t ∘ Sum.inr) (photo p)‖ := by
  rw [norm_couple_anchor, stereo_rvec]

open MeasureTheory Filter Set

/-- Properties of snapshot law in the recovery step. -/
structure FrameLaw (μ : Measure (Snapshot a)) : Prop where
  ne_zero : μ ≠ 0
  compact : ∃ K, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K
  indep : ∀ᵐ x ∂μ, LinearIndependent ℝ x.1

variable {μ : Measure (Snapshot a)}

lemma frameLaw_of_fst {ν : Measure (Roster a)} (h : μ.map Prod.fst = ν)
    (hc : IsCompact ν.support)
    (hi : ∀ y ∈ ν.support, LinearIndependent ℝ y) (hne : μ ≠ 0) :
    FrameLaw μ := by
  have hae : ∀ᵐ x ∂μ, x.1 ∈ ν.support := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [h]
    exact Measure.support_mem_ae
  exact ⟨hne,
    ⟨ν.support ×ˢ univ, hc.prod isCompact_univ, hae.mono fun _ hx => ⟨hx, trivial⟩⟩,
    hae.mono fun _ hx => hi _ hx⟩

lemma FrameLaw.basis (h : FrameLaw μ) {z : ℍ} (hz : z ≠ 0) :
    ∀ᵐ x ∂μ, Function.Bijective (anchor z x) :=
  h.indep.mono fun _ hx => anchor_bijective hz hx

variable [IsFiniteMeasure μ]

lemma FrameLaw.integrable (h : FrameLaw μ) {f : Snapshot a → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨K, hc, hk⟩ := h.compact
  rw [← Measure.restrict_eq_self_of_ae_mem hk]
  exact hf.continuousOn.integrableOn_compact hc

lemma FrameLaw.integrable_prod (h : FrameLaw μ)
    {f : Snapshot a × Snapshot a → ℝ} (hf : Continuous f) :
    Integrable f (μ.prod μ) := by
  obtain ⟨K, hc, hk⟩ := h.compact
  have hKK : ∀ᵐ p ∂μ.prod μ, p ∈ K ×ˢ K :=
    (Measure.quasiMeasurePreserving_fst.ae hk).and (Measure.quasiMeasurePreserving_snd.ae hk)
  rw [← Measure.restrict_eq_self_of_ae_mem hKK]
  exact hf.continuousOn.integrableOn_compact (hc.prod hc)

/-- A snapshot event small enough to approximate a given roster.
Tolerances scale automatically with probe norms. -/
structure TightEvent (μ : Measure (Snapshot a)) (v : Roster a)
    (ε : ℝ) (s : Set (Snapshot a)) : Prop where
  meas : MeasurableSet s
  pos : 0 < μ.real s
  bound (i j) (z z' : ℍ) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    |‖aligned x i ⬝ᵣ z + aligned y j ⬝ᵣ z'‖^2 -
      ‖v i ⬝ᵣ z + v j ⬝ᵣ z'‖^2| ≤ ε * (‖z‖ + ‖z'‖)^2

omit [IsFiniteMeasure μ] in
lemma TightEvent.unary {v ε s} (h : TightEvent μ v ε s) (i) (z : ℍ) {x} (hx : x ∈ s) :
    |‖aligned x i ⬝ᵣ z‖^2 - ‖v i ⬝ᵣ z‖^2| ≤ ε * ‖z‖^2 := by
  simpa using h.bound i i z 0 hx hx

private lemma dist_term {u v : Roster a} {δ : ℝ} (h : dist u v ≤ δ) (i) (z : ℍ) :
    dist (u i ⬝ᵣ z) (v i ⬝ᵣ z) ≤ δ * ‖z‖ := by
  rw [dist_eq_norm,
    show u i ⬝ᵣ z - v i ⬝ᵣ z = (u i - v i) ⬝ᵣ z from
      (map_sub (Multi.action.flip z) _ _).symm,
    Multi.norm_rsmul, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_right ((dist_le_pi_dist ..).trans h) (norm_nonneg _)

private lemma sq_bound (A B : Multi a) {ε δ C r : ℝ}
    (hc : δ * (2*C+δ) ≤ ε)
    (hb : ‖B‖ ≤ C*r) (hd : dist A B ≤ δ*r) :
    |‖A‖^2 - ‖B‖^2| ≤ ε*r^2 := by
  have he : |‖A‖ - ‖B‖| ≤ δ*r := (abs_norm_sub_norm_le _ _).trans (by rwa [← dist_eq_norm])
  have hadd : ‖A‖ + ‖B‖ ≤ (2*C+δ)*r := by cash only [hb, he]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖A‖ + ‖B‖)]
  exact (mul_le_mul hadd he (abs_nonneg _) (le_trans (by positivity) hadd)).trans
    (by cash only [hc])

lemma FrameLaw.exists_tight (h : FrameLaw μ) :
    ∃ v, LinearIndependent ℝ v ∧ ∀ ε, 0 < ε → ∃ s, TightEvent μ v ε s := by
  have : NeZero μ := ⟨h.ne_zero⟩
  obtain ⟨x₀, hi, hs⟩ := (h.indep.and (show ∀ᵐ x ∂μ, x ∈ μ.support from
    Measure.support_mem_ae)).exists
  let v := aligned x₀
  refine ⟨v, aligned_indep x₀ hi, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hc⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (2*‖v‖+δ) ≤ ε := by
    have ht : Tendsto (fun δ : ℝ => δ * (2*‖v‖+δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.mul (tendsto_const_nhds (x := 2*‖v‖) |>.add tendsto_id)) :
        Tendsto _ (𝓝[>] (0:ℝ)) _)
    exact (eventually_mem_nhdsWithin.and (ht.eventually (ge_mem_nhds hε))).exists
  have ho : IsOpen (aligned ⁻¹' Metric.ball v δ) :=
    Metric.isOpen_ball.preimage continuous_aligned
  refine ⟨_, ho.measurableSet, ENNReal.toReal_pos ?_ (measure_ne_top _ _), ?_⟩
  · exact ne_of_gt <| (Measure.mem_support_iff_forall _).mp hs _
      (ho.mem_nhds (Metric.mem_ball_self hδ))
  intro i j z z' x y hx hy
  refine sq_bound _ _ hc ?_ ?_
  · apply (norm_add_le ..).trans
    rw [Multi.norm_rsmul, Multi.norm_rsmul, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm ..) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm ..) (norm_nonneg _))
  · rw [mul_add]
    exact (dist_add_add_le ..).trans (add_le_add
      (dist_term (Metric.mem_ball.mp hx).le _ _)
      (dist_term (Metric.mem_ball.mp hy).le _ _))

end OAI.NumberTheory.BSD.C12.Recover
