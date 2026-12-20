module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagConeMetric
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.NumberTheory.HeckeWeil.G.GaussLaw
import OAI.NumberTheory.HeckeWeil.AR.ClipMetric

/-!
# Flag limits for fixed laws

For transport of books. Even with unbounded scores, cut limits are
exact at every level when all marginal laws are the same. To pass
metrics we approximate by clipping, with uniform control of second
moment tails (here by equality of second moments and approximation
of the limit flag).
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology MeasureTheory Set

variable {ι : Type*} {l : Filter ι}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, FTh (L i)]
variable {M : Type*} [RankLat M] [FTh M]
variable (c : RankCone l L M)
variable {x y z : ∀ i, F (L i)} {μ ν ρ : Measure ℝ}

/-- A family of flags with a fixed size law (marginal score distribution). -/
@[expose] def FixedLaw (l : Filter ι) (x : ∀ i, F (L i)) (μ : Measure ℝ) : Prop :=
  ∀ᶠ i in l, displ 0 (x i) = μ

attribute [local instance] cutTheoryCone

private local instance lawTheory {N : Type*} [RankLat N] [FTh N] : LawTheory (F N) :=
  (FTh.theory N).laws _

section Exact

variable [l.NeBot]

omit [FTh M] in
private lemma fixed_tail (hx : FixedLaw l x μ) (t : ℝ) :
    μ.real (Ici t) = len (c.lim (fun i => cut (x i) t)) :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr' (hx.mono fun i hi => by rw [← hi, tail_displ]))
    (c.tendsto_len' _)

/-- Every cut is transported, even at atoms. -/
lemma cut_limF_fixedLaw (hx : FixedLaw l x μ) (t : ℝ) :
    cut (c.limF x) t = c.lim (fun i => cut (x i) t) := by
  let f s := c.lim fun i => cut (x i) s
  have anti : Antitone f := fun _ _ h => c.monotone fun i => antitone_cut (x i) h
  obtain ⟨j, hj⟩ := hx.exists
  have mass : μ.real univ = total M :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (hx.mono fun i hi => by rw [← hi, displ_mass, rate_F]))
      c.tendsto_total'
  rw [← hj, displ_mass, rate_F] at mass
  have length' (s) : len (f s) = len (cut (x j) s) := by
    rw [← tail_displ, hj, c.fixed_tail hx]
  have left (s) : ContinuousWithinAt f (Iic s) s := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply (tendsto_iff_dist_tendsto_zero.mp (cut_left (x j) s)).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [dist_comm, dist_rank_of_le (antitone_cut (x j) ha),
        dist_comm, dist_rank_of_le (anti ha), length', length']
  have hf : IsFil f := by
    refine ⟨anti, left, ?_⟩
    simpa only [tailLen, length', ← mass] using! (isFil_cut (x j)).tail
  have e : c.level x = f := by
    funext s
    apply le_antisymm
    · apply ge_of_tendsto ((left s).mono Iio_subset_Iic_self)
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact iInf₂_le a ha
    · exact le_iInf₂ fun _ h => anti h.le
  rw [limF, e, cut_assemble hf]

lemma displ_zero_limF (hx : FixedLaw l x μ) :
    displ 0 (c.limF x) = μ := by
  obtain ⟨j, hj⟩ := hx.exists
  have : IsFiniteMeasure μ := hj ▸ inferInstanceAs (IsFiniteMeasure (displ 0 (x j)))
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := μ), tail_displ,
    c.cut_limF_fixedLaw hx, c.fixed_tail hx]

lemma limF_clip_fixedLaw (hx : FixedLaw l x μ) {a b : ℝ} (hab : a ≤ b) :
    c.limF (fun i => clip (x i) a b) = clip (c.limF x) a b := by
  apply c.limF_eq_of_cut (uniform_clip x hab)
  intro t
  simp_rw [cut_clip]
  split
  · exact c.lim_top
  split
  · exact (c.cut_limF_fixedLaw hx t).symm
  exact c.lim_bot

private lemma fixed_size_sq (hx : FixedLaw l x μ) :
    Tendsto (fun i => size (x i) ^ 2) l (𝓝 (size (c.limF x) ^ 2)) :=
  tendsto_const_nhds.congr' (hx.mono fun i hi => by
    dsimp only
    rw [← tight_iff_second.mp (bt_tight _), ← tight_iff_second.mp (bt_tight _), hi,
      c.displ_zero_limF hx])

end Exact

section Approx

/-- In the closure of the graph of limF on uniformly bounded flags. -/
private def Approx (x : ∀ i, F (L i)) (p : F M) : Prop :=
  ∀ ε > (0 : ℝ), ∃ z : ∀ i, F (L i),
    Uniform l z ∧ dist p (c.limF z) ≤ ε ∧ ∀ᶠ i in l, dist (x i) (z i) ≤ ε

variable [l.NeBot] {p q : F M}

private lemma clip_bound {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    {X : Type*} [WBT X] (u : X) : size u ^ 2 - ε ^ 2 < size (clip u (-t) t) ^ 2 →
    dist u (clip u (-t) t) ≤ ε := by
  have e := (projects_clip u ((neg_nonpos.mpr ht).trans ht)).sq_le
    (show InCap (-t) t (0 : X) from ⟨anchor_nonpos (neg_nonpos.mpr ht), anchor_nonneg ht⟩)
  rw [dist_origin, dist_origin] at e
  intro g
  exact (lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)).le

private lemma approx (hx : FixedLaw l x μ) : c.Approx x (c.limF x) := by
  intro ε hε
  have h := ((bt_tight (c.limF x)).tendsto_clip.size.pow 2).eventually_const_lt
    (sub_lt_self _ (sq_pos_of_pos hε))
  obtain ⟨t, ht, hs⟩ := ((eventually_ge_atTop (0 : ℝ)).and h).exists
  have hnt : -t ≤ t := (neg_nonpos.mpr ht).trans ht
  refine ⟨_, uniform_clip x hnt, ?_, ?_⟩
  · rw [c.limF_clip_fixedLaw hx hnt]
    exact clip_bound ht hε _ hs
  · have v := c.tendsto_size_sq_limF' (uniform_clip x hnt)
    rw [c.limF_clip_fixedLaw hx hnt] at v
    exact (((c.fixed_size_sq hx).sub_const _).eventually_lt v hs).mono
      fun _ hi => clip_bound ht hε _ hi

variable {c}

omit [l.NeBot] in
/-- Uniformly Lipschitz pair observations preserving limits on bounded flags. -/
private lemma pass (hx : c.Approx x p) (hy : c.Approx y q)
    (f : ∀ i, F (L i) → F (L i) → ℝ) (g : F M → F M → ℝ) {k : ℝ} (hk : 0 < k)
    (hf : ∀ᶠ i in l, ∀ a b d e, dist (f i a b) (f i d e) ≤ k * (dist a d + dist b e))
    (hg : ∀ a b d e, dist (g a b) (g d e) ≤ k * (dist a d + dist b e))
    (lim : ∀ a b, Uniform l a → Uniform l b →
      Tendsto (fun i => f i (a i) (b i)) l (𝓝 (g (c.limF a) (c.limF b)))) :
    Tendsto (fun i => f i (x i) (y i)) l (𝓝 (g p q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  let δ := ε / 6 / k
  have hd : 0 < δ := by unfold δ; positivity
  have heq : k * (δ + δ) = ε / 3 := by unfold δ; field_simp; ring
  obtain ⟨a, ua, pa, xa⟩ := hx δ hd
  obtain ⟨b, ub, qb, yb⟩ := hy δ hd
  filter_upwards [xa, yb, hf, Metric.tendsto_nhds.mp (lim _ _ ua ub) _ he]
    with i xi yi fi hi
  apply lt_of_le_of_lt (dist_triangle4 _ (f i (a i) (b i)) (g (c.limF a) (c.limF b)) _)
  have h₁ : dist (f i (x i) (y i)) (f i (a i) (b i)) ≤ ε / 3 :=
    (fi ..).trans ((mul_le_mul_of_nonneg_left (add_le_add xi yi) hk.le).trans_eq heq)
  have h₂ : dist (g (c.limF a) (c.limF b)) (g p q) ≤ ε / 3 :=
    (dist_comm ..).trans_le ((hg ..).trans
      ((mul_le_mul_of_nonneg_left (add_le_add pa qb) hk.le).trans_eq heq))
  exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h₁ hi) h₂).trans_eq (by ring)

private lemma dist_pass (hx : c.Approx x p) (hy : c.Approx y q) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist p q)) := by
  apply pass hx hy (fun _ => dist) dist zero_lt_one
  · exact .of_forall fun _ _ _ _ _ => (dist_dist_dist_le ..).trans_eq (one_mul _).symm
  · exact fun _ _ _ _ => (dist_dist_dist_le ..).trans_eq (one_mul _).symm
  · exact fun _ _ => c.tendsto_dist_limF'

private lemma call_lip {X : Type*} [WBT X] (t : ℝ) {k : ℝ} (hk : Real.sqrt (rate X) ≤ k)
    (a b d e : X) :
    dist (call a b t) (call d e t) ≤ k * (dist a d + dist b e) := by
  rw [Real.dist_eq]
  apply (call_distance ..).trans
  apply (add_le_add (d1_le ..) (d1_le ..)).trans
  rw [← mul_add]
  gcongr

private lemma call_pass (hx : c.Approx x p) (hy : c.Approx y q) (t : ℝ) :
    Tendsto (fun i => call (x i) (y i) t) l (𝓝 (call p q t)) := by
  obtain ⟨k, hk⟩ := exists_gt (Real.sqrt (total M))
  apply pass hx hy (fun _ a b => call a b t) (fun a b => call a b t)
    ((Real.sqrt_nonneg _).trans_lt hk)
  · filter_upwards [c.tendsto_total'.sqrt.eventually_lt_const hk] with i hi
    apply call_lip t
    rw [rate_F]
    exact hi.le
  · apply call_lip t
    rw [rate_F]
    exact hk.le
  · exact fun _ _ u v => c.tendsto_call_limF' u v t

private lemma add_approx (hx : c.Approx x p) (hy : c.Approx y q) :
    c.Approx (fun i => cadd (x i) (y i)) (cadd p q) := by
  intro ε hε
  obtain ⟨a, ua, pa, xa⟩ := hx _ (half_pos hε)
  obtain ⟨b, ub, qb, yb⟩ := hy _ (half_pos hε)
  refine ⟨_, ua.cadd ub, ?_, ?_⟩
  · rw [c.limF_cadd ua ub]
    exact (dist_cadd_le ..).trans ((add_le_add pa qb).trans_eq (add_halves _))
  · filter_upwards [xa, yb] with i xi yi
    exact (dist_cadd_le ..).trans ((add_le_add xi yi).trans_eq (add_halves _))

end Approx

variable [l.NeBot]

lemma tendsto_dist_limF_fixedLaw (hx : FixedLaw l x μ) (hy : FixedLaw l y ν) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist (c.limF x) (c.limF y))) :=
  dist_pass (c.approx hx) (c.approx hy)

lemma tendsto_call_limF_fixedLaw (hx : FixedLaw l x μ) (hy : FixedLaw l y ν) (t : ℝ) :
    Tendsto (fun i => call (x i) (y i) t) l (𝓝 (call (c.limF x) (c.limF y) t)) :=
  call_pass (c.approx hx) (c.approx hy) t

lemma limF_cadd_fixedLaw (hx : FixedLaw l x μ) (hy : FixedLaw l y ν)
    (hz : FixedLaw l z ρ)
    (h : ∀ᶠ i in l, z i = cadd (x i) (y i)) :
    c.limF z = cadd (c.limF x) (c.limF y) :=
  dist_eq_zero.mp <| tendsto_nhds_unique
    (dist_pass (c.approx hz) (add_approx (c.approx hx) (c.approx hy)))
    (tendsto_const_nhds.congr' (h.mono fun _ hi => (dist_eq_zero.mpr hi).symm))

lemma cadd_limF_eq_zero_fixedLaw (hx : FixedLaw l x μ) (hy : FixedLaw l y ν)
    (h : ∀ᶠ i in l, cadd (x i) (y i) = 0) :
    cadd (c.limF x) (c.limF y) = 0 := by
  have f : c.Approx (fun _ => 0) 0 := by
    intro ε hε
    refine ⟨_, uniform_zero, ?_⟩
    simpa [c.limF_zero] using hε.le
  exact dist_eq_zero.mp <| tendsto_nhds_unique
    (dist_pass (add_approx (c.approx hx) (c.approx hy)) f)
    (tendsto_const_nhds.congr' (h.mono fun _ hi => (dist_eq_zero.mpr hi).symm))

open ProbabilityTheory

lemma gaussian_displ_limF [StrikeAPI] (hx : FixedLaw l x μ) (hy : FixedLaw l y ν)
    (h : ∀ᶠ i in l, displ (x i) (y i) =
      gaussianReal 0 (dist (x i) (y i) ^ 2).toNNReal) :
    displ (c.limF x) (c.limF y) =
      gaussianReal 0 (dist (c.limF x) (c.limF y) ^ 2).toNNReal := by
  change displ (c.limF x) (c.limF y) = OAI.NumberTheory.HeckeWeil.G.gauss _
  refine displ_unique (OAI.NumberTheory.HeckeWeil.G.gauss_int _) fun t => ?_
  apply tendsto_nhds_unique (c.tendsto_call_limF_fixedLaw hx hy t)
  apply (((OAI.NumberTheory.HeckeWeil.G.continuous_strike_gauss t).tendsto _).comp
    (c.tendsto_dist_limF_fixedLaw hx hy)).congr'
  filter_upwards [h] with i hi
  rw [← displ_call, hi]
  rfl

end OAI.NumberTheory.BSD.RADCOM.RankCone
