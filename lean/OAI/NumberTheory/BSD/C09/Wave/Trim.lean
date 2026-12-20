module
public import OAI.NumberTheory.BSD.C09.Wave.AsProfile
public import OAI.NumberTheory.BSD.C08.Diag.Profile
import OAI.NumberTheory.BSD.C09.Wave.Moments
import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Trimming wave sums

Shrink a wave of length `L` symmetrically to length `1+r*(L-1)`.
We use mixed degree `r • q`, giving a strict decrease in angular
density when `0 ≤ r < 1`.

Consequently every wave sum is the limit from inside, pointwise and in
moments and error, of wave sums (`WaveSum.trim`). This is one use of
the strict length cutoff in our formal treatment.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Quaternion Topology

namespace OAI.NumberTheory.BSD.WaveSum

def shave (r L : ℝ) : ℝ := (1 - max r 0) * (L - 1) / 2

def shrinkHom (r : ℝ) : WaveSum →+ WaveSum :=
  lift (fun w => single (max r 0 • w.q)
    (w.a + shave r (w.b-w.a)) (w.b - shave r (w.b-w.a)))

/-- Scale excess length and mixed degree by the same factor (or zero
if negative). -/
def shrink (P : WaveSum) (r : ℝ) : WaveSum := shrinkHom r P

variable (P Q : WaveSum) (r s : ℝ) {G : PhaseGroup} (z : Z G)

theorem shrinkHom_apply : shrinkHom r P = P.shrink r := rfl

theorem shrink_zero : (0 : WaveSum).shrink r = 0 := map_zero (shrinkHom r)

theorem shrink_add : (P + Q).shrink r = P.shrink r + Q.shrink r :=
  map_add (shrinkHom r) _ _

theorem shrink_sum {ι : Type*} (t : Finset ι) (f : ι → WaveSum) :
    (∑ i ∈ t, f i).shrink r = ∑ i ∈ t, (f i).shrink r :=
  map_sum (shrinkHom r) _ _

theorem shrink_single (q : ℍ) (a b : ℝ) :
    (single q a b).shrink r =
      single (max r 0 • q) (a + shave r (b-a)) (b - shave r (b-a)) := by
  by_cases hq : q = 0
  · simp [hq, shrink_zero]
  rcases lt_or_ge 1 (b-a) with hl | hl
  · exact lift_single _ hl hq
  rw [single_short _ hl, shrink_zero, single_short _ (by cash unfold [shave])]

theorem shrink_nonpos {r : ℝ} (hr : r ≤ 0) : P.shrink r = 0 := by
  induction P <;> simp [*, shrink_zero, shrink_add, shrink_single]

theorem shrink_one : P.shrink 1 = P := by
  induction P <;> simp [*, shrink_zero, shrink_add, shrink_single, shave]

theorem shrink_shrink {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (P.shrink r).shrink s = P.shrink (s*r) := by
  induction P with
  | zero => simp [shrink_zero]
  | add => simp [shrink_add, *]
  | single =>
    simp only [shrink_single, shave, max_eq_left hr, max_eq_left hs,
      smul_smul, max_eq_left (mul_nonneg hs hr)]
    congr 1 <;> ring

theorem shrink_star : (star P).shrink r = star (P.shrink r) := by
  induction P with
  | zero => simp [shrink_zero]
  | add => simp [shrink_add, *]
  | single =>
    simp only [shrink_single, shave, star_single, Quaternion.star_smul]
    congr 1 <;> ring

theorem shrink_smul : (s • P).shrink r = s • P.shrink r := by
  induction P with
  | zero => simp [shrink_zero]
  | add => simp [shrink_add, smul_add, *]
  | single =>
    simp only [shrink_single, smul_single]
    rw [smul_comm]

theorem shrink_tr : (P.tr z).shrink r = (P.shrink r).tr z := by
  induction P with
  | zero => simp [shrink_zero]
  | add => simp [shrink_add, *]
  | single =>
    simp only [shrink_single, shave, tr_single, smul_mul_assoc]
    congr 1 <;> ring

theorem shrink_tl : (P.tl z).shrink r = (P.shrink r).tl z := by
  induction P with
  | zero => simp [shrink_zero]
  | add => simp [shrink_add, *]
  | single =>
    simp only [shrink_single, shave, tl_single, mul_smul_comm]
    congr 1 <;> ring

theorem shrink_shift : (P.shift s).shrink r = (P.shrink r).shift s :=
  shrink_tr ..

theorem shrink_weight (t : ℝ) :
    (P.weight s t).shrink r = (P.shrink r).weight s t := by
  rw [weight, shrink_smul, shrink_shift, weight]

private theorem length {a b r : ℝ} (hl : 1 < b-a) (hr : 0 < r) :
    1 < b - shave r (b-a) - (a + shave r (b-a)) := by
  cash unfold [shave]

theorem q_shrink : (P.shrink r).q = max r 0 • P.q := by
  rcases le_or_gt r 0 with hr | hr
  · simp [shrink_nonpos _ hr, hr]
  induction P with
  | zero => simp [shrink_zero]
  | add => simp [shrink_add, smul_add, *]
  | single q a b hl _ =>
    rw [shrink_single, q_single _ (length hl hr), q_single _ hl]

theorem amp_shrink : (P.shrink r).amp = max r 0 * P.amp := by
  rcases le_or_gt r 0 with hr | hr
  · simp [shrink_nonpos _ hr, hr]
  induction P with
  | zero => simp [shrink_zero]
  | add => simp [shrink_add, mul_add, *]
  | single q a b hl _ =>
    rw [shrink_single, amp_single _ (length hl hr), amp_single _ hl,
      norm_smul, Real.norm_of_nonneg (le_max_right ..), mul_left_comm]

variable {r s}

theorem err_shrink_le (hr : r ≤ 1) : (P.shrink r).err ≤ P.err := by
  rcases le_or_gt r 0 with hr' | hr'
  · simp [shrink_nonpos _ hr']
  induction P with
  | zero => simp [shrink_zero]
  | add P Q hp hq =>
    rw [shrink_add, err_add, err_add]
    exact add_le_add hp hq
  | single q a b hl _ =>
    rw [shrink_single, err_single _ (length hl hr'), err_single _ hl,
      norm_smul, max_eq_left hr'.le, Real.norm_of_nonneg hr'.le]
    have h : r * Real.sqrt (b-a) ≤ Real.sqrt (b - shave r (b-a) - (a + shave r (b-a))) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (by cash : 0 ≤ b-a)]
      exact (mul_le_mul_of_nonneg_right (by cash : r^2 ≤ r) (by cash : 0 ≤ b-a)).trans
        (by cash unfold [shave])
    cash [length hl hr', norm_nonneg q]

theorem le_err_shrink (hr : r ≤ 1) : r * P.err ≤ (P.shrink r).err := by
  rcases le_or_gt r 0 with hr' | hr'
  · exact (mul_nonpos_of_nonpos_of_nonneg hr' P.err_nonneg).trans (err_nonneg _)
  induction P with
  | zero => simp [shrink_zero]
  | add P Q hp hq =>
    rw [shrink_add, err_add, err_add, mul_add]
    exact add_le_add hp hq
  | single q a b hl _ =>
    rw [shrink_single, err_single _ (length hl hr'), err_single _ hl,
      norm_smul, max_eq_left hr'.le, Real.norm_of_nonneg hr'.le,
      ← mul_div_assoc, mul_left_comm]
    have hlen := zero_lt_one.trans (length hl hr')
    gcongr <;> cash unfold [shave]

private theorem mem_single_envelope {q : ℍ} {a b : ℝ} (hl : 1 < b-a)
    {p : Z G × ℝ} (hp : p ∈ closure ((single q a b).profile G).hypo) :
    p.1.t ∈ Icc a b ∧ p.2 ≤ harm q p.1.g / (b-a) / p.1.rho := by
  let K := {p : Z G × ℝ | p.1.t ∈ Icc a b ∧ p.2 ≤ harm q p.1.g / (b-a) / p.1.rho}
  have hK : IsClosed K :=
    (isClosed_Icc.preimage (Z.continuous_t.comp continuous_fst)).inter
      (isClosed_le continuous_snd
        (Continuous.div (by fun_prop) (by fun_prop) (fun _ => Z.rho_ne _)))
  refine closure_minimal ?_ hK hp
  rintro x ⟨hx,hx'⟩
  rw [profile_single_apply _ hl] at hx'
  split at hx'
  · exact ⟨Ioo_subset_Icc_self ‹_›, hx'.le⟩
  · exact (hx'.not_ge hx).elim

variable (G)

theorem inside_shrink (hr : r < 1) :
    ((P.shrink r).profile G).Inside (P.profile G) := by
  rcases le_or_gt r 0 with hr' | hr'
  · simp [shrink_nonpos _ hr']
  induction P with
  | zero => simp [shrink_zero]
  | add P Q hp hq =>
    rw [shrink_add, profile_add, profile_add]
    exact hp.add hq
  | single q a b hl hq =>
    rw [shrink_single, max_eq_left hr'.le, Profile.inside_iff_closure_hypo (lsc_profile _ _)]
    intro p hp
    obtain ⟨⟨h₁,h₂⟩,hh⟩ := mem_single_envelope (length hl hr') hp
    have hs : 0 < shave r (b-a) := by cash unfold [shave]
    have ht : p.1.t ∈ Ioo a b := ⟨by cash, by cash⟩
    refine ⟨Profile.hypo_nonneg _ hp, hh.trans_lt ?_⟩
    rw [profile_single_apply _ hl, ite_eq_left ht, harm_smul _ _ hr'.le]
    apply (div_lt_div_iff_of_pos_right p.1.rho_pos).mpr
    have hlen : r * (b-a) < b - shave r (b-a) - (a + shave r (b-a)) := by cash unfold [shave]
    cash only [hlen,hl,hr',harm_pos hq p.1.g]

theorem inside_shrink_shrink (h : r < s) :
    ((P.shrink r).profile G).Inside ((P.shrink s).profile G) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [shrink_nonpos _ hr]
  have hs := hr.trans h
  have h' := (P.shrink s).inside_shrink G (show r/s < 1 by cash)
  rwa [shrink_shrink _ hs.le (div_nonneg hr.le hs.le), div_mul_cancel₀ _ hs.ne'] at h'

theorem monotone_shrink_profile :
    Monotone (fun r => (P.shrink r).profile G) :=
  monotone_iff_forall_lt.mpr fun _ _ h => (inside_shrink_shrink P G h).le

/-- Shrink factors increasing from zero to one. -/
def trimRate (n : ℕ) : ℝ := 1 - ((n:ℝ)+1)⁻¹

theorem trimRate_zero : trimRate 0 = 0 := by simp [trimRate]

theorem strictMono_trimRate : StrictMono trimRate := by
  intro i j hij
  have : (i:ℝ) < j := by exact_mod_cast hij
  cash [Nat.cast_nonneg (α := ℝ) i] unfold [trimRate]

theorem tendsto_trimRate : Tendsto trimRate atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  unfold trimRate
  simpa using h.const_sub 1

variable (n : ℕ)

theorem trimRate_nonneg : 0 ≤ trimRate n := trimRate_zero ▸ strictMono_trimRate.monotone n.zero_le

theorem trimRate_lt : trimRate n < 1 := sub_lt_self _ (by positivity)

/-- Exhaustion by shrinking both length and amplitude. -/
def trim (P : WaveSum) (n : ℕ) : WaveSum := P.shrink (trimRate n)

@[simp] theorem trim_at_zero : P.trim 0 = 0 := shrink_nonpos _ trimRate_zero.le

@[simp] theorem trim_zero : (0 : WaveSum).trim n = 0 := shrink_zero _

theorem trim_add : (P+Q).trim n = P.trim n + Q.trim n := shrink_add ..

theorem trim_sum {ι : Type*} (t : Finset ι) (f : ι → WaveSum) :
    (∑ i ∈ t, f i).trim n = ∑ i ∈ t, (f i).trim n := shrink_sum ..

theorem trim_star : (star P).trim n = star (P.trim n) := shrink_star ..

theorem trim_smul (s : ℝ) : (s • P).trim n = s • P.trim n := shrink_smul ..

theorem trim_tr {G : PhaseGroup} (z : Z G) : (P.tr z).trim n = (P.trim n).tr z := shrink_tr ..

theorem trim_tl {G : PhaseGroup} (z : Z G) : (P.tl z).trim n = (P.trim n).tl z := shrink_tl ..

theorem trim_shift (s : ℝ) : (P.shift s).trim n = (P.trim n).shift s := shrink_shift ..

theorem trim_weight (s t : ℝ) : (P.weight s t).trim n = (P.trim n).weight s t :=
  shrink_weight ..

theorem inside_trim : ((P.trim n).profile G).Inside (P.profile G) :=
  inside_shrink _ _ (trimRate_lt n)

theorem inside_trim_trim {m n : ℕ} (h : m < n) :
    ((P.trim m).profile G).Inside ((P.trim n).profile G) :=
  inside_shrink_shrink _ _ (strictMono_trimRate h)

theorem monotone_trim_profile : Monotone (fun n => (P.trim n).profile G) :=
  (monotone_shrink_profile _ _).comp strictMono_trimRate.monotone

theorem support_trim_subset : (P.trim n).support ⊆ P.support := by
  intro t ht
  exact (profile_pos P (Z.e t : Z ⊤)).mp
    (((profile_pos (P.trim n) (Z.e t : Z ⊤)).mpr ht).trans_le ((P.inside_trim ⊤ n).le _))

theorem q_trim : (P.trim n).q = trimRate n • P.q := by
  rw [trim, q_shrink, max_eq_left (trimRate_nonneg _)]

theorem amp_trim : (P.trim n).amp = trimRate n * P.amp := by
  rw [trim, amp_shrink, max_eq_left (trimRate_nonneg _)]

theorem amp_trim_le : (P.trim n).amp ≤ P.amp := by
  rw [amp_trim]
  exact mul_le_of_le_one_left P.amp_nonneg (trimRate_lt n).le

theorem err_trim_le : (P.trim n).err ≤ P.err :=
  err_shrink_le P (trimRate_lt n).le

theorem mass_trim_le : (P.trim n).mass ≤ P.mass := by
  have hG : PhaseGroup.Standard ⊤ := .inl rfl
  simpa only [mass_profile _ hG] using Profile.mass_mono (P.inside_trim ⊤ n).le

theorem comass_trim_le : (P.trim n).comass ≤ P.comass := by
  simpa only [trim_star, mass_star] using (star P).mass_trim_le n

theorem tendsto_trim_apply {G : PhaseGroup} (z : Z G) :
    Tendsto (fun n => (P.trim n).profile G z) atTop (𝓝 (P.profile G z)) := by
  induction P with
  | zero => simp
  | add P Q hp hq =>
    simp only [trim_add, profile_add, Profile.add_apply]
    exact hp.add hq
  | single q a b hl hq =>
    by_cases ht : z.t ∈ Ioo a b
    swap
    · have hz : (single q a b).profile G z = 0 := by
        rw [profile_single_apply _ hl, ite_eq_right ht]
      have h (n : ℕ) : ((single q a b).trim n).profile G z = 0 :=
        le_antisymm (((single q a b).inside_trim G n).le z |>.trans_eq hz)
          (Profile.nonneg _ _)
      simp [hz, h]
    let c n := a + shave (trimRate n) (b-a)
    let d n := b - shave (trimRate n) (b-a)
    have hs : Tendsto (fun n => shave (trimRate n) (b-a)) atTop (𝓝 0) := by
      unfold shave
      simpa using
        (((tendsto_trimRate.max (tendsto_const_nhds (x := 0))).const_sub 1).mul_const
          (b-a-1)).div_const 2
    have hc : Tendsto c atTop (𝓝 a) := by simpa [c] using hs.const_add a
    have hd : Tendsto d atTop (𝓝 b) := by simpa [d] using hs.const_sub b
    have hu : Tendsto (fun n => trimRate n * harm q z.g) atTop (𝓝 (harm q z.g)) := by
      simpa using tendsto_trimRate.mul_const (harm q z.g)
    rw [profile_single_apply _ hl, ite_eq_left ht]
    refine ((hu.div (hd.sub hc) (zero_lt_one.trans hl).ne').div_const _).congr' ?_
    filter_upwards [hc.eventually_lt_const ht.1, hd.eventually_const_lt ht.2,
      tendsto_trimRate.eventually_const_lt zero_lt_one] with n hc hd hr
    rw [trim, shrink_single, profile_single_apply _ (length hl hr), ite_eq_left ⟨hc,hd⟩,
      max_eq_left hr.le, harm_smul _ _ hr.le]
    rfl

theorem tendsto_trim_profile :
    Tendsto (fun n => (P.trim n).profile G) atTop (𝓝 (P.profile G)) :=
  Profile.tendsto_of_dominated _ (.of_forall fun n => (P.inside_trim G n).le)
    P.tendsto_trim_apply

theorem tendsto_trim_q : Tendsto (fun n => (P.trim n).q) atTop (𝓝 P.q) := by
  simp_rw [q_trim]
  simpa using tendsto_trimRate.smul_const P.q

theorem tendsto_trim_amp : Tendsto (fun n => (P.trim n).amp) atTop (𝓝 P.amp) := by
  simp_rw [amp_trim]
  simpa using tendsto_trimRate.mul_const P.amp

theorem tendsto_trim_mass : Tendsto (fun n => (P.trim n).mass) atTop (𝓝 P.mass) := by
  have hG : PhaseGroup.Standard ⊤ := .inl rfl
  simpa only [mass_profile _ hG] using Profile.tendsto_mass (P.tendsto_trim_profile ⊤)

theorem tendsto_trim_comass : Tendsto (fun n => (P.trim n).comass) atTop (𝓝 P.comass) := by
  simpa only [trim_star, mass_star] using (star P).tendsto_trim_mass

theorem tendsto_trim_err : Tendsto (fun n => (P.trim n).err) atTop (𝓝 P.err) := by
  have h : Tendsto (fun n => trimRate n * P.err) atTop (𝓝 P.err) := by
    simpa using tendsto_trimRate.mul_const P.err
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => le_err_shrink P (trimRate_lt n).le) P.err_trim_le

end OAI.NumberTheory.BSD.WaveSum
