module

public import OAI.Analysis.AsymptoticField.HolomorphicStrips
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Param


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain.ArcProof

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- A universal cutoff: dominates log-sized frequencies,
still costs one to sum up to this frequency. -/
def N : 𝓡 := cceil (clog (cpowN 1) ^ 2)

abbrev band := irange (-N) N

def damp (r : ℝ) (k : 𝓡) := cexp (-fixed r * |k|)

lemma Nint : N ∈ cInt := cceil_mem _

private lemma large (a : ℝ) : fixed a ≤ clog (cpowN 1) :=
  (fixed_lt_clog_cpowN _ zero_lt_one).le

lemma one_le_N : 1 ≤ N :=
  (one_le_pow₀ (by simpa using large 1)).trans (le_cceil _)

lemma Nnorm : ‖N‖ ≤ 1 := by
  have h : ‖clog (cpowN 1) ^ 2‖ = 1 := by rw [norm_pow, norm_clog_cpowN_one, one_pow]
  rw [N, norm_cceil_eq (sq_nonneg _) h.ge, h]

variable {r : ℝ} {k : 𝓡}

lemma damp_ok (hr : 0 < r) (k : 𝓡) : ExpOK (-fixed r * |k|) :=
  .of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (fixed_nonneg_iff.mpr hr.le))
    (abs_nonneg _))

lemma damp_ne (hr : 0 < r) (k : 𝓡) : damp r k ≠ 0 ↔ ExpOK |k| := by
  rw [damp, cexp_ne_zero_iff (damp_ok hr k), neg_mul, neg_neg]
  refine ⟨fun h => ?_, fun h => h.fixed_mul hr.le⟩
  have h' := h.fixed_mul (inv_nonneg.mpr hr.le)
  rwa [fixed_inv, inv_mul_cancel_left₀ (fixed_pos_iff.mpr hr).ne'] at h'

lemma damp_zero (hr : 0 < r) (hk : N ≤ |k|) : damp r k = 0 := by
  by_contra e
  obtain ⟨s, hs⟩ := ((damp_ne hr k).mp e).exists_lt
  apply hs.not_ge
  rw [clog_cpowN]
  calc
    _ ≤ clog (cpowN 1) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (large s) (by simpa using large 0)
    _ ≤ _ := (le_cceil _).trans hk

lemma damp_off (hr : 0 < r) (hk : k ∈ cInt) (h : k ∉ band) : damp r k = 0 :=
  damp_zero hr (le_of_not_gt fun h' => h ⟨hk, abs_le.mp h'.le⟩)

/-! ## Dual kernels on a band -/

def avg (g : 𝓡 → 𝓒) := P⁻¹ • intervalIntegral 0 P g

/-- Wave packet with prescribed coefficients at negative frequencies. -/
def packet (c : 𝓡 → 𝓒) (t : 𝓡) :=
  isum (-N) N fun k => c k * cchar P (-k) t

variable {g c : 𝓡 → 𝓒} {A : ℝ}

/-- Restrict nearly-internal to the integration interval. -/
lemma short (hg : NearlyInternal g) : NearlyInternalOn g (uIcc 0 P) := hg.mono (subset_univ _)

lemma norm_avg (hg : NearlyInternal g) (hb : ∀ t, ‖g t‖ ≤ A) : ‖avg g‖ ≤ A := by
  rw [avg, ← pcf_zero]
  exact norm_pcf_le Ppos.ne' (short hg) (fun t _ => hb t) _

lemma niOn_packet {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set X} {c : X → 𝓡 → 𝓒} {t : X → 𝓡}
    (hc : NearlyInternalOn (fun p => c p.1 p.2) (S ×ˢ band)) (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun x => packet (c x) (t x)) S :=
  .isum (hc.mul (.cchar P NearlyInternalOn.id.snd.neg ht.liftLeft))

lemma ni_packet (hc : NearlyInternalOn c band) : NearlyInternal (packet c) :=
  niOn_packet (c := fun _ => c) hc.liftRight NearlyInternalOn.id

lemma norm_packet (hc : NearlyInternalOn c band) (ha : 0 ≤ A) (hb : ∀ k ∈ band, ‖c k‖ ≤ A)
    (t : 𝓡) : ‖packet c t‖ ≤ A := by
  apply (norm_isum_bound (hc.mul (.cchar P NearlyInternalOn.id.neg (.const t)))
    (fun k hk => by simpa using hb k hk)).trans
  exact mul_le_of_le_one_left ha ((norm_isize_centered one_le_N).trans Nnorm)

lemma pairing (hc : NearlyInternalOn c band) (hg : NearlyInternal g) :
    avg (fun t => packet c t * g t) = isum (-N) N (fun k => c k * pcf P g k) := by
  have e t : packet c t * g t = isum (-N) N (fun k => c k * (cchar P (-k) t * g t)) := by
    simp only [← mul_assoc]
    exact (isum_map (L := fun z => z * g t) (hc.mul (.cchar P NearlyInternalOn.id.neg (.const t)))
      (NearlyInternalOn.id.mul (.const _)) (fun _ _ => sub_mul ..)).symm
  simp only [e]
  rw [avg, ← pcf_zero, pcf_isum]
  · refine isum_congr fun k _ => ?_
    rw [pcf_cmul _ ((NearlyInternalOn.cchar P (.const _) .id).mul (short hg)),
      pcf_shift_freq, sub_neg_eq_add, zero_add]
  · exact hc.liftRight.mul
      ((NearlyInternalOn.cchar P NearlyInternalOn.id.snd.neg NearlyInternalOn.id.fst).mul
        (hg.after NearlyInternalOn.id.fst))

/-- Dual kernel differentiating band-limited functions at zero. -/
def mark := packet (cfreq P)

lemma regular_freq : Regular (cfreq P) := by
  unfold cfreq
  simp only [div_eq_mul_inv]
  fun_prop

lemma regular_mark : Regular mark :=
  RegularOn.isum_const_open ((regular_freq.after RegularOn.id.snd).mul
    (.cchar P RegularOn.id.snd.neg RegularOn.id.fst)) isOpen_univ

lemma norm_mark (t : 𝓡) : ‖mark t‖ ≤ 1 := by
  refine norm_packet (regular_freq.ni.mono (subset_univ _)) zero_le_one (fun k hk => ?_) t
  simpa [norm_cfreq, P] using (norm_le_of_abs_le (abs_le.mpr hk.2)).trans Nnorm

lemma derive (hg : Regular g) (hp : Function.Periodic g P)
    (hv : ∀ k ∈ cInt, k ∉ band → pcf P g k = 0) :
    dirDerivWithin univ 1 g 0 = avg (fun t => mark t * g t) := by
  let d := dirDerivWithin univ 1 g
  have hn : NearlyInternal d := (hg.cds_univ isOpen_univ [1]).ni
  have h (t) : HasRegularDerivAlongAt t 1 g (d t) := (hg.regAt Filter.univ_mem).cdat _
  have e k (hk : k ∈ cInt) : pcf P d k = cfreq P k * pcf P g k :=
    pcf_deriv (short hg.ni) (short hn) (fun t _ => (h t).hasDerivAt.hasDerivWithinAt)
      (by simpa using hp 0) hk
  have v k (hk : k ∈ cInt) (hb : k ∉ band) : pcf P d k = 0 := by
    rw [e k hk, hv k hk hb, mul_zero]
  change d 0 = avg (fun t => packet (cfreq P) t * g t)
  rw [pairing (regular_freq.ni.mono (subset_univ _)) hg.ni,
    ← pcf_inversion hn (periodic_dirDerivWithin hp 1) Ppos v]
  exact isum_congr fun k hk => by rw [e k hk.1, cchar_zero, one_mul]

/-! ## The derivative stencil -/

variable {F : 𝓒 → 𝓒} {a : ℝ}

lemma disk_decay (hf : Hol F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A)
    (ha : Ellipse a r) {w : 𝓒} (hw : cabs w = fixed a)
    (hk : k ∈ cInt) :
    ‖pcf P (fun t => F (lens w (zz t 0))) k‖ ≤ A * ‖damp r k‖ := by
  have hm x y (hy : |y| ≤ fixed r) : 0 + lens w (zz x y) ∈ disk := by
    rw [zero_add]
    exact disk_point ha.small ((lens_size w x hy).trans (by rw [fixed_mul, hw]))
  have hs := lens_strip hf isOpen_disk hm
  simpa only [damp, zero_add] using hs.decay (fixed_nonneg_iff.mpr ha.rpos.le)
    (fun x y hy => hb _ (hm x y hy)) hk

def probe (a : ℝ) (t : 𝓡) := fixed a * csin t

lemma regular_probe (a) : Regular (probe a) :=
  (RegularOn.const _).mul regular_csin

lemma probe_mem (ha : Ellipse a r) (t : 𝓡) : probe a t ∈ slit :=
  slit_mul ⟨_, ha.lt, (abs_of_pos (fixed_pos_iff.mpr ha.apos)).le⟩ (abs_csin_le_one t)

lemma regular_trace (hf : Hol F disk) (ha : Ellipse a r) :
    Regular (fun t => F (probe a t)) :=
  hf.reg.comp (regular_probe _).ofReal (fun t _ => ofReal_mem_disk.mpr (probe_mem ha t))

lemma sample (hf : Hol F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A)
    (ha : Ellipse a r) :
    ↑(fixed a : 𝓡) * cz F 0 = avg (fun t => mark t * F (probe a t)) := by
  have d : HasRegularDerivAlongAt 0 1 (probe a) (fixed a) :=
    ((HasRegularDerivAlongAt.const _).mul HasRegularDerivAlongAt.id.csin).of_eq (by simp)
  have e := (hf.cdat isOpen_disk (ofReal_mem_disk.mpr (probe_mem ha 0)) _).comp
    (f := fun t => (probe a t : 𝓒)) d.ofReal
  rw [mul_comm]
  have d0 := e.eqn
  rw [show (probe a 0 : 𝓒) = 0 by simp [probe]] at d0
  rw [← d0]
  apply derive (regular_trace hf ha) (fun t => by simp only [probe, csin_periodic t])
  intro k hk hk'
  have hw : cabs (cI * fixed a) = fixed a := by
    rw [cabs_mul, cabs_cI, one_mul, cabs_of_nonneg (fixed_nonneg_iff.mpr ha.apos.le)]
  have h := disk_decay hf hb ha hw hk
  simp only [lens_sin, damp_off ha.rpos hk hk', norm_zero, mul_zero, norm_le_zero_iff] at h
  exact h

lemma cz_bound_zero (hf : Hol F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A)
    (ha : Ellipse a r) :
    ‖cz F 0‖ ≤ A := by
  have h := norm_avg (regular_mark.ni.mul (regular_trace hf ha).ni)
    (fun t => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mark t)).trans
        (hb _ (ofReal_mem_disk.mpr (probe_mem ha t))))
  rw [← sample hf hb ha, norm_mul] at h
  simpa [norm_fixed ha.apos.ne'] using h

lemma cz_bound (hf : Hol F disk) (hb : ∀ z ∈ disk, ‖F z‖ ≤ A)
    (ha : Ellipse a r) {z : 𝓒} (hz : z ∈ disk) :
    ‖cz F z‖ ≤ A := by
  obtain ⟨b, hb', hm⟩ := tube_disk hz
  let c : 𝓒 := (fixed b : 𝓡)
  have m w (hw : w ∈ disk) : z + c * w ∈ disk := by
    have h : cabs (c * w) ≤ fixed b := by
      rw [cabs_mul, show cabs c = _ from cabs_of_nonneg (fixed_nonneg_iff.mpr hb'.le)]
      exact mul_le_of_le_one_right (fixed_nonneg_iff.mpr hb'.le) (cabs_lt_of_disk hw).le
    simpa using hm 1 (right_mem_Icc.mpr zero_le_one) _ h
  have g := hf.comp ((Hol.const ..).add ((Hol.const ..).mul (.id _) isOpen_disk) isOpen_disk)
    isOpen_disk isOpen_disk m
  have h := cz_bound_zero g (fun w hw => hb _ (m w hw)) ha
  have d : HasRegularDerivAlongAt 0 1 (fun w => z + c * w) c :=
    ((HasRegularDerivAlongAt.const z).add
      ((HasRegularDerivAlongAt.const c).mul HasRegularDerivAlongAt.id)).of_eq (by simp)
  have e := (hf.cdat isOpen_disk (m _ zero_mem_disk) c).comp (f := fun w => z + c * w) d
  rw [cz, e.eqn, mul_zero, add_zero, norm_mul] at h
  simpa [c, norm_fixed hb'.ne'] using h

def weight (a : ℝ) (t : 𝓡) := (fixed a)⁻¹ * cre (mark (t * P))

def arg (a : ℝ) (t : 𝓡) := probe a (t * P)

lemma regular_weight (a) : Regular (weight a) :=
  (RegularOn.const _).mul ((regular_mark.after (RegularOn.id.mul (.const _))).cre)

lemma regular_arg (a) : Regular (arg a) := (regular_probe a).after (RegularOn.id.mul (.const _))

lemma norm_weight (ha : Ellipse a r) (t : 𝓡) : ‖weight a t‖ ≤ 1 := by
  rw [weight, norm_mul, norm_inv, norm_fixed ha.apos.ne', inv_one, one_mul]
  exact (norm_cre_le _).trans (norm_mark _)

lemma avg_unit (hg : NearlyInternal g) : avg g = intervalIntegral 0 1 (fun t => g (t * P)) := by
  rw [avg, intervalIntegral_unit (short hg)]
  simp only [sub_zero, zero_add, inv_smul_smul₀ Ppos.ne']

lemma stencil_scalar (hf : Hol F disk) {f : 𝓡 → 𝓡}
    (he : ∀ x ∈ slit, F x = f x)
    (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) (ha : Ellipse a r) :
    dirDerivWithin univ 1 f 0 = intervalIntegral 0 1 (fun t => weight a t * f (arg a t)) := by
  have eq : EqOn f (fun t => cre (F t)) slit := fun t ht => by simp only [he _ ht, cre_ofReal]
  have d : HasRegularDerivAlongAt (0 : 𝓡) 1 (fun t : 𝓡 => (t : 𝓒)) 1 :=
    HasRegularDerivAlongAt.id.ofReal.of_eq (by simp)
  have e := ((hf.cdat isOpen_disk (ofReal_mem_disk.mpr zero_mem_slit) 1).comp
    (f := fun t : 𝓡 => (t : 𝓒)) d).clm cre
  rw [dirDerivWithin_congr_open isOpen_slit zero_mem_slit eq, e.eqn, map_zero, mul_one]
  have hn := regular_mark.ni.mul (regular_trace hf ha).ni
  have hn' : NearlyInternalOn (fun t => mark (t * P) * F (probe a (t * P))) (uIcc 0 1) :=
    hn.after (NearlyInternalOn.id.mul (.const _))
  rw [← inv_mul_cancel_left₀ (fixed_pos_iff.mpr ha.apos).ne' (cre _), ← smul_eq_mul, ← smul_eq_mul,
    ← map_smul, Algebra.smul_def (fixed a), sample hf hb ha, avg_unit hn, ← intervalIntegral_clm hn',
    ← intervalIntegral_smul (hn'.cre)]
  refine intervalIntegral_congr fun t _ => ?_
  rw [he _ (probe_mem ha _), cre_mul, cre_ofReal, cim_ofReal, mul_zero, sub_zero,
    smul_eq_mul, ← mul_assoc]
  rfl

/-! ## Real cosine profiles -/

def profile (f : 𝓡 → 𝓡) (a : ℝ) (t : 𝓡) : 𝓒 := f (fixed a * ccos t)

variable {f : 𝓡 → 𝓡}

lemma profile_period : Function.Periodic (profile f a) P :=
  fun t => by rw [profile, ccos_periodic t, profile]

lemma profile_even (t) : profile f a (-t) = profile f a t := by simp [profile]

lemma profile_ni (hf : NearlyInternalOn f slit) (ha : Ellipse a r) : NearlyInternal (profile f a) :=
  (hf.comp ((NearlyInternalOn.const _).mul NearlyInternalOn.id.ccos)
    (fun t _ => ha.mem_slit t)).ofReal

lemma norm_profile (hf : NearlyInternalOn f slit) (ha : Ellipse a r) (hk : k ∈ cInt) :
    ‖pcf P (profile f a) k‖ = ‖cheb f a k‖ := by
  rw [← cosCoef_eq_pcf (profile_ni hf ha) profile_period profile_even hk]
  change ‖cheb (fun t => cOfRealCLM (f t)) a k‖ = _
  rw [ha.cheb_clm hf]
  rw [cOfRealCLM_apply, norm_algebraMap']

lemma cheb_necessary (hf : Hol F disk) (he : ∀ x ∈ slit, F x = f x)
    (hb : ∀ z ∈ disk, ‖F z‖ ≤ A) :
    Cheb f A := by
  intro a r ha k hk
  have h := disk_decay hf hb ha (cabs_of_nonneg (fixed_nonneg_iff.mpr ha.apos.le)) hk
  have e : profile f a = fun t => F (lens (fixed a : 𝓡) (zz t 0)) := by
    funext t
    rw [lens_cos, he _ (ha.mem_slit t)]
    rfl
  rw [← norm_profile (hf.arc he).reg.ni ha hk, e]
  exact h

end AsymptoticField.MovingDomain.ArcProof

end

end OAI.Analysis
