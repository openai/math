module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ShapeLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Plane
public import OAI.NumberTheory.HeckeWeil.M.Scan
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay

/-!
# Gaussian planes and spike probabilities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M Gauss

variable {E : Curve} {g : ℕ} {s : Play E g}

/-- Gaussian model with scores readable at a compatible set of keys. -/
abbrev Model (s : Play E g) := Plane (canonLift s.G)

abbrev Readable (s : Play E g) (M : s.Model) (f : s.A.X) : Prop :=
  canonical f ∈ M.keys

abbrev Reads (s : Play E g) (M : s.Model) :=
  Find.Reads (canonLift s.G) M.keys

abbrev Var (s : Play E g) := RV (F s.A.L)

def raw (s : Play E g) (f : s.A.X) : s.Var :=
  coord (canonical f)

def std (s : Play E g) (a : s.A.X) : s.Var :=
  s.σ⁻¹ • s.raw a

namespace Ready
variable (h : s.Ready)
include h

lemma read_two (a f : s.A.X) :
    ∃ M : s.Model, s.Readable M a ∧ s.Readable M f :=
  h.link.gauss.plane_two _ _

lemma read_cluster {c} (hc : s.Legal c) :
    ∃ M : s.Model, ∀ r ∈ Set.Icc (0:ℝ) 1, s.Readable M (s.small c r) := by
  obtain ⟨A,flt,r⟩ := h.flat hc
  obtain ⟨M,rfl⟩ := h.link.gauss.plane flt
  exact ⟨M,r⟩


variable {M : s.Model} {a f : s.A.X}

lemma raw_cov (ra : s.Readable M a) (rf : s.Readable M f) :
    M.c (s.raw a) (s.raw f) = pair a f :=
  (h.link.gauss.cov M ra rf).trans (pair_canonical a f)

lemma mixed_cov (ra : s.Readable M a) (rf : s.Readable M f) :
    s.Λ * s.pred f a = T g s.n * M.c (s.std a) (s.raw f) := by
  rw [std, M.c_smul_left, h.raw_cov ra rf, pair_comm, pred]
  change T g s.n * s.m / s.σ * _ = _
  have := h.mp.ne'
  field_simp

lemma std_var (ra : s.Readable M a) (ha : s.IsSmall a) :
    M.c (s.std a) (s.std a) = 1 := by
  rw [std, M.c_smul_left, M.c_smul_right, h.raw_cov ra ra, pair_self, h.norm_eq ha]
  have := h.σp.ne'
  field_simp

lemma std_cov {c} (hc : s.Legal c) {r t : ℝ}
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (rr : s.Readable M (s.small c r)) (rt : s.Readable M (s.small c t)) :
    M.c (s.std (s.small c r)) (s.std (s.small c t)) = 1 - |r - t| := by
  rw [std, std, M.c_smul_left, M.c_smul_right, h.raw_cov rr rt, h.small_pair hc hr ht]
  have := h.σp.ne'
  field_simp

lemma hcut_eq (f : s.A.X) (t : ℝ) :
    s.hcut f t = cut (s.G f) (s.Λ * t) := by
  rw [hcut, H, cut_dil (inv_pos.mpr h.Λp), cut_canonical, div_inv_eq_mul, mul_comm]

omit h in
lemma reads_raw (rf : s.Readable M f) (t : ℝ) :
    s.Reads M (cut (X := s.B.X) (s.G f) t) {ω | t ≤ s.raw f ω} := by
  rw [← cut_canonical, ← canonLift_canonical]
  exact .cut rf t

lemma reads_hcut (rf : s.Readable M f) (t : ℝ) :
    s.Reads M (s.hcut f t) {ω | t ≤ s.raw f ω / s.Λ} := by
  simp_rw [h.hcut_eq, le_div_iff₀' h.Λp]
  exact reads_raw rf _

lemma reads_hit (ra : s.Readable M a) (z : ℝ) :
    s.Reads M (s.hit z a) (spike (s.std a) (tz g s.n z)) := by
  simp_rw [spike, std, Gauss.RV.smul_eval, le_inv_mul_iff₀ h.σp]
  exact reads_raw ra _

lemma hit_rank (ha : s.IsSmall a) (z : ℝ) :
    len (s.hit z a) = tail (tz g s.n z) := by
  obtain ⟨M,ra,_⟩ := h.read_two a a
  rw [M.mass (h.reads_hit ra z), Gauss.Model.spike_eq (h.std_var ra ha)]

open Real

variable {z : ℝ}

lemma exp_half_le :
    exp (-(T g s.n ^ 2) / 2) ≤ 4 * T g s.n * s.q := by
  rw [Play.q, q0, dens_eq]
  money only [h.Tp]

/-- Windowed estimates. -/
lemma tz_sq (z : ℝ) :
    tz g s.n z ^ 2 = T g s.n ^ 2 + 2*z + (z / T g s.n) ^ 2 := by
  have := h.Tp.ne'
  unfold tz
  field_simp
  ring

lemma tz_lo (hz : Window s.n z) : T g s.n / 2 ≤ tz g s.n z := by
  unfold tz
  pmoney h only [hz]

lemma tz_pos (hz : Window s.n z) : 0 < tz g s.n z :=
  (half_pos h.Tp).trans_le (h.tz_lo hz)

lemma exp_tz (hz : Window s.n z) :
    exp (-(tz g s.n z ^ 2) / 2) ≤ s.q * T g s.n * N s.n ^ (0.002:ℝ) := by
  rw [h.tz_sq]
  pmoney h only [hz, h.exp_half_le]

lemma dens_tz (hz : Window s.n z) :
    dens (tz g s.n z) ≤ s.q * T g s.n * N s.n ^ (0.002:ℝ) := by
  apply le_trans _ (h.exp_tz hz)
  rw [dens_eq]
  money only

lemma tail_tz (hz : Window s.n z) :
    tail (tz g s.n z) ≤ s.q * N s.n ^ (0.003:ℝ) := by
  apply (tail_upper (h.tz_pos hz)).trans
  pmoney h only [h.tz_lo hz, h.dens_tz hz]

lemma hit_le (ha : s.IsSmall a) (hz : Window s.n z) :
    len (s.hit z a) ≤ s.q * N s.n ^ (0.003:ℝ) :=
  (h.hit_rank ha z).le.trans (h.tail_tz hz)

lemma mills_tz (hz : Window s.n z) :
    dens (tz g s.n z) / T g s.n * (1 + slack s.n) ≤
      tail (tz g s.n z) + s.q * N s.n ^ (-0.29:ℝ) := by
  have a : (1 - slack s.n) / T g s.n ≤
      tz g s.n z / (tz g s.n z ^ 2 + 1) := by
    rw [div_le_div_iff₀ h.Tp (by positivity)]
    have e : tz g s.n z - T g s.n ≤ 1 := by
      unfold tz
      pmoney h only [hz]
    have b : tz g s.n z + 1 ≤ slack s.n * (tz g s.n z ^ 2 + 1) := by
      pmoney h only [h.tz_lo hz]
    have t := h.tz_pos hz
    linear_combination tz g s.n z * e + b
  rw [show 1 + slack s.n = (1 - slack s.n) + 2 * slack s.n by ring, mul_add]
  apply add_le_add
  · apply le_trans _ (tail_lower _)
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left a (dens_pos _).le
  · pmoney h only [h.dens_tz hz]

end Ready
end OAI.NumberTheory.BSD.RADCOM.Find.Play
