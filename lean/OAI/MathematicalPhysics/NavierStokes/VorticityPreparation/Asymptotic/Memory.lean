module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
public import OAI.Analysis.AsymptoticField.Hyperfinite.SumAnalysis
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List

/-!
# Regular winding arithmetic and memory

* Arithmetic of depths in a `Single`. Placement radius grows at a rate
  sub-power with respect to winding degree, so through any fitting
  number of steps (total degree still moderate) this growth costs
  nothing in sharp norm. Balance between the sharp growth of total
  degree and shrinking of transverse width. These powers and their
  sharp images are also nearly internal, for such depths.
* Can choose depths for any target sharp winding factor ≥ 1.
* Memory of angle words of fitting length. Splitting the sum at a
  given depth shows that folds compose according to concatenation.
  Regularity and differentiation of the sum.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace VorticityPreparation.Asymptotic

open Set
open scoped FastCol Hyper

/-! ## Angles -/

namespace Hyper
variable (θ φ : Hyper Ang)

theorem toRealAng_nonneg :
    0 ≤ (toRealAng θ) := by transfer i; exact (Ang.real_mem _).1
theorem toRealAng_le_one : (toRealAng θ) ≤
    1 := by transfer i; exact (Ang.real_mem _).2.le

variable [Scale]

theorem moderate_toRealAng : (toRealAng θ).Moderate :=
  Hyper.slow_one.moderate.of_le (toRealAng_nonneg θ)
    (toRealAng_le_one θ)

/-- Canonical range (can include the upper endpoint after passing to Col). -/
theorem colAng_mem : (colAng θ) ∈ Icc 0 1 :=
  ⟨(moderate_toRealAng θ).col_nonneg (toRealAng_nonneg θ),
   ((moderate_toRealAng θ).col_le Hyper.slow_one.moderate
     (toRealAng_le_one θ)).trans Hyper.col_one.le⟩

@[simp] theorem colAng_zero : (colAng (0 : Hyper Ang)) = 0 := by
  rw [colAng, show (toRealAng (0 : Hyper Ang)) =
    0 by transfer i; exact Ang.real_zero, Hyper.col_zero]

private theorem of_ang_zero {x : Hyper ℝ} {a : 𝓡} (hx : x.ProjectsTo a)
    (h : ⌜(↧x : Ang)⌝ = 0) : a ∈ cInt := by
  obtain ⟨n, hn⟩ : ∃ n : Hyper ℤ, ⌜(↧n : ℝ)⌝ = x := by
    transfer i [h]
    simpa using (AddCircle.coe_eq_zero_iff 1).mp h
  rw [← n.mk_seq] at hn
  rw [← hn] at hx
  have hr : RepInt n.seq a := Hyper.projectsTo_mk.mp hx
  exact hr.mem

theorem colAng_add : (colAng (θ + φ)) -
    (colAng θ + (colAng φ)) ∈ cInt := by
  apply of_ang_zero ((moderate_toRealAng (θ + φ)).represents.sub
    ((moderate_toRealAng θ).represents.add
      (moderate_toRealAng φ).represents))
  transfer i
  rw [AddCircle.coe_sub, AddCircle.coe_add, Ang.coe_real, Ang.coe_real, Ang.coe_real, sub_self]

theorem colAng_mk (x : Hyper ℝ) (hx : x.Moderate) :
    (Hyper.colAng ⌜(↧x : Ang)⌝) - x.col ∈ cInt := by
  apply of_ang_zero ((Hyper.moderate_toRealAng ⌜(↧x : Ang)⌝).represents.sub hx.represents)
  transfer i
  rw [AddCircle.coe_sub, Ang.coe_real, sub_self]

theorem ni_colAng : NearlyInternal colAng := NearlyInternalOn.hcol
    (by ni_hyper) (fun θ _ => moderate_toRealAng θ)

end Hyper

/-! ## Natural number tools -/

namespace Hyper

theorem ipow_zero {M : Type} [Monoid M] (x : Hyper M) :
    x.ipow (0 : Hyper ℕ) = 1 := by transfer i; simp

theorem ipow_one {M : Type} [Monoid M] (x : Hyper M) :
    x.ipow (1 : Hyper ℕ) = x := by transfer i; simp

theorem ipow_add {M : Type} [Monoid M] (x : Hyper M) (a b : Hyper ℕ) :
    x.ipow (a + b) = x.ipow a * x.ipow b := by transfer i; exact pow_add ..

/-- Calibrate total winding to any prescribed norm, in multiplicative
steps of norm one. -/
theorem calibrate [Scale] {b : Hyper ℕ} {δ : ℝ} (p : 1 < b) (s : b.Small) (hδ : 1 ≤ δ) :
    ∃ d : Hyper ℕ, 0 < d ∧ (b.ipow d).Poly ∧ ‖(b.ipow d).colNat‖ = δ := by
  obtain ⟨n, hn, u, rfl⟩ := Hyper.exists_poly_colNat_norm hδ
  obtain ⟨d, hd, lo, hi⟩ :
      ∃ d : Hyper ℕ, 0 < d ∧ n ≤ b.ipow d ∧ b.ipow d ≤ n * b := by
    transfer i [hn, p]
    obtain ⟨k, l, r⟩ := exists_nat_pow_near (Nat.succ_le_of_lt hn) p
    exact ⟨k + 1, by omega, r.le, by rw [pow_succ]; gcongr⟩
  have v := u.mul s.poly
  have w := v.mono hi
  have a := norm_mono w.colNat_nonneg (v.colNat_mono hi)
  rw [u.colNat_mul s.poly, norm_mul, s.norm_colNat (one_pos.trans p), mul_one] at a
  exact ⟨d, hd, w, a.antisymm (norm_mono u.colNat_nonneg (w.colNat_mono lo))⟩

end Hyper

/-! ## Fits -/

namespace Wind.Single

open Hyper

variable [Scale] (s : Single) {a b : Hyper ℕ}

theorem one_le_m : 1 ≤ s.m := s.m_big 1

theorem one_le_up : 1 ≤ s.m.up := Hyper.up_one.ge.trans (Hyper.up_le.mpr s.one_le_m)

theorem one_le_σ : 1 ≤ s.σ := le_trans (by norm_num) s.σ_ge

theorem fits_zero : s.fits 0 := by rw [fits, ipow_zero]; exact Hyper.poly_one
theorem fits_one : s.fits 1 := by rw [fits, ipow_one]; exact s.m_small.poly

variable {s}

theorem fits.poly (ha : s.fits a) : (s.m.ipow a).Poly := ha

private theorem degree_mono (s : Single) (le : a ≤ b) : s.m.ipow a ≤ s.m.ipow b := by
  have p := s.one_le_m
  transfer i [le, p]; exact Nat.pow_le_pow_right p le

theorem fits.mono (ha : s.fits a) (h : b ≤ a) : s.fits b :=
  ha.poly.mono (s.degree_mono h)

theorem fits.add (ha : s.fits a) (hb : s.fits b) : s.fits (a + b) := by
  rw [fits, ipow_add]
  exact ha.poly.mul hb.poly

theorem fits.natMul (ha : s.fits a) (n : ℕ) : s.fits (n * a) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact s.fits_zero
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact ih.add ha

theorem fits.sub (ha : s.fits a) (b) : s.fits (a - b) := ha.mono tsub_le_self

theorem fits.pow_slow (ha : s.fits a) {x : Hyper ℝ} (hp : 0 ≤ x)
    (h : ∀ k : ℕ, x ^ k ≤ s.m.up) : (x.ipow a).Slow := by
  refine Hyper.slow_of_all_pow_le ?_ ha.poly.moderate ?_
  · transfer i [hp]; exact pow_nonneg hp _
  · intro k
    have hs := h k
    transfer i [hs, hp]
    rw [pow_right_comm, Nat.cast_pow]
    exact pow_le_pow_left₀ (pow_nonneg hp _) hs _

theorem fits.fixed_slow (ha : s.fits a) {x : ℝ} (hp : 0 ≤ x) : ((Hyper.std x).ipow a).Slow := by
  apply ha.pow_slow (by transfer i; exact hp)
  intro k
  obtain ⟨n, h⟩ := exists_nat_gt (x ^ k)
  have b := s.m_big n
  transfer i [b]
  exact h.le.trans (Nat.cast_le.mpr b)

theorem fits.σ_slow (ha : s.fits a) : (s.σ.ipow a).Slow :=
  ha.pow_slow (zero_le_one.trans s.one_le_σ) s.σ_le

theorem fits.small (ha : s.fits a) : a.Small := by
  apply (ha.fixed_slow (x := 2) (by norm_num)).of_le a.up_nonneg
  transfer i
  exact_mod_cast (Nat.lt_two_pow_self ..).le

/-! ## Length: axial expansion (degree power) -/

variable (s) {n : RepresentativeSequence ℕ} {m : RepresentativeSequence ℝ}

@[simp] theorem len_zero : s.len 0 = 1 := by rw [len, ipow_zero, Hyper.colNat_one]

theorem len_one : s.len 1 = s.m.colNat := by rw [len, ipow_one]

theorem len_add (ha : s.fits a) (hb : s.fits b) :
    s.len (a + b) = s.len a * s.len b := by
  rw [len, ipow_add]; exact ha.poly.colNat_mul hb.poly

theorem len_split (ha : s.fits a) (le : b ≤ a) :
    s.len a = s.len (a - b) * s.len b := by
  rw [← s.len_add (ha.sub b) (ha.mono le), tsub_add_cancel_of_le le]

theorem ni_len : NearlyInternalOn s.len {i | s.fits i} :=
    NearlyInternalOn.colNat (by ni_hyper) fun _ h => h

theorem len_int (ha : s.fits a) : s.len a ∈ cInt := ha.poly.colNat_mem

theorem len_ge (ha : s.fits a) : 1 ≤ s.len a := by
  apply Hyper.colNat_one.ge.trans (ha.poly.colNat_mono _)
  have := s.one_le_m
  transfer i [this]
  exact one_le_pow₀ this

theorem len_pos (ha : s.fits a) : 0 < s.len a := zero_lt_one.trans_le (s.len_ge ha)

theorem len_mono (hb : s.fits b) (le : a ≤ b) : s.len a ≤ s.len b :=
  hb.poly.colNat_mono (s.degree_mono le)

theorem norm_len_mono (hb : s.fits b) (le : a ≤ b) : ‖s.len a‖ ≤ ‖s.len b‖ :=
  norm_mono (s.len_pos (hb.mono le)).le (s.len_mono hb le)

theorem norm_len_ge (ha : s.fits a) : 1 ≤ ‖s.len a‖ := by
  simpa using norm_mono zero_le_one (s.len_ge ha)

theorem norm_len_one : ‖s.len 1‖ = 1 := by
  rw [len_one]
  exact s.m_small.norm_colNat s.m_big.pos

theorem represents_len (ha : s.fits a) (e : Hyper.mk n = a) (u : Hyper.mk m = s.m.up) :
    Represents (fun i => m i ^ n i) (s.len a) := by
  rw [← Hyper.projectsTo_mk, show Hyper.mk _ = (s.m.ipow a).up from ?_]
  · exact ha.poly.represents
  · change (Hyper.mk m).ipow (Hyper.mk n) = _
    rw [u, e]
    transfer i; exact (Nat.cast_pow ..).symm

/-! ## Size: cumulative placement scale -/

theorem one_le_σ_pow (a : Hyper ℕ) : 1 ≤ s.σ.ipow a := by
  have := s.one_le_σ
  transfer i [this]; exact one_le_pow₀ this

@[simp] theorem size_zero : s.size 0 = 1 := by rw [size, ipow_zero, Hyper.col_one]

theorem size_one : s.size 1 = s.σ.col := by rw [size, ipow_one]

theorem size_add (ha : s.fits a) (hb : s.fits b) :
    s.size (a + b) = s.size a * s.size b := by
  rw [size, ipow_add]
  exact ha.σ_slow.moderate.col_mul hb.σ_slow.moderate

theorem size_split (ha : s.fits a) (le : b ≤ a) :
    s.size a = s.size (a - b) * s.size b := by
  rw [← s.size_add (ha.sub b) (ha.mono le), tsub_add_cancel_of_le le]

theorem ni_size : NearlyInternalOn s.size {i | s.fits i} :=
  NearlyInternalOn.hcol (by ni_hyper) fun _ h => (fits.σ_slow h).moderate

theorem size_ge (ha : s.fits a) : 1 ≤ s.size a :=
  Hyper.col_one.ge.trans (Hyper.slow_one.moderate.col_le ha.σ_slow.moderate (s.one_le_σ_pow a))

theorem size_pos (ha : s.fits a) : 0 < s.size a := zero_lt_one.trans_le (s.size_ge ha)

theorem size_mono (hb : s.fits b) (le : a ≤ b) : s.size a ≤ s.size b := by
  rw [s.size_split hb le]
  exact le_mul_of_one_le_left (s.size_pos (hb.mono le)).le (s.size_ge (hb.sub a))

theorem norm_size (ha : s.fits a) : ‖s.size a‖ = 1 :=
  le_antisymm ha.σ_slow.norm_le (by simpa using norm_mono zero_le_one (s.size_ge ha))

theorem represents_size (ha : s.fits a) (e : Hyper.mk n = a) (u : Hyper.mk m = s.σ) :
    Represents (fun i => m i ^ n i) (s.size a) := by
  rw [← Hyper.projectsTo_mk, show Hyper.mk _ = s.σ.ipow a from by rw [← u, ← e]; rfl]
  exact ha.σ_slow.moderate.represents

/-! ## Width: transverse shrinkage (well defined for all depths) -/

theorem α_le : s.α ≤ 1 := by
  by_contra! h
  apply s.det.not_gt
  calc
    1 < s.α ^ 2 := one_lt_pow₀ h (by decide)
    _ ≤ s.σ ^ 3 * s.α ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ s.one_le_σ)
    _ ≤ _ := le_mul_of_one_le_right
      (mul_nonneg (zero_le_one.trans (one_le_pow₀ s.one_le_σ)) (sq_nonneg _)) s.one_le_up

theorem α_pow_pos (a : Hyper ℕ) : 0 < s.α.ipow a := by
  have := s.α_pos
  transfer i [this]
  exact pow_pos this _

theorem α_pow_le (a : Hyper ℕ) : s.α.ipow a ≤ 1 := by
  have hp := s.α_pos
  have hl := s.α_le
  transfer i [hp, hl]
  exact pow_le_one₀ hp.le hl

theorem α_slow (a : Hyper ℕ) : (s.α.ipow a).Slow :=
  Hyper.slow_one.of_le (s.α_pow_pos a).le (s.α_pow_le a)

@[simp] theorem wid_zero : s.wid 0 = 1 := by rw [wid, ipow_zero, Hyper.col_one]

theorem wid_one : s.wid 1 = s.α.col := by rw [wid, ipow_one]

theorem wid_add (a b) : s.wid (a + b) = s.wid a * s.wid b := by
  rw [wid, ipow_add]
  exact (s.α_slow a).moderate.col_mul (s.α_slow b).moderate

theorem wid_natMul (a) (n : ℕ) : s.wid (n * a) = s.wid a ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, wid_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, wid_add, ih, pow_succ]

theorem wid_split (le : b ≤ a) :
    s.wid a = s.wid (a - b) * s.wid b := by
  rw [← s.wid_add, tsub_add_cancel_of_le le]

theorem ni_wid : NearlyInternal s.wid :=
  NearlyInternalOn.hcol (by ni_hyper) fun _ _ => (s.α_slow _).moderate

theorem wid_nonneg (a) : 0 ≤ s.wid a :=
  (s.α_slow a).moderate.col_nonneg (s.α_pow_pos a).le

theorem wid_le (a) : s.wid a ≤ 1 :=
  ((s.α_slow a).moderate.col_le Hyper.slow_one.moderate (s.α_pow_le a)).trans Hyper.col_one.le

theorem norm_wid_le (a) : ‖s.wid a‖ ≤ 1 := (s.α_slow a).norm_le

theorem wid_anti (le : a ≤ b) : s.wid b ≤ s.wid a := by
  rw [s.wid_split le]
  exact mul_le_of_le_one_left (s.wid_nonneg _) (s.wid_le _)

theorem norm_wid_anti (le : a ≤ b) : ‖s.wid b‖ ≤ ‖s.wid a‖ :=
  norm_mono (s.wid_nonneg b) (s.wid_anti le)

theorem represents_wid (e : Hyper.mk n = a) (u : Hyper.mk m = s.α) :
    Represents (fun i => m i ^ n i) (s.wid a) := by
  rw [← Hyper.projectsTo_mk, show Hyper.mk _ = s.α.ipow a from by rw [← u, ← e]; rfl]
  exact (s.α_slow a).moderate.represents

/-! ## Balance for fitting depths -/

theorem det_pow (ha : s.fits a) : s.size a ^ 3 * s.wid a ^ 2 * s.len a = 1 := by
  refine (((ha.σ_slow.moderate.represents.pow 3).mul
    ((s.α_slow a).moderate.represents.pow 2)).mul ha.poly.represents).col.symm.trans ?_
  have ht : s.σ.ipow a ^ 3 * s.α.ipow a ^ 2 * (s.m.ipow a).up = 1 := by
    have := s.det
    transfer i [this]
    rw [pow_right_comm, pow_right_comm _ _ 2, Nat.cast_pow, ← mul_pow, ← mul_pow, this, one_pow]
  rw [ht, Hyper.col_one]

theorem wid_pos (ha : s.fits a) : 0 < s.wid a := by
  refine (s.wid_nonneg a).lt_of_ne ?_
  intro h
  simpa [← h] using s.det_pow ha

theorem balance (ha : s.fits a) : ‖s.wid a‖ ^ 2 * ‖s.len a‖ = 1 := by
  simpa [s.norm_size ha] using congrArg norm (s.det_pow ha)

theorem norm_wid_lt (ha : s.fits a) (stretch : 1 < ‖s.len a‖) : ‖s.wid a‖ < 1 := by
  refine (s.norm_wid_le a).lt_of_ne (fun e => stretch.ne' ?_)
  simpa [e] using s.balance ha

/-! ## Depth selection -/

theorem depth {B : ℝ} (hB : 1 ≤ B) :
    ∃ a, s.fits a ∧ 0 < a ∧ ‖s.len a‖ = B :=
  let ⟨_, p, h, e⟩ := calibrate (s.m_big.gt 1) s.m_small hB
  ⟨_, h, p, e⟩

theorem exists_norm_len {B : ℝ} (hB : 1 ≤ B) :
    ∃ a, s.fits a ∧ ‖s.len a‖ = B :=
  let ⟨_, h, _, e⟩ := s.depth hB
  ⟨_, h, e⟩

theorem exists_stride : ∃ a, s.fits a ∧ ‖s.wid a‖ < 1 := by
  obtain ⟨_, h, e⟩ := s.exists_norm_len (B := 2) (by norm_num)
  exact ⟨_, h, s.norm_wid_lt h (by rw [e]; norm_num)⟩

end Wind.Single

/-! ## The memory formula and fold -/

namespace Wind.Single

open Hyper

variable {l k : Hyper (List Ang)}

private theorem get_pureList (θ : Hyper Ang) : θ.pureList.get 0 = θ := by transfer i; rfl

variable [Scale] (s : Single)

theorem off_nil : s.off .nil = 0 := by rw [off, Hyper.length_nil, Hyper.sum_range_zero]

theorem off_single (θ : Hyper Ang) :
    s.off (Hyper.pureList θ) = (s.m.colNat - 1) * (colAng θ) := by
  rw [off, Hyper.length_pureList, Hyper.sum_range_one, get_pureList]

theorem ni_off : NearlyInternalOn s.off {l | s.fits l.length} := by
  unfold off
  apply NearlyInternalOn.hyperSum_var (by ni_hyper) (fun _ h => (fits.small h).poly.card_range)
  exact (NearlyInternalOn.const _).mul (ni_colAng.after (by ni_hyper <;> fun_prop))

theorem off_append (hl : s.fits l.length) (hk : s.fits k.length) :
    s.off (l ++ k) = s.off l + s.off k := by
  unfold off
  rw [Hyper.length_append, Hyper.sum_range_add hl.small.poly hk.small.poly
      ((NearlyInternalOn.const _).mul (ni_colAng.after (by ni_hyper)))]
  simp_rw [Hyper.get_append_inr]
  congr 1
  exact Hyper.sum_congr hl.small.poly.card_range
    (fun i hi => by rw [Hyper.get_append_inl (Hyper.mem_range.mp hi)])

theorem memory_nil (z : 𝓡) : s.memory .nil z = 0 := by
  rw [memory, Hyper.length_nil, Hyper.sum_range_zero]

/-- The one-step addition to the transverse coordinate (after shrinking).
Compare `fold_h`, `fold_f`, `len_one`, `wid_one`, `size_one`: recovers
exactly the single-winding formula. -/
theorem memory_single (θ : Hyper Ang) (z : 𝓡) :
    s.memory (Hyper.pureList θ) z = s.c (z + (colAng θ)) := by
  rw [memory, Hyper.length_pureList, Hyper.sum_range_one, get_pureList, len_zero, one_mul,
    show (1 : Hyper ℕ) - 1 - 0 = 0 by transfer i; rfl, wid_zero, one_smul]

-- Each summand in memory is a copy of `s.c` with these three
-- coefficients (residual shrink, current frequency, phase).
-- Internal across the word; thus regularity through the sum.
private def coeff (p : Hyper (List Ang) × Hyper ℕ) : 𝓡 × 𝓡 × 𝓡 :=
  (s.wid (p.1.length - 1 - p.2), s.len p.2, colAng (p.1.get p.2))

private def part (p : (𝓡 × 𝓡 × 𝓡) × 𝓡) : AsymptoticVector2 :=
  p.1.1 • s.c (p.1.2.1 * p.2 + p.1.2.2)

private theorem regular_part : Regular s.part := by
  unfold part
  have := s.regular_c
  fun_prop

private theorem ni_coeff :
    NearlyInternalOn s.coeff {p | s.fits p.1.length ∧ p.2 ∈ p.1.length.range} :=
  (s.ni_wid.after (by ni_hyper <;> fun_prop)).prod <|
  (s.ni_len.comp NearlyInternalOn.id.snd (fun _ h => h.1.mono (Hyper.mem_range.mp h.2).le)).prod <|
  ni_colAng.after (by ni_hyper <;> fun_prop)

private theorem ni_coeff_one (hl : s.fits l.length) :
    NearlyInternalOn (fun i => s.coeff (l, i)) l.length.range.carrier :=
  s.ni_coeff.comp ((NearlyInternalOn.const l).prod NearlyInternalOn.id) fun _ h => ⟨hl, h⟩

theorem ni_memory : NearlyInternalOn (Function.uncurry s.memory) {p | s.fits p.1.length} := by
  unfold Function.uncurry memory
  apply NearlyInternalOn.hyperSum_var
    (by ni_hyper; fun_prop) (fun _ h => (fits.small h).poly.card_range)
  exact s.regular_part.ni.after
    ((s.ni_coeff.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
      (fun _ => id)).prod NearlyInternalOn.id.fst.snd)

private theorem ni_entry (hl : s.fits l.length) (z : 𝓡) :
    NearlyInternalOn (fun i => s.wid (l.length - 1 - i) • s.c
      (s.len i * z + (colAng (l.get i))))
      l.length.range.carrier :=
  s.regular_part.ni.after ((s.ni_coeff_one hl).prod (NearlyInternalOn.const z))

theorem memory_period (hl : s.fits l.length) {n : 𝓡} (hn : n ∈ cInt) :
    Function.Periodic (s.memory l) n := by
  intro z
  apply Hyper.sum_congr hl.small.poly.card_range
  intro i hi
  rw [mul_add, add_right_comm, s.periodic_c
    (mul_mem (s.len_int (hl.mono (Hyper.mem_range.mp hi).le)) hn)]

theorem memory_append (hl : s.fits l.length) (hk : s.fits k.length) (z : 𝓡) :
    s.memory (l ++ k) z =
      s.wid k.length • s.memory l z + s.memory k (s.len l.length * z) := by
  have hf := s.ni_entry (l := l ++ k) (by rw [Hyper.length_append]; exact hl.add hk) z
  rw [Hyper.length_append] at hf
  unfold memory
  rw [Hyper.length_append, Hyper.sum_range_add hl.small.poly hk.small.poly hf,
      ← Hyper.sum_smul hl.small.poly.card_range (s.ni_entry hl z)]
  congr 1
  · apply Hyper.sum_congr hl.small.poly.card_range
    intro i hi
    rw [Hyper.get_append_inl (Hyper.mem_range.mp hi),
        show l.length + k.length - 1 - i = k.length + (l.length - 1 - i) by
          transfer j [hi]; simp at hi; omega,
        s.wid_add, mul_smul]
  · apply Hyper.sum_congr hk.small.poly.card_range
    intro i hi
    rw [Hyper.get_append_inr,
        show l.length + k.length - 1 - (l.length + i) = k.length - 1 - i by transfer j; omega,
        s.len_add hl (hk.mono (Hyper.mem_range.mp hi).le), mul_comm (s.len _), mul_assoc]

theorem family_entry (hl : s.fits l.length) :
    RegFamily
      (fun i z => s.wid (l.length - 1 - i) • s.c (s.len i * z + (colAng (l.get i))))
      l.length.range.carrier univ :=
  RegFamily.slice s.regular_part uniqueDiffOn_univ (s.ni_coeff_one hl) uniqueDiffOn_univ
    (fun _ _ _ _ => mem_univ _)

theorem regular_memory (hl : s.fits l.length) : Regular (s.memory l) :=
  (s.family_entry hl).hyperSum hl.small.poly.card_range (.of_isOpen isOpen_univ)
    uniqueDiffOn_univ

/-- Slope read at the final longitudinal rate: each contribution
gets differentiated at the inverse expansion of its suffix. -/
theorem dirDerivWithin_memory (hl : s.fits l.length) (z : 𝓡) :
    dirDerivWithin univ (s.len l.length)⁻¹ (s.memory l) z = l.length.range.sum (fun i =>
      s.wid (l.length - 1 - i) •
        dirDerivWithin univ (s.len (l.length - i))⁻¹ s.c
          (s.len i * z + (colAng (l.get i)))) := by
  refine ((s.family_entry hl).dirDerivWithin_hyperSum hl.small.poly.card_range
    (.of_isOpen isOpen_univ)
    uniqueDiffOn_univ _ (mem_univ z)).trans (Hyper.sum_congr hl.small.poly.card_range ?_)
  intro i hi
  have h : RegularAt (fun x => s.len i * x) z := by fun_prop
  have k := h.add (RegularAt.const (colAng (l.get i)))
  rw [((s.regular_c.regAt Filter.univ_mem).comp k).cdr.dirDerivWithin_const_smul,
    (s.regular_c.regAt Filter.univ_mem).cdr.dirDerivWithin_after k.cdr,
    h.cdr.dirDerivWithin_add (RegularAt.const _).cdr, RegularAt.id.cdr.dirDerivWithin_const_mul,
    dirDerivWithin_id_univ, dirDerivWithin_const, add_zero]
  have le := (Hyper.mem_range.mp hi).le
  have eq : s.len i * (s.len l.length)⁻¹ = (s.len (l.length - i))⁻¹ := by
    rw [s.len_split hl le, mul_inv_rev, mul_inv_cancel_left₀ (s.len_pos (hl.mono le)).ne']
  rw [eq]

/-! ## The fold -/

@[simp] theorem fold_h (l : Hyper (List Ang)) (z : 𝓡) :
    (s.fold l).h z = s.wid l.length := rfl

@[simp] theorem fold_c (l : Hyper (List Ang)) :
    (s.fold l).c = s.memory l := rfl

@[simp] theorem fold_f (l : Hyper (List Ang)) (z : 𝓡) :
    (s.fold l).f z = s.len l.length * z := rfl

@[simp] theorem fold_g (l : Hyper (List Ang)) (z : 𝓡) :
    (s.fold l).g z = s.len l.length := by
  change dirDerivWithin univ 1 (fun x => _ * x) z = _
  rw [RegularAt.id.cdr.dirDerivWithin_const_mul, dirDerivWithin_id_univ, mul_one]

theorem fold_nil (p : AsymptoticVector3) : s.fold .nil p = p := by
  simp [Fold.toFun, Hyper.length_nil, memory_nil]

/-- Memory as a monoid action on chart space. -/
theorem fold_append (hl : s.fits l.length) (hk : s.fits k.length) (p : AsymptoticVector3) :
    s.fold (l ++ k) p = s.fold k (s.fold l p) := by
  simp only [Fold.toFun, fold_h, fold_c, fold_f, mk3_two, hor_mk3, Hyper.length_append]
  rw [s.wid_add, s.len_add hl hk, s.memory_append hl hk, mul_comm (s.wid _),
      mul_comm (s.len _) (s.len _), mul_smul, smul_add, add_assoc, mul_assoc]

theorem fold_shift (hl : s.fits l.length) {n : 𝓡} (hn : n ∈ cInt) (p : AsymptoticVector3) :
    s.fold l (shift n p) = shift (s.len l.length * n) (s.fold l p) := by
  apply pair3.symm.injective
  simp [Fold.toFun, shift, s.memory_period hl hn (p 2), mul_add]

end Wind.Single

namespace Wind

variable [Scale]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

omit [Scale] in
theorem ni_length : NearlyInternal (Hyper.length (α := Ang)) := by ni_hyper

theorem Single.ni_fold (s : Single) {U : Set X}
    {L : X → Hyper (List Ang)} {y : X → AsymptoticVector3}
    (a : NearlyInternalOn L U) (b : NearlyInternalOn y U) (h : ∀ z ∈ U, s.fits (L z).length) :
    NearlyInternalOn (fun z => s.fold (L z) (y z)) U := by
  have e := ni_length.after a
  have c := b.apply 2
  have m := s.ni_memory.comp (a.prod c) h
  exact ((((s.ni_wid.after e).smul (b.clm hor)).add m).prod
    ((s.ni_len.comp e h).mul c)).clm pair3.toContinuousLinearMap

theorem Single.Filled.strip_returns {s : Single} (h : s.Filled)
    {l : Hyper (List Ang)} (fit : s.fits l.length) :
    Returns (strip 1) (strip 0.4) l.length (s.fold l) where
  self e p _ := by
    have z := Hyper.drop_length l
    rw [e, Hyper.drop_zero] at z
    rw [z]
    exact s.fold_nil p
  core := h.image fit

theorem Single.Law.fold_strip {s : Single} (h : s.Law)
    {l : Hyper (List Ang)} (fit : s.fits l.length)
    {r : 𝓡} (small : 0.4 ≤ r) (large : r ≤ 1) :
    MapsTo (s.fold l) (strip r) (strip r) :=
  (h.toFilled.strip_returns fit).mapsTo (strip_mono large) (strip_mono small)

end Wind
end VorticityPreparation.Asymptotic

end

end OAI.MathematicalPhysics.NavierStokes
