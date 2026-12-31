module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Time
public import OAI.Analysis.AsymptoticField.Array
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.MomentProblem.WeightedInterval

/-!
# Moment kernels in càdlàg time

First, raw formulas in normalized coordinates (cells every `C` units).
Each channel reads a cutoff moment and writes at a small part of the
right shoulder of its cell, through Gram biorthogonality on that part.
We take advantage of freedom of support to make *all* writes disjoint,
even those of the same cell.

Then descent. Saturation chooses the moment count;
read (`probe`) and write (`printPage`) have regular traces, as
well as the exact support, sparsity and readback identities in
the model.
-/

open OAI.Analysis AsymptoticField.Hyperfinite
open AsymptoticField.SmoothRepresentative
open AsymptoticField.ValuationHistory NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Tests.Stamp

open scoped FastNormed

namespace Raw
open Set Filter Topology _root_.MeasureTheory
open scoped ContDiff

variable {C : ℝ} {q : ℕ}

/-! ## Biorthogonal channels -/

@[no_expose] def fence : ℕ → ℝ := (exists_seq_strictMono_tendsto' zero_lt_one).choose

theorem fence_mono : StrictMono fence := (exists_seq_strictMono_tendsto' zero_lt_one).choose_spec.1

theorem fence_unit : ∀ n, fence n ∈ Ioo 0 1 :=
  (exists_seq_strictMono_tendsto' zero_lt_one).choose_spec.2.1

/-- A disjoint fitting of closed intervals inside (0,1). -/
def zone (r : Fin q) := Icc (fence (2 * r.val)) (fence (2 * r.val + 1))

private theorem gram_zone (r : Fin q) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ≠ 0 → x ∈ zone r) ∧
      ∀ i : Fin q, ∫ x in (0 : ℝ)..1, x ^ i.val * f x = if i = r then 1 else 0 := by
  obtain ⟨_, h₁, h₂, h₃⟩ := MomentProblem.exists_poly Fin.val_injective
    (fence_mono (Nat.lt_succ_self (2 * r.val))) (fence_unit _).1.le (fence_unit _).2.le
    (fun i => if i = r then 1 else 0)
  exact ⟨_, h₁, fun _ hx => Ioo_subset_Icc_self (h₂ hx),
    fun i => by simp_rw [mul_comm (_ ^ _)]; exact h₃ i⟩

/-- Write bump. -/
@[no_expose] def θ (r : Fin q) := (gram_zone r).choose

theorem zone_unit {r : Fin q} : zone r ⊆ Icc 0 1 :=
  Icc_subset_Icc (fence_unit _).1.le (fence_unit _).2.le

theorem smooth_θ (r : Fin q) : ContDiff ℝ ∞ (θ r) := (gram_zone _).choose_spec.1

theorem zone_θ {r : Fin q} {x} (hx : θ r x ≠ 0) : x ∈ zone r :=
  (gram_zone _).choose_spec.2.1 x hx

theorem compact_θ (r : Fin q) : HasCompactSupport (θ r) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ => zone_θ)

theorem read_θ (i r : Fin q) :
    ∫ x in (0 : ℝ)..1, x ^ i.val * θ r x = if i = r then 1 else 0 :=
  (gram_zone _).choose_spec.2.2 i

/-- Read bump (coordinate power times cutoff). -/
def ink (C : ℝ) (r : Fin q) (x : ℝ) : ℝ :=
  (Real.smoothTransition (x + C - 1) - Real.smoothTransition (x - 1)) * x ^ r.val

theorem smooth_ink (r : Fin q) : ContDiff ℝ ∞ (ink C r) :=
  ((Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop)

theorem zone_ink (hc : 4 ≤ C) {r : Fin q} {x} (hx : ink C r x ≠ 0) :
    x ∈ Ioo (1 - C) 2 := by
  constructor <;> by_contra! h <;> apply hx
  · rw [ink, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self, zero_mul]
  · rw [ink, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

theorem compact_ink (hc : 4 ≤ C) (r : Fin q) : HasCompactSupport (ink C r) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx => Ioo_subset_Icc_self (zone_ink hc hx))

/-- A subpower budget will be chosen by letting q grow slowly. -/
structure Budget (C : ℝ) (q : ℕ) (B : ℝ) : Prop where
  count : q ≤ B
  ink (r : Fin q) {n : ℕ} : n ≤ q → ∀ x, ‖iteratedFDeriv ℝ n (ink C r) x‖ ≤ B
  mark (r : Fin q) {n : ℕ} : n ≤ q → ∀ x, ‖iteratedFDeriv ℝ n (θ r) x‖ ≤ B

theorem budget (hc : 4 ≤ C) (q : ℕ) : ∃ B, Budget C q B := by
  have uniform (f : Fin q → ℝ → ℝ) (hs : ∀ r, ContDiff ℝ ∞ (f r))
      (hc : ∀ r, HasCompactSupport (f r)) :
      ∃ B, ∀ r n, n ≤ q → ∀ x, ‖iteratedFDeriv ℝ n (f r) x‖ ≤ B := by
    choose b hb using fun r n =>
      ((hc r).iteratedFDeriv n).exists_bound_of_continuous
        ((hs r).continuous_iteratedFDeriv (mod_cast le_top))
    obtain ⟨B, hB⟩ := Finite.exists_le (fun p : Fin q × Fin (q + 1) => b p.1 p.2)
    exact ⟨B, fun r n hn x => (hb r n x).trans (hB (r, ⟨n, by omega⟩))⟩
  obtain ⟨_, hf⟩ := uniform _ smooth_ink (compact_ink hc)
  obtain ⟨_, hg⟩ := uniform _ smooth_θ compact_θ
  exact ⟨_, le_max_right ..,
    fun r _ hn x => le_max_of_le_left (le_max_of_le_left (hf r _ hn x)),
    fun r _ hn x => le_max_of_le_left (le_max_of_le_right (hg r _ hn x))⟩

variable {K : ℕ}

/-- Channel indices (cell, moment). -/
abbrev Mark (K q : ℕ) := Fin K × Fin q

def z (C : ℝ) (i : Mark K q) (s : ℝ) : ℝ := s - i.1.val * C

theorem smooth_z (i : Mark K q) : ContDiff ℝ ∞ (z C i) := contDiff_id.sub contDiff_const

/-- If in one cell probe and writing, the write belongs to that cell. -/
theorem same (hc : 4 ≤ C) {i j : Mark K q} {s}
    (hi : z C i s ∈ Ioo (1 - C) 2) (hj : z C j s ∈ Icc 0 1) :
    i.1 = j.1 := by
  rw [mem_Ioo, z] at hi
  rw [mem_Icc, z] at hj
  have step {a b : ℕ} (h : a * C < (b + 1 : ℝ) * C) : a ≤ b := by
    have := lt_of_mul_lt_mul_right h (le_trans (by norm_num) hc)
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  exact Fin.ext (le_antisymm (step (by linarith)) (step (by linarith)))

theorem sparse (hc : 4 ≤ C) {i j : Mark K q} {s}
    (hi : z C i s ∈ zone i.2) (hj : z C j s ∈ zone j.2) : i = j := by
  have he := same hc (Icc_subset_Ioo (by linarith) (by norm_num) (zone_unit hi)) (zone_unit hj)
  rw [show z C i s = z C j s by rw [z, z, he]] at hi
  refine Prod.ext he (Fin.ext ?_)
  have h₁ := fence_mono.le_iff_le.mp (hi.1.trans hj.2)
  have h₂ := fence_mono.le_iff_le.mp (hj.1.trans hi.2)
  omega

/-! ## Assembling channels -/

def pick (C : ℝ) [NeZero K] [NeZero q] (s : ℝ) : Mark K q :=
  Classical.epsilon (fun i => z C i s ∈ zone i.2)

def sense (C : ℝ) (i : Mark K q) (s : ℝ) := ink C i.2 (z C i s)

theorem smooth_sense (i : Mark K q) : ContDiff ℝ ∞ (sense C i) :=
  (smooth_ink _).comp (smooth_z _)

theorem smooth_shift (i : Mark K q) : ContDiff ℝ ∞ (fun t => θ i.2 (z C i t)) :=
  (smooth_θ _).comp (smooth_z _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stamp (C : ℝ) (a : Mark K q → E) (s : ℝ) :=
  ∑ i, θ i.2 (z C i s) • a i

theorem smooth_stamp (a : Mark K q → E) : ContDiff ℝ ∞ (stamp C a) := by
  apply ContDiff.sum
  intro i _
  exact (smooth_shift _).smul contDiff_const

section
variable [NeZero K] [NeZero q]

/-- The write sum locally reduces to a *single* mark. -/
theorem stamp_pick (hc : 4 ≤ C) (a : Mark K q → E) (s) :
    let i : Mark K q := pick C s
    stamp C a =ᶠ[𝓝 s] fun t => θ i.2 (z C i t) • a i := by
  intro i
  have h : ∀ᶠ t in 𝓝 s, ∀ j : Mark K q, j ≠ i → θ j.2 (z C j t) = 0 := by
    rw [eventually_all]
    intro j
    rw [eventually_imp_distrib_left]
    intro hj
    have off : z C j s ∉ zone j.2 := by
      intro hz
      have hi : z C i s ∈ zone i.2 := Classical.epsilon_spec
        (show ∃ k : Mark K q, z C k s ∈ zone k.2 from ⟨j, hz⟩)
      exact hj (sparse hc hz hi)
    filter_upwards [(smooth_z _).continuous.continuousAt
      (isClosed_Icc.isOpen_compl.mem_nhds off)]
    exact fun _ ho => of_not_not (fun hn => ho (zone_θ hn))
  filter_upwards [h] with t ht
  exact Fintype.sum_eq_single _ (fun j hj => by rw [ht j hj, zero_smul])

theorem Budget.stamp (hc : 4 ≤ C) {B} (h : Budget C q B) (a : Mark K q → E)
    {n : ℕ} (hn : n ≤ q) (s) :
    ‖iteratedFDeriv ℝ n (stamp C a) s‖ ≤ ‖a‖ * B := by
  let i : Mark K q := pick C s
  have hf : ContDiff ℝ n (fun t => θ i.2 (z C i t)) :=
    (smooth_shift _).of_le (mod_cast le_top)
  rw [((stamp_pick hc a s).iteratedFDeriv ℝ n).self_of_nhds,
    iteratedFDeriv_smul_const_apply hf.contDiffAt]
  unfold z
  rw [iteratedFDeriv_comp_sub]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le ..).trans
    (mul_le_mul (by simpa using norm_le_pi_norm a i) (h.mark _ hn _)
      (norm_nonneg _) (norm_nonneg _))

end

theorem compact_stamp (C) (a : Mark K q → E) : HasCompactSupport (stamp C a) := by
  have e : stamp C a = ∑ i, fun s => θ i.2 (z C i s) • a i :=
    funext fun _ => by rw [stamp, Finset.sum_apply]
  rw [e]
  apply HasCompactSupport.finset_sum
  intro i _
  exact ((compact_θ _).comp_homeomorph (Homeomorph.subRight _)).smul_right (f' := fun _ => a i)

theorem compact_sense (hc : 4 ≤ C) (i : Mark K q) : HasCompactSupport (sense C i) :=
  (compact_ink hc _).comp_homeomorph (Homeomorph.subRight _)

/-! ## Readback identity -/

private theorem orth (hc : 4 ≤ C) (i j : Mark K q) {l u}
    (hl : z C i l ≤ 0) (hu : 1 ≤ z C i u) :
    ∫ s in l..u, sense C i s * θ j.2 (z C j s) = if i = j then 1 else 0 := by
  by_cases he : i.1 = j.1
  case neg =>
    have e (s) : sense C i s * θ j.2 (z C j s) = 0 := by
      by_contra h
      exact he (same hc (zone_ink hc (left_ne_zero_of_mul h))
        (zone_unit (zone_θ (right_ne_zero_of_mul h))))
    simp [e, show i ≠ j from fun h => he (congrArg _ h)]
  have e (s) : sense C i s * θ j.2 (z C j s) =
      z C i s ^ i.2.val * θ j.2 (z C i s) := by
    rw [show z C j s = z C i s by rw [z, z, he]]
    by_cases h : θ j.2 (z C i s) = 0
    · simp [h]
    obtain ⟨hx, hy⟩ := zone_unit (zone_θ h)
    rw [sense, ink, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul]
  simp_rw [e, z]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ i.2.val * θ j.2 x)]
  have h {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) :
      ∫ x in a..b, x ^ i.2.val * θ j.2 x = ∫ x, x ^ i.2.val * θ j.2 x :=
    intervalIntegral.integral_eq_integral_of_support_subset fun _ hx =>
      Icc_subset_Ioc (ha.trans_lt (fence_unit _).1) ((fence_unit _).2.le.trans hb)
        (zone_θ (right_ne_zero_of_mul hx))
  unfold z at hl hu
  rw [h hl hu, ← h le_rfl le_rfl, read_θ]
  simp [Prod.ext_iff, he]

variable [CompleteSpace E]

private theorem read (hc : 4 ≤ C) (a : Mark K q → E) (i : Mark K q) {l u}
    (hl : z C i l ≤ 0) (hu : 1 ≤ z C i u) :
    ∫ s in l..u, sense C i s • stamp C a s = a i := by
  simp only [stamp, Finset.smul_sum, smul_smul]
  rw [intervalIntegral.integral_finsetSum]
  · simp [intervalIntegral.integral_smul_const, orth hc i _ hl hu, ite_smul]
  · intro j _
    exact (((smooth_sense _).continuous.mul (smooth_shift _).continuous).smul
      continuous_const).intervalIntegrable ..

/-- Biorthogonality on the unit interval after rescaling. -/
theorem read_slot (hc : 4 ≤ C) (a : Mark K q → E) (i : Mark K q)
    (o : ℝ) {w : ℝ} (hw : 0 < w)
    (hl : z C i ((0 - o) / w) ≤ 0) (hu : 1 ≤ z C i ((1 - o) / w)) :
    ∫ t in (0 : ℝ)..1, sense C i ((t - o) / w) • stamp C a ((t - o) / w) = w • a i := by
  rw [intervalIntegral.integral_comp_sub_right
      (fun t => sense C i (t / w) • stamp C a (t / w)),
    intervalIntegral.integral_comp_div
      (fun s => sense C i s • stamp C a s) hw.ne',
    read hc a i hl hu]

end Raw

/-! ## Descent -/

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- Kernel shape. Number of moments per cell goes to infinity,
but slowly enough to pay for the derivative costs of biorthogonality. -/
class Dial where
  C : ℝ
  ok : 4 ≤ C
  q : RepresentativeSequence ℕ
  [nz : ∀ i, NeZero (q i)]
  B : RepresentativeSequence ℝ
  large (n : ℕ) : Ev i, n < q i
  budget (i) : Raw.Budget C (q i) (B i)
  slow : B ≼ 1

attribute [instance] Dial.nz

export Dial (C q B)

theorem exists_dial (c : ℝ) (hc : 4 ≤ c) : ∃ _ : Dial, C = c := by
  choose b hb using Raw.budget hc
  obtain ⟨n, hn, hb'⟩ := overspill (P := fun n => (fun i => b (n i + 1)) ≼ 1)
    (by ns_closed) (fun _ => Growth.const _)
  exact ⟨⟨c, hc, fun i => n i + 1, _, fun m => (hn m).mono fun _ h => Nat.lt_add_one_of_le h,
    fun _ => hb _, hb'⟩, rfl⟩

/-- Number of cells, placement and scale. `orig` is `center 0`. -/
class Grid where
  K : RepresentativeSequence ℕ
  [nz : ∀ i, NeZero (K i)]
  orig : Hyper ℝ
  w : Hyper ℝ
  orig_mod : orig.Moderate
  w_mod : w.Moderate
  w_pos : 0 < w
  w_ne : w.col ≠ 0

attribute [instance] Grid.nz
export Grid (K orig w)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [Dial]

theorem q_small : (Hyper.mk q).Small := by
  suffices h : (Hyper.mk q).up ≤ Hyper.mk B from
    (Hyper.slow_mk.mpr Dial.slow).of_le (Hyper.up_nonneg _) h
  transfer i
  exact (Dial.budget i).count

variable [Grid]

abbrev Key (i : ℕ) := Raw.Mark (K i) (q i)
abbrev Tag := Ultra Key

/-- Data, one vector per channel. -/
abbrev Page (E : Type) [NormedAddCommGroup E] := ColArray Key (fun _ => E)

def cell (d : Tag) := Hyper.mk fun i => (reprSeq d i).1.val

abbrev cells := Hyper.mk K

theorem cell_lt (d) : cell d < cells := by
  transfer i
  exact (reprSeq d i).1.isLt

def coord (t : Hyper ℝ) := (t - orig) / w

/-- Local dimensionless coordinate of cell `n` (center goes to zero). -/
def znum (n : Hyper ℕ) (t : Hyper ℝ) : Hyper ℝ := coord t - n.up * Hyper.std C
abbrev z (d : Tag) := znum (cell d)

theorem represents_cell {d₀} {d : Tag} (hd : Represents d₀ d) :
    cell d = Hyper.mk fun i => (d₀ i).1.val :=
  Filter.Germ.coe_eq.mpr ((Ultra.ev_eq (represents_reprSeq d) hd).mono fun _ hi => by simp only [hi])

theorem ni_cell : NearlyInternal cell :=
    ⟨fun _ d => d.1.val, fun _ _ _ hd => (represents_cell hd).symm⟩

open scoped ContDiff

omit [Scale] [Dial] [Grid] [NormedSpace ℝ E] in
theorem cad {f : ℝ → E} (hf : Continuous f) (hc : HasCompactSupport f) (o w : ℝ) :
    IsCad (fun t => f ((t - o) / w)) := by
  by_cases hw : w = 0
  · simp only [hw, div_zero]; exact .const _
  simp only [div_eq_mul_inv]
  let e := (Homeomorph.subRight o).trans (Homeomorph.mulRight₀ w⁻¹ (inv_ne_zero hw))
  have h := (hc.comp_homeomorph e).is_zero_at_infty
  exact .ofContinuous (hf.comp e.continuous)
    ⟨_, h.mono_left atTop_le_cocompact⟩ ⟨_, h.mono_left atBot_le_cocompact⟩

omit [Dial] in
/-- Descent tool to prove smoothness of both read and write.
Growth bounds on raw derivatives in C-spacing coordinates
become jet estimates at rate `‖w.col‖⁻¹`. -/
private theorem desc {R} (hr : ‖w.col‖ = Real.exp (-R))
    {f : CCad E} (A : ℝ) (g : RepresentativeSequence (ℝ → E))
    (r : ∀ t : Hyper ℝ, Represents (fun i => g i ((t.seq i - orig.seq i) / w.seq i)) (f t))
    (hs : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ n (t : RepresentativeSequence ℝ),
      (fun i => iteratedFDeriv ℝ n (g i) (t i)) ≼ scalePower A) :
    SmoothTrace R f (Real.exp A) := by
  rw [SmoothTrace, ← hr]
  have tame : TameOn g (univ : Set 𝓡) :=
    fun _ _ _ _ => ⟨fun k => holds_of_all fun _ => ((hs _).of_le
      (mod_cast le_top)).contDiffAt,
      fun k => (h k _).polyGrowth⟩
  obtain ⟨v, hv⟩ := tame.exists_sMRepOn (Col E)
  refine ⟨fun x => v (w.col⁻¹ • (x - orig.col)), hv.regOn.after (by fun_prop), ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [smul_eq_mul, ← div_eq_inv_mul]
    exact (r t).eq (hv.repOn trivial
      ((ht.rep.sub Grid.orig_mod.rep).div Grid.w_mod.rep Grid.w_ne))
  · intro x
    have j (y) := SMRep.cjet_of_growth (a := A) (r := 0) hv (represents_reprSeq y)
      (fun k => by simpa using h k (reprSeq y))
    refine (j _).comp (((PositiveOrderJetBound.id (by simp) Subset.rfl).sub_const _).const_smul _ ?_)
    rw [Real.exp_zero]
    intro d hd
    change ‖_ * d‖ ≤ 1
    rw [norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans inv_mul_le_one

/-! ## Pointwise writing -/

def s (t : Hyper ℝ) (i : ℕ) := (t.seq i - orig.seq i) / w.seq i

def whereRaw (t : Hyper ℝ) (i : ℕ) : Key i := Raw.pick C (s t i)
def spot (t : Hyper ℝ) : Tag := Ultra.mk (whereRaw t)
def doseRaw (t) (i : ℕ) := Raw.θ (whereRaw t i).2 (Raw.z C (whereRaw t i) (s t i))
def dose (t : Hyper ℝ) : 𝓡 := DCol.lift (doseRaw t)

theorem dose_slow (t) : doseRaw t ≼ scalePower 0 := by
  rw [scalePower_zero]
  refine Dial.slow.mono' (holds_of_all fun i => ?_)
  simpa [doseRaw] using (Dial.budget i).mark _ (Nat.zero_le _) _

theorem represents_dose (t) : Represents (doseRaw t) (dose t) :=
  DCol.represents_lift (dose_slow t).polyGrowth

theorem norm_dose (t) : ‖dose t‖ ≤ 1 := by
  rw [← Real.exp_zero, (represents_dose t).norm_le_exp_iff]
  exact dose_slow t

theorem dose_zone {t} (ht : dose t ≠ 0) : z (spot t) t ∈ Icc 0 1 := by
  have ev := (represents_dose t).ev_ne_zero ht
  rw [z, spot, represents_cell (Ultra.represents_mk _), mem_Icc]
  transfer i [ev]
  exact Raw.zone_unit (Raw.zone_θ ev)

def printRaw (i) (a : Key i → E) : Cad E :=
  .mk _ (cad (Raw.smooth_stamp a).continuous (Raw.compact_stamp C a) (orig.seq i) (w.seq i))

/-- Write all entries into a smooth history. -/
def printPage (a : Page E) : CCad E :=
  MCad.lift fun i => printRaw i (reprSeq a i)

private theorem print_eq {a : Page E} {a₀} (ha : Represents a₀ a) (u : RepresentativeSequence ℝ) :
    Represents (fun i => printRaw i (a₀ i) (u i))
      (dose (Hyper.mk u) • cget a (spot (Hyper.mk u))) := by
  let t := Hyper.mk u
  refine ((represents_dose t).smul (ha.cget (Ultra.represents_mk (whereRaw t)))).congr ?_
  filter_upwards [Hyper.seq_mk u] with i hi
  rw [← hi]
  exact ((Raw.stamp_pick Dial.ok (a₀ i) (s t i)).self_of_nhds).symm

/-- Reduction to a single channel, independently of data. -/
theorem print_apply (a : Page E) (t) :
    printPage a t = dose t • cget a (spot t) :=
  MCad.lift_apply (fun t => dose t • cget a (spot t)) (print_eq (represents_reprSeq a)) t

theorem represents_print {a : Page E} {a₀} (ha : Represents a₀ a) :
    Represents (fun i => printRaw i (a₀ i)) (printPage a) :=
  MCad.represents_iff.mpr fun u => by rw [print_apply]; exact print_eq ha u

theorem ni_print : NearlyInternal (printPage (E := E)) := ⟨_, fun _ _ _ => represents_print⟩

theorem trace_print {r} (hr : ‖w.col‖ = Real.exp (-r))
    {a : Page E} {A} (ha : ‖a‖ ≤ Real.exp A) :
    SmoothTrace r (printPage a) (Real.exp A) := by
  refine desc hr A (fun i => Raw.stamp C (reprSeq a i))
    (Rep.atSeq (represents_print (represents_reprSeq a)))
      (fun _ => Raw.smooth_stamp _) (fun n _ => ?_)
  rw [← add_zero A]
  refine (((represents_reprSeq _).norm_le_exp_iff.mp ha).mag.mul_scalePower
    (show B ≼ scalePower 0 by rw [scalePower_zero]; exact Dial.slow)).mono' ?_
  filter_upwards [Dial.large n] with i hi
  exact (Dial.budget i).stamp Dial.ok _ hi.le _

/-! ## Reading -/

def probeRaw (i) (d : Key i) : Cad ℝ :=
  .mk _ (cad (Raw.smooth_sense d).continuous (Raw.compact_sense Dial.ok d)
    (orig.seq i) (w.seq i))

/-- Read multiplier. -/
def probe (d : Tag) : CCad ℝ := MCad.lift fun i => probeRaw i (reprSeq d i)

private theorem probe_slow (d : Tag) : (fun i => probeRaw i (reprSeq d i)) ≼ scalePower 0 := by
  rw [scalePower_zero]
  refine Dial.slow.mono' (holds_of_all fun i => Cad.norm_le_iff.mpr fun _ => ?_)
  change ‖Raw.ink ..‖ ≤ _
  simpa using (Dial.budget i).ink _ (Nat.zero_le _) _

theorem probe_seq (d) : Represents (fun i => probeRaw i (reprSeq d i)) (probe d) :=
  MCad.represents_lift (probe_slow d).polyGrowth

theorem represents_probe {d₀ d} (hd : Represents d₀ d) :
    Represents (fun i => probeRaw i (d₀ i)) (probe d) :=
  (probe_seq d).congr ((Ultra.ev_eq (represents_reprSeq d) hd).mono fun _ => congrArg _)

theorem ni_probe : NearlyInternal probe := ⟨_, fun _ _ _ => represents_probe⟩

theorem norm_probe (d) : ‖probe d‖ ≤ 1 := by
  rw [← Real.exp_zero]
  exact (probe_seq d).norm_le_exp_iff.mpr (probe_slow d)

theorem taper_probe {r} (hr : ‖w.col‖ = Real.exp (-r)) (d) : Taper r (probe d) := by
  rw [Taper, ← Real.exp_zero]
  refine desc hr 0 (fun i => Raw.sense C (reprSeq d i)) (Rep.atSeq (probe_seq d))
    (fun _ => Raw.smooth_sense _) (fun n _ => ?_)
  rw [scalePower_zero]
  refine Dial.slow.mono' ?_
  filter_upwards [Dial.large n] with i hi
  unfold Raw.sense Raw.z
  rw [iteratedFDeriv_comp_sub]
  exact (Dial.budget i).ink _ hi.le _

theorem probe_zone {d t} (ht : probe d t ≠ 0) :
    z d t ∈ Ioo (1 - Hyper.std C) 2 := by
  have ev := (Rep.atSeq (probe_seq d) t).ev_ne_zero ht
  rw [mem_Ioo]
  transfer i [ev]
  exact Raw.zone_ink Dial.ok ev

theorem probe_print [CompleteSpace E] (d) (hl : z d 0 ≤ 0) (hu : 1 ≤ z d 1) (a : Page E) :
    MCad.ii 0 1 (probe d •ₜ printPage a) = w.col • cget a d := by
  refine (MCad.represents_ii Represents.zero Represents.one
    (represents_overlay (probe_seq d) (represents_print (represents_reprSeq a)))).eq_of_eq
    (Grid.w_mod.rep.smul ((represents_reprSeq a).cget (represents_reprSeq d))) ?_
  have hw := Grid.w_pos
  transfer i [hl, hu, hw]
  exact Raw.read_slot Dial.ok _ _ _ hw hl hu

/-! ## Probe polynomials of standard order -/

def pitch := Hyper.std C
def span := pitch * w
def foot (n : Hyper ℕ) := orig + (n.up - 1) * span
def center (n : Hyper ℕ) := foot (n + 1)
def roof (n : Hyper ℕ) := center n + 2 * w
def edge (n) := ramp (foot n + w) w

/-- Cell cutoff; `moment` relates to `probe`. -/
def mask (n) := edge n - edge (n + 1)

omit [Grid] in
theorem pitch_ge : 4 ≤ pitch := by transfer i; exact Dial.ok

theorem span_ge : 4 * w ≤ span := mul_le_mul_of_nonneg_right pitch_ge Grid.w_pos.le

theorem center_foot (n) : center n = foot n + span := by
  simp only [center, foot, Hyper.up_add, Hyper.up_one]
  ring

theorem znum_eq (n t) : znum n t = (t - center n) / w := by
  have hw := Grid.w_pos
  rw [znum, coord, center_foot, foot, span, pitch]
  field_simp
  ring

/-- For each cell, the probes include all standard powers times its cutoff. -/
theorem moment {n : Hyper ℕ} (h : n < cells) (k : ℕ)
    (hm : (center n).Moderate) :
    ∃ d, cell d = n ∧ ∀ t : Hyper ℝ, t.Moderate →
      (t.col - (center n).col) ^ k * mask n t = w.col ^ k * probe d t := by
  have hk := Dial.large k
  have : Ev i, ∃ d : Key i, d.1.val = n.seq i ∧ d.2.val = k := by
    transfer i [h, hk]
    exact ⟨(⟨_, h⟩, ⟨_, hk⟩), rfl, rfl⟩
  obtain ⟨d, hev⟩ := holds_exists_dep.mp this
  refine ⟨Ultra.mk d, ?_, fun t ht => ?_⟩
  · rw [represents_cell (Ultra.represents_mk d)]
    transfer i [hev]
    exact hev.1
  rw [mask, MCad.sub_apply, edge, edge]
  refine (((ht.rep.sub hm.rep).pow k).mul
    ((represents_ramp_val _ _ t).sub (represents_ramp_val _ _ t))).eq_of_eq
    ((Grid.w_mod.rep.pow k).mul (Rep.atSeq (represents_probe (Ultra.represents_mk d)) t)) ?_
  have hw := Grid.w_pos
  -- Express both edge arguments in the normalized coordinate z.
  -- 'mk ...seq' so transfer uses these particular representatives.
  have hf : (t - Hyper.mk (foot n + w).seq) / w = znum n t + pitch - 1 := by
    rw [Hyper.mk_seq, znum_eq, center_foot, span]
    field_simp; ring
  have hc : (t - Hyper.mk (center n + w).seq) / w = znum n t - 1 := by
    rw [Hyper.mk_seq, znum_eq]
    field_simp; ring
  have hz : t - Hyper.mk (center n).seq = znum n t * w := by
    rw [Hyper.mk_seq, znum_eq, div_mul_cancel₀ _ hw.ne']
  transfer i [hw, hf, hc, hz, hev]
  change _ * (Real.smoothTransition ((t.seq i - (foot n + w).seq i) / |w.seq i|)
    - Real.smoothTransition ((t.seq i - (center n + w).seq i) / |w.seq i|))
    = _ * Raw.ink C (d i).2
      ((t.seq i - orig.seq i) / w.seq i - _ * C)
  rw [abs_of_pos hw, hf, hc, hz, Raw.ink, hev.1, hev.2, mul_pow]
  rw [mul_rotate, mul_assoc]

/-! ## Support -/

abbrev zone (n) := Icc (foot n) (roof n)
abbrev band (n) := Icc (center n) (roof n)

theorem band_subset (n) : band n ⊆ zone n :=
  Icc_subset_Icc (by rw [center_foot]; linarith [span_ge, Grid.w_pos]) le_rfl

theorem center_mem (n) : center n ∈ zone n :=
  band_subset n ⟨le_rfl, by unfold roof; linarith [Grid.w_pos]⟩

theorem here {t} (ht : dose t ≠ 0) : t ∈ band (cell (spot t)) := by
  have h := dose_zone ht
  rw [z, znum_eq, mem_Icc, div_le_one Grid.w_pos, le_div_iff₀ Grid.w_pos] at h
  constructor
  · linarith
  · unfold roof; linarith [Grid.w_pos]

theorem there {d t} (ht : probe d t ≠ 0) : t ∈ zone (cell d) := by
  have h := probe_zone ht
  rw [z, znum_eq, mem_Ioo, div_lt_iff₀ Grid.w_pos, lt_div_iff₀ Grid.w_pos] at h
  constructor
  · rw [center_foot, span, pitch] at h
    linarith [Grid.w_pos]
  · unfold roof; linarith

theorem ni_roof : NearlyInternal roof := by ni_hyper

theorem ni_edge : NearlyInternal edge := by
  have hr : NearlyInternal (fun a => ramp a w) := by
    refine ⟨fun i a => Raw.ramp a (w.seq i), fun a x _ ha => ?_⟩
    change Hyper.mk a = x at ha
    subst x
    simpa only [Hyper.mk_seq] using represents_ramp a w.seq
  exact hr.after (f := fun n => foot n + w) (by ni_hyper)

end StableCascade.Tests.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
