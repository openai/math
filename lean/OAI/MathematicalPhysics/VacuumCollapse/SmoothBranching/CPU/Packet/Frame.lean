module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Metric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Spacetime packet frames

Ch7. We build an analysis-synthesis operator with atoms indexed
(in part) by a beam. We allow the field input to analysis to
depend on that beam: in effect, different inputs to different
pieces of the operator. This convention will serve both for
constructing a solution operator and for decomposing it later by
predicates involving *both* source and target.

Construction by a partition on unit time slabs, a partition
into spacetime cells, and local Fourier analysis in box coordinates.
We record:

* exact linearity, smoothness, conjugation;
* an exact, local finite-sum formula by packet pairs, also
  valid globally on suitably supported input;
* inversion modulo negligible errors.

The cell size and the use of quadratic coordinates are set by
the frame mode ("thin" or "narrow").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

noncomputable section

open scoped Ultra.Grow

open Param Ultra EAlg WJ
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

@[expose] public section

structure Dart where
  b : Beam
  rd : CFld
  out : CFld

abbrev Palette := Beam → CFld

def Dart.emit (d : Dart) : Palette →ₗ[ℂ] CFld where
  toFun F := pair d.rd (F d.b) • d.out
  map_add' _ _ := by rw [Pi.add_apply, map_add, add_smul]
  map_smul' _ _ := by rw [Pi.smul_apply, map_smul, smul_assoc, RingHom.id_apply]

lemma Dart.emit_apply (d : Dart) (F : Palette) :
    d.emit F = pair d.rd (F d.b) • d.out := rfl

end

namespace Mosaic
open scoped FilterAll

/-! ## Smooth partition -/

open Real (smoothTransition)

def block (d t : ℝ) : ℝ :=
  smoothTransition (t+d) - smoothTransition (t-d+1)

lemma block_smooth (d : ℝ) : ContDiff ℝ ∞ (block d) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const))

lemma block_supp {d t : ℝ} (hd : 1 ≤ d) (h : block d t ≠ 0) : |t| ≤ d := by
  unfold block at h
  rw [abs_le]
  constructor <;> by_contra! g
  · exact h (sub_eq_zero.mpr ((Real.smoothTransition.zero_of_nonpos (by linarith)).trans
      (Real.smoothTransition.zero_of_nonpos (by linarith)).symm))
  · exact h (sub_eq_zero.mpr ((Real.smoothTransition.one_of_one_le (by linarith)).trans
      (Real.smoothTransition.one_of_one_le (by linarith)).symm))

lemma block_one {t : ℝ} (h : |t| ≤ 1) : block 2 t = 1 := by
  rw [abs_le] at h
  rw [block, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma block_series {a b : ℤ} (t : ℝ) (le : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, block 1 (t-i) =
      smoothTransition (t-a+1) - smoothTransition (t-b) := by
  simp only [block, sub_add_cancel]
  induction b, le using Int.leInduction with
  | base => simp
  | succ n le ih =>
    have e : Finset.Icc a (n+1) = insert (n+1) (Finset.Icc a n) := by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp), ih, Int.cast_add, Int.cast_one,
      ← sub_sub, sub_add_cancel]
    abel

lemma block_sum {a b : ℤ} {t : ℝ} (lo : a ≤ t) (hi : t ≤ b) :
    ∑ i ∈ Finset.Icc a b, block 1 (t-i) = 1 := by
  rw [block_series t (by exact_mod_cast lo.trans hi),
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

def cube (d : ℝ) (x : V 4) := ∏ i : Fin 4, block d (x i)

lemma cube_smooth (d : ℝ) : ContDiff ℝ ∞ (cube d) :=
  contDiff_prod (fun i _ => (block_smooth d).comp (contDiff_pi.mp contDiff_id i))

lemma cube_supp {d : ℝ} {x : V 4} (hd : 1 ≤ d) (h : cube d x ≠ 0) :
    ‖x‖ ≤ d :=
  (pi_norm_le_iff_of_nonneg (zero_le_one.trans hd)).mpr fun i =>
    block_supp hd (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _))

lemma cube_one {x : V 4} (h : ‖x‖ ≤ 1) :
    cube 2 x = 1 :=
  Finset.prod_eq_one fun i _ => block_one ((norm_le_pi_norm x i).trans h)

open Micro (Λ freq osc grid)

def lattice (r : ℝ) : Finset (Λ 4) :=
  Fintype.piFinset (fun _ => Finset.Icc (-⌈r⌉) ⌈r⌉)

lemma cube_sum {r : ℝ} {x : V 4} (h : ‖x‖ ≤ r) :
    ∑ j ∈ lattice r, cube 1 (x - grid j) = 1 := by
  refine (Finset.prod_univ_sum
      (fun _ => Finset.Icc (-⌈r⌉) ⌈r⌉) (fun i j => block 1 (x i - j))).symm.trans
    (Finset.prod_eq_one fun i _ => ?_)
  have hi : |x i| ≤ ⌈r⌉ := (norm_le_pi_norm x i).trans (h.trans (Int.le_ceil r))
  exact block_sum (by rw [Int.cast_neg]; exact (abs_le.mp hi).1) (abs_le.mp hi).2

lemma lattice_card {r : ℝ} (h : 0 ≤ r) :
    ((lattice r).card : ℝ) ≤ (2*r+3)^4 := by
  simp [lattice, Int.card_Icc]

  apply pow_le_pow_left₀ (by positivity)
  have g := Int.ceil_nonneg h
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [Int.ceil_lt_add_one r]

/-! ## Analysis / synthesis per cell -/

/-- A time slab, spacing and cell center, and box-coordinate bend.
Each of analysis and synthesis uses both a slab window and
a cell window; synthesis windows plateau on analysis windows. -/
structure Cell where
  m : ℤ
  r : ℝ
  z : V 4
  γ : Bend

namespace Cell

variable (c : Cell)

def mask (d : ℝ) (x : V 4) : ℝ :=
  block d (x 0 - c.m) * cube d (c.r⁻¹ • (x - c.z))

lemma mask_smooth (d : ℝ) : ContDiff ℝ ∞ (c.mask d) := by
  unfold mask
  refine ContDiff.mul ((block_smooth d).comp
    ((contDiff_pi.mp contDiff_id 0).sub contDiff_const)) ?_
  exact (cube_smooth d).comp ((contDiff_id.sub contDiff_const).const_smul _)

def close (x : V 4) : Prop :=
  |x 0 - c.m| ≤ 2 ∧ ‖c.r⁻¹ • (x - c.z)‖ ≤ 2

lemma mask_close {x : V 4} (h : c.mask 2 x ≠ 0) : c.close x :=
  ⟨block_supp (by norm_num) (left_ne_zero_of_mul h),
    cube_supp (by norm_num) (right_ne_zero_of_mul h)⟩

lemma plateau {x : V 4} (h : c.mask 1 x ≠ 0) : c.mask 2 x = 1 := by
  rw [mask, block_one (block_supp le_rfl (left_ne_zero_of_mul h)),
    cube_one (cube_supp le_rfl (right_ne_zero_of_mul h)), mul_one]

def vol (x : V 4) : ℝ :=
  Bend.jac (Bend.chart c.γ) (x - c.z)

def wave (k : Λ 4) (x : V 4) :=
  osc k ((home c.γ c.z).symm x)

def atom (a : V 4 → ℝ) (k : Λ 4) (i : SymIx) : CFld :=
  fun x => Pi.single i (c.wave k x * (a x : ℂ))

/-- Matched atoms. Analysis against the first includes the Jacobian,
so it yields a Fourier coefficient in box coordinates. -/
def dart (k : Λ 4) (i : SymIx) : Dart :=
  ⟨⟨c.z, freq k⟩, c.atom (c.vol * c.mask 1) k i, c.atom (c.mask 2) k i⟩

lemma wave_smooth (k : Λ 4) : ContDiff ℝ ∞ (c.wave k) := by
  exact (Micro.contDiff_osc k).comp ((Bend.chart_cd c.γ).comp (contDiff_id.sub contDiff_const))

lemma smooth (k : Λ 4) (i : SymIx) :
    ContDiff ℝ ∞ (c.dart k i).out :=
  (ContinuousLinearMap.single ℝ (fun _ => ℂ) i).contDiff.comp
    ((c.wave_smooth k).mul (Complex.ofRealCLM.contDiff.comp (c.mask_smooth 2)))

lemma atom_star (a : V 4 → ℝ) (k : Λ 4) (i : SymIx) :
    star (c.atom a k i) = c.atom a (-k) i := by
  funext x
  simp [atom, Pi.star_single, wave, Micro.osc, Micro.conj_cis]

variable {c} {k : Λ 4} {i : SymIx} {x : V 4}

lemma ne_of_atom {a : V 4 → ℝ} (h : c.atom a k i x ≠ 0) : a x ≠ 0 :=
  fun e => h (by simp [atom, e])

lemma rd_close (h : (c.dart k i).rd x ≠ 0) : c.close x :=
  c.mask_close ((c.plateau (right_ne_zero_of_mul (ne_of_atom h))).symm ▸ one_ne_zero)

lemma out_close (h : (c.dart k i).out x ≠ 0) : c.close x :=
  c.mask_close (ne_of_atom h)

variable (c)

/-- Sum in a cell. -/
def draw (S : Finset (Λ 4)) : Palette →ₗ[ℂ] CFld :=
  ∑ k ∈ S, ∑ i : SymIx, (c.dart k i).emit

lemma draw_smooth (S : Finset (Λ 4)) (F : Palette) :
    ContDiff ℝ ∞ (c.draw S F) := by
  change ContDiff ℝ ∞ (fun x => c.draw S F x)
  simp only [draw, LinearMap.sum_apply, Finset.sum_apply, Dart.emit_apply]
  refine ContDiff.sum (fun k _ => ContDiff.sum (fun i _ => ?_))
  exact (c.smooth k i).const_smul (_ : ℂ)

lemma draw_star (S : Finset (Λ 4)) (hs : ∀ k ∈ S, -k ∈ S) (F : Palette) :
    star (c.draw S F) = c.draw S (fun b => star (F b.neg)) := by
  simp only [draw, LinearMap.sum_apply, Dart.emit_apply, star_sum]
  refine Finset.sum_bij' (fun k _ => -k) (fun k _ => -k) hs hs
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun k _ => Finset.sum_congr rfl ?_)
  intro i _
  rw [star_smul, ← pair_star]
  simp only [dart, atom_star, Micro.freq_neg, Beam.neg, neg_neg]

lemma draw_close (S : Finset (Λ 4)) (F : Palette) (h : c.draw S F x ≠ 0) :
    c.close x ∧ ∃ b y, c.close y ∧ F b y ≠ 0 := by
  simp only [draw, LinearMap.sum_apply, Finset.sum_apply, Dart.emit_apply, Pi.smul_apply] at h
  obtain ⟨k, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hp,hx⟩ := smul_ne_zero_iff.mp h
  refine ⟨out_close hx, (c.dart k i).b, ?_⟩
  by_contra! g
  apply hp
  rw [pair_def]
  have e (y : V 4) : star ((c.dart k i).rd y) ⬝ᵥ F (c.dart k i).b y = 0 := by
    rcases eq_or_ne ((c.dart k i).rd y) 0 with h|h
    · simp [h]
    · simp [g y (rd_close h)]
  simp only [e]
  exact map_zero _

end Cell

section
variable [Scale]

/-! ## Cell estimates -/

lemma bounded_typed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Fact Scale.Ok] (x : Hy E)
    {f : E → ℝ} (fd : ContDiff ℝ ∞ f) {R : ℝ} (h : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) :
    Typed 0 0 f x := by
  by_cases g : Ev (‖x‖ ≤ R)
  · have e : Lim ‖x‖ := by
      unfold Lim
      ugrow [g, (Std.const (k := YY) R).level_bound]
    exact (Warm.of_lim e).typed (.const _) (.of_forall (fun _ _ => fd.contDiffAt))
  · refine Typed.zero.congr ((ev_not.mpr g).mono ?_)
    intro _ g
    exact (continuous_norm.continuousAt.eventually
      (lt_mem_nhds (not_le.mp g))).mono fun y hy =>
      by_contra fun n => not_lt_of_ge (h y n) hy

/-- Spacing at positive exponent no greater than 1/3. -/
structure Pitch (p r : Hy ℝ) : Prop where
  std : Std YY p
  lo : Ev (0 < p)
  hi : Ev (p ≤ 1/3)
  size : r ≐[sub] hh ^ p

namespace Cell

variable {c : Hy Cell} {p : Hy ℝ} (h : Pitch p c.r)
include h

lemma close_mic {x : Hy (V 4)} (ok : Scale.Ok) (g : Ev (c.close x)) :
    Mic p c.z x := by
  have le : Ev (|c.r⁻¹| * ‖x - c.z‖ ≤ 2) := g.mono fun g => by
    simpa only [norm_smul, Real.norm_eq_abs] using g.2
  constructor
  · ugrow [le, ok.pos, h.size, ok.strict_rpow h.std h.lo, level_le_sub]
  · ugrow [le, ok.pos, h.size]

variable [Fact Scale.Ok]

lemma mask_amp {d : ℝ} (hd : 1 ≤ d) (le : d ≤ 2) :
    BoxAmp p c.z (c.mask d) := by
  have ok : Scale.Ok := Fact.out
  refine ⟨.of_forall (c.mask_smooth d), ?_, ?_⟩
  · intro x
    have A : Typed p 0 (fun y : V 4 => block d (y 0 - c.m)) x := by
      refine (bounded_typed _ (block_smooth d) (fun _ => block_supp hd)).comp_centered
        (f := fun y : V 4 => y 0 - c.m) ?_
      simp only [sub_sub_sub_cancel_right]
      exact ((Typed.id_sub (x := @x)).map (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)).mono
        (.of_forall le_rfl) (h.lo.mono le_of_lt)
    have B : Typed p 0 (fun y => cube d (c.r⁻¹ • (y - c.z))) x := by
      refine (bounded_typed _ (cube_smooth d) (fun _ => cube_supp hd)).comp_centered
        (f := fun y => c.r⁻¹ • (y - c.z)) ?_
      simp only [← smul_sub, sub_sub_sub_cancel_right]
      exact (Typed.id_sub.const_smul_cost (b := -p)
        (by ugrow [ok.pos, h.size])).congr_cost (.of_forall (neg_add_cancel _))
    exact (A.mul B).congr_cost (.of_forall (zero_add _))
  · intro x n
    exact close_mic h ok (n.mono fun n => ⟨(block_supp hd (left_ne_zero_of_mul n)).trans le,
      (cube_supp hd (right_ne_zero_of_mul n)).trans le⟩)

variable (gc : Lim ‖c.γ‖)
include gc

lemma rd_amp : BoxAmp p c.z (c.vol * c.mask 1) := by
  have g := mask_amp h le_rfl (by norm_num)
  apply BoxAmp.of_supp
  · exact fun y n => g.supp y (n.mono right_ne_zero_of_mul)
  · intro y _
    exact .of_forall (ContDiffAt.mul
      ((Bend.jac_chart_smooth.comp (contDiff_const.prodMk
        (contDiff_id.sub contDiff_const))).contDiffAt) (c.mask_smooth _).contDiffAt)
  · intro y hy
    have f : Typed p 0 c.vol y := (Bend.typed_local Bend.jac_chart_smooth gc hy.zero).mono
      (h.lo.mono le_of_lt) (.of_forall le_rfl)
    exact (f.mul (g.small y)).congr_cost (.of_forall (zero_add _))

omit h in
lemma atom_bent {a : Hy (V 4 → ℝ)} (amp : BoxAmp p c.z a) (k : Hy (Λ 4)) (i : Hy SymIx) :
    Bent c.γ p ⟨c.z,freq k⟩ (c.atom a k i) := by
  have std : Std 0 i := Std.of_mem_finite (.const Set.univ)
    (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  obtain ⟨j,e⟩ := std_zero_iff.mp std
  refine ⟨fun y => Pi.single j (a y : ℂ),
    (amp.map Complex.ofRealCLM).map (ContinuousLinearMap.single ℝ (fun _ => ℂ) j),
    ev_forall.mpr fun y => ?_⟩
  by_cases n : Ev (a y = 0)
  · exact n.mono fun n => by simp [atom,n]
  have m : Mic p 0 (y-c.z) := by
    simpa only [Mic, sub_zero] using amp.supp y (ev_not.mpr n)
  filter_upwards [chart_eq gc m, e] with _ g e
  change (Pi.single i (Micro.osc k (Bend.chart c.γ (y - c.z)) * _) : Ten ℂ) = _
  rw [g, e, ← Pi.single_smul]
  rfl

lemma rd_bent (k : Hy (Λ 4)) (i : Hy SymIx) :
    Bent c.γ p (c.dart k i).b (c.dart k i).rd :=
  atom_bent gc (rd_amp h gc) k i

lemma out_bent (k : Hy (Λ 4)) (i : Hy SymIx) :
    Bent c.γ p (c.dart k i).b (c.dart k i).out :=
  atom_bent gc (mask_amp h (by norm_num) le_rfl) k i

def pullMask (c : Cell) (z : V 4) : ℂ :=
  c.mask 1 (home c.γ c.z z)

def feed (c : Cell) (f : CFld) (i : SymIx) (z : V 4) : ℂ :=
  f (home c.γ c.z z) i

lemma pull_mask : WFMask p 0 c.pullMask :=
  (home_slow gc).mask (symm_home_slow gc) (h.lo.mono le_of_lt)
    (((mask_amp h le_rfl (by norm_num)).map Complex.ofRealCLM).wfMask)

variable {f : Hy CFld} (hf : MicTyped p 1 f c.z)
include hf

omit h in
lemma fed (i : SymIx) : MicTyped p 1 (c.feed f i) 0 := by
  have g := home_slow (x := c.z) gc
  obtain ⟨a,s,t⟩ := hf
  exact ⟨a,s,fun y hy => (g.compose hy.zero (.of_forall zero_le_one) (t _ (g.mic hy))).map
    (ContinuousLinearMap.proj i : Ten ℂ →L[ℝ] ℂ)⟩

lemma probe_pair (k : Hy (Λ 4)) (i : SymIx) :
    Ev (probe c.pullMask (freq k) (c.feed f i) = pair (c.dart k i).rd f) := by
  have bent := rd_bent h gc k i
  have I := pair_integrable bent.supp (fun _ _ =>
    bent.smooth.mono fun g => g.continuous.continuousAt) hf.cont
  filter_upwards [I, (pull_mask h gc).probe_eq_integral (fed gc hf i).cont (freq k)] with _ I P
  rw [P, pair_eq I, Bend.integral_to_chart c.γ c.z]
  congr 1
  funext y
  have e : Bend.chart c.γ (y-c.z) = (home c.γ c.z).symm y := rfl
  simp only [dart, atom, wave, Micro.osc, pullMask, feed, vol, e,
    Equiv.apply_symm_apply, Pi.mul_apply, Pi.star_single, single_dotProduct, star_mul,
    Complex.star_def, Complex.ofReal_mul, Complex.conj_ofReal, Micro.conj_cis,
    Complex.real_smul]
  ring

omit [Scale] [Fact Scale.Ok] h gc hf in
lemma channel (c : Cell) (x : V 4) (s : Finset (Λ 4)) (f : CFld) (i : SymIx) :
    c.draw s (fun _ => f) x i =
      (∑ k ∈ s, pair (c.dart k i).rd f * c.wave k x) * c.mask 2 x := by
  simp only [draw, LinearMap.sum_apply, Finset.sum_apply, Dart.emit_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [dart, atom, Pi.single_eq_same, mul_assoc]
  · intro j _ n
    simp [dart, atom, n.symm]
  · simp

variable [FocusTheory] {s : Hy (Finset (Λ 4))}

lemma channel_err {x : Hy (V 4)} (m : Mic p c.z x)
    (mem : ∀ k : Hy (Λ 4), ‖freq k‖ ≲[sub] hh ^ (-(max p 1)) → Ev (k ∈ s))
    (i : SymIx) :
    ‖(c.mask 1 x : ℂ) • f x i - c.draw s (fun _ => f) x i‖ ≺[powb] 1 := by
  let y : Hy (V 4) := (home c.γ c.z).symm x
  have hy : Ev (‖y - 0‖ ≤ 1/3) := by
    have g : Mic p 0 y := symm_home_mic gc m
    ugrow [g.tiny]
  have negl := (pull_mask h gc).synthesis scaleOk h.std (h.lo.mono le_of_lt) (.const _)
    (fed gc hf i) mem hy
  let err : Hy ℂ := c.pullMask y * c.feed f i y -
    ∑ k ∈ s, probe c.pullMask (freq k) (c.feed f i) * osc k y
  change ‖err‖ ≺[powb] 1 at negl
  have e : Ev (‖(c.mask 1 x : ℂ) • f x i - c.draw s (fun _ => f) x i‖ =
      ‖err‖ * ‖c.mask 2 x‖) := by
    have pp : Ev (∀ k, probe c.pullMask (freq k) (c.feed f i) = pair (c.dart k i).rd f) :=
      ev_forall.mpr fun k => probe_pair h gc hf k i
    filter_upwards [pp] with _ g
    have id : c.mask 1 x * c.mask 2 x = c.mask 1 x := by
      rcases eq_or_ne (c.mask 1 x) 0 with h|h
      · simp only [h, zero_mul]
      · rw [c.plateau h, mul_one]
    rw [← Complex.norm_real, ← norm_mul, smul_eq_mul, channel]
    congr 1
    simp only [err, g, y, pullMask, feed, Equiv.apply_symm_apply, sub_mul, wave]
    rw [mul_right_comm _ (f x i) _, ← Complex.ofReal_mul, id]
  have bd := ((mask_amp h (by norm_num) le_rfl).small x).val
  simp only [Real.rpow_zero] at bd
  ugrow [e, negl, bd, sub_le_powb]

end Cell
end

lemma negl_ten [Scale] {v : Hy (Ten ℂ)} (h : ∀ i : SymIx, ‖v i‖ ≺[powb] 1) :
    ‖v‖ ≺[powb] 1 := by
  have e : Ev (∃ i, ‖v‖ ≤ ‖v i‖) := by
    apply Ev.of_forall
    intro
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
      Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ j)⟩
  obtain ⟨i,g⟩ := ev_exists.mp e
  have std : Std 0 i := Std.of_mem_finite (.const Set.univ)
    (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  obtain ⟨j,ij⟩ := std_zero_iff.mp std
  have le : Ev (‖v‖ ≤ ‖v j‖) := filter_all _ => ¡ij ▸ ¡g
  ugrow [le, h j]

/-! ## Slabs and global rendering -/

def span (l r : ℝ) : Finset ℤ :=
  Finset.Icc ⌊l - 2⌋ ⌈r + 2⌉

lemma span_mem {l r t : ℝ} {m : ℤ} (lo : l ≤ t) (hi : t ≤ r) (h : |t-m| ≤ 2) :
    m ∈ span l r := by
  rw [abs_le] at h
  exact Finset.mem_Icc.mpr ⟨Int.cast_le (R := ℝ) |>.mp ((Int.floor_le _).trans (by linarith)),
    (Int.cast_le (R := ℝ)).mp (le_trans (by linarith) (Int.le_ceil _))⟩

lemma span_sum (t : ℝ) :
    ∑ m ∈ span t t, block 1 (t-m) = 1 :=
  block_sum ((Int.floor_le _).trans (by linarith)) ((by linarith : t ≤ t+2).trans (Int.le_ceil _))

structure Table where
  spacing : ℤ → ℝ
  band : ℤ → ℝ
  curve : V 4 → Bend

namespace Table

variable (t : Table)

def boxes (m : ℤ) := lattice (t.spacing m)⁻¹

def modes (m : ℤ) := Micro.freqBall 4 (t.band m)

def cell (m : ℤ) (j : Λ 4) : Cell :=
  let z := tx (m:ℝ) 0 + t.spacing m • grid j
  ⟨m, t.spacing m, z, t.curve z⟩

lemma sum_mask {m : ℤ} (r : 0 < t.spacing m) (x : V 4) (hx : ‖sp x‖ ≤ 1) :
    ∑ j ∈ t.boxes m, (t.cell m j).mask 1 x = block 1 (x 0-m) := by
  simp only [cell, boxes, Cell.mask, ← Finset.mul_sum]
  by_cases z : block 1 (x 0 - m) = 0
  · rw [z, zero_mul]
  have g : ‖x - tx (m:ℝ) 0‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact block_supp le_rfl z
    · simp
      exact (norm_le_pi_norm (sp x) j).trans hx
  simp only [← sub_sub, smul_sub, inv_smul_smul₀ r.ne']
  rw [cube_sum, mul_one]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) g

def slab (m : ℤ) : Palette →ₗ[ℂ] CFld :=
  ∑ j ∈ t.boxes m, (t.cell m j).draw (t.modes m)

def render : Palette →ₗ[ℂ] CFld where
  toFun F x := ∑ m ∈ span (x 0) (x 0), t.slab m F x
  map_add' F G := by funext x; simp [Finset.sum_add_distrib]
  map_smul' a F := by funext x; simp [Finset.smul_sum]

lemma slab_smooth (m : ℤ) (F : Palette) :
    ContDiff ℝ ∞ (t.slab m F) := by
  change ContDiff ℝ ∞ (fun x => t.slab m F x)
  simp only [slab, LinearMap.sum_apply, Finset.sum_apply]
  exact ContDiff.sum (fun j _ => (t.cell m j).draw_smooth _ _)

lemma slab_star (m : ℤ) (F : Palette) :
    star (t.slab m F) = t.slab m (fun b => star (F b.neg)) := by
  simp only [slab, LinearMap.sum_apply, star_sum]
  exact Finset.sum_congr rfl (fun j _ => Cell.draw_star _ _
    (fun k hk => by simpa only [modes, Micro.mem_freqBall, Micro.freq_neg, norm_neg] using hk) _)

lemma render_star (F : Palette) :
    star (t.render F) = t.render (fun b => star (F b.neg)) := by
  funext x
  simp only [Pi.star_apply, render, LinearMap.coe_mk, AddHom.coe_mk]
  rw [star_sum]
  exact Finset.sum_congr rfl (fun m _ => congrFun (t.slab_star m F) x)

lemma slab_support {m : ℤ} {F : Palette} {x : V 4} (h : t.slab m F x ≠ 0) :
    |x 0 - m| ≤ 2 ∧ ∃ (b : Beam) (y : V 4), |y 0 - m| ≤ 2 ∧ F b y ≠ 0 := by
  simp only [slab, LinearMap.sum_apply, Finset.sum_apply] at h
  obtain ⟨_, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨close, b,y,close',yy⟩ := Cell.draw_close _ _ _ h
  exact ⟨close.1,b,y,close'.1,yy⟩

lemma render_eq (F : Palette) (x : V 4) {S : Finset ℤ}
    (h : ∀ m, t.slab m F x ≠ 0 → m ∈ S) :
    t.render F x = ∑ m ∈ S, t.slab m F x :=
  (finsum_eq_sum_of_support_subset _ (fun _ n => span_mem le_rfl le_rfl (t.slab_support n).1)).symm.trans
    (finsum_eq_sum_of_support_subset _ (fun _ => h _))

lemma render_smooth (F : Palette) : ContDiff ℝ ∞ (t.render F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let S := span (x 0 - 1) (x 0 + 1)
  have g : ContDiff ℝ ∞ (fun y => ∑ m ∈ S, t.slab m F y) :=
    ContDiff.sum (fun _ _ => t.slab_smooth ..)
  refine g.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))] using
    fun _ h => t.render_eq F _ (fun _ n => span_mem h.1 h.2 (t.slab_support n).1)

/-! ### Restrict to finitely many cells -/

abbrev Idx := (_ : ℤ) × Λ 4 × Λ 4 × SymIx

def dart (a : Idx) :=
  (t.cell a.1 a.2.1).dart a.2.2.1 a.2.2.2

open Classical

def active (K : Set (V 4)) (m : ℤ) : Finset (Λ 4 × Λ 4 × SymIx) :=
  ((t.boxes m).filter fun j => ∃ y ∈ K, (t.cell m j).close y) ×ˢ
    (t.modes m ×ˢ Finset.univ)

lemma slice_eq {l r : ℝ} {K : Set (V 4)} (time : ∀ y ∈ K, y 0 ∈ Set.Icc l r)
    (F : Palette) (x : V 4) (loc : x ∈ K ∨ ∀ b y, F b y ≠ 0 → y ∈ K) :
    t.render F x =
      (∑ a ∈ (span l r).sigma (t.active K), (t.dart a).emit F) x := by
  have large (m : ℤ) (n : t.slab m F x ≠ 0) : m ∈ span l r := by
    obtain ⟨cx, b,y,cy,ne⟩ := t.slab_support n
    rcases loc with h|h
    · exact span_mem (time x h).1 (time x h).2 cx
    · exact span_mem (time y (h b y ne)).1 (time y (h b y ne)).2 cy
  rw [t.render_eq F x large, Finset.sum_sigma, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [active, Finset.sum_product, Finset.sum_apply, slab, LinearMap.sum_apply, Finset.sum_apply]
  refine (Finset.sum_filter_of_ne (p := fun j => ∃ y ∈ K, (t.cell m j).close y) ?_).symm.trans
    (Finset.sum_congr rfl (fun j _ => ?_))
  · intro j _ n
    obtain ⟨cx,b,y,cy,ne⟩ := Cell.draw_close _ _ _ n
    exact loc.elim (fun g => ⟨_, g, cx⟩) (fun g => ⟨_, g _ _ ne, cy⟩)
  · simp only [Finset.sum_product, dart, Cell.draw, LinearMap.sum_apply]

end Table
end Mosaic

@[expose] public section

/-! ## Frame modes and theorems -/

inductive Frame
  | thin
  | narrow

namespace Frame
open scoped Ultra.ShowStd Ultra.UPar

def width : Frame → Hy ℝ
  | thin => thinWidth
  | narrow => 1/3

lemma std (m : Frame) : Std YY m.width := by
  cases m
  · unfold width
    show_std []
  · exact .const _

lemma pos (m : Frame) : Ev (0 < m.width) := by
  cases m <;> unfold width <;> upar

lemma third (m : Frame) : Ev (m.width ≤ 1/3) := by
  cases m <;> unfold width <;> upar

end Frame
end

variable [Clock] [Drum]

namespace Frame

@[expose] public def curve : Frame → Hy (V 4 → Bend)
  | thin => 0
  | narrow => bend

@[expose] public def Test [Scale] (m : Frame) (b : Hy Beam) (X : Hy CFld) : Prop :=
  Bent (m.curve b.x) m.width b X

variable (m : Frame)

open Mosaic

def table : Hy Table where
  spacing j := hc (j:ℝ) ^ m.width
  band j := hc (j:ℝ) ^ (-1.1 : ℝ)
  curve := m.curve

public def render : Hy (Palette →ₗ[ℂ] CFld) := m.table.render

public lemma smooth [UIdx] (F : Palette) : ContDiff ℝ ∞ (m.render F) :=
  m.table.render_smooth F

public lemma conj [UIdx] (F : Palette) :
    star (m.render F) = m.render (fun b => star (F b.neg)) :=
  m.table.render_star F

@[expose] public section

variable [Scale]

structure Active (d : Hy Dart) : Prop where
  center : InCh d.b.x
  rd : m.Test d.b d.rd
  out : m.Test d.b d.out
  band : d.b.freq ≲[sub] hh ^ (-1.1 : ℝ)

/-- The exact finite sum. Even the compact-input formula
uses the same set of atoms. -/
structure Slice {ι : Type} (K : Hy (Set (V 4))) (I : Hy (Finset ι)) (row : Hy (ι → Dart)) :
    Prop where
  nonempty : Nonempty ι
  card : ↑I.card ≲[sub] hh ^ (-20 : ℝ)
  site (i : Hy ι) : Ev (i ∈ I) → m.Active (row i) ∧
    ∃ y : Hy (V 4), Ev (y ∈ K) ∧ Mic m.width y (row i).b.x
  eq : Ev (∀ F x, x ∈ K ∨ (∀ b y, F b y ≠ 0 → y ∈ K) →
    m.render F x = (∑ i ∈ I, (row i).emit F) x)

end

end Frame

omit [Clock] [Drum] in
public lemma sum_witness {ι E : Type} [SeminormedAddCommGroup E]
    {I : Hy (Finset ι)} {f : Hy (ι → E)}
    (pos : Ev (0 < ‖∑ i ∈ I, f i‖)) :
    ∃ i : Hy ι, Ev (i ∈ I) ∧ Ev (‖∑ i ∈ I, f i‖ ≤ I.card * ‖f i‖) := by
  simp only [← ev_and]
  suffices g : Ev (∃ i ∈ I, ‖∑ i ∈ I, f i‖ ≤ I.card * ‖f i‖) from ev_exists.mp g
  filter_upwards [pos] with _ pos
  have ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => by simp [e] at pos)
  obtain ⟨i, mem, top⟩ := I.exists_max_image (fun i => ‖f i‖) ne
  refine ⟨i, mem, ?_⟩
  rw [← nsmul_eq_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ top)

variable [Scale]

omit [Clock] [Drum] in
public lemma sum_negligible {ι E : Type} [SeminormedAddCommGroup E]
    {I : Hy (Finset ι)} {f : Hy (ι → E)}
    (card : ↑I.card ≲[powb] 1)
    (tiny : ∀ i : Hy ι, Ev (i ∈ I) → ‖f i‖ ≺[powb] 1) :
    ‖∑ i ∈ I, f i‖ ≺[powb] 1 := by
  by_cases pos : Ev (0 < ‖∑ i ∈ I, f i‖)
  · obtain ⟨i, mem, g⟩ := sum_witness pos
    ugrow [card, g, tiny i mem]
  · ugrow [ev_not.mpr pos]

omit [Clock] [Drum] in
public lemma sum_paid {ι E : Type} [SeminormedAddCommGroup E] (ok : Scale.Ok)
    {I : Hy (Finset ι)} {f : Hy (ι → E)} {e d : Hy ℝ}
    (card : ↑I.card ≲[sub] hh ^ (-d))
    (paid : hh ^ e ≲[sub] ‖∑ i ∈ I, f i‖) :
    ∃ i : Hy ι, Ev (i ∈ I) ∧ hh ^ (e + d) ≲[sub] ‖f i‖ := by
  have pos : Ev (0 < ‖∑ i ∈ I, f i‖) := by ugrow [ok.pos, paid]
  obtain ⟨i, mem, le⟩ := sum_witness pos
  exact ⟨i, mem, by ugrow [paid, card, ok.pos, le]⟩

namespace Frame

open Mosaic
variable {l r : Hy ℝ} {j : Hy ℤ} {x : Hy (V 4)}

omit [Clock] [Drum] [Scale] in
lemma span_card_aux (a b : ℝ) :
    ((span a b).card : ℝ) ≤ |b - a| + 7 := by
  rw [span, Int.card_Icc, ← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max]
  push_cast
  exact max_le (by linarith only [Int.ceil_lt_add_one (b+2),
    Int.lt_floor_add_one (a-2), le_abs_self (b-a)]) (by positivity)

omit [Clock] [Drum] in
lemma span_card (ok : Scale.Ok) (nr : NearTime l r) :
    ↑(span l r).card ≲[sub] 1 := by
  have g : Ev (((span l r).card : ℝ) ≤ |r - l| + 7) := .of_forall (span_card_aux l r)
  have z : Ev (0 ≤ ((span l r).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [g,z,nr.bound ok]

variable [ClockOK]

omit [Drum] in
lemma span_alive (a : Alive l) (nr : NearTime l r) (mem : Ev (j ∈ span l r)) :
    Alive j := by
  have g : Ev (|(j:ℝ) - l| ≤ |r-l| + 3) := by
    filter_upwards [mem] with _ h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
    rw [abs_le]
    exact ⟨by linarith only [Int.lt_floor_add_one (l-2), Int.cast_le (R := ℝ) |>.mpr lo,
              abs_nonneg (r-l)],
      by linarith only [Int.ceil_lt_add_one (r+2), Int.cast_le (R := ℝ) |>.mpr hi, le_abs_self (r-l)]⟩
  exact a.shift (by ugrow [g,nr.moderate a.ok])

variable (m : Frame)

lemma pitch (a : Alive j) : Pitch m.width (m.table.spacing j) :=
  ⟨m.std, m.pos, m.third, ⟨(a.same_rpow m.std).1.mono level_le_sub,
    (a.same_rpow m.std).2.mono level_le_sub⟩⟩

omit [Scale] in
lemma spacing_pos : Ev (0 < m.table.spacing j) :=
  (hc_pos j).mono (fun g => Real.rpow_pos_of_pos g _)

lemma boxes (a : Alive j) :
    ↑(m.table.boxes j).card ≲[sub] hh ^ (-5 : ℝ) := by
  refine .trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (m.spacing_pos.mono (fun g => lattice_card (inv_nonneg.mpr g.le)))) ?_
  ugrow [(m.pitch a).size, a.ok.pos, a.ok.rpow_le m.third,
    a.ok.strict_rpow (.const 1) (.of_forall zero_lt_one)]

lemma band (a : Alive j) : m.table.band j ≐[sub] hh ^ (-1.1 : ℝ) :=
  ⟨(a.same_rpow (.const _)).1.mono level_le_sub, (a.same_rpow (.const _)).2.mono level_le_sub⟩

omit [Scale] in
lemma band_pos : Ev (0 < m.table.band j) :=
  (hc_pos j).mono (fun g => Real.rpow_pos_of_pos g _)

lemma modes (a : Alive j) :
    ↑(m.table.modes j).card ≲[sub] hh ^ (-5 : ℝ) := by
  refine .trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (m.band_pos.mono (fun g => Micro.card_freqBall_le g.le))) ?_
  ugrow [m.band a, a.ok.pos, a.ok.strict_rpow (.const 1) (.of_forall zero_lt_one)]

lemma covered (a : Alive j) (k : Hy (Micro.Λ 4))
    (h : ‖Micro.freq k‖ ≲[sub] hh ^ (-(max m.width 1))) :
    Ev (k ∈ m.table.modes j) := by
  simp only [Table.modes, Micro.mem_freqBall]
  have gap : hh ^ (-(max m.width 1)) ≺[sub] hh ^ (-1.1 : ℝ) :=
    (a.ok.rpow_lt_rpow (m.std.map (fun p => -(max p 1))) (.const _)).mpr (m.third.mono fun g => by
      rw [max_eq_right (g.trans (by norm_num : (1:ℝ)/3 ≤ 1))]
      norm_num)
  ugrow [h, gap, m.band a, m.band_pos (j := @j)]

lemma active_card (a : Alive l) (nr : NearTime l r) (K : Hy (Set (V 4))) :
    ↑((span l r).sigma (m.table.active K)).card ≲[sub] hh ^ (-20 : ℝ) := by
  classical
  simp only [Finset.card_sigma, Nat.cast_sum]
  suffices ‖∑ j ∈ span l r, ((m.table.active K j).card : ℝ)‖ ≲[sub] hh ^ (-20 : ℝ) by
    ugrow [this]
  refine .norm_sum_of_card (span_card a.ok nr) fun j hj => ?_
  have g := span_alive a nr hj
  have le : Ev (‖((m.table.active K j).card : ℝ)‖ ≤
      ↑(m.table.boxes j).card * (↑(m.table.modes j).card * Fintype.card SymIx)) := by
    apply Ev.of_forall
    intro
    rw [Real.norm_of_nonneg (by positivity), Table.active, Finset.card_product,
      Finset.card_product, Finset.card_univ, Nat.cast_mul, Nat.cast_mul]
    gcongr
    exact Finset.filter_subset ..
  have size : (fun [UIdx] => (Fintype.card SymIx : ℝ)) ≲[sub] 1 :=
    (Std.const _).level_bound.mono level_le_sub
  ugrow [le, m.boxes g, m.modes g, size, a.ok.pos,
    a.ok.strict_rpow (.const 1) (.of_forall zero_lt_one)]

variable [DrumOK] [CbLow]

public lemma lim (hx : InCh x) : Lim ‖m.curve x‖ := by
  cases m
  · simp only [curve, Pi.zero_apply, norm_zero, Lim]
    ugrow []
  · exact bend_lim hx

/-- Local rendering and rendering on compact input, with one family of darts. -/
public lemma slice (a : Alive l) (nr : NearTime l r) {K : Hy (Set (V 4))}
    (good : ∀ y : Hy (V 4), Ev (y ∈ K) → InCh y)
    (time : ∀ y : Hy (V 4), Ev (y ∈ K) → Ev (y 0 ∈ Set.Icc l r)) :
    ∃ (ι : Type) (I : Hy (Finset ι)) (row : Hy (ι → Dart)), m.Slice K I row := by
  classical
  refine ⟨_, _, m.table.dart, inferInstance, m.active_card a nr K, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_sigma, Table.active, Finset.mem_product, Finset.mem_filter] at hi
    obtain ⟨y, hy⟩ := ev_exists.mp hi.right.left.right
    have g := span_alive a nr hi.left
    have d := Cell.close_mic (c := m.table.cell i.1 i.2.1) (m.pitch g) a.ok hy.right
    have hx := (good _ hy.left).mic d.symm
    let : Fact Scale.Ok := ⟨a.ok⟩
    refine ⟨⟨hx, ?_, ?_, ?_⟩, y, hy.left, d.symm⟩
    · exact Cell.rd_bent (c := m.table.cell i.1 i.2.1) (m.pitch g) (m.lim hx) _ _
    · exact Cell.out_bent (c := m.table.cell i.1 i.2.1) (m.pitch g) (m.lim hx) _ _
    · have mem := hi.right.right.left
      simp only [Table.modes, Micro.mem_freqBall] at mem
      exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) mem).trans (m.band g).1
  · have e : Ev (∀ y ∈ K, y 0 ∈ Set.Icc l r) :=
      ev_forall.mpr fun y => ev_imp.mpr (time y)
    exact e.mono fun e => m.table.slice_eq e

variable [FocusTheory] {f : Hy CFld}

lemma box_error (hx : InCh x) (hf : MicTyped m.width 1 f x)
    (a : Alive j) (k : Hy (Micro.Λ 4)) :
    let c : Hy Cell := m.table.cell j k
    ‖(c.mask 1 x : ℂ) • f x - c.draw (m.table.modes j) (fun _ => f) x‖ ≺[powb] 1 := by
  intro c
  by_cases h : Ev (c.close x)
  · let : Fact Scale.Ok := ⟨a.ok⟩
    have d := Cell.close_mic (m.pitch a) a.ok h
    have feed : MicTyped m.width 1 f c.z := by
      obtain ⟨v,s,g⟩ := hf
      exact ⟨v,s,fun y n => g y (d.symm.trans n)⟩
    exact negl_ten (fun i => Cell.channel_err (c := @c) (m.pitch a)
      (m.lim (hx.mic d.symm)) feed d (m.covered a) i)
  · have z : Ev (‖(c.mask 1 x : ℂ) • f x - c.draw (m.table.modes j) (fun _ => f) x‖ = 0) := by
      filter_upwards [ev_not.mpr h] with _ h
      have d : c.draw (m.table.modes j) (fun _ => f) x = 0 :=
        by_contra fun g => h (c.draw_close _ _ g).1
      have p : c.mask 1 x = 0 :=
        by_contra fun g => h (c.mask_close ((c.plateau g).symm ▸ one_ne_zero))
      simp only [d, p, Complex.ofReal_zero, zero_smul, sub_self, norm_zero]
    ugrow [z]

lemma slab_error (hx : InCh x) (hf : MicTyped m.width 1 f x)
    (a : Alive j) :
    ‖(block 1 (x 0-j) : ℂ) • f x - m.table.slab j (fun _ => f) x‖ ≺[powb] 1 := by
  have cost : ↑(m.table.boxes j).card ≲[powb] 1 := by
    ugrow [m.boxes a, hx.ok.powb_rpow (.const (-5)), sub_le_powb]
  let d : Hy (Micro.Λ 4 → Ten ℂ) := fun k =>
    ((m.table.cell j k).mask 1 x : ℂ) • f x -
      (m.table.cell j k).draw (m.table.modes j) (fun _ => f) x
  have e : Ev (‖(block 1 (x 0-j) : ℂ) • f x - m.table.slab j (fun _ => f) x‖ =
      ‖∑ k ∈ m.table.boxes j, d k‖) := by
    filter_upwards [m.spacing_pos (j := @j), hx.inner.lt] with _ p u
    have g : ‖sp x‖ ≤ 1 := (norm_le_rad _).trans (u.le.trans (by norm_num [Rcpu]))
    rw [← m.table.sum_mask p x g, Complex.ofReal_sum, Finset.sum_smul,
      Table.slab, LinearMap.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  ugrow [e, sum_negligible cost (f := @d) (fun k _ => m.box_error hx hf a k)]

/-- Inversion when the palette is constant. -/
public lemma inversion (hx : InCh x) (hf : MicTyped m.width 1 f x) :
    ‖m.render (fun _ => f) x - f x‖ ≺[powb] 1 := by
  let d : Hy (ℤ → Ten ℂ) := fun j =>
    (block 1 (x 0-j) : ℂ) • f x - m.table.slab j (fun _ => f) x
  have e : Ev (‖m.render (fun _ => f) x - f x‖ = ‖∑ j ∈ span (x 0) (x 0), d j‖) := by
    apply Ev.of_forall
    intro
    rw [norm_sub_rev]
    simp only [d, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, span_sum,
      Complex.ofReal_one, one_smul]
    rfl
  have cost := (span_card hx.ok (.refl (x 0))).mono sub_le_powb
  ugrow [e, sum_negligible cost (f := @d)
    (fun _ g => m.slab_error hx hf (span_alive hx.alive (.refl _) g))]

end Frame

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
