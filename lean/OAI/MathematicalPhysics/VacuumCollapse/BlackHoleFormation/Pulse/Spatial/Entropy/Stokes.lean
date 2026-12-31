module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Box
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Slice integrals and Stokes on the cylinder

On a slice of constant depth integrate in time t and in a fixed
annulus of spin frames q.
We derive a differential identity for the depth flux on slices of the box.
Horizontal derivatives integrate to zero by infinitesimal rotation,
leaving time boundary terms and a term for the moving edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith

open AP (Q qsq)
open SmoothBranching.Ultra
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open MeasureTheory

@[expose] public section

/-! ## Slice geometry -/

/-- Rotation-invariant angular domain. -/
def shell := qsq ⁻¹' Icc (1/2) 2

theorem regular_shell {p : Pt} (h : p.q ∈ shell) : p.Regular := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨a, b⟩ := AP.norm_qsq p.q
  exact ⟨le_of_sq_le_sq (by rarith [h₁, b]) (norm_nonneg _),
    le_of_sq_le_sq (by rarith [h₂, a]) (by norm_num)⟩

theorem compact_shell : IsCompact shell :=
  AP.compact_spin_ring ..

theorem angular_haar : (volume (α := Q)).IsAddHaarMeasure :=
  inferInstanceAs (((volume (α := ℂ)).prod (volume (α := ℂ))).IsAddHaarMeasure)

def radial (r : ℝ) : Pt →L[ℝ] Pt := .prod (.fst ℝ _ _) (r • qproj)

theorem open_unit_shell : {q | qsq q = 1} ⊆ interior shell := by
  intro q (h : qsq q = 1)
  apply mem_interior_iff_mem_nhds.mpr
  apply (AP.contDiff_qsq (m := 1)).continuous.continuousAt (x := q) (U := Icc (1/2) 2)
  rw [h]
  exact Icc_mem_nhds (by norm_num) (by norm_num)

theorem unit_shell : {q | qsq q = 1} ⊆ shell := open_unit_shell.trans interior_subset

theorem shell_pos : 0 < volume shell :=
  volume.measure_pos_of_mem_nhds (x := (1, 0))
    (mem_interior_iff_mem_nhds.mp (open_unit_shell (by simp [qsq])))

theorem radial_unit {p : Pt} (hp : p.q ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ qsq (radial r p).q = 1 := by
  obtain ⟨r, hr, e⟩ := AP.exists_smul_qsq_real hp
  exact ⟨r, hr, e⟩

abbrev Tang := ℝ × Q

def slab (w : Wing) (b : Box) (x : ℝ) : Set Tang :=
  Icc b.lo (b.right w x) ×ˢ shell

def atLayer (x : ℝ) (z : Tang) : Pt := ((z.1, x), z.2)

/-- Angular integral at fixed depth and time. -/
def wall (x t : ℝ) (f : Pt → ℝ) :=
  ∫ q in shell, f ((t, x), q)

/-- Oriented time integral of walls. (Useful for differentiating.) -/
def slice (w : Wing) (b : Box) (x : ℝ) (f : Pt → ℝ) :=
  ∫ t in b.lo..b.right w x, wall x t f

theorem layer_cd (x : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (atLayer x) :=
  (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd

variable {w : Wing} {b : Box} {x : ℝ}

theorem slab_compact : IsCompact (slab w b x) := isCompact_Icc.prod compact_shell

theorem slab_mem (hx : x ∈ b.depths w) {z : Tang} (hz : z ∈ slab w b x) :
    b.Within w (atLayer x z) ∧ (atLayer x z).Regular :=
  let h := regular_shell (p := atLayer x z) hz.2
  ⟨⟨hx, hz.1, norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le h.1)⟩, h⟩

/-! ## Integrals -/

/-- Integral over the slab. -/
structure SumsTo (w : Wing) (b : Box) (x : ℝ) (f : Pt → ℝ) (a : ℝ) : Prop where
  integrable : IntegrableOn (fun z => f (atLayer x z)) (slab w b x)
  eq : ∫ z in slab w b x, f (atLayer x z) = a

namespace SumsTo

variable {f g : Pt → ℝ} {a c : ℝ}

theorem slice_eq (hf : SumsTo w b x f a) (le : b.lo ≤ b.right w x) :
    slice w b x f = a := by
  rw [slice, intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc, ← hf.eq]
  exact (setIntegral_prod _ hf.integrable).symm

theorem of_cont (le : b.lo ≤ b.right w x)
    (hc : ∀ z ∈ slab w b x, ContinuousAt f (atLayer x z)) :
    SumsTo w b x f (slice w b x f) := by
  have c : ContinuousOn (fun z => f (atLayer x z)) (slab w b x) := fun z hz =>
    ((hc z hz).comp (layer_cd x (n := 1)).continuous.continuousAt).continuousWithinAt
  have h : SumsTo w b x f _ := ⟨c.integrableOn_compact slab_compact, rfl⟩
  rw [h.slice_eq le]
  exact h

theorem add (hf : SumsTo w b x f a) (hg : SumsTo w b x g c) :
    SumsTo w b x (fun p => f p + g p) (a+c) :=
  ⟨hf.integrable.add hg.integrable, by rw [integral_add hf.integrable hg.integrable, hf.eq, hg.eq]⟩

theorem mul (hf : SumsTo w b x f a) (r : ℝ) :
    SumsTo w b x (fun p => r * f p) (r*a) :=
  ⟨hf.integrable.const_mul _, by rw [integral_const_mul, hf.eq]⟩

theorem le (hf : SumsTo w b x f a) (hg : SumsTo w b x g c)
    (h : ∀ z ∈ slab w b x, f (atLayer x z) ≤ g (atLayer x z)) : a ≤ c := by
  rw [← hf.eq, ← hg.eq]
  exact setIntegral_mono_on hf.integrable hg.integrable slab_compact.measurableSet h

theorem nonneg (hf : SumsTo w b x f a)
    (h : ∀ z ∈ slab w b x, 0 ≤ f (atLayer x z)) : 0 ≤ a := by
  rw [← hf.eq]
  exact setIntegral_nonneg slab_compact.measurableSet h

end SumsTo

/-! ## The integrable time profile -/

theorem σ_pos (t : ℝ) : 0 < σ t := Real.exp_pos _

theorem σ_le_one {t : ℝ} (ht : 0 ≤ t) : σ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by norm_num))

def tail (p : Pt) := σ p.t ^ 2

theorem tail_cont : Continuous tail :=
  ((continuous_fst.fst.neg.div_const _).rexp).pow 2

theorem sums_tail (le : b.lo ≤ b.right w x) :
    SumsTo w b x tail (slice w b x tail) :=
  .of_cont le (fun _ _ => tail_cont.continuousAt)

theorem slice_tail_le (h : 0 ≤ b.lo) :
    slice w b x tail ≤ volume.real shell * 8 := by
  have e (t) : wall x t tail = volume.real shell * Real.exp (-t / 8) := by
    change ∫ _ in shell, σ t ^ 2 = _
    rw [setIntegral_const, smul_eq_mul, σ, sq, ← Real.exp_add,
      show -t/16 + -t/16 = -t/8 by ring]
  let F (t : ℝ) := -8 * Real.exp (-t/8)
  have hd (t) : HasDerivAt F (Real.exp (-t/8)) t :=
    ((((hasDerivAt_id' t).neg.div_const 8).exp).const_mul (-8)).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  rw [slice, funext e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_id.neg.div_const _).rexp.intervalIntegrable _ _)]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have le : Real.exp (-b.lo / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by rarith [h])
  unfold F
  rarith [le, Real.exp_pos (-b.right w x / 8)]

/-! ## Hyperreal versions -/

/-- Hyperpoint of the cylinder with regular angular radius. -/
abbrev Here (w : Wing) (b : Hy Box) (p : Hy Pt) := Ev (b.Within w p ∧ p.Regular)

variable {b : Hy Box} {x : Hy ℝ}

/-- Transfer pointwise bounds to slice-integral bounds. -/
theorem sums_bound {f g : Hy (Pt → ℝ)} {a c : Hy ℝ}
    (hf : Ev (SumsTo w b x f a)) (hg : Ev (SumsTo w b x g c))
    (h : ∀ z : Hy Tang, Ev (z ∈ slab w b x) →
      Ev (0 ≤ g (atLayer x z)) ∧ f (atLayer x z) ≲ g (atLayer x z)) :
    a ≲ c := by
  obtain ⟨C, _, H⟩ := uniformizeBound (· ∈ slab w b x) (f ∘ atLayer x) (g ∘ atLayer x)
    (fun z hz => (h z hz).2)
  have hn : Ev (∀ z ∈ slab w b x, 0 ≤ g (atLayer x z)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  refine Bound.of_at C ?_
  filter_upwards [hf, hg, H, hn] with _ hf hg h hn
  have le z hz := abs_le.mp (show |f (atLayer x z)| ≤ C * g (atLayer x z) by
    rw [← abs_of_nonneg (hn z hz)]; exact h z hz)
  rw [abs_of_nonneg (hg.nonneg hn), abs_le, ← neg_mul]
  exact ⟨(hg.mul _).le hf (fun z hz => by rw [neg_mul]; exact (le z hz).1),
    hf.le (hg.mul _) fun z hz => (le z hz).2⟩

end

/-! ## Angular cancellation -/

open scoped ENNReal

theorem rotate (L : Q →L[ℝ] Q) (h : ∀ q, qsq (L q) = qsq q) (f : Q → ℝ) :
    ∫ q in shell, f (L q) = ∫ q in shell, f q := by
  have ker : LinearMap.ker L.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun q hq => ?_
    by_contra hz
    change L q = 0 at hq
    have e := h q
    rw [hq, AP.qsq_zero] at e
    exact (AP.qsq_pos hz).ne e
  have emb := L.continuous.measurableEmbedding (LinearMap.ker_eq_bot.mp ker)
  have pre : L ⁻¹' shell = shell := Set.ext fun q => by
    simp only [shell, mem_preimage, h]
  have hp : MeasurePreserving L volume volume := by
    have := angular_haar
    have hs : volume.map L = ENNReal.ofReal |(LinearMap.det L.toLinearMap)⁻¹| • volume :=
      volume.map_linearMap_addHaar_eq_smul_addHaar
        (fun he => LinearMap.det_eq_zero_iff_ker_ne_bot.mp he ker)
    have e := Measure.map_apply (μ := volume) emb.measurable compact_shell.measurableSet
    rw [pre, hs, Measure.smul_apply, smul_eq_mul] at e
    have one := (ENNReal.mul_left_inj shell_pos.ne' compact_shell.measure_lt_top.ne).mp
      (e.trans (one_mul _).symm)
    exact ⟨emb.measurable, by rw [hs, one, one_smul]⟩
  simpa only [pre] using hp.setIntegral_preimage_emb emb f shell

variable {f : Pt → ℝ}

/-- Differentiate a family of walls under a deformation. -/
theorem wall_d {u x t : ℝ} (hf : ∀ q ∈ shell, ContDiffAt ℝ 1 f ((t, x), q))
    (d : Dir) {m : ℝ → Q → Pt} (he : ∀ q, m u q = ((t, x), q))
    (hc : ∀ q, ContDiffAt ℝ 1 (fun p : ℝ × Q => m p.1 p.2) (u, q))
    (hd : ∀ q, HasDerivAt (fun y => m y q) (d.val ((t, x), q)) u) :
    HasDerivAt (fun y => ∫ q in shell, f (m y q)) (wall x t (d.D f)) u := by
  have h q (hq : q ∈ shell) : ContDiffAt ℝ 1 f (m u q) := by rw [he]; exact hf q hq
  refine (hasDerivAt_setIntegral_compact compact_shell
    (fun q hq => (h q hq).comp (u, q) (hc q))).congr_deriv ?_
  refine setIntegral_congr_fun compact_shell.measurableSet (fun q hq => ?_)
  have e := (((h q hq).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u (hd q)).deriv
  rw [he] at e
  exact e

theorem wall_horizontal {x t : ℝ} (hf : ∀ q ∈ shell, ContDiffAt ℝ 1 f ((t, x), q)) (z : Bool) :
    wall x t ((Dir.H z).D f) = 0 := by
  let L := Dir.horizontal z
  let P (s : ℝ) : Q →L[ℝ] Q :=
    Real.cos (s/2) • .id _ _ + (2 * Real.sin (s/2)) • L
  have rot (s : ℝ) (q : Q) : qsq (P s q) = qsq q :=
    (Dir.horiz_qsq z q _ _).trans (by rw [Real.sin_sq_add_cos_sq, one_mul])
  have init (q : Q) : P 0 q = q := by
    change (_:ℝ) • q + (_:ℝ) • L q = _
    simp
  have d (q : Q) : HasDerivAt (fun s => P s q) (L q) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).div_const 2
    exact ((h.cos.smul_const q).add ((h.sin.const_mul 2).smul_const (L q))).congr_deriv
      (by norm_num)
  have dd := wall_d hf (.H z) (m := fun s q => ((t, x), P s q))
    (fun q => Prod.ext rfl (init q))
    (fun _ => contDiffAt_const.prodMk <|
      ((contDiffAt_fst.div_const _).cos.smul contDiffAt_snd).add
        ((contDiffAt_const.mul (contDiffAt_fst.div_const _).sin).smul
          (L.contDiff.contDiffAt.comp _ contDiffAt_snd)))
    (fun q => (hasDerivAt_const 0 _).prodMk (d q))
  exact dd.unique ((hasDerivAt_const 0 (wall x t f)).congr_of_eventuallyEq
    (.of_forall fun s => rotate _ (rot s) (fun q => f ((t, x), q))))

/-! ## Moving edge -/

theorem moving {a x r' : ℝ} {r : ℝ → ℝ} (hle : a ≤ r x) (hr : HasDerivAt r r' x)
    {g : ℝ → ℝ → ℝ} {d : ℝ → ℝ}
    (hc : ∀ t ∈ Icc a (r x), ContDiffAt ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2) (x, t))
    (hd : ∀ t ∈ Icc a (r x), HasDerivAt (fun y => g y t) (d t) x) :
    HasDerivAt (fun y => ∫ t in a..r y, g y t)
      ((∫ t in a..r x, d t) + r' * g x (r x)) x := by
  let u := (x, r x)
  let P (p : ℝ × ℝ) := ∫ t in a..p.2, g p.1 t
  have cd : ContDiffAt ℝ 1 P u := by
    refine contDiffAt_const.integral (n := 1) (r₀ := fun p => g p.1.1 p.2) contDiffAt_snd ?_ (by simp)
    intro t ht
    exact (hc t ((uIcc_of_le hle) ▸ ht)).comp (u, t)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  let L := fderiv ℝ P u
  have diff : HasFDerivAt P L u := (cd.differentiableAt one_ne_zero).hasFDerivAt
  have time : L (0, 1) = g x (r x) := by
    refine (diff.comp_hasDerivAt (f := fun t => (x, t)) (r x)
      ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _))).unique ?_
    have gt (t) (ht : t ∈ Icc a (r x)) : ContDiffAt ℝ 1 (g x) t :=
      (hc t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)
    have ct : ContinuousOn (g x) (Icc a (r x)) := fun t ht =>
      (gt t ht).continuousAt.continuousWithinAt
    have e := gt _ (right_mem_Icc.mpr hle)
    refine intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable_of_Icc hle)
      ?_ e.continuousAt
    obtain ⟨s, sub, op, mem⟩ := mem_nhds_iff.mp (e.eventually (by simp))
    exact ContinuousAt.stronglyMeasurableAtFilter op
      (fun t h => (show ContDiffAt ℝ 1 (g x) t from sub h).continuousAt) _ mem
  have depth : L (1, 0) = ∫ t in a..r x, d t := by
    refine (diff.comp_hasDerivAt (f := fun y => (y, r x)) x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (r x)))).unique ?_
    change HasDerivAt (fun y => ∫ t in a..r x, g y t) _ _
    simp_rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    exact (hasDerivAt_setIntegral_compact isCompact_Icc hc).congr_deriv
      (setIntegral_congr_fun measurableSet_Icc (fun t ht => (hd t ht).deriv))
  refine (diff.comp_hasDerivAt (f := fun y => (y, r y)) x
    ((hasDerivAt_id' x).prodMk hr)).congr_deriv ?_
  rw [show ((1, r') : ℝ × ℝ) = (1, 0) + r' • (0, 1) by ext <;> simp,
    map_add, map_smul, time, depth, smul_eq_mul]

variable {w : Wing} {b : Box} {x : ℝ}

def speed : Wing → ℝ → ℝ
  | .past, _ => 0
  | .future, x => 10*x⁻¹

theorem derivative_right (hb : b.Ok w) (hx : x ∈ b.depths w) :
    HasDerivAt (b.right w) (speed w x) x := by
  cases w with
  | past => exact hasDerivAt_const x (b.hi+0)
  | future => exact ((Real.hasDerivAt_log (hb.future_pos hx).ne').const_mul 10).const_add b.hi

theorem slice_deriv (hb : b.Ok w) (hx : x ∈ b.depths w)
    (hf : ∀ z ∈ slab w b x, ContDiffAt ℝ 1 f (atLayer x z)) :
    HasDerivAt (fun y => slice w b y f)
      (slice w b x (Dir.X.D f) + speed w x * wall x (b.right w x) f) x := by
  refine moving (hb.right_gt hx).le (derivative_right hb hx) ?_ ?_
  · intro t ht
    refine contDiffAt_setIntegral_compact compact_shell (fun q hq => ?_) (by simp)
    exact (hf (t, q) ⟨ht, hq⟩).comp ((x, t), q)
      ((contDiffAt_fst.snd.prodMk contDiffAt_fst.fst).prodMk contDiffAt_snd)
  · intro t ht
    exact wall_d (fun q hq => hf (t, q) ⟨ht, hq⟩) .X (m := fun y q => ((t, y), q)) (fun _ => rfl)
      (fun _ => (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
      (fun q => ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x q))

public theorem slice_diff (hb : b.Ok w) (hx : x ∈ b.depths w)
    (hf : ∀ z ∈ slab w b x, ContDiffAt ℝ 1 f (atLayer x z)) :
    DifferentiableAt ℝ (fun y => slice w b y f) x :=
  (slice_deriv hb hx hf).differentiableAt

/-! ## Flux derivative -/

section

variable (le : b.lo ≤ b.right w x)
  (hf : ∀ z ∈ slab w b x, ContDiffAt ℝ 1 f (atLayer x z))
include le hf

theorem sum_D (d : Dir) : SumsTo w b x (d.D f) (slice w b x (d.D f)) :=
  .of_cont le (fun z hz => (d.cd_D (k := 0) (by rw [zero_add]; exact hf z hz)).continuousAt)

theorem slice_time :
    slice w b x (Dir.T.D f) = wall x (b.right w x) f - wall x b.lo f := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => wall x t f) ?_ ?_
  · rw [uIcc_of_le le]
    exact fun t ht => wall_d (fun q hq => hf (t, q) ⟨ht, hq⟩) .T
      (m := fun y q => ((y, x), q)) (fun _ => rfl)
      (fun _ => (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
      (fun q => ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)).prodMk (hasDerivAt_const t q))
  · refine (intervalIntegrable_iff_integrableOn_Icc_of_le le).mpr
      (Integrable.integral_prod_left (f := fun z => Dir.T.D f (atLayer x z)) ?_)
    rw [Measure.prod_restrict]
    exact (sum_D le hf .T).integrable

theorem slice_horizontal (z : Bool) : slice w b x ((Dir.H z).D f) = 0 := by
  rw [slice, intervalIntegral.integral_congr
    (g := fun _ => 0) ?_, intervalIntegral.integral_zero]
  rw [uIcc_of_le le]
  exact fun t ht => wall_horizontal (fun q hq => hf (t, q) ⟨ht, hq⟩) z

end

theorem stokes (hb : b.Ok w) (hx : x ∈ b.depths w)
    (j : Current) (hr : ∀ z ∈ slab w b x, j.Regular (atLayer x z)) :
    HasDerivAt (fun y => slice w b y (j .depth))
      (slice w b x j.div + wall x b.lo (j .time) +
        (speed w x * wall x (b.right w x) (j .depth) - wall x (b.right w x) (j .time))) x := by
  have le := (hb.right_gt hx).le
  have h c z hz := hr z hz c
  have m c := sum_D le (h c)
  have e := ((((m .depth .X).add (m .time .T)).add
    (m .one (.H false))).add (m .two (.H true))).slice_eq le
  rw [slice_horizontal le (h .one), slice_horizontal le (h .two), add_zero, add_zero,
    slice_time le (h .time)] at e
  change slice w b x j.div = _ at e
  exact (slice_deriv hb hx (h .depth)).congr_deriv (by rarith [e])

/-! ## Signs of the edge terms -/

/-- In evolution direction both edges are favorable except for
the left edge in the past. `I` bounds the incoming density there. -/
public theorem Current.deriv_le (j : Current) (hb : b.Ok w) (hx : x ∈ b.depths w)
    (cd : ∀ z ∈ slab w b x, j.Regular (atLayer x z))
    (time : ∀ z ∈ slab w b x, 0 ≤ j .time (atLayer x z))
    (edge : w = .future → ∀ z ∈ slab w b x,
      j .time (atLayer x z) ≤ 10 * x⁻¹ * j .depth (atLayer x z))
    {I : ℝ} (hI : 0 ≤ I)
    (left : w = .past → ∀ q ∈ shell, j .time ((b.lo, x), q) ≤ I) :
    orientation w * deriv (fun y => slice w b y (j .depth)) x ≤
      orientation w * slice w b x j.div + volume.real shell * I := by
  rw [(stokes hb hx j cd).deriv]
  have le := (hb.right_gt hx).le
  have int t (ht : t ∈ Icc b.lo (b.right w x)) c : IntegrableOn (fun q => j c ((t, x), q)) shell := by
    refine ContinuousOn.integrableOn_compact compact_shell (fun q hq => ?_)
    have hc : ContinuousAt (j c) ((t, x), q) := (cd (t, q) ⟨ht, hq⟩ c).continuousAt
    exact (hc.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have flux_nn t (ht : t ∈ Icc b.lo (b.right w x)) : 0 ≤ wall x t (j .time) :=
    setIntegral_nonneg compact_shell.measurableSet (fun q hq => time (t, q) ⟨ht, hq⟩)
  have lo := left_mem_Icc.mpr le
  have hi := right_mem_Icc.mpr le
  cases w with
  | past =>
    have h : wall x b.lo (j .time) ≤ volume.real shell * I := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (int _ lo _)
        (continuousOn_const.integrableOn_compact compact_shell)
        compact_shell.measurableSet (left rfl)
    rw [orientation, speed]
    rarith [h, flux_nn _ hi]
  | future =>
    have h : wall x (b.right .future x) (j .time) ≤
        10 * x⁻¹ * wall x (b.right .future x) (j .depth) := by
      rw [wall, wall, ← integral_const_mul]
      exact setIntegral_mono_on (int _ hi .time) ((int _ hi .depth).const_mul _)
        compact_shell.measurableSet (fun q hq => edge rfl (_, q) ⟨hi, hq⟩)
    rw [orientation, speed]
    rarith [h, flux_nn _ lo, mul_nonneg (measureReal_nonneg (μ := volume) (s := shell)) hI]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
