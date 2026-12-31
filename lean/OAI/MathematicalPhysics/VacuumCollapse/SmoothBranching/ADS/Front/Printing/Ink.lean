module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Smoothing

/-!
# Preparing the scalar potential

First stage in our phase quantization for ADS (Xray and yearly).
The potential is intended to represent scalar multiplication by a
given symbol in phase space, but should be instantaneous in time
and have many compatibility properties; see `API.V`.

Here:

* `Mist.lp`: a low pass on ESU at scale q ≥ 1, with finite
  rank and rapidly decaying kernel estimates. Implemented via an
  annular spectral multiplier and modulation; we use the
  single-scale calculus. Input by finite sampling (no measurability
  needed), useful both to trim the spectral shift and to have
  continuity of the coordinates for the pointwise topology.
* `Mosaic`: interpolation by a trigonometric polynomial.
* `tint`: combine the two into a scalar factor. A symbol will be
  quantized as a sum over tiles. Each uses an orientation (original
  frame or wall reflected), a sign, a choice of whether to use a
  certain twist (for exact TT preservation), and interpolation
  coordinates (node and Fourier variables). `tint` is the function
  on ESU sampled from the symbol; `markTile` predicts the scalar
  action. Summing predictions recovers the symbol to some
  precision (`coat_fit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.VPrice
open Ultra RM Years Micro
open MeasureTheory
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Exact bands -/

section
variable [Period]

/-- Trigonometric-polynomial cutoff. -/
inductive Low (q : ℝ) : (ESU → ℂ) → Prop
| zero : Low q 0
| add {f g} : Low q f → Low q g → Low q (f + g)
| wave (k : ℤ) (hk : |tau k| ≤ q) {n} (hn : (n:ℕ) ≤ q) {f} (hf : SPoly n f) :
    Low q (fun x => tchar k x.1 * f x.2)

namespace Low

variable {q : ℝ} {f : ESU → ℂ}

theorem smul (h : Low q f) (c : ℂ) : Low q (c • f) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ a b => rw [smul_add]; exact a.add b
  | wave k hk hn hf =>
    convert wave k hk hn (hf.smul c) using 1
    ext
    exact mul_left_comm ..

theorem conjugate (h : Low q f) : Low q (fun x => conj (f x)) := by
  induction h with
  | zero => simp only [Pi.zero_apply, map_zero]; exact .zero
  | add _ _ a b => simp only [Pi.add_apply, map_add]; exact a.add b
  | wave k hk hn hf =>
    simp only [map_mul, conj_tchar]
    exact wave (-k) (by simpa) hn hf.conj

theorem sum {α : Type} (s : Finset α) (g : α → ESU → ℂ) (h : ∀ i ∈ s, Low q (g i)) :
    Low q (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact .zero
  | insert a _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem per (h : Low q f) : Per f := by
  induction h with
  | zero => exact fun _ => rfl
  | add _ _ a b => exact fun x => congrArg₂ (· + ·) (a x) (b x)
  | wave k => exact fun x => congrArg (· * _) (periodic_tchar k x.1)

variable [BaseAPI] [TimeAPI]

theorem cm (h : Low q f) : Cm ESU ∞ f := by
  induction h with
  | zero => exact cm_const
  | add _ _ a b => exact a.add b
  | wave k _ _ hf =>
    exact (ESU.cm_fst.postcomp (contDiff_tchar k)).mul (hf.cm.comp (cd_snd S3.reg))

theorem cont (h : Low q f) : Continuous f := h.cm.continuous

end Low
end

section
variable [Period] [BaseAPI] [TimeAPI] {I : Type} [Fintype I] {q : ℝ} {f : ESU → ℂ}

theorem Low.slice (h : Low q f) (t : ℝ) : Continuous (fun x => f (t,x)) :=
  h.cont.comp (continuous_const.prodMk continuous_id)

private theorem low_mul (k : ℤ) {g : S3 → ℂ} (hg : Continuous g) :
    scalarOp (I := I) (fun x => tchar k x.1 * g x.2) =
      scalarOp (fun x => tchar k x.1) ⊚ fiberOp (fun _ => sscalarOp g) := by
  rw [← scalarOp_space (memLp_one_iff_integrable.mp (memLp_area3 hg))]
  exact (scalarOp_mul_scalarOp (memLp_cylVol ((contDiff_tchar _).continuous.comp continuous_fst))
    (memLp_cylVol (hg.comp continuous_snd))).symm

theorem Low.instant (h : Low q f) :
    LocalTime (scalarOp (I := I) f) (fun t => sscalarOp (fun x => f (t,x))) := by
  induction h with
  | zero =>
    rw [map_zero]
    convert LocalTime.zero using 1
    funext t; exact map_zero (sscalarOp (I := I))
  | @add f g _ _ a b =>
    rw [map_add]
    convert a.add b using 1
    funext t; exact map_add sscalarOp (fun x => f (t,x)) (fun x => g (t,x))
  | @wave k _ _ _ f hf =>
    rw [low_mul k hf.cm.continuous]
    convert (localTime_tchar (I := I) k).mul (.const hf.srowFin hf.scolFin) using 1
    funext t
    rw [MatOp.smul_mul, MatOp.one_mul]
    exact map_smul sscalarOp (tchar k t) f

theorem Low.band (h : Low q f) {j i : RM.CIdx × I} (hne : (scalarOp f).get j i ≠ 0) :
    |slam j.1.2 - slam i.1.2| ≤ q ∧ |tau j.1.1 - tau i.1.1| ≤ q := by
  induction h with
  | zero => rw [map_zero] at hne; exact (hne rfl).elim
  | add ha hb a b =>
    rw [map_add, MatOp.add_get] at hne
    have tmp : ∀ {x y : ℂ}, x + y ≠ 0 → x ≠ 0 ∨ y ≠ 0 := by
      intro x y hx
      by_contra! h
      exact hx (by rw [h.1,h.2,add_zero])
    exact (tmp hne).elim a b
  | wave k hk hn hf =>
    rw [low_mul k hf.cm.continuous, scalarOp_tchar, MatOp.reindex_mul_get, fiberOp_get] at hne
    split at hne
    · rename_i he
      obtain ⟨hu,hl,_⟩ := hf.sband hne
      constructor
      · dsimp at hu hl
        rify at hu hl
        unfold slam; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [← he, tau_sub, sub_sub_cancel]; exact hk
    · exact (hne rfl).elim

end

namespace Mist

/-! ## Sampling -/

section
variable [Period] [BaseAPI] [LocalGeoAPI]

theorem exists_sample (q : ℝ) : ∃ g : SimpleFunc ESU ESU, Per g ∧
    (0 < q → ∀ x, cdist x (g x) ≤ q⁻¹) := by
  classical
  rcases le_or_gt q 0 with h | h
  · exact ⟨SimpleFunc.const _ (0,1), fun _ => rfl, fun e => (not_lt_of_ge h e).elim⟩
  let B (x : ESU) := {y | cdist x y < q⁻¹}
  have ho x : IsOpen (B x) := isOpen_lt
    (continuous_cdist.comp (continuous_const.prodMk continuous_id)) continuous_const
  have aux (s : Finset ESU) : ∃ g : SimpleFunc ESU ESU, Per g ∧
      ∀ x y, y ∈ s → x ∈ B y → x ∈ B (g x) := by
    induction s using Finset.induction with
    | empty =>
      exact ⟨SimpleFunc.const _ (0,1), fun _ => rfl, fun _ _ h => by simp at h⟩
    | insert z _ _ ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      refine ⟨SimpleFunc.piecewise _ (ho z).measurableSet (SimpleFunc.const _ z) g, ?_, ?_⟩
      · intro x
        rw [SimpleFunc.piecewise_apply, SimpleFunc.piecewise_apply, hg]
        simp only [B, Set.mem_ofPred_eq, per_cdist z x, SimpleFunc.const_apply]
      · intro x y hy hxy
        rw [SimpleFunc.piecewise_apply]
        split
        · rename_i he; exact he
        · rcases Finset.mem_insert.mp hy with rfl|hy
          · contradiction
          · exact hg' x y hy hxy
  have hk : IsCompact ((Set.Icc 0 (0 + Period.len)) ×ˢ Set.univ : Set ESU) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover B ho (fun x _ =>
    Set.mem_iUnion.mpr ⟨x, show cdist x x < _ from cdist_self x ▸ (by positivity)⟩)
  obtain ⟨g,hg,hg'⟩ := aux s
  refine ⟨g,hg,fun _ x => ?_⟩
  obtain ⟨y,hys,hy⟩ := Set.mem_iUnion₂.mp (hs (a := cylWrap x)
    ⟨Set.Ioc_subset_Icc_self (toIocMod_mem_Ioc _ _ _), Set.mem_univ _⟩)
  rw [cdist_comm]
  apply le_of_lt
  apply hg' x y hys
  change cdist y x < _
  rwa [← (per_cdist y).wrap]

/-- Finite grid (possibly irregular), mesh at most 1/q. -/
def sample (q : ℝ) : SimpleFunc ESU ESU := (exists_sample q).choose

theorem per_sample (q) : Per (sample q) := (exists_sample q).choose_spec.1

theorem near_sample {q} (h : 0 < q) x : cdist x (sample q x) ≤ q⁻¹ :=
  (exists_sample q).choose_spec.2 h x

end
end Mist

/-! ## A fixed spectral window -/

def shelf (x : ℝ) :=
  Real.smoothTransition (32*x - 2) * Real.smoothTransition (16 - x)

theorem shelf_eq {x : ℝ} (h : 3/32 ≤ x) (h' : x ≤ 15) : shelf x = 1 := by
  rw [shelf, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem shelf_supp {x} (h : shelf x ≠ 0) : 1/16 ≤ x ∧ x ≤ 16 := by
  constructor
  · by_contra! e
    apply h
    rw [shelf, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · by_contra! e
    apply h
    rw [shelf, Real.smoothTransition.zero_of_nonpos (show 16-x ≤ 0 by linarith), mul_zero]

theorem shelf_cut : RingCut shelf where
  smooth := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  supp := ⟨16, by norm_num, fun _ h => by simpa only [one_div] using shelf_supp h⟩

namespace Mist
section
variable [Period]

/-! ## The low pass

Pre-modulate by a temporal character at frequency about q, apply a smooth
annular spectral cutoff passing that frequency, and modulate back.
Thus constants are fixed exactly. Average with the conjugate filter. -/
def key (q : ℝ) : ℤ := -⌈q * Period.rad⌉

theorem tune (q : ℝ) : q ≤ tau (key q) ∧ tau (key q) ≤ q+1 := by
  rw [key, tau, Int.cast_neg, neg_neg, le_div_iff₀ Period.rad_pos, div_le_iff₀ Period.rad_pos]
  exact ⟨Int.le_ceil _, by linarith [Int.ceil_lt_add_one (q * Period.rad), Period.valid]⟩

def bandOp (q : ℝ) : COp Unit Unit :=
  MatOp.diag (fun i => shelf (lam i.1 / q))

theorem band_ap (q v i) : bandOp q v i = shelf (lam i.1/q) * v i := by
  rw [bandOp, MatOp.diag_ap]

theorem band_supp (q v i) (h : bandOp q v i ≠ 0) : lam i.1 ≤ 16*q := by
  rw [band_ap] at h
  have hh := shelf_supp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul h))
  rcases le_or_gt q 0 with h | h
  · linarith [div_nonpos_of_nonneg_of_nonpos (lam_pos i.1).le h]
  exact (div_le_iff₀ h).mp hh.2

variable [BaseAPI]

theorem band_fin (q v) : FinSupp (bandOp q v) :=
  ((finite_lam_le (16*q)).prod (Set.toFinite Set.univ)).subset fun i hi =>
    ⟨band_supp _ _ i hi, Set.mem_univ _⟩

/-- Filter then demodulate. -/
def demod (q : ℝ) : CField Unit →ₗ[ℂ] ESU → ℂ where
  toFun v x := tchar (-key q) x.1 * toFn (bandOp q v) x ()
  map_add' v w := by
    rw [map_add, map_add]
    ext; exact mul_add ..
  map_smul' c v := by
    rw [map_smul, map_smul]
    ext; exact mul_left_comm ..

theorem demod_low {q} (hq : 1 ≤ q) (v) : Low (20*q) (demod q v) := by
  let s := (finite_lam_le (16*q)).toFinset
  have e x : toFn (bandOp q v) x () = ∑ k ∈ s, cmode k x * bandOp q v (k,()) := by
    refine (hasSum_toFn_apply ((band_fin q v).fits _) x ()).unique (hasSum_sum_of_ne_finset_zero ?_)
    intro k hk
    rw [show bandOp q v (k,()) = 0 from by
      by_contra h
      exact hk ((finite_lam_le (16*q)).mem_toFinset.mpr (band_supp q v (k,()) h)), mul_zero]
  change Low _ (fun x => tchar _ _ * toFn _ x ())
  simp only [e, Finset.mul_sum]
  apply Low.sum
  intro k hk
  have hl : lam k ≤ 16*q := ((finite_lam_le (16*q)).mem_toFinset).mp hk
  have ht : |tau (-key q + k.1)| ≤ 20*q := by
    rw [tau_add, tau_neg, abs_le]
    obtain ⟨a,b⟩ := abs_le.mp (abs_tau_le k.1)
    constructor <;> linarith only [hq,a,b,hl,tlam_le_lam k,tune q]
  have hg : (S3.deg k.2 : ℝ) ≤ 20*q := by
    have h := slam_le_lam k
    unfold slam at h; linarith only [h,hl,hq]
  refine (congrArg (Low (20*q)) ?_).mp (Low.wave _ ht hg ((spoly_psi k.2).smul
    (bandOp q v (k,()) / (Real.sqrt Period.len : ℝ))))
  funext x
  rw [cmode, tmode, tchar_freq_add]
  ring

variable [TimeAPI] [LocalGeoAPI]

/-- The sampled and modulated function. -/
def feed (q : ℝ) : (ESU → ℂ) →ₗ[ℂ] ESU → Arr Unit where
  toFun f x _ := tchar (key q) x.1 * f (sample q x)
  map_add' _ _ := funext fun _ => funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => funext fun _ => mul_left_comm ..

omit [TimeAPI] in
theorem norm_feed (q f x) : ‖feed q f x‖ = ‖f (sample q x)‖ := by
  change ‖fun _ : Unit => tchar (key q) x.1 * _‖ = _
  simp

theorem feed_rep (q f) : CRep (coeff (feed q f)) (feed q f) := by
  refine ⟨?_, ?_, rfl⟩
  · exact fun x => funext fun _ =>
      congrArg₂ (· * ·) (periodic_tchar _ x.1) (congrArg f (per_sample q x))
  · obtain ⟨C,hC⟩ := ((sample q).finite_range.image (fun x => ‖f x‖)).bddAbove
    refine MemLp.of_bound ?_ C (.of_forall (fun x => (norm_feed q f x).trans_le
      (hC (Set.mem_image_of_mem _ (Set.mem_range_self x)) )))
    exact (Measurable.of_eval fun _ =>
      ((contDiff_tchar _).continuous.comp continuous_fst).measurable.mul
        ((sample q).map f).measurable).aestronglyMeasurable

section
omit [TimeAPI]
def before (q : ℝ) : (ESU → ℂ) →ₗ[ℂ] CField Unit := coeff.comp (feed q)

def half (q : ℝ) := (demod q).comp (before q)

def other (q : ℝ) : (ESU → ℂ) →ₗ[ℂ] ESU → ℂ where
  toFun f := star (half q (star f))
  map_add' f g := by rw [star_add, map_add, star_add]
  map_smul' c f := by rw [star_smul, map_smul, star_smul, star_star]; rfl

/-- Linear low-pass filter of bandwidth ≤20q at q≥1. -/
def lp (q : ℝ) : (ESU → ℂ) →ₗ[ℂ] ESU → ℂ :=
  (2:ℂ)⁻¹ • (half q + other q)

theorem lp_def (q f) :
    lp q f = (2:ℂ)⁻¹ • (half q f + star (half q (star f))) := rfl

attribute [irreducible] lp

theorem lp_conj (q f) : lp q (star f) = star (lp q f) := by
  rw [lp_def, lp_def, star_smul, star_add, star_star, star_star,
    add_comm (half q _)]
  simp

theorem low_half {q} (hq : 1 ≤ q) (f) : Low (20*q) (half q f) :=
  demod_low hq (before q f)

theorem low {q} (hq : 1 ≤ q) (f) : Low (20*q) (lp q f) := by
  rw [lp_def]
  exact ((low_half hq f).add (low_half hq (star f)).conjugate).smul _

theorem half_congr {q : ℝ} {f g} (h : Set.EqOn f g (Set.range (sample q))) :
    half q f = half q g :=
  congrArg (demod q) (congrArg coeff (funext fun x => funext fun _ =>
    congrArg (tchar (key q) x.1 * ·) (h (Set.mem_range_self x))))

theorem lp_congr {q : ℝ} {f g} (h : Set.EqOn f g (Set.range (sample q))) :
    lp q f = lp q g := by
  have h' : Set.EqOn (star f) (star g) (Set.range (sample q)) :=
    fun _ hx => congrArg conj (h hx)
  rw [lp_def, lp_def, half_congr h, half_congr h']

end
theorem before_constant (q : ℝ) (c : ℂ) (k l) (h : before q (fun _ => c) ((k,l),()) ≠ 0) :
    k = key q ∧ S3.deg l = 0 := by
  let f : ESU → ℂ := fun _ => c
  let d : ℂ := c * Real.sqrt Period.len
  have ht x i : (fun t => feed q f (t,x) i) = d • tmode (key q) := by
    have hs : (Real.sqrt Period.len : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Period.len_pos).ne'
    funext t
    change tchar _ _ * c = (c * _) * _
    rw [tmode]
    field_simp
  change fiber k (coeff (feed q f)) (l,()) ≠ 0 at h
  rw [fiber_coeff ((feed_rep q f).memLp.integrable (by norm_num))] at h
  simp only [ht, map_smul, tcoeff_tmode, Pi.smul_apply] at h
  constructor
  · by_contra! he
    rw [unit_of_ne he, smul_zero] at h
    change scoeff (I := Unit) 0 _ ≠ 0 at h
    rw [map_zero] at h
    exact h rfl
  · exact Nat.eq_zero_of_le_zero (((spoly_iff 0 _).mp (fun _ => SPoly.const _)).2 (l,()) h)

theorem half_constant {q} (hq : 1 ≤ q) (c : ℂ) :
    half q (fun _ => c) = (fun _ => c) := by
  let f : ESU → ℂ := fun _ => c
  have e : bandOp q (before q f) = before q f := by
    funext ⟨⟨k,l⟩,⟨⟩⟩
    rw [band_ap]
    by_cases h : before q f ((k,l),()) = 0
    · rw [h,mul_zero]
    obtain ⟨rfl,h0⟩ := before_constant q c k l h
    have hl := lam_sq (key q,l)
    rw [show slam l = 1 by simp [slam,h0]] at hl
    obtain ⟨ha,hb⟩ := tune q
    have hp := lam_pos (key q,l)
    rw [shelf_eq, Complex.ofReal_one, one_mul]
    · rw [le_div_iff₀ (by linarith)]
      dsimp at *
      nlinarith
    · rw [div_le_iff₀ (by linarith)]
      dsimp at *
      nlinarith
  have r : CRep (before q f) (feed q f) := feed_rep q f
  have hc : Continuous (feed q f) :=
    continuous_pi fun _ =>
      ((contDiff_tchar _).continuous.comp continuous_fst).mul continuous_const
  funext x
  change tchar _ _ * toFn (bandOp q (before q f)) x () = c
  rw [e,r.toFn_eq hc]
  change _ * (tchar _ _ * c) = _
  rw [← mul_assoc, ← tchar_freq_add, neg_add_cancel, tchar_freq_zero, one_mul]

theorem lp_constant {q} (hq : 1 ≤ q) (c : ℂ) :
    lp q (fun _ => c) = (fun _ => c) := by
  rw [lp_def, half_constant hq, show star (fun _ : ESU => c) = (fun _ => star c) from rfl,
    half_constant hq]
  funext x
  change _ * (c + star (star c)) = _
  rw [star_star]
  ring

end
end Mist

/-! ## Single-point jets -/

section

variable [Request] [Design] [Scene]
variable {x : Hy ESU} {f g : Hy (ESU → ℂ)} {q A B : Hy ℝ}

/-- Smooth with controlled derivatives at x. -/
structure Dew (x : Hy ESU) (q A : Hy ℝ) (f : Hy (ESU → ℂ)) : Prop where
  cm : Ev (Cm ESU ∞ f)
  bound (w : List (Fin 4)) : ‖Ederivs w f x‖ ≲[faint] A * q ^ w.length

namespace Dew

theorem mono (h : Dew x q A f) (a : A ≲[faint] B) : Dew x q B f :=
  ⟨h.cm, fun w => (h.bound w).trans (a.mul .rfl)⟩

theorem head (h : Dew x q A f) : ‖f x‖ ≲[faint] A := by
  simpa using h.bound []

theorem congr (h : Dew x q A f) (e : Ev (f = g)) : Dew x q A g where
  cm := by filter_upwards [e,h.cm] with _ e c; rwa [← e]
  bound w := by
    have t : Ev (Ederivs w f x = Ederivs w g x) :=
      e.mono (fun e => congrArg (fun k => Ederivs w k _) e)
    avprice [t,h.bound w]

theorem lower (h : Dew x q A f) (w : List (Fin 4)) :
    Ev (CmAt ESU w.length f x) :=
  h.cm.mono fun c => (c x).of_le (WithTop.coe_le_coe.mpr le_top)

theorem deriv (h : Dew x q A f) (i) : Dew x q (A*q) (Ederiv i f) where
  cm := h.cm.mono (fun c => c.Ederiv i)
  bound w := by
    have t := h.bound (w ++ [i])
    simp only [Ederivs, frDs_snoc, List.length_append, List.length_singleton, pow_succ'] at t
    simpa only [mul_assoc] using t

theorem add (hf : Dew x q A f) (hg : Dew x q A g) : Dew x q A (f + g) where
  cm := by filter_upwards [hf.cm,hg.cm] with _ a b; exact a.add b
  bound w := by
    have t : Ev (Ederivs w (f + g) x = Ederivs w f x + Ederivs w g x) := by
      filter_upwards [hf.lower w,hg.lower w] with _ a b
      exact ESU.isDFrame.frDs_add w a b
    avprice [t,hf.bound w,hg.bound w]

theorem nsame {E : Type} [SeminormedAddCommGroup E] {u v : Hy E} (h : Ev (u = v))
    (b : ‖v‖ ≲[faint] A) : ‖u‖ ≲[faint] A :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (h.mono fun e => (congrArg norm e).le)).trans b

theorem nsum {E : Type} [SeminormedAddCommGroup E] {α : Type} (s : Finset α) (u : Hy (α → E))
    (h : ∀ i, ‖u i‖ ≲[faint] A) : ‖∑ i ∈ s, u i‖ ≲[faint] A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, norm_zero]; exact .zero
  | insert i _ e ih => simp only [Finset.sum_insert e]; avprice [h i,ih]

theorem mul (hf : Dew x q A f) (hg : Dew x q B g) : Dew x q (A*B) (f*g) where
  cm := by filter_upwards [hf.cm,hg.cm] with _ a b; exact a.mul b
  bound w := by
    have t : Ev (Ederivs w (f*g) x = ∑ s : FrSplit w, Ederivs s.left f x * Ederivs s.right g x) := by
      filter_upwards [hf.lower w,hg.lower w] with _ a b
      exact ESU.isDFrame.frDs_mul w a b
    refine nsame t (nsum _ _ fun s => ?_)
    have a := (hf.bound s.left).mul (hg.bound s.right)
    have e (a b t : ℝ) : a*t^s.left.length * (b*t^s.right.length) = a*b*t^w.length := by
      rw [mul_mul_mul_comm, ← pow_add, s.length_add]
    simpa only [norm_mul,e] using a

theorem constant {c : Hy ℂ} (hc : ‖c‖ ≲[faint] A) : Dew x q A (fun _ => c) where
  cm := .of_forall cm_const
  bound w := by
    rcases eq_or_ne w [] with rfl|h
    · simpa using hc
    · simp only [Ederivs, frDs_const _ h, Pi.zero_apply, norm_zero]
      exact .zero

theorem conjugate (h : Dew x q A f) : Dew x q A (star f) where
  cm := h.cm.mono (fun c => c.postcomp Complex.conjCLE.contDiff)
  bound w := by
    have t : Ev (Ederivs w (star f) x = conj (Ederivs w f x)) :=
      (h.lower w).mono (fun c => ESU.isDFrame.frDs_clm w c Complex.conjCLE.toContinuousLinearMap)
    exact nsame t (by simp only [Complex.norm_conj]; exact h.bound w)

end Dew

end

namespace Mist

section
variable [Request] [Design] [Scene] [RoughAPI]

/-! ## The low pass has the desired local estimates even after
differentiations

All derivatives of the annular cutoff have the good single-scale
kernel estimates (`zoom`); demodulation is a pointwise product by a
function with the right derivative estimates too (or recover this
from applying the cutoff to an exact mode, see `counter`). -/
theorem zoom [BaseAPI] [GlideAPI] {q : Hy ℝ} (hq : Ev (1 ≤ q)) (w) :
    ZoomSmooth faint (q ^ w.length) q (framesOp w ⊚ bandOp q) := by
  induction w with
  | nil =>
    simp only [List.length_nil, pow_zero, framesOp_nil, MatOp.one_mul]
    exact fun r => ((focus_lam shelf_cut hq).zoom r).smooth
  | cons i w ih =>
    intro r
    simp only [List.length_cons, pow_succ, framesOp_cons]
    have h := (Smooth.frameOp i).mul (ih (r-1))
    rw [add_sub_cancel] at h
    refine (h.congr (.of_forall ((rowFin_frameOp i).mul_assoc _ _).symm)).mono ?_
    have e : Ev (1 * (q^w.length / q^(r-1)) = q^w.length*q / q^r) := by
      filter_upwards [hq] with _ h
      rw [Real.rpow_sub (by linarith), Real.rpow_one, div_div_eq_mul_div, one_mul]
    aprice [e]

omit [RoughAPI] in
theorem bill [KernelAPI] [LocalGeoAPI] {q A : Hy ℝ} (hq : Ev (0 < q)) (x : Hy ESU)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Hy (ESU → E))
    (h : ∀ y : Hy ESU, ‖f y‖ ≲[faint] A * (q^4 / (1 + q*cdist x y)^5)) :
    ‖∫ y, f y ∂cylVol‖ ≲[faint] A := by
  let t : Hy (ESU → ℝ) := fun y => q^4 / (1 + q*cdist x y)^5
  have c : (∫ y, t y ∂cylVol) ≲ 1 := Page.cyl.integral_tail x hq (le_refl 5)
  obtain ⟨C,a,b,g⟩ := GRel.uniform (R := faint.Bound) (fun _ => True)
    (fun y => ‖f y‖) (fun y => A*t y) (fun y _ => h y)
  have e : Ev (‖∫ y, f y ∂cylVol‖ ≤ C * |A| * (∫ y, t y ∂cylVol)) := by
    have i : Ev (Integrable t cylVol) := Page.cyl.integrable_tail x hq 5
    filter_upwards [hq,i,g] with _ p i g
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (i.const_mul _)
    refine .of_forall (fun y => ((le_abs_self _).trans (g y trivial)).trans ?_)
    apply le_of_eq
    have hp := cdist_nonneg x y
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t y by unfold t; positivity), mul_assoc]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) e).trans (by aprice [a,c])

def Envelope (q : Hy ℝ) (x : Hy ESU) (A : Hy ℝ) (n : ℕ) (f : Hy (ESU → ℂ)) : Prop :=
  ∀ y : Hy ESU, ‖f y‖ ≲[faint] A * (1 + q*cdist x y)^n

variable [KernelAPI] [LocalGeoAPI] [BaseAPI] [TimeAPI] [GlideAPI]
variable {q A : Hy ℝ} {n : ℕ} {x : Hy ESU} {f : Hy (ESU → ℂ)}

theorem painted (hq : Ev (1 ≤ q)) (hf : Envelope q x A n f) (w : List (Fin 4)) :
    ‖toFn (framesOp w (bandOp q (before q f))) x‖ ≲[faint] A * q ^ w.length := by
  have p : Ev (0 < q) := hq.mono (lt_of_lt_of_le zero_lt_one)
  have swift := (zoom hq w).swift hq (5+n)
  let K : Hy (ESU → Matrix Unit Unit ℂ) := kernel .cyl (framesOp w ⊚ bandOp q) x
  have e : Ev (toFn (framesOp w (bandOp q (before q f))) x =
      ∫ y, K y *ᵥ feed q f y ∂cylVol) := by
    filter_upwards [swift.reg] with _ h
    rw [← (rowFin_framesOp w).mul_ap]
    have r : CRep (before q f) (feed q f) := feed_rep q f
    exact h.eval_rep r x
  apply Dew.nsame e
  refine bill p x _ (fun y => ?_)
  let d : Hy ℝ := 1 + q*cdist x y
  have g : ‖K y‖ ≲[faint] q^w.length * q^4 / d^(5+n) := swift.bound x y
  have hd : Ev (0 < d) := p.mono (fun p => add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg p.le (cdist_nonneg ..)))

  have g' : ‖feed q f y‖ ≲[faint] A * d^n := by
    have b : Ev (0 ≤ 1 + q*cdist x (sample q y) ∧ 1 + q*cdist x (sample q y) ≤ 2*d) := by
      filter_upwards [p] with _ p
      have := cdist_nonneg x (sample q y)
      refine ⟨by positivity, ?_⟩
      have e := mul_le_mul_of_nonneg_left
        ((cdist_triangle x y _).trans (add_le_add_right (near_sample p y) _)) p.le
      rw [mul_add, mul_inv_cancel₀ p.ne'] at e
      unfold d
      nlinarith [cdist_nonneg x y]
    have c : (1 + q*cdist x (sample q y)) ≲[faint] d :=
      (Budget.Bound.of_le (b.mono And.left) (b.mono And.right)).trans (by aprice [])
    apply (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_feed q f y).le)).trans
    exact (hf _).trans ((Budget.Bound.refl (x := A)).mul (c.pow n))
  change _ ≲[faint] _ * (q^4 / d^5)
  simp only [pow_add] at g
  avprice [g,g', hd]

theorem stained (hq : Ev (1 ≤ q)) (hf : Envelope q x A n f) :
    Dew x q A (fun y => toFn (bandOp q (before q f)) y ()) where
  cm := .of_forall ((cm_toFn_fin (band_fin _ _)).apply ())
  bound w := by
    apply Budget.Bound.trans _ (painted hq hf w)
    refine Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_
    apply Ev.of_forall
    intro
    rw [Ederivs, ESU.isDFrame.frDs_apply _ ((cm_toFn_fin (band_fin _ _) _).of_le
      (WithTop.coe_le_coe.mpr le_top))]
    rw [← Ederivs, Ederivs_toFn _ ((band_fin _ _).fits _)]
    exact norm_le_pi_norm _ _

theorem counter (hq : Ev (1 ≤ q)) (x : Hy ESU) :
    Dew x q 1 (fun y => tchar (-key q) y.1) := by
  have h : Envelope q x 1 0 (fun _ => 1) := by intro; simp only [norm_one, pow_zero, mul_one]; exact .rfl
  refine (stained hq h).conjugate.congr ?_
  filter_upwards [hq] with _ h
  ext y
  simp only [Pi.star_apply, Complex.star_def]
  rw [← conj_tchar]
  congr 1
  apply mul_left_cancel₀ (show tchar (-key q) y.1 ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [← tchar_freq_add, neg_add_cancel, tchar_freq_zero]
  exact congrFun (half_constant h 1) y

theorem half_dew (hq : Ev (1 ≤ q)) (hf : Envelope q x A n f) :
    Dew x q A (half q f) :=
  ((counter hq x).mul (stained hq hf)).mono (by simp only [one_mul]; exact .rfl)

/-- The local-scale estimate for the filter. Input may have
polynomial growth from the point; hence the estimate gains
arbitrary powers when far from support. -/
theorem lp_dew (hq : Ev (1 ≤ q)) (hf : Envelope q x A n f) :
    Dew x q A (lp q f) := by
  have hg : Envelope q x A n (star f) := by
    intro y
    simpa only [Pi.star_apply, norm_star] using hf y
  have hd := (half_dew hq hf).add (half_dew hq hg).conjugate
  have hc : Dew x q 1 (fun _ => (2:ℂ)⁻¹) := .constant (.const _)
  exact (((hc.mul hd).mono (by simp only [one_mul]; exact .rfl))).congr
    (.of_forall (lp_def _ _).symm)

theorem lp_bound (hq : Ev (1 ≤ q)) (hf : ∀ y : Hy ESU, ‖f y‖ ≲[faint] A)
    (x : Hy ESU) : Dew x q A (lp q f) :=
  lp_dew (n := 0) hq (fun y => by simpa only [pow_zero,mul_one] using hf y)

theorem lp_error (hq : Ev (1 ≤ q)) (hf : ∀ y : Hy ESU, ‖f y - f x‖ ≲[faint] A * cdist x y) :
    ‖lp q f x - f x‖ ≲[faint] A / q := by
  let g : Hy (ESU → ℂ) := f - (fun _ => f x)
  have h : Envelope q x (A/q) 1 g := by
    intro y
    apply (hf y).trans
    simp only [pow_one]
    aprice [hq, show Ev (0 ≤ cdist x y) from .of_forall (cdist_nonneg ..)]
  apply Dew.nsame _ (lp_dew hq h).head
  filter_upwards [hq] with _ hq
  unfold g; rw [map_sub, lp_constant hq]; rfl

theorem lp_far (hq : Ev (1 ≤ q)) (hf : ∀ y : Hy ESU, ‖f y‖ ≲[faint] A)
    (hx : ∀ y : Hy ESU, Ev (f y ≠ 0) → N^(0.001:ℝ) ≲[faint] q*cdist x y)
    (k : ℕ) :
    Dew x q (A/N^k) (lp q f) := by
  refine lp_dew (n := 1000*k) hq (fun y => ?_)
  by_cases hy : Ev (f y ≠ 0)
  · have h : N ≲[faint] (1+q*cdist x y)^1000 := by
      aprice [hx y hy, show Ev (0 ≤ cdist x y) from .of_forall (cdist_nonneg ..), hq,
        show Ev (0 < N) from .of_forall N_pos]
    simp only [pow_mul]
    have p : Ev (0 < N^k) := .of_forall (pow_pos N_pos k)
    aprice [p, h.pow k, hf y]
  · have e : Ev (f y = 0) := by simpa using (ev_not.mpr hy)
    exact Dew.nsame e (by simp only [norm_zero]; exact .zero)

end
end Mist

/-! ## Lipschitz from uniform first derivative estimates -/

section

variable [BaseAPI] [LocalGeoAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem e_frame_lip : ∃ C : ℝ, ∀ [Period] {f : ESU → E} {A : ℝ}, Per f → Cm ESU 1 f →
    (∀ (w : List (Fin 4)), w.length ≤ 1 → ∀ z, ‖Ederivs w f z‖ ≤ A) →
    ∀ x y, ‖f x - f y‖ ≤ C*A*cdist x y := by
  obtain ⟨c,j⟩ := Patch.jnorm_pt (E := E) 1
  obtain ⟨ε,hε,near⟩ := Patch.near_pt (a := 1/16) (b := 25/64) (by norm_num) (by norm_num)
  obtain ⟨d,hd,dist⟩ := Patch.dist_pt
  refine ⟨max (2/ε) (|c| * d), ?_⟩
  intro inst f A per cm h x y
  have h0 z : ‖f z‖ ≤ A := h [] (by decide) z
  have a := (norm_nonneg _).trans (h0 x)
  have hxy := cdist_nonneg x y
  rcases le_or_gt (cdist x y) ε with hxy'|hxy'
  · obtain ⟨s,u,hu,rfl⟩ := Patch.cover x
    let v := s.focus y
    obtain ⟨hv',hv⟩ := near s u hu y hxy'
    have hu' := hu.trans (show (1:ℝ)/16 ≤ 25/64 by norm_num)
    have hcv : cdist (s.pt v) y = 0 := s.pt_focus hv'
    have eq : f (s.pt v) = f y := by
      rw [← per.wrap, (cdist_zero_iff.mp hcv), per.wrap]
    calc
      _ ≤ |c| * A * ‖u-v‖ := by
        rw [← eq]
        refine (convex_closedBall (0 : V 4) (25/64)).norm_image_sub_le_of_norm_fderiv_le
          (𝕜 := ℝ) (f := fun t => f (s.pt t)) (fun t _ =>
            ((s.cmAt_pt (by simp)).mp (cm _)).differentiableAt one_ne_zero) ?_
          (mem_closedBall_zero_iff.mpr hv.le) (mem_closedBall_zero_iff.mpr hu')
        intro t ht
        apply (fderiv_le_jnorm le_rfl).trans
        exact ((j s t (mem_closedBall_zero_iff.mp ht) f (by simpa using cm _)).1 A
          (fun w e => h w e _)).trans (by gcongr; exact le_abs_self _)
      _ ≤ |c| * A * (d * cdist (s.pt u) y) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (dist s u v hu' hv.le).2.trans ?_
        have hh := cdist_triangle (s.pt u) y (s.pt v)
        rw [cdist_comm y, hcv, add_zero] at hh
        gcongr
      _ ≤ _ := by
        rw [← mul_assoc, mul_right_comm _ A]
        gcongr
        exact le_max_right ..
  · calc
      _ ≤ A + A := (norm_sub_le ..).trans (add_le_add (h0 _) (h0 _))
      _ = 2/ε * A * ε := by field_simp; ring
      _ ≤ _ := by gcongr; exact le_max_left ..

omit [BaseAPI] [LocalGeoAPI] in
theorem lock {I : Type} [Finite I] (i : Hy I) : ∃ a : I, Ev (i = a) :=
  std_zero_iff.mp (Std.of_mem_finite (.const Set.univ) (.of_forall (Set.toFinite _))
    (.of_forall (Set.mem_univ _)))

theorem e_frame_cost [Request] [Design] [Scene] {f : Hy (ESU → E)} {A : Hy ℝ}
    (per : Ev (Per f)) (cm : Ev (Cm ESU 1 f))
    (h : ∀ w : List (Fin 4), w.length ≤ 1 → ∀ z : Hy ESU, ‖Ederivs w f z‖ ≲[faint] A)
    (x y : Hy ESU) :
    ‖f x - f y‖ ≲[faint] A * cdist x y := by
  obtain ⟨C,t⟩ := e_frame_lip (E := E)
  let word (i : Option (Fin 4)) := i.toList
  obtain ⟨B,b,_,e⟩ := GRel.uniform (R := faint.Bound) (fun _ => True)
    (fun p : Option (Fin 4) × ESU => ‖Ederivs (word p.1) f p.2‖) (fun _ => A) (fun p _ => by
      obtain ⟨i,hi⟩ := lock p.1
      apply Dew.nsame _ (h (word i) (by cases i <;> simp [word]) p.2)
      filter_upwards [hi] with _ hi
      rw [hi])
  have k : Ev (‖f x - f y‖ ≤ C*(B*|A|)*cdist x y) := by
    filter_upwards [per,cm,e] with _ p c e
    refine t p c ?_ x y
    intro w hw z
    obtain ⟨i,rfl⟩ : ∃ i, word i = w := by
      match w with
      | [] => exact ⟨none,rfl⟩
      | [i] => exact ⟨some i,rfl⟩
      | _::_::_ => simp at hw
    exact (le_abs_self _).trans (e (i,z) trivial)
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) k).trans (by aprice [b])

theorem Dew.lip [Request] [Design] [Scene] {f : Hy (ESU → ℂ)} {A q : Hy ℝ}
    (h : ∀ x : Hy ESU, Dew x q A f) (per : Ev (Per f)) (hq : 1 ≲[faint] q)
    (x y : Hy ESU) :
    ‖f x - f y‖ ≲[faint] A*q * cdist x y := by
  apply e_frame_cost per ((h x).cm.mono fun c => c.of_le (by simp))
  intro w hw z
  apply ((h z).bound w).trans
  interval_cases w.length <;> aprice [hq]

end

/-! ## Fourier interpolation

In one dimension: Fejér weights on a rotated lattice of k-th roots
of unity, normalized exactly. They expand as a double sum over
rows r,s and have mean distance O(1/√k) away from the seam.
In three dimensions we take products. -/

namespace Mosaic

def rotor (x : ℝ) : ℂ := Complex.exp (Complex.I * x)
theorem plus (x y) : rotor (x + y) = rotor x * rotor y := by
  rw [rotor, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl
theorem conjugate (x) : conj (rotor x) = rotor (-x) := by
  simp [rotor, ← Complex.exp_conj]
theorem rot_norm (x) : ‖rotor x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

variable {k : ℕ}

def sector (l : Fin k) : ℝ :=
  (π/k)*(2*l.1+1-k)

def weight (x : ℝ) (l : Fin k) : ℝ :=
  ‖∑ r : Fin k, rotor (r.1 * (x-sector l))‖ ^ 2 / k^2

theorem rotor_zero : rotor 0 = 1 := by simp [rotor]

theorem times (a : ℝ) (n : ℕ) : rotor a ^ n = rotor (n*a) := by
  induction n with
  | zero => simp [rotor_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, plus, pow_succ, ih]

theorem sector_lt (l : Fin k) : |sector l| < π := by
  have h : (0:ℝ) < k := by exact_mod_cast l.pos
  rw [sector, div_mul_eq_mul_div, abs_lt, lt_div_iff₀ h, div_lt_iff₀ h]
  have u : (l.val:ℝ)+1 ≤ k := by exact_mod_cast l.isLt
  have v : (0:ℝ) ≤ l.val := by positivity
  constructor <;> nlinarith [Real.pi_pos]

theorem inject : Function.Injective (fun l : Fin k => rotor (sector l)) := by
  have h (l : Fin k) :
      (Complex.I * sector l).im ∈ Set.Ioo (-π) π := by
    simpa using abs_lt.mp (sector_lt l)
  intro l m e
  have b := Complex.exp_inj_of_neg_pi_lt_of_le_pi (h l).1 (h l).2.le (h m).1 (h m).2.le e
  have k0 : (0:ℝ) < k := by exact_mod_cast l.pos
  have c := Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero b)
  rw [sector, sector] at c
  have d := mul_left_cancel₀ (by positivity) c
  exact Fin.ext (by exact_mod_cast (show (l.val : ℝ) = m.val by linarith))

theorem vanish (x : ℝ) (r s : Fin k) (h : r ≠ s) :
    ∑ l : Fin k, rotor (((r.val : ℝ)-s.val)*(x-sector l)) = 0 := by
  let z := sector s - sector r
  have b : rotor z ≠ 1 := by
    intro e
    apply h
    apply inject
    dsimp only
    rw [show sector s = z + sector r by simp [z], plus, e, one_mul]
  have k0 : (0:ℝ) < k := by exact_mod_cast r.pos
  have t : k*z = ((s.val:ℝ)-r.val)*(2*π) := by
    unfold z sector
    field_simp
    ring
  have c : rotor z ^ k = 1 := by
    rw [times,t,rotor]
    convert Complex.exp_int_mul_two_pi_mul_I ((s.val : ℤ) - r.val) using 2
    push_cast
    ring
  let a := ((r.val : ℝ)-s.val)*(x-(π/k)*(1-k))
  have e (l : Fin k) :
      rotor (((r.val : ℝ)-s.val)*(x-sector l)) = rotor a * rotor z ^ l.val := by
    rw [times, ← plus]
    congr 1
    unfold a z sector
    ring
  simp only [e, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => rotor z ^ i), geom_sum_eq b, c,
    sub_self, zero_div, mul_zero]

theorem expansion (x) (l : Fin k) :
    (weight x l : ℂ) = (k^2 : ℂ)⁻¹ *
      ∑ r : Fin k, ∑ s : Fin k, rotor (((r.val : ℝ)-s.val)*(x-sector l)) := by
  rw [weight, Complex.ofReal_div, Complex.ofReal_pow (k:ℝ), Complex.ofReal_natCast,
    div_eq_inv_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    mul_comm (conj _), map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, conjugate, add_mul, neg_mul, sub_eq_add_neg, ← plus]

theorem sum_one (x) (hk : 0 < k) : ∑ l : Fin k, weight x l = 1 := by
  have h (r : Fin k) :
      (∑ l : Fin k, ∑ s : Fin k, rotor (((r.val:ℝ)-s.val)*(x-sector l))) = k := by
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)
      (fun s _ h => vanish _ _ _ (Ne.symm h))]
    simp [rotor_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [expansion, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sq, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne')), Complex.ofReal_one]

theorem chord (x : ℝ) (hx : |x| ≤ π+1) :
    |x| ≤ 8 * ‖rotor x - 1‖ := by
  rw [rotor, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have a : Real.sin (|x|/2) ≤ |Real.sin (x/2)| := by
    rcases abs_choice x with h|h
    · rw [h]; exact le_abs_self _
    · rw [h, neg_div, Real.sin_neg]; exact neg_le_abs _
  have b {t : ℝ} (h : 0 ≤ t) (e : t ≤ π/2) : t ≤ 2 * Real.sin t := by
    have v : (1:ℝ)/2 ≤ 2/π := by
      rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith [Real.mul_le_sin h e]
  rcases le_or_gt (|x|/2) (π/2) with h|h
  · linarith [b (by positivity) h, abs_nonneg x]
  · have v := b (t := π - |x|/2) (by linarith [Real.two_le_pi]) (by linarith)
    rw [Real.sin_pi_sub] at v
    linarith [Real.two_le_pi]

theorem weight_nonneg (x) (l : Fin k) : 0 ≤ weight x l := by unfold weight; positivity

theorem second {x} (hx : |x| ≤ 1) (l : Fin k) :
    weight x l * |x-sector l|^2 ≤ 16^2/(k:ℝ)^2 := by
  simp only [weight, ← times]
  set y := x - sector l
  rw [Fin.sum_univ_eq_sum_range (fun n => rotor y ^ n),
    div_mul_eq_mul_div, ← mul_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ _ * (8 * ‖rotor y - 1‖) :=
      mul_le_mul_of_nonneg_left (chord y ((abs_sub _ _).trans (by linarith [sector_lt l])))
        (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm, ← norm_mul, geom_sum_mul]
      have h := norm_sub_le (rotor y ^ k) (1 : ℂ)
      rw [norm_pow, rot_norm, one_pow, norm_one] at h
      linarith

theorem first {x} (hx : |x| ≤ 1) (hk : 0 < k) :
    ∑ l : Fin k, weight x l * |x-sector l| ≤ 16/√k := by
  let a (l : Fin k) := |x-sector l|
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun l => √(weight x l)) (fun l => √(weight x l) * a l)
  have e l : √(weight x l) * (√(weight x l) * a l) = weight x l * a l := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (weight_nonneg ..)]
  simp only [e,mul_pow,Real.sq_sqrt (weight_nonneg ..),sum_one _ hk,one_mul] at h
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  apply (Finset.sum_le_sum (fun l _ => second hx l)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_pow, Real.sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp

/-! Three-dimensional interpolation, scaled to target range [-64,64]. -/

abbrev Cell (k) := Fin 3 → Fin k

def node (l : Cell k) : V 3 := fun j => 64 * sector (l j)

def mass (ζ : V 3) (l : Cell k) : ℝ := ∏ j, weight (ζ j / 64) (l j)

def offset (r s : Cell k) : V 3 :=
  fun j => ((r j).val - ((s j).val : ℝ)) / 64

theorem offset_flip (r s : Cell k) : offset s r = -offset r s := by
  ext; simp [offset]; ring

theorem offset_norm (r s : Cell k) : ‖offset r s‖ ≤ k := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have a (j : Fin k) : (0:ℝ) ≤ j.val ∧ (j.val : ℝ) ≤ k :=
    ⟨by positivity, by exact_mod_cast j.isLt.le⟩
  rw [Real.norm_eq_abs, offset, abs_le]
  constructor <;> linarith [a (r i), a (s i)]

def flip (l : Cell k) : Cell k := fun j => Fin.rev (l j)

theorem flip_flip (l : Cell k) : flip (flip l) = l :=
  funext fun _ => Fin.rev_rev _

theorem node_flip (l : Cell k) : node (flip l) = -node l := by
  ext i
  simp only [node, flip, sector, Fin.val_rev, Pi.neg_apply, Nat.cast_sub
    (show (l i).val+1 ≤ k from (l i).isLt), Nat.cast_add, Nat.cast_one]
  ring

theorem node_norm (l : Cell k) : ‖node l‖ ≤ 256 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  rw [Real.norm_eq_abs, node, abs_mul]
  norm_num
  linarith [sector_lt (l i), Real.pi_le_four]

theorem mass_nonneg (ζ : V 3) (l : Cell k) : 0 ≤ mass ζ l :=
  Finset.prod_nonneg fun _ _ => weight_nonneg ..

theorem mass_sum (ζ : V 3) (hk : 0 < k) : ∑ l : Cell k, mass ζ l = 1 := by
  have h := (Fintype.prod_sum (fun j : Fin 3 => weight (k:=k) (ζ j / 64))).symm
  simp only [sum_one _ hk, Finset.prod_const_one] at h
  exact h

theorem marginal (ζ : V 3) (hk : 0 < k) (i : Fin 3) (f : Fin k → ℝ) :
    ∑ l : Cell k, mass ζ l * f (l i) = ∑ r, weight (ζ i / 64) r * f r := by
  have h (j : Fin 3) :
      ∑ r, weight (ζ j / 64) r * (if i = j then f r else 1) =
        if i = j then ∑ r, weight (ζ i / 64) r * f r else 1 := by
    by_cases e : i = j
    · simp [e]
    · simp [e, sum_one _ hk]
  have b := (Fintype.prod_sum (fun j r =>
    weight (ζ j / 64) r * (if i = j then f r else 1))).symm
  simp only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq] at b
  exact b

theorem mean_cost {ζ : V 3} (hz : ‖ζ‖ ≤ 64) (hk : 0 < k) :
    ∑ l : Cell k, mass ζ l * ‖node l - ζ‖ ≤ 3072/√k := by
  let d (i : Fin 3) (r : Fin k) := |ζ i / 64 - sector r|
  have c l : ‖node l - ζ‖ ≤ ∑ i, d i (l i) * 64 := by
    have h i : 0 ≤ d i (l i) * 64 := by unfold d; positivity
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => h i)).mpr fun i => ?_
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i))
    unfold d
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm, node,
      show ζ i - 64 * sector (l i) = (ζ i / 64 - sector (l i)) * 64 by ring, abs_mul]
    norm_num
  apply (Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (c l) (mass_nonneg ζ l))).trans
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, marginal _ hk]
  have b i : |ζ i / 64| ≤ 1 := by
    have e := (norm_le_pi_norm ζ i).trans hz
    rw [Real.norm_eq_abs] at e
    rw [abs_div]; norm_num; linarith
  apply (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ => first (b i) hk))
    (by norm_num)).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

theorem mosaic (ζ : V 3) (l : Cell k) :
    (mass ζ l : ℂ) =
    (k^6 : ℂ)⁻¹ * ∑ r : Cell k, ∑ s : Cell k,
        rotor (-(offset r s ⬝ᵥ node l)) * rotor (offset r s ⬝ᵥ ζ) := by
  let f (i : Fin 3) (a b : Fin k) := ((a.val : ℝ)-b.val)*(ζ i / 64-sector (l i))
  rw [mass, Complex.ofReal_prod]
  simp only [expansion, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
  apply congrArg _
  rw [Fintype.prod_sum (fun i a => ∑ b, rotor (f i a b))]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.prod_sum (fun i b => rotor (f i (r i) b))]
  apply Finset.sum_congr rfl
  intro s _
  rw [← plus]
  have e : -(offset r s ⬝ᵥ node l) + offset r s ⬝ᵥ ζ =
      ∑ i, f i (r i) (s i) := by
    rw [dotProduct, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [offset,node]; unfold f; ring
  rw [e]
  unfold rotor
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

end Mosaic

/-! ## Two orientations, related by the wall -/

def turn : Bool → S3 → S3
  | false => id
  | true => S3.mirror

def side (o : Bool) (z : ESU) : ESU := (z.1, turn o z.2)

/-- Transfer of frequencies. -/
def spin : Bool → S3 → V 3 → V 3
  | false, _, ξ => ξ
  | true, x, ξ => Reflection.rot x *ᵥ ξ

theorem turn_turn (o x) : turn o (turn o x) = x := by
  cases o
  · rfl
  · exact S3.mirror_mirror _

theorem side_side (o z) : side o (side o z) = z := Prod.ext rfl (turn_turn ..)

theorem spin_minus (o x ξ) : spin o x (-ξ) = -spin o x ξ := by
  cases o <;> simp [spin, Matrix.mulVec_neg]

theorem spin_rad (o x ξ) : rad (spin o x ξ) = rad ξ := by
  cases o
  · rfl
  · change rad (-S3.rotate _ *ᵥ ξ) = _
    rw [Matrix.neg_mulVec, rad_neg, S3.rotate_rad]

theorem spin_spin (o x ξ) : spin o (turn o x) (spin o x ξ) = ξ := by
  cases o
  · rfl
  · change -S3.rotate (S3.mirror x)⁻¹ *ᵥ (-S3.rotate x⁻¹ *ᵥ ξ) = _
    rw [Matrix.mulVec_mulVec, neg_mul_neg, S3.rotate_inv, S3.mirror, S3.rotate_neg,
      S3.rotate_transpose_mul, Matrix.one_mulVec]

theorem turn_im (o x) : imQ (turn o x).val = imQ x.val := by
  cases o
  · rfl
  · funext i
    fin_cases i <;> exact neg_neg _

theorem turn_dist (o x y) : dist (turn o x) (turn o y) = dist x y := by
  have h (x y : S3) : dist (turn o x) (turn o y) ≤ dist x y := by
    cases o
    · exact le_rfl
    · change dist (-(conjQ x.val)) (-(conjQ y.val)) ≤ dist x.val y.val
      rw [dist_neg_neg]
      refine (dist_pi_le_iff dist_nonneg).mpr (fun i => ?_)
      suffices dist (conjQ x.val i) (conjQ y.val i) = dist (x.val i) (y.val i) by
        exact this.trans_le (dist_le_pi_dist ..)
      fin_cases i
      · exact dist_neg_neg ..
      · exact dist_neg_neg ..
      · exact dist_neg_neg ..
      · rfl
  exact le_antisymm (h x y) (by simpa only [turn_turn] using h (turn o x) (turn o y))

theorem side_cdist [Period] (o x y) : cdist (side o x) (side o y) = cdist x y := by
  unfold cdist side
  dsimp
  rw [turn_dist]

theorem spin_lip : ∃ C : ℝ, ∀ o x y ξ, ‖spin o x ξ - spin o y ξ‖ ≤
    C * (dist x y * ‖ξ‖) := by
  obtain ⟨K,h⟩ := Loom.sph_lip S3.cm_rotate
  refine ⟨3*K, ?_⟩
  rintro (_|_) x y ξ
  · rw [spin, spin, sub_self, norm_zero]; positivity
  · change ‖(-S3.rotate x⁻¹) *ᵥ ξ - (-S3.rotate y⁻¹) *ᵥ ξ‖ ≤ _
    rw [← Matrix.sub_mulVec, S3.rotate_inv, S3.rotate_inv, ← neg_sub', ← Matrix.transpose_sub]
    apply (VPrice.act ..).trans
    rw [norm_neg, Matrix.norm_transpose, ← dist_eq_norm, Fintype.card_fin,
      Nat.cast_ofNat, mul_assoc, ← mul_assoc (K:ℝ)]
    gcongr
    exact h.dist_le_mul ..

theorem spin_sub (o x ξ ζ) :
    ‖spin o x ξ - spin o x ζ‖ ≤ 2 * ‖ξ-ζ‖ := by
  have e : spin o x ξ - spin o x ζ = spin o x (ξ-ζ) := by
    cases o <;> simp [spin, Matrix.mulVec_sub]
  rw [e]; apply (norm_le_rad _).trans
  rw [spin_rad]
  exact (rad_le _).trans (by gcongr; rw [Real.sqrt_le_iff]; norm_num)

/-! ## Formula for the scalar factor of the potential -/

open Mosaic

variable [Request] [Design]

section
variable [Moment]

def K : ℕ := ⌈N^(0.002:ℝ)⌉₊

theorem K_pos : 0 < K := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos N_pos _)

instance : NeZero K := ⟨K_pos.ne'⟩

def tintScale (R : ℝ) := max (N^(0.02:ℝ)/R) 1

theorem tintScale_one (R) : 1 ≤ tintScale R := le_max_right ..

abbrev Jar := Cell K
abbrev Tile := Bool × Bool × Sense × Jar × Jar × Jar

namespace Tile
abbrev o (i : Tile) := i.1
abbrev twist (i : Tile) := i.2.1
abbrev sg (i : Tile) := i.2.2.1
abbrev l (i : Tile) := i.2.2.2.1
abbrev r (i : Tile) := i.2.2.2.2.1
abbrev s (i : Tile) := i.2.2.2.2.2
abbrev ξ (i : Tile) := node i.l
abbrev h (i : Tile) := offset i.r i.s

def wall (i : Tile) : Tile := (!i.o, i.twist, i.sg, i.l, i.r, i.s)
def twistMore (i : Tile) : Tile := (i.o, !i.twist, i.sg, i.l, i.r, i.s)
def adj (i : Tile) : Tile := (i.o, i.twist, i.sg, i.l, i.s, i.r)
def cc (i : Tile) : Tile := (i.o, i.twist, -i.sg, Mosaic.flip i.l, i.r, i.s)

theorem wall_inv : Function.Involutive wall := by
  rintro ⟨_|_, _⟩ <;> rfl

theorem twistMore_inv : Function.Involutive twistMore := by
  rintro ⟨_, _|_, _⟩ <;> rfl

theorem adj_inv : Function.Involutive adj := fun _ => rfl

theorem cc_inv : Function.Involutive cc := by
  intro i
  change (i.o, i.twist, - -i.sg, Mosaic.flip (Mosaic.flip i.l), i.r, i.s) = i
  rw [Mosaic.flip_flip, show ∀ s : Sense, - -s = s by decide]

theorem adj_h (i : Tile) : i.adj.h = -i.h := offset_flip ..

theorem cc_ξ (i : Tile) : i.cc.ξ = -i.ξ := node_flip ..

end Tile

theorem card_tile : Fintype.card Tile = 8*K^9 := by
  have : Fintype.card Sense = 2 := by decide
  simp [Tile, Jar, Cell, this]
  ring

def gather (o : Bool) (sg : Sense) (ξ : V 3) : VSym →ₗ[ℂ] ESU → ℂ where
  toFun a z := a sg z.1 (turn o z.2) (spin o z.2 ξ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [BaseAPI] [LocalGeoAPI]

/-- Filtered symbol sample. -/
def wash (R : ℝ) (o : Bool) (sg : Sense) (l : Jar) : VSym →ₗ[ℂ] ESU → ℂ :=
  (Mist.lp (tintScale R)).comp (gather o sg (node l))

/-- Scalar factor for a tile: filtered sample times the phase used
in the interpolation. -/
def tint (R : ℝ) (i : Tile) : VSym →ₗ[ℂ] ESU → ℂ :=
  rotor (-(i.h ⬝ᵥ i.ξ)) • wash R i.o i.sg i.l

theorem tint_formula (R i a) :
    tint R i a = rotor (-(i.h ⬝ᵥ i.ξ)) • Mist.lp (tintScale R) (gather i.o i.sg i.ξ a) := rfl

theorem tint_wash (R i a z) :
    tint R i a z = rotor (-(i.h ⬝ᵥ i.ξ)) * wash R i.o i.sg i.l a z := rfl

theorem tint_twist (R) (i : Tile) : tint R i.twistMore = tint R i := rfl

attribute [irreducible] tint

theorem low_tint (R i a) : Low (20*tintScale R) (tint R i a) := by
  rw [tint_formula]; exact (Mist.low (tintScale_one R) _).smul _

theorem tint_wall (R) (i : Tile) (a : VSym) :
    tint R i.wall a.mirror = tint R i a := by
  have e : gather i.wall.o i.wall.sg i.wall.ξ a.mirror = gather i.o i.sg i.ξ a := by
    funext z
    rcases i with ⟨_|_,j⟩
    · change a _ _ (turn true (turn true z.2))
          (spin true (turn true z.2) (spin true z.2 _)) = _
      rw [turn_turn, spin_spin]; rfl
    · rfl
  rw [tint_formula, tint_formula, e]; rfl

theorem tint_adj {v : PartVeil} (hv : v.Symmetric) (i : Tile) :
    tint v.R i.adj v.sym = star (tint v.R i v.sym) := by
  have e : star (gather i.o i.sg i.ξ v.sym) = gather i.o i.sg i.ξ v.sym :=
    funext fun _ => hv.real ..
  rw [tint_formula, tint_formula, star_smul, ← Mist.lp_conj, e, Tile.adj_h, neg_dotProduct,
    Complex.star_def, conjugate]
  rfl

theorem tint_cc {v : PartVeil} (hv : v.Symmetric) (i : Tile) :
    tint v.R i.cc v.sym = star (tint v.R i v.sym) := by
  have e : star (gather i.o i.sg i.ξ v.sym) = gather i.o (-i.sg) (-i.ξ) v.sym := by
    funext z
    change conj (v.sym _ _ _ _) = v.sym _ _ _ (spin _ _ (-i.ξ))
    rw [hv.real, spin_minus, hv.even]
  rw [tint_formula, tint_formula, star_smul, ← Mist.lp_conj, e, Tile.cc_ξ, dotProduct_neg,
    Complex.star_def, conjugate]
  rfl

/-! Continuity test: any family of scalar readings through these
finitely sampled measurements has joint continuity if continuous
in time at each symbol. -/

theorem joint (R) (T : VSym →ₗ[ℂ] ℝ → ℂ) (hc : ∀ a, Continuous (T a))
    (h : ∀ a b, (∀ i, tint R i a = tint R i b) → T a = T b) :
    Continuous (fun z : VSym × ℝ => T z.1 z.2) := by
  classical
  let addr (i : Tile) (z : ESU) := (i.sg,z.1, turn i.o z.2,spin i.o z.2 i.ξ)
  let S := ⋃ i : Tile, addr i '' Set.range (Mist.sample (tintScale R))
  have s : S.Finite := Set.finite_iUnion (fun i => (Mist.sample _).finite_range.image _)
  let δ (p : Sense × ℝ × S3 × V 3) : VSym :=
    fun a b c d => if (a,b,c,d) = p then 1 else 0
  let ev (p : Sense × ℝ × S3 × V 3) (a : VSym) := a p.1 p.2.1 p.2.2.1 p.2.2.2
  have e (a) : T a = ∑ p ∈ s.toFinset, ev p a • T (δ p) := by
    simp only [← map_smul, ← map_sum]
    apply h
    intro i
    rw [tint_formula, tint_formula]
    apply congrArg (_ • ·)
    apply Mist.lp_congr
    intro z hz
    have hp : addr i z ∈ s.toFinset :=
      s.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ hz⟩)
    change a _ _ _ _ = (∑ p ∈ _, ev p a • δ p) _ _ _ _
    unfold addr at hp
    simp only [δ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, hp, ↓reduceIte]
    rfl
  suffices w : (fun z : VSym × ℝ => T z.1 z.2) =
      fun z => ∑ p ∈ s.toFinset, ev p z.1 • T (δ p) z.2 by
    rw [w]
    refine continuous_finsetSum _ (fun p _ => Continuous.mul ?_
      ((hc (δ p)).comp continuous_snd))
    simp only [ev]
    fun_prop
  ext z
  conv_lhs => rw [e z.1]
  simp

end

section
variable [Scene]

section
open scoped Years.TimePrice

theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨y,e⟩ := std_zero_iff.mp hx
  price [e]

theorem vast : 1 ≺[faint] N := by price [huge.one_strict]

theorem moderate : N ≲[coarse] 1 := by price [huge.same_poly.1]

end

theorem big : Ev (1 < N) :=
  (huge.scale_eq (.of_forall N_pos) vast moderate).1.one_lt

theorem tiny {a : Hy ℝ} (h : ∀ k : ℕ, a ≲[faint] (N^k)⁻¹) : a ≺[coarse] 1 := by
  obtain ⟨g,e,_⟩ := huge.scale_eq (.of_forall N_pos) vast moderate
  change a ≺[Budget.poly 0 m⁻¹] 1
  rw [← e]
  intro hc
  obtain ⟨d,hd,ha⟩ := g.bound_poly_iff.mp hc
  obtain ⟨r,er⟩ := std_zero_iff.mp hd
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have b : Ev (1 ≤ N^k * |a|) := by
    filter_upwards [ha,er,big] with _ h e p
    rw [abs_one,e] at h
    apply h.trans
    rw [← Real.rpow_natCast]
    gcongr
    exact p.le
  have u : a ≲[faint] (N^k*N)⁻¹ := by simpa only [pow_succ] using h (k+1)
  apply vast
  aprice [b,u,big,show Ev (0 < N^k) from .of_forall (pow_pos N_pos k)]

theorem fine : faint ≤ coarse := Budget.subpow_le_poly ..

theorem K_cast : ↑K ≲[faint] N^(0.002:ℝ) := by
  unfold K; aprice [big]

variable [BaseAPI] [LocalGeoAPI] [KernelAPI] [GlideAPI] [RoughAPI] [TimeAPI]
  {v : Hy PartVeil}

theorem tint_price {A : Hy ℝ} (h : Ev (∀ s t x ξ, ‖v.sym s t x ξ‖ ≤ A))
    (i : [UIdx] → Tile) (x : Hy ESU) :
    Dew x (tintScale v.R) A (tint v.R i v.sym) := by
  have u := Mist.lp_bound (.of_forall (tintScale_one v.R))
    (f := gather i.o i.sg i.ξ v.sym)
    (fun _ => Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (h.mono (fun h => h _ _ _ _))) x
  have r : ‖rotor (-(i.h ⬝ᵥ i.ξ))‖ ≲[faint] 1 := by simp only [rot_norm]; exact .rfl
  exact (((Dew.constant r).mul u).mono (by simp only [one_mul]; exact .rfl)).congr
    (.of_forall (tint_formula ..).symm)

/-- The symbol support domain enlarged very slightly. -/
def Nearby [UIdx] (v : PartVeil) (x : ESU) : Prop :=
  ∃ y : ESU, ∃ s ξ, cdist x y ≤ v.R * N^(-0.015:ℝ) ∧ v.sym s y.1 y.2 ξ ≠ 0

theorem tint_faded (hv : PartVeil.Basic v) (i : [UIdx] → Tile) (x : Hy ESU)
    (hx : Ev (¬Nearby v (side i.o x))) (k : ℕ) :
    Dew x (tintScale v.R) ((N^k)⁻¹) (tint v.R i v.sym) := by
  let f : Hy (ESU → ℂ) := gather i.o i.sg i.ξ v.sym
  have b (y : Hy ESU) : ‖f y‖ ≲[faint] N^(0.0001:ℝ) :=
    Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hv.bound.mono fun h => h _ _ _ _)
  have d (y : Hy ESU) (hy : Ev (f y ≠ 0)) :
      N^(0.001:ℝ) ≲[faint] tintScale v.R * cdist x y := by
    have e : Ev (v.R*N^(-0.015:ℝ) < cdist x y) := by
      filter_upwards [hx,hy] with _ hx hy
      by_contra! g
      exact hx ⟨side i.o y, _, _, (side_cdist ..).trans_le g, hy⟩
    unfold tintScale
    aprice [hv.R_pos,big,e]
  have u := Mist.lp_far (.of_forall (tintScale_one v.R)) b d (k+1)
  have r : ‖rotor (-(i.h ⬝ᵥ i.ξ))‖ ≲[faint] 1 := by simp only [rot_norm]; exact .rfl
  refine (((Dew.constant r).mul u).mono ?_).congr (.of_forall (tint_formula ..).symm)
  simp only [pow_succ]
  aprice [big, show Ev (0 < N^k) from .of_forall (pow_pos N_pos k)]

/-! ## Interpolation -/

open RM.Period

theorem at_node (hv : PartVeil.Basic v) (o : Hy Bool) (sg : Hy Sense) (l : [UIdx] → Jar)
    (x : Hy ESU) :
    ‖wash v.R o sg l v.sym x - gather o sg (node l) v.sym x‖ ≲[faint] N^(-0.01:ℝ) := by
  let f : Hy (ESU → ℂ) := gather o sg (node l) v.sym
  apply Budget.Bound.trans (Mist.lp_error (x := x) (f := f)
    (A := N^(0.0001:ℝ)/v.R) (.of_forall (tintScale_one v.R)) _)
  · unfold tintScale
    aprice [hv.R_pos, big]
  intro y
  let J : Hy ℝ := ‖spin o y.2 (node l) - spin o x.2 (node l)‖
  have e : Ev (‖f y - f x‖ ≤
      N^(0.0001:ℝ)*((arc y.1 x.1 + dist y.2 x.2)/v.R + J)) := by
    filter_upwards [hv.lip,hv.periodic] with _ h hp
    obtain ⟨n,e⟩ := exists_fold (y.1-x.1)
    have per : Function.Periodic (v.sym sg) len := hp _
    specialize h sg (y.1+n • len) (turn o y.2) (spin o y.2 (node l)) x.1
      (turn o x.2) (spin o x.2 (node l))
    rw [per.zsmul n y.1, add_sub_right_comm, ← e, turn_dist] at h
    exact h
  apply (Budget.Bound.of_le (.of_forall (norm_nonneg _)) e).trans
  obtain ⟨C,hC⟩ := spin_lip
  have d : J ≲[faint] dist y.2 x.2 :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (hC o y.2 x.2 (node l)))).trans (by
      have u := Budget.Bound.of_le (b := faint) (.of_forall (norm_nonneg _))
        (.of_forall (node_norm l))
      aprice [u])
  have m : Ev (max (arc y.1 x.1) (dist y.2 x.2) = cdist x y) :=
    .of_forall (cdist_comm ..)
  aprice [hv.R_pos, hv.R_le, m, d,
    show Ev (0 ≤ arc y.1 x.1) from .of_forall (arc_nonneg ..),
    show Ev (0 ≤ dist y.2 x.2) from .of_forall dist_nonneg]

theorem mass_error (hv : PartVeil.Basic v) (o : Hy Bool) (sg : Hy Sense)
    (x : Hy ESU) (ζ : Hy (V 3)) (hz : Ev (‖ζ‖ ≤ 64)) :
    Ev (‖(∑ l : Jar, mass ζ l * wash v.R o sg l v.sym x) - gather o sg ζ v.sym x‖ ≤
      N^(-0.0008:ℝ)) := by
  have node_good : Ev (∀ l : Jar, ‖wash v.R o sg l v.sym x - gather o sg (node l) v.sym x‖ ≤
      N^(-0.002:ℝ)) := by
    refine ev_forall'.mpr (fun l => ?_)
    aprice [at_node hv o sg l x, big, vast]
  have budget : Ev (N^(-0.002:ℝ) + (3072/√K) * (N^(0.0001:ℝ) * 2) ≤ N^(-0.0008:ℝ)) := by
    unfold K; aprice [vast,big]
  filter_upwards [node_good,hz,hv.lip,budget] with _ e hz lip b
  let a := gather o sg ζ v.sym x
  have one (l : Jar) :
      ‖wash v.R o sg l v.sym x - a‖ ≤
        N^(-0.002:ℝ) + ‖node l - ζ‖ * (N^(0.0001:ℝ) * 2) := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (gather o sg (node l) v.sym x) _).trans
    refine add_le_add (e _) ((lip ..).trans ?_)
    rw [dist_self,sub_self,abs_zero,add_zero,zero_div,zero_add,mul_comm _ (_ * 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (spin_sub ..)
      (Real.rpow_nonneg N_pos.le _)

  have p := Real.rpow_nonneg N_pos.le (0.0001:ℝ)
  have A : a = ∑ l : Jar, (mass ζ l:ℂ)*a := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, mass_sum _ K_pos, Complex.ofReal_one, one_mul]
  change ‖_ - a‖ ≤ _
  rw [A, ← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  simp only [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg ..)]
  apply (Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (one l)
      (mass_nonneg ζ l))).trans
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
    mass_sum _ K_pos, one_mul]
  rw [mul_assoc]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mean_cost hz K_pos)
    (by positivity))).trans b

end

section

variable [Moment] [BaseAPI] [LocalGeoAPI]

/-- Sum of tile weights includes the averaging over twist and orientation,
but not the final inverse-length factor. -/
def coat : ℂ := (4:ℂ)⁻¹ * (K^6:ℂ)⁻¹

/-- The scalar action expected from a single tile, at
normalized frequency ζ and input sign sg. -/
def markTile (v : PartVeil) (i : Tile) (x : ESU) (ζ : V 3) (sg : Sense) : ℂ :=
  if i.sg = sg then
    tint v.R i v.sym (side i.o x) *
      rotor (i.h ⬝ᵥ spin i.o x.2 ζ) *
      (shelf (rad ζ) : ℂ)^2
  else 0

def dose (v : PartVeil) (o : Bool) (x : ESU) (ζ : V 3) (sg : Sense) : ℂ :=
  (∑ l, mass (spin o x.2 ζ) l * wash v.R o sg l v.sym (side o x)) *
    (shelf (rad ζ) : ℂ)^2

theorem dose_expansion (v o j x ζ sg) :
    dose v o x ζ sg = (K^6:ℂ)⁻¹ * ∑ t : Sense × Jar × Jar × Jar,
      markTile v (o,j,t) x ζ sg := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem sg (Finset.mem_univ _)]
  · rw [dose, Finset.sum_mul, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mosaic,Fintype.sum_prod_type]
    rw [mul_assoc _ _ (wash _ _ _ _ _ _), mul_assoc]
    apply congrArg _
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [markTile, ite_eq_left rfl, tint_wash]
    rw [mul_right_comm (rotor _) (rotor _)]
  · intro b _ h
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right h

theorem dose_coat (v x ζ sg) :
    coat * ∑ i : Tile, markTile v i x ζ sg =
      (dose v false x ζ sg + dose v true x ζ sg)/2 := by
  have h o :
      (K^6:ℂ)⁻¹ * ∑ t, markTile v (o,t) x ζ sg = ∑ _ : Bool, dose v o x ζ sg := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => (dose_expansion _ _ j _ _ _).symm)
  rw [coat, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum (a := (K^6:ℂ)⁻¹)]
  simp only [h,Fintype.sum_bool]
  ring

end

omit [Request] [Design] in
theorem shelf_small (x) : shelf x ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

omit [Request] [Design] in
theorem shelf_band (ζ : V 3) (h : ‖ζ‖ ∈ Set.Icc (1/8) 8) : shelf (rad ζ) = 1 := by
  apply shelf_eq ((by norm_num : (3:ℝ)/32 ≤ 1/8).trans (h.1.trans (norm_le_rad _)))
  refine (rad_le ζ).trans ((mul_le_mul_of_nonneg_left h.2 (by positivity)).trans ?_)
  rw [← le_div_iff₀ (by norm_num : (0:ℝ)<8), Real.sqrt_le_iff]; norm_num

variable [Scene]

theorem coat_cost :
    ‖coat‖ * Fintype.card Tile ≲[faint] N^(0.006:ℝ) := by
  simp only [coat, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, card_tile, Nat.cast_mul,
    Nat.cast_pow]
  aprice [K_cast, show Ev (0 < (K:ℝ)) from .of_forall (Nat.cast_pos.mpr K_pos), big]

variable [BaseAPI] [LocalGeoAPI] [KernelAPI] [GlideAPI] [RoughAPI] [TimeAPI]
  {v : Hy PartVeil}

theorem dose_fit (hv : PartVeil.Basic v) (o : Hy Bool) (sg : Hy Sense)
    (x : Hy ESU) (ζ : Hy (V 3)) :
    Ev (‖dose v o x ζ sg - v.sym sg x.1 x.2 ζ‖ ≤ N^(-0.0008:ℝ)) := by
  have h := hv.band
  by_cases e : Ev (shelf (rad ζ) = 0)
  · filter_upwards [e,h] with _ e h
    have z : v.sym sg x.1 x.2 ζ = 0 := by
      by_contra g
      rw [shelf_band _ (h _ _ _ _ g)] at e
      exact one_ne_zero e
    rw [dose, e, z, Complex.ofReal_zero, sq, zero_mul, mul_zero, sub_zero, norm_zero]
    exact Real.rpow_nonneg N_pos.le _
  have n : Ev (‖spin o x.2 ζ‖ ≤ 64) := by
    filter_upwards [ev_not.mpr e] with _ e
    apply (norm_le_rad _).trans
    rw [spin_rad]; exact (shelf_supp e).2.trans (by norm_num)
  filter_upwards [h, mass_error hv o sg (side o x) _ n] with _ h b
  let a := v.sym sg x.1 x.2 ζ
  have e' : gather o sg (spin o x.2 ζ) v.sym (side o x) = a := by
    change v.sym _ _ (turn _ (turn _ _)) (spin o (turn _ _) _) = _
    rw [turn_turn, spin_spin]
    rfl
  rw [e'] at b
  have f : a = a * (shelf (rad ζ) : ℂ)^2 := by
    by_cases g : a = 0
    · rw [g,zero_mul]
    · rw [shelf_band _ (h _ _ _ _ g), Complex.ofReal_one, one_pow, mul_one]
  change ‖_ - a‖ ≤ _
  rw [f, dose, ← sub_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (shelf_small _).1]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (shelf_small _).1 (shelf_small _).2)).trans b

theorem coat_fit (hv : PartVeil.Basic v) :
    Ev (∀ x ζ sg, ‖coat * ∑ i : Tile, markTile v i x ζ sg - v.sym sg x.1 x.2 ζ‖ ≤
      N^(-0.0008:ℝ)) := by
  refine ev_forall.mpr (fun x => ev_forall.mpr (fun ζ => ev_forall.mpr (fun sg => ?_)))
  filter_upwards [dose_fit hv false sg x ζ, dose_fit hv true sg x ζ] with _ a b
  rw [dose_coat, show ∀ r s t : ℂ, (r+s)/2 - t = ((r-t)+(s-t))/2 by intros; ring,
    norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ)<2),
    mul_two]
  exact (norm_add_le ..).trans (add_le_add a b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Printing
