module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyWindows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.GalaxyWindowScalar
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Window multiplication operators; temporal kernels

For ADS Y setup. Proves the common properties of the various windows,
their unions, narrow-band support for the bandlimited versions,
and uniform estimates. Also proves temporal kernel estimates.
Scalar estimates are from WindowScalar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

section
namespace WindowOps

open MeasureTheory Filter Micro Ultra
open scoped ContDiff

/-! ## Multipliers from smooth time windows -/

lemma natSmooth (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by
  rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

lemma coeff [RoughAPI] [HPeriod] {f : Hy (ℝ → ℝ)}
    (hp : ∀ [UIdx], Function.Periodic f Period.len)
    (hc : ∀ [UIdx], ContDiff ℝ ∞ f)
    (he : ∀ k, ∃ C, ∀ [UIdx] (t : ℝ), |iteratedDeriv k f t| ≤ C) (b : Budget) :
    Coeff b 1 (fun x => (f x.1 : ℂ)) := by
  apply Coeff.of_time (f := fun t => (f t : ℂ))
  · exact .of_forall (fun t => congrArg _ (hp t))
  intro t
  apply AllJetAt.map Complex.ofRealCLM
  choose C hC using he
  intro k
  let s := Finset.Iic k
  have p : s.Nonempty := ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  apply JetAt.of_bound (.const (s.sup' p C))
  apply Ev.of_forall
  refine ⟨(hc.of_le (natSmooth k)).contDiffAt, jnorm_le_iff.mpr (fun j hj => ?_)⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact (hC j t).trans (Finset.le_sup' C (Finset.mem_Iic.mpr hj))

/-- Sobolev action on a single cylinder also follows by taking
a constant family of periods. -/
lemma maps [RoughAPI] [p : Period] {I} [Fintype I] {f X}
    (h : Shutter f X) (s : ℝ) :
    MMaps (full s) (full s) (X I) ∧ MMaps (temp s) (temp s) (X I) := by
  let : HPeriod := ⟨p⟩
  have est (k) : ∃ C, ∀ t, |iteratedDeriv k f t| ≤ C := by
    have per : Function.Periodic (iteratedDeriv k f) Period.len :=
      congrFun (by rw [← iteratedDeriv_comp_add_const, funext h.periodic])
    have cp : IsCompact (Set.Icc (-(Period.len/2)) (Period.len/2)) := isCompact_Icc
    obtain ⟨C,hC⟩ := cp.exists_bound_of_continuousOn
      (h.smooth.continuous_iteratedDeriv k (natSmooth k)).continuousOn
    refine ⟨C, fun t => ?_⟩
    rw [← periodic_fold per t, ← Real.norm_eq_abs]
    exact hC _ (abs_le.mp (fold_bound t))
  have c := coeff h.periodic h.smooth
    (fun k => (est k).imp (fun _ e => e)) Budget.base
  have g : Smooth Budget.base 1 0 (X I) := by rw [h.eq_scalar]; exact c.smooth_scalarOp
  obtain ⟨_,a,b⟩ := ((g.shift.bound s).maps.and ((g.tt le_rfl).shift.bound s).maps).exists_point
  rw [add_zero] at a b
  exact ⟨a,b⟩

section
variable [Period] {I J : Type}
variable {f g : ℝ → ℝ} {X Y : ∀ I, COp I I}

lemma per (h : Shutter f X) : Per (fun x => (f x.1 : ℂ)) :=
  fun x => congrArg _ (h.periodic x.1)

lemma bound (h : Shutter f X) (t) : ‖(f t : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h.bound _

lemma mem (h : Shutter f X) {p} : MemLp (fun x => (f x.1 : ℂ)) p cylVol :=
  .of_bound (Complex.continuous_ofReal.comp
      (h.smooth.continuous.comp continuous_fst)).aestronglyMeasurable
    1 (.of_forall (fun x => bound h x.1))

lemma dag (h : Shutter f X) : (X I)† = X I := by
  rw [h.eq_scalar, dag_scalarOp]
  simp only [Complex.conj_ofReal]

variable [BaseAPI] [Fintype I]

lemma mbd (h : Shutter f X) : MBd 1 1 (X I) 1 := by
  rw [h.eq_scalar]
  exact mbd_scalarOp (mem (p := 2) h).aestronglyMeasurable (.of_forall fun x => bound h x.1)

lemma product (h : Shutter f X) (j : Shutter g Y) :
    X I ⊚ Y I = scalarOp (fun x => (f x.1 : ℂ) * g x.1) := by
  rw [h.eq_scalar, j.eq_scalar]
  exact scalarOp_mul_scalarOp (mem h) (mem j)

lemma component (h : Shutter f X) (k l) :
    fiberBlock k l (X I) = tmean (fun t => (f t : ℂ)) (k-l) • 1 := by
  rw [h.eq_scalar]
  apply fiberBlock_scalarOp_time (f := fun t => (f t : ℂ))
  rw [← memLp_one_iff_integrable]
  exact .of_bound (Complex.continuous_ofReal.comp h.smooth.continuous).aestronglyMeasurable
    1 (.of_forall (bound h))

lemma spatial (h : Shutter f X) [Fintype J] (T : SOp I J) :
    fiberOp (fun _ => T) ⊚ X I = X J ⊚ fiberOp (fun _ => T) := by
  apply fiberBlock_ext
  intro k l
  have a : T.CompOK (fiberBlock k l (X I)) := by
    rw [component h]
    exact .of_colFin (.smul .one _)
  have b : (fiberBlock k l (X J)).CompOK T := by
    rw [component h]
    exact .of_rowFin (.smul .one _)
  rw [fiberBlock_fiberOp_mul (T := fun _ => T) a, fiberBlock_mul_fiberOp (S := fun _ => T) b,
    component h, component h, MatOp.mul_smul, MatOp.smul_mul,
    MatOp.one_mul, MatOp.mul_one]

end

/-! ## Narrow band -/

def point {I : Type} (q : S3.Freq × I) : ℤ ↪ CIdx × I where
  toFun k := ((k,q.1),q.2)
  inj' := fun _ _ h => congrArg (fun p => p.1.1) h

section
variable [Period]

def closeFreq (k : ℤ) : Finset ℤ :=
  Finset.Icc ⌈(k:ℝ) - 1e-7 * Period.rad⌉ ⌊(k:ℝ) + 1e-7 * Period.rad⌋

lemma close_iff {k l} : l ∈ closeFreq k ↔ |tau k - tau l| ≤ 1e-7 := by
  rw [closeFreq, Finset.mem_Icc, Int.ceil_le, Int.le_floor, tau, tau, ← sub_div,
    abs_div, abs_of_pos Period.rad_pos, div_le_iff₀ Period.rad_pos, abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

variable {f : ℝ → ℝ} {X : ∀ I, COp I I}
variable {I : Type} [Fintype I]

lemma near (h : NarrowShutter f X) (q : S3.Freq × I) (k) {p}
    (hp : (X I).get (point q k) p ≠ 0) : p ∈ (closeFreq k).map (point q) := by
  obtain ⟨a,b,c⟩ := h.band hp
  exact Finset.mem_map.mpr ⟨p.1.1, close_iff.mpr a, Prod.ext (Prod.ext rfl b) c⟩

lemma rowFin (h : NarrowShutter f X) : (X I).RowFin := by
  apply MatOp.RowFin.of_row
  rintro ⟨⟨k,q⟩,i⟩
  exact ((closeFreq k).map (point (q,i))).finite_toSet.subset
    (fun _ hp => near h (q,i) k hp)

lemma colFin (h : NarrowShutter f X) : (X I).ColFin := by
  rw [← dag h.toShutter]
  exact rowFin h

variable [BaseAPI]

def tap (f : ℝ → ℝ) (k l : ℤ) := tmean (fun t => (f t : ℂ)) (k-l)

/-- Exact finite application formula; no summability hypothesis on `x`. -/
lemma formula (h : NarrowShutter f X) (x : CField I) (k : ℤ) (q : S3.Freq × I) :
    X I x (point q k) = ∑ l ∈ closeFreq k, tap f k l * x (point q l) := by
  have hx : (X I).AppOK x := .of_rowFin (rowFin h)
  rw [← (hx.hasSum _).tsum_eq, tsum_eq_sum (s := (closeFreq k).map (point q)), Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro l _
    have e : (X I).get (point q k) (point q l) = tap f k l := by
      rw [show (X I).get _ _ = (fiberBlock k l (X I)).get q q by rw [fiberBlock_get]; rfl,
        component h.toShutter, MatOp.smul_get, MatOp.one_get, unit_self, smul_eq_mul, mul_one]
      rfl
    exact congrArg (· * _) e
  intro p hp
  have z : (X I).get (point q k) p = 0 := Classical.byContradiction (fun a => hp (near h q k a))
  rw [z, zero_mul]

end

public theorem makeShutters [BaseAPI] [RoughAPI] : StarFacts.Shutters where
  per := per
  memLp h := mem h
  dag h := dag h
  mbd h := mbd h
  barMat_eq h := by
    intro I _
    rw [h.eq_scalar, barMat_scalarOp]
    simp only [Complex.conj_ofReal]
  spatial h := spatial h
  comm h _ _ j := by
    intro I _
    rw [product h j, product j h]
    exact congrArg _ (funext (fun x => mul_comm _ _))
  full_maps h _ _ s := (maps h s).1
  temp_maps h _ _ s := (maps h s).2
  rowFin h := rowFin h
  colFin h := colFin h
  ap_band h := by
    rintro I _ x ⟨⟨k,q⟩,i⟩ hx
    have nz := fun e => hx ((formula h x k (q,i)).trans e)
    obtain ⟨l,hl,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    exact ⟨l, close_iff.mp hl, right_ne_zero_of_mul a⟩
  fiber := by
    intro _ f _ h k
    refine ⟨closeFreq k, tap f k, fun _ hl => close_iff.mp hl, ?_⟩
    intro I _ x
    funext q
    simp only [fiber_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact formula h x k q

/-! ## The partitions -/

open WindowScalar

section
variable [Period] {I : Type}

lemma film_band [BaseAPI] (i) {q p : CIdx × I} (h : (film i).get q p ≠ 0) :
    |tau q.1.1 - tau p.1.1| ≤ 1e-8 ∧ q.1.2 = p.1.2 ∧ q.2 = p.2 := by
  classical
  obtain ⟨s,a,hs,e⟩ := film_expansion i
  have e' : (fun x : ESU => (filmFn i x.1 : ℂ)) =
      ∑ k ∈ s, a k • (fun x => tchar k x.1) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
  rw [film, e', map_sum, MatOp.sum_get] at h
  obtain ⟨k,hk,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, MatOp.smul_get, scalarOp_tchar, MatOp.reindex_get, unit_apply] at h
  split at h
  · subst p
    refine ⟨?_, rfl, rfl⟩
    dsimp only
    rw [tau_sub, sub_sub_cancel]
    exact hs k hk
  · exact (h (smul_zero _)).elim

lemma pane_bound (i t) : |paneFn i t| ≤ 1 := by
  have n (j) : 0 ≤ paneFn j t := sq_nonneg _
  rw [abs_of_nonneg (n i), ← pane_partition t]
  exact Finset.single_le_sum (f := fun j => paneFn j t) (fun j _ => n j) (Finset.mem_univ _)

omit [Period] in
lemma root_bound {x : ℝ} (h : |x^2| ≤ 1) : |x| ≤ 1 := by
  rw [← abs_one (α := ℝ), ← sq_le_sq, one_pow]
  exact (le_abs_self _).trans h

lemma filmN [BaseAPI] (i) : NarrowShutter (filmFn i) (fun _ => film i) where
  periodic := film_periodic i
  smooth := film_smooth i
  bound t := root_bound (pane_bound i t)
  eq_scalar := rfl
  band h := ⟨(film_band i h).1.trans (by norm_num), (film_band i h).2⟩

lemma filmSq [BaseAPI] [Fintype I] (i) :
    film (I := I) i ⊚ film i = pane i := by
  have h := (filmN i).toShutter
  rw [product h h, pane]
  simp only [paneFn, Complex.ofReal_mul, sq]

omit [Period] in
lemma through {A B : COp I I} [BaseAPI] (ha : A.RowFin) {q p}
    (h : (A ⊚ B).get q p ≠ 0) :
    ∃ r, A.get q r ≠ 0 ∧ B.get r p ≠ 0 := by
  have e := (MatOp.AppOK.of_rowFin (u := B.col p) ha).hasSum q
  by_contra! bad
  rw [MatOp.mul_get, ← e.tsum_eq] at h
  apply h
  have z (r) : A.get q r * B.col p r = 0 := by
    by_cases ne : A.get q r = 0
    · rw [ne, zero_mul]
    · rw [MatOp.col_apply, bad r ne, mul_zero]
  simp only [z, tsum_zero]

lemma paneN [BaseAPI] (i) : NarrowShutter (paneFn i) (fun _ => pane i) where
  periodic := pane_periodic i
  smooth := pane_smooth i
  bound := pane_bound i
  eq_scalar := rfl
  band := by
    intro I _ p q h
    rw [← filmSq] at h
    obtain ⟨r,a,b⟩ := through (rowFin (filmN i)) h
    obtain ⟨a₁,a₂,a₃⟩ := film_band i a
    obtain ⟨b₁,b₂,b₃⟩ := film_band i b
    refine ⟨(abs_sub_le _ (tau r.1.1) _).trans ?_, a₂.trans b₂, a₃.trans b₃⟩
    linarith only [a₁,b₁]

lemma tile_zero {i t} (h : 3/4 ≤ arc t (mark i)) : tileFn i t = 0 := by
  rw [tileFn, window_zero h, sq, zero_mul]

lemma tileS [PaneAPI] (i) : Shutter (tileFn i) (fun _ => tile i) where
  periodic t := congrArg (· ^ 2) (window_periodic i t)
  smooth := (window_smooth i).pow _
  bound t := by
    have n (j) : 0 ≤ tileFn j t := sq_nonneg _
    rw [abs_of_nonneg (n i), ← sum_tileFn t]
    exact Finset.single_le_sum (f := fun j => tileFn j t) (fun j _ => n j) (Finset.mem_univ _)
  eq_scalar := rfl

lemma windowS [PaneAPI] (i) : Shutter (window i) (fun _ => windowOp i) where
  periodic := window_periodic i
  smooth := window_smooth i
  bound t := root_bound ((tileS i).bound t)
  eq_scalar := rfl

lemma disjoint [PaneAPI] [BaseAPI] [Fintype I] {i j}
    (h : 3/2 ≤ arc (mark i) (mark j)) : tile (I := I) i ⊚ tile j = 0 := by
  have e : (fun x : ESU => (tileFn i x.1 : ℂ) * tileFn j x.1) = 0 := by
    funext x
    rw [Pi.zero_apply]
    by_cases a : 3/4 ≤ arc x.1 (mark i)
    · rw [tile_zero a, Complex.ofReal_zero, zero_mul]
    · have b : 3/4 ≤ arc x.1 (mark j) := by
        linarith only [arc_triangle (mark i) x.1 (mark j), arc_comm x.1 (mark i), a, h]
      rw [tile_zero b, Complex.ofReal_zero, mul_zero]
  rw [product (tileS i) (tileS j), e, map_zero]

lemma scalar_sum (f : Pane → ℝ → ℝ) (s : Finset Pane) :
    (∑ i ∈ s, scalarOp (I := I) (fun x => f i x.1)) =
      scalarOp (fun x => (↑(∑ i ∈ s, f i x.1) : ℂ)) := by
  rw [← map_sum]
  exact congrArg _ (funext (fun x => by rw [Finset.sum_apply, Complex.ofReal_sum]))

end

public theorem makePartitions [PaneAPI] [BaseAPI] : StarFacts.Partitions where
  window_shutter := windowS
  tile_shutter := tileS
  film_narrow := filmN
  pane_narrow := paneN
  tileFn_nonneg _ _ := sq_nonneg _
  paneFn_nonneg _ _ := sq_nonneg _
  sum_paneFn := pane_partition
  sum_pane := by
    intro _ _
    unfold pane
    rw [scalar_sum paneFn]
    simp only [pane_partition, Complex.ofReal_one]
    exact scalarOp_one
  sum_tile := by
    intro _ _
    unfold tile
    rw [scalar_sum tileFn]
    simp only [sum_tileFn, Complex.ofReal_one]
    exact scalarOp_one
  film_sq := filmSq
  windowOp_sq i := by
    rw [product (windowS i) (windowS i), tile]
    simp only [tileFn, Complex.ofReal_mul, sq]
  filmFn_decay := film_decay
  paneFn_decay := pane_decay
  paneFn_lower := pane_lower
  paneFn_shift := pane_shift
  integral_paneFn := pane_integral
  tileFn_zero := tile_zero
  tile_disjoint := disjoint

/-! ## Unions -/

section
variable [Period]

lemma combine {f : Pane → ℝ → ℝ} {X : Pane → ∀ I, COp I I}
    (h : ∀ i, Shutter (f i) (X i)) (hn : ∀ i t, 0 ≤ f i t)
    (h1 : ∀ t, ∑ i, f i t = 1) (s : Finset Pane) :
    Shutter (fun t => ∑ i ∈ s, f i t) (fun _ => scalarOp (fun x => ↑(∑ i ∈ s, f i x.1))) where
  periodic t := Finset.sum_congr rfl (fun i _ => (h i).periodic t)
  smooth := ContDiff.sum (fun i _ => (h i).smooth)
  bound t := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => hn i t)), ← h1 t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i t)
  eq_scalar := rfl

lemma quiltSum {I} (s) : quilt (I := I) s = ∑ i ∈ s, tile i :=
  (scalar_sum tileFn s).symm

lemma mosaicSum {I} (s) : mosaic (I := I) s = ∑ i ∈ s, pane i :=
  (scalar_sum paneFn s).symm

variable [StarFacts.Partitions]

lemma mosaicN (s) : NarrowShutter (mosaicFn s) (fun _ => mosaic s) where
  toShutter := combine (fun i => (pane_narrow i).toShutter) paneFn_nonneg sum_paneFn s
  band := by
    intro I _ p q h
    rw [mosaicSum, MatOp.sum_get] at h
    obtain ⟨i,_,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (pane_narrow i).band a

end

public theorem makeUnions [PaneAPI] [StarFacts.Partitions] : StarFacts.Unions where
  quilt_shutter := combine tile_shutter tileFn_nonneg sum_tileFn
  quiltFn_nonneg _ _ := Finset.sum_nonneg (fun i _ => tileFn_nonneg i _)
  quiltFn_est := quilt_est
  quiltFn_zero h :=
    Finset.sum_eq_zero (fun i hi => tile_zero ((show (3:ℝ)/4 ≤ 1 by norm_num).trans
      (le_of_not_gt (fun a => h i a hi))))
  quiltFn_one := by
    intro _ _ t h
    rw [quiltFn, ← sum_tileFn t]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
      tile_zero ((show (3:ℝ)/4 ≤ 1 by norm_num).trans (le_of_not_gt (fun a => hi (h i a)))))
  quilt_sum := quiltSum
  quilt_compl s := by
    rw [quiltSum, quiltSum, eq_sub_iff_add_eq, Finset.sum_compl_add_sum, sum_tile]
  mosaic_narrow := mosaicN
  mosaicFn_nonneg _ _ := Finset.sum_nonneg (fun i _ => paneFn_nonneg i _)
  mosaicFn_est := mosaic_est
  mosaic_sum := mosaicSum
  mosaic_compl s := by
    rw [mosaicSum, mosaicSum, eq_sub_iff_add_eq, Finset.sum_compl_add_sum, sum_pane]

public theorem makeWideOps [StarFacts.Unions] : StarFacts.WideOps where
  mem_wideSet i j := by simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and]
  Wide_narrow i := mosaic_narrow (wideSet i)
  WideFn_nonneg i := mosaicFn_nonneg (wideSet i)
  WideFn_est k := by
    obtain ⟨C,h⟩ := mosaicFn_est k
    exact ⟨C, fun i => h (wideSet i)⟩
  Wide_sum i := mosaic_sum (wideSet i)

/-! ## Uniform action -/

lemma transfer [RoughAPI] [HPeriod] {α : [Period] → Type}
    (f : [Period] → α → ℝ → ℝ)
    {X : [Period] → α → ∀ I, COp I I}
    (h : ∀ [Period] i, Shutter (f i) (X i))
    (he : ∀ k, ∃ C, ∀ [Period] i t, |iteratedDeriv k (f i) t| ≤ C)
    (b : Budget) (i : [UIdx] → α) :
    Coeff b 1 (fun x => (f i x.1 : ℂ)) := by
  apply coeff (h i).periodic (h i).smooth _ b
  intro k
  obtain ⟨C,g⟩ := he k
  exact ⟨C, g i⟩

public theorem makeUniform [RoughAPI] [PaneAPI] [StarFacts.Partitions] [StarFacts.Unions] :
    StarFacts.Uniform := by
  have hw [HPeriod] := transfer window window_shutter window_est
  have ht [HPeriod] := transfer tileFn tile_shutter tile_est
  have hf [HPeriod] := transfer filmFn (fun i => (film_narrow i).toShutter)
    (fun k => by simpa only [pow_zero, one_mul] using filmFn_decay 0 k)
  have hp [HPeriod] := transfer paneFn (fun i => (pane_narrow i).toShutter)
    (fun k => by simpa only [pow_zero, one_mul] using paneFn_decay 0 k)
  have hq [HPeriod] := transfer quiltFn quilt_shutter quiltFn_est
  have hm [HPeriod] := transfer mosaicFn (fun s => (mosaic_narrow s).toShutter) mosaicFn_est
  exact {
    coeff_window := hw
    coeff_tileFn := ht
    coeff_filmFn := hf
    coeff_paneFn := hp
    coeff_quiltFn := hq
    coeff_mosaicFn := hm
    coeff_WideFn b i := hm b (wideSet i)
    smooth_windowOp b i := (hw b i).smooth_scalarOp
    smooth_tile b i := (ht b i).smooth_scalarOp
    smooth_film b i := (hf b i).smooth_scalarOp
    smooth_pane b i := (hp b i).smooth_scalarOp
    smooth_quilt b s := (hq b s).smooth_scalarOp
    smooth_mosaic b s := (hm b s).smooth_scalarOp
    smooth_Wide b i := (hm b (wideSet i)).smooth_scalarOp
  }

end WindowOps
end

namespace WindowKernel
open Period WindowScalar
open MeasureTheory Filter
open scoped ComplexConjugate Topology ContDiff

/-! ## Kernel mass

Integrate the inverse quadratic majorant in arc-length, changing
to the centered period interval. -/

variable {r : ℝ}

def density [Period] (r x : ℝ) := r / (1 + r * arc x 0)^2

lemma density_cont [Period] (hr : 0 < r) : Continuous (density r) := by
  apply continuous_const.div
    ((continuous_const.add (continuous_const.mul (continuous_arc _))).pow 2)
  intro x
  have := arc_nonneg x 0
  change (1 + r * arc x 0)^2 ≠ 0
  positivity

section
variable [Period]

lemma half_mass (hr : 0 < r) : (∫ x in 0..len/2, density r x) ≤ 1 := by
  have p := (half_pos len_pos).le
  let F (x : ℝ) := -1 / (1+r*x)
  have c : ContinuousOn F (Set.Icc 0 (len/2)) := by
    refine continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id' _))) ?_
    intro x hx
    have := hx.1
    change 1+r*x ≠ 0
    positivity
  have d (x) (hx : x ∈ Set.Ioo 0 (len/2)) : HasDerivAt F (density r x) x := by
    have hp := hx.1
    rw [density, arc, sub_zero, fold_self (by rw [abs_of_pos hp]; exact hx.2), abs_of_pos hp]
    have ne : 1+r*x ≠ 0 := by positivity
    exact ((hasDerivAt_const x (-1 : ℝ)).div
      (((hasDerivAt_id' x).const_mul r).const_add 1) ne).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p c d
    ((density_cont hr).intervalIntegrable ..)]
  unfold F
  rw [mul_zero, add_zero, div_one]
  have : -1 / (1+r*(len/2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  linarith only [this]

lemma total_mass (hr : 0 < r) (t : ℝ) :
    (∫ s, density r (t-s) ∂timeVol) ≤ 2 := by
  have per : Function.Periodic (density r) len :=
    fun x => congrArg (fun a => r / (1+r*a)^2) (arc_periodic_left 0 x)
  have even (x) : density r (-x) = density r x := by
    simp only [density, arc, sub_zero, abs_fold_neg]
  have eqn : (∫ x in -(len/2)..0, density r x) = ∫ x in 0..len/2, density r x := by
    simpa only [even, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := len/2) (density r)).symm
  have i := (density_cont hr).intervalIntegrable (μ := volume)
  rw [timeVol, ← intervalIntegral.integral_of_le len_pos.le,
    intervalIntegral.integral_comp_sub_left, show t - 0 = t - len + len by ring,
    per.intervalIntegral_add_eq _ (-(len/2)), show -(len/2)+len = len/2 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (i _ 0) (i 0 _), eqn]
  exact (add_le_add (half_mass hr) (half_mass hr)).trans (by norm_num)

end

variable {f : ℝ → ℂ}

def moment [Period] (f : ℝ → ℂ) (n : ℕ) (r t s : ℝ) :=
  (1 + r * arc t s)^n * ‖clipKernel f r (t-s)‖

lemma kernel_cont [Period] [TimeAPI] (hf : HasCompactSupport f) (hr : 1 ≤ r) :
    Continuous (clipKernel f r) := by
  obtain ⟨s,h⟩ := samples hf (one_pos.trans_le hr)
  rw [funext (kernel_finite h)]
  exact (continuous_finsetSum _ (fun k _ =>
    continuous_const.mul (contDiff_tchar k).continuous)).div_const _

lemma int_moment [Period] [TimeAPI] (hf : HasCompactSupport f) (hr : 1 ≤ r) (n t) :
    Integrable (moment f n r t) timeVol := by
  have a : Continuous (arc t) := by rw [funext (arc_comm t)]; exact continuous_arc t
  exact (((continuous_const.add (continuous_const.mul a)).pow _).mul
    ((kernel_cont hf hr).comp (continuous_const.sub continuous_id')).norm).integrableOn_Ioc

lemma mass [TimeAPI] (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ [Period] {r : ℝ}, 1 ≤ r → ∀ t,
      (∫ s, moment f n r t s ∂timeVol) ≤ C := by
  obtain ⟨A,h⟩ := decay hc hf (2+n)
  refine ⟨|A| * 2, by positivity, ?_⟩
  intro _ r hr t
  have p := one_pos.trans_le hr
  have c : Continuous (fun s => |A| * density r (t-s)) :=
    continuous_const.mul ((density_cont p).comp (continuous_const.sub continuous_id'))
  have i : Integrable (fun s => |A| * density r (t-s)) timeVol := c.integrableOn_Ioc
  apply le_trans (integral_mono (int_moment hf hr n t) i _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (total_mass p t) (abs_nonneg _)
  · intro s
    have a := arc_nonneg (t-s) 0
    have e : arc t s = arc (t-s) 0 := by rw [arc, arc, sub_zero]
    change moment f n r t s ≤ |A| * density r (t-s)
    rw [density, ← mul_div_assoc, le_div_iff₀' (by positivity), moment,
      e, ← mul_assoc, ← pow_add]
    exact (h hr _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) p.le)

/-! ## Convolution

Convolution represents `clipTime` on L². Work a mode at a time:
extract a temporal fiber (`CRep.fiber_rep`), then reinsert it.
The resulting finite Fourier series agrees a.e. with convolution. -/

open Micro

section
variable [Period] {I : Type}

lemma insert_mode [BaseAPI] [TimeAPI] [Fintype I] {v : SField I} {g} (h : SRep v g) (k) :
    CRep (inject k v) (fun x => tmode k x.1 • g x.2) := by
  apply CRep.of_slice
  · exact fits_inject.mpr h.fits
  · intro x
    change tmode k (x.1 + len) • g x.2 = tmode k x.1 • g x.2
    rw [periodic_tmode k x.1]
  · have hw : MemLp (fun x => tmode k x.1) ⊤ cylVol := by
      apply MemLp.of_bound ((contDiff_tmode k).continuous.comp
        continuous_fst).aestronglyMeasurable (1 / ‖(Real.sqrt len : ℂ)‖)
      exact .of_forall fun x => by change ‖tmode k x.1‖ ≤ _; rw [tmode, norm_div, norm_tchar]
    have hg : MemLp (fun x => g x.2) 2 cylVol := h.memLp.comp_snd timeVol
    exact hw.smul hg
  · apply Eventually.of_forall
    intro t
    rw [atTime_inject]
    exact h.smul _

variable {S : Finset ℤ} {u : CField I}

lemma clip_sum (hs : ∀ k ∉ S, f (tau k / r) = 0) :
    clipTime f r u = ∑ k ∈ S, f (tau k / r) • inject k (fiber k u) := by
  funext p
  simp only [clipTime, MatOp.diag_ap, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, inject_apply, mul_ite, mul_zero, Finset.sum_ite_eq]
  split
  · rw [fiber_apply]
  next h => rw [hs _ h, zero_mul]

lemma kernel_proj (hs : ∀ k ∉ S, f (tau k / r) = 0) (t s) :
    clipKernel f r (t-s) =
      ∑ k ∈ S, f (tau k / r) * (tmode k t * tmode (-k) s) := by
  have sq : (Real.sqrt len : ℂ)^2 = len := by exact_mod_cast Real.sq_sqrt len_pos.le
  rw [kernel_finite hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [sub_eq_add_neg, tchar_add, tchar_neg, tmode, tmode,
    div_mul_div_comm, ← pow_two, sq, ← mul_div_assoc]

lemma period (x) : clipKernel f r (x + len) = clipKernel f r x := by
  simp only [clipKernel, tchar_add, tchar_len, mul_one]

variable [Fintype I]

lemma convolution [TimeAPI] (hs : ∀ k ∉ S, f (tau k / r) = 0)
    (g : ℝ → Arr I) (hg : Integrable g timeVol) (t : ℝ) :
    (∫ s, clipKernel f r (t-s) • g s ∂timeVol) =
      ∑ k ∈ S, f (tau k / r) • tmode k t • (fun i => tcoeff (fun s => g s i) k) := by
  have h (k) : Integrable (fun s => tmode (-k) s • g s) timeVol := by
    apply hg.bdd_smul (1 / ‖(Real.sqrt len : ℂ)‖)
      (contDiff_tmode _).continuous.aestronglyMeasurable
    exact .of_forall fun x => by rw [tmode, norm_div, norm_tchar]
  have e (k) : (∫ s, tmode (-k) s • g s ∂timeVol) = fun i => tcoeff (fun s => g s i) k := by
    funext i
    rw [eval_integral (h k).eval, tcoeff_apply (hg.eval i)]
    simp only [Pi.smul_apply, smul_eq_mul, conj_tmode]
  simp only [kernel_proj hs, Finset.sum_smul, mul_smul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_smul, integral_smul, e]
  · exact fun k _ => ((h k).smul (tmode k t)).smul (f (tau k / r))

lemma rep_sum [BaseAPI] {v : ℤ → CField I} {g : ℤ → ESU → Arr I}
    (h : ∀ k, CRep (v k) (g k)) :
    CRep (∑ k ∈ S, v k) (∑ k ∈ S, g k) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact CRep.zero
  | @insert k S hn ih => rw [Finset.sum_insert hn, Finset.sum_insert hn]; exact (h k).add ih

variable [BaseAPI] [TimeAPI] {g : ESU → Arr I}

lemma rep (hf : HasCompactSupport f) (hr : 1 ≤ r) (hg : CRep u g) :
    CRep (clipTime f r u)
      (fun p => ∫ s, clipKernel f r (p.1-s) • g (s,p.2) ∂timeVol) := by
  obtain ⟨S,hs⟩ := samples hf (one_pos.trans_le hr)
  rw [clip_sum hs]
  apply (rep_sum (fun k => (insert_mode (hg.fiber_rep k) k).smul _)).congr
  · intro p
    simp only [ESU.shift, add_sub_right_comm p.1 len, period]
  · have i : Integrable g (timeVol.prod area3) := hg.memLp.integrable (by norm_num)
    change _ =ᵐ[timeVol.prod area3] _
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae i.prod_left_ae] with p hi
    simpa only [Finset.sum_apply, Pi.smul_apply] using (convolution hs _ hi p.1).symm

end

/-! ## Localized L∞ bound -/

lemma envelope [Period] {t v s A B x : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ)
    (hv : arc v t < 3/2)
    (ha : arc s t ≤ 2 → x ≤ A) (hb : x ≤ B) :
    x ≤ (A + B/r^n) * 2^n * (1 + r * arc v s)^n := by
  rw [mul_assoc, ← mul_pow]
  let y := 2 * (1 + r * arc v s)
  have y1 : 1 ≤ y := by
    unfold y
    linarith only [mul_nonneg hr.le (arc_nonneg v s)]
  by_cases near : arc s t ≤ 2
  · apply (ha near).trans
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ B/r^n)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ y1))
  · have far : 1/2 ≤ arc v s := by
      linarith only [near,hv,arc_triangle s v t,arc_comm v s]
    have hy : r ≤ y := by
      unfold y
      linarith only [mul_le_mul_of_nonneg_left far hr.le]
    calc
      x ≤ B := hb
      _ = (B/r^n) * r^n := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ (A + B/r^n) * y^n :=
        mul_le_mul (le_add_of_nonneg_left hA) (pow_le_pow_left₀ hr.le hy _)
          (by positivity) (by positivity)

public theorem makeKernel [TimeAPI] [BaseAPI] : StarFacts.Kernel where
  clipKernel_decay := decay
  clipKernel_mass hc hf n := by
    obtain ⟨C,-,h⟩ := mass hc hf n
    exact ⟨C,h⟩
  clipTime_rep hf _ hr := rep hf hr
  clipTime_bound := by
    intro f hc hf n
    obtain ⟨C,hC,hm⟩ := mass hc hf n
    refine ⟨C * 2^n, ?_⟩
    intro _ r hr I _ u g hg t A B hA hB ha hb p hp
    have rp := one_pos.trans_le hr
    have ho : IsOpen {y : ESU | arc y.1 t < 3/2} :=
      isOpen_lt ((continuous_arc _).comp continuous_fst) continuous_const
    refine (rep hf hr hg).toFn_bound ho ?_ (hp.trans_lt (by norm_num))
    have slices : ∀ᵐ q ∂area3, ∀ᵐ s ∂timeVol,
        (arc s t ≤ 2 → ‖g (s,q)‖ ≤ A) ∧ ‖g (s,q)‖ ≤ B :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ha.and hb))
    change ∀ᵐ y ∂(volume.prod area3), _
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae slices] with y hy
    intro hv
    let W := (A+B/r^n) * 2^n
    apply le_trans (norm_integral_le_of_norm_le ((int_moment hf hr n y.1).const_mul W) _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hm hr y.1) (show 0 ≤ W by unfold W; positivity)).trans_eq
        (by unfold W; ring)
    · filter_upwards [hy] with s hs
      rw [norm_smul, mul_comm, moment, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (envelope rp hA hB n hv hs.1 hs.2) (norm_nonneg _)

end WindowKernel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
