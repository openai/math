module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak path calculus on weighted spaces

Weak continuity and derivatives here are simply coordinatewise, but bounds
in weighted spaces allow testing against the full dual, and product
differentiation for pairings and operators.

* `BallOn`, `FitsOn`: fixed weight bound on a trajectory (no continuity).
* `wpg`: path gauge for fixed weight (includes continuity).
* `BdOn`, `MapsOn`: uniform bounds on operators.
* `PathDerivOn.pair`, `EntryDerivOn.apply`.
* `WPOn`: IVP property on every compact interval in a time set.
* `WPOn.duhamel`, `WPOn.upgrade`, `WPOn.upgrade_fin`.
* `LocalSol`, `LocalFlow`, `IsKernel`: evolution respecting constraints,
  e.g. vanishing on a region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology

variable {I J K : Type}

/-! ## Fixed-weight estimates -/

abbrev fixedQ (w : Wt I) : ℝ → Gauge (Arr I) := fun _ => wg w
abbrev wpg (T : Set ℝ) (w : Wt I) := pg T (fixedQ w)

def BallOn (T : Set ℝ) (w : Wt I) (y : Traj I) (r : ℝ) : Prop :=
  ∀ t ∈ T, Ball w (y t) r

def FitsOn (T : Set ℝ) (w : Wt I) (y : Traj I) : Prop :=
  ∃ r, BallOn T w y r

def BdOn (T : Set ℝ) (w : Wt I) (v : Wt J) (A : ℝ → Op I J) (C : ℝ) : Prop :=
  ∀ t ∈ T, Bd w v (A t) C

def MapsOn (T : Set ℝ) (w : Wt I) (v : Wt J) (A : ℝ → Op I J) : Prop :=
  ∃ C, BdOn T w v A C

theorem wpg_valid (T : Set ℝ) (w : Wt I) : (wpg T w).Valid :=
  pg_valid (fun _ _ => wg_valid w)

variable {S T : Set ℝ} {w w' : Wt I} {v v' : Wt J} {u : Wt K} {r r' C D : ℝ}
variable {y z y' z' : Traj I} {A A' : ℝ → Op I J} {B B' : ℝ → Op J K}

namespace BallOn

theorem fitsOn (h : BallOn T w y r) : FitsOn T w y := ⟨_, h⟩

theorem restrict (h : BallOn T w y r) (hs : S ⊆ T) : BallOn S w y r :=
  fun _ ht => h _ (hs ht)

theorem mono (h : BallOn T w y r) (hr : r ≤ r') : BallOn T w y r' :=
  fun _ ht => (h _ ht).mono hr

theorem wmono (h : BallOn T w y r) (hw : w' ≤ w) : BallOn T w' y r :=
  fun _ ht => (h _ ht).wmono hw

theorem zero : BallOn T w 0 0 := fun _ _ => .zero

theorem add (h : BallOn T w y r) (g : BallOn T w z r') : BallOn T w (y+z) (r+r') :=
  fun _ ht => (h _ ht).add (g _ ht)

theorem neg (h : BallOn T w y r) : BallOn T w (-y) r := fun _ ht => (h _ ht).neg

theorem sub (h : BallOn T w y r) (g : BallOn T w z r') : BallOn T w (y-z) (r+r') :=
  fun _ ht => (h _ ht).sub (g _ ht)

end BallOn

namespace FitsOn

theorem pos_bound (h : FitsOn T w y) : ∃ r, 0 < r ∧ BallOn T w y r :=
  let ⟨r, hr⟩ := h
  ⟨max 1 r, zero_lt_one.trans_le (le_max_left ..), hr.mono (le_max_right ..)⟩

theorem fits (h : FitsOn T w y) {t} (ht : t ∈ T) : Fits w (y t) :=
  let ⟨_, hy⟩ := h; (hy _ ht).fits

theorem restrict (h : FitsOn T w y) (hs : S ⊆ T) : FitsOn S w y :=
  let ⟨_, hy⟩ := h; (hy.restrict hs).fitsOn

theorem wmono (h : FitsOn T w y) (hw : w' ≤ w) : FitsOn T w' y :=
  let ⟨_, hy⟩ := h; (hy.wmono hw).fitsOn

theorem const {x} (h : Fits w x) : FitsOn T w (fun _ => x) :=
  let ⟨_, hx⟩ := h; ⟨_, fun _ _ => hx⟩

theorem zero : FitsOn T w 0 := BallOn.zero.fitsOn

theorem add (h : FitsOn T w y) (g : FitsOn T w z) : FitsOn T w (y+z) :=
  let ⟨_, hy⟩ := h; let ⟨_, hz⟩ := g; (hy.add hz).fitsOn

theorem neg (h : FitsOn T w y) : FitsOn T w (-y) :=
  let ⟨_, hy⟩ := h; hy.neg.fitsOn

theorem sub (h : FitsOn T w y) (g : FitsOn T w z) : FitsOn T w (y-z) :=
  let ⟨_, hy⟩ := h; let ⟨_, hz⟩ := g; (hy.sub hz).fitsOn

theorem wpg_mem (h : FitsOn T w y) (hc : ContinuousOn y T) : (wpg T w).mem y :=
  let ⟨_, hr, hy⟩ := h.pos_bound; ⟨_, hr.le, hc, hy⟩

end FitsOn

theorem PathBall.ballOn (h : PathBall T (fixedQ w) y r) : BallOn T w y r :=
  h.bound

theorem wpg_fitsOn (h : (wpg T w).mem y) : FitsOn T w y :=
  let ⟨_, hy⟩ := h; hy.ballOn.fitsOn

theorem wpg_mem_iff : (wpg T w).mem y ↔ FitsOn T w y ∧ ContinuousOn y T :=
  ⟨fun h => ⟨wpg_fitsOn h, pg_cont h⟩, fun h => h.1.wpg_mem h.2⟩

theorem PathBall.wmono (h : PathBall T (fixedQ w) y r) (hw : w' ≤ w) :
    PathBall T (fixedQ w') y r :=
  ⟨h.nonneg, h.cont, h.ballOn.wmono hw⟩

theorem wpg_mem_mono (h : (wpg T w).mem y) (hw : w' ≤ w) : (wpg T w').mem y :=
  let ⟨_, hy⟩ := h; (hy.wmono hw).mem

namespace BdOn

theorem mapsOn (h : BdOn T w v A r) : MapsOn T w v A := ⟨_, h⟩

theorem restrict (h : BdOn T w v A r) (hs : S ⊆ T) : BdOn S w v A r :=
  fun _ ht => h _ (hs ht)

theorem mono (h : BdOn T w v A r) (hr : r ≤ r') : BdOn T w v A r' :=
  fun _ ht => (h _ ht).mono hr

theorem wmono (h : BdOn T w v A r) (hw : w ≤ w') (hv : v' ≤ v) : BdOn T w' v' A r :=
  fun _ ht => (h _ ht).wmono hw hv

theorem zero : BdOn T w v 0 0 := fun _ _ => .zero

theorem add (h : BdOn T w v A r) (g : BdOn T w v A' r') : BdOn T w v (A + A') (r+r') :=
  fun _ ht => (h _ ht).add (g _ ht)

theorem neg (h : BdOn T w v A r) : BdOn T w v (-A) r := fun _ ht => (h _ ht).neg

theorem sub (h : BdOn T w v A r) (g : BdOn T w v A' r') : BdOn T w v (A - A') (r+r') :=
  fun _ ht => (h _ ht).sub (g _ ht)

end BdOn

namespace MapsOn

theorem pos_bound (h : MapsOn T w v A) : ∃ r, 0 < r ∧ BdOn T w v A r :=
  let ⟨r, hr⟩ := h
  ⟨max 1 r, zero_lt_one.trans_le (le_max_left ..), hr.mono (le_max_right ..)⟩

theorem maps (h : MapsOn T w v A) {t} (ht : t ∈ T) : Maps w v (A t) :=
  let ⟨_, hy⟩ := h; (hy _ ht).maps

theorem restrict (h : MapsOn T w v A) (hs : S ⊆ T) : MapsOn S w v A :=
  let ⟨_, hy⟩ := h; (hy.restrict hs).mapsOn

theorem wmono (h : MapsOn T w v A) (hw : w ≤ w') (hv : v' ≤ v) : MapsOn T w' v' A :=
  let ⟨_, hy⟩ := h; (hy.wmono hw hv).mapsOn

theorem const {x} (h : Maps w v x) : MapsOn T w v (fun _ => x) :=
  let ⟨_, hx⟩ := h; ⟨_, fun _ _ => hx⟩

theorem zero : MapsOn T w v 0 := BdOn.zero.mapsOn

theorem add (h : MapsOn T w v A) (g : MapsOn T w v A') : MapsOn T w v (A + A') :=
  let ⟨_, hy⟩ := h; let ⟨_, hz⟩ := g; (hy.add hz).mapsOn

theorem neg (h : MapsOn T w v A) : MapsOn T w v (-A) :=
  let ⟨_, hy⟩ := h; hy.neg.mapsOn

theorem sub (h : MapsOn T w v A) (g : MapsOn T w v A') : MapsOn T w v (A - A') :=
  let ⟨_, hy⟩ := h; let ⟨_, hz⟩ := g; (hy.sub hz).mapsOn

theorem comp (hB : MapsOn T v u B) (hA : MapsOn T w v A) :
    MapsOn T w u (fun t => B t ∘ₗ A t) :=
  let ⟨_, ha⟩ := hA; let ⟨_, hb⟩ := hB; ⟨_, fun _ ht => (hb _ ht).comp (ha _ ht)⟩

theorem ap (h : MapsOn T w v A) (hy : FitsOn T w y) :
    FitsOn T v (instant A y) :=
  let ⟨_, ha⟩ := h; let ⟨_, hb⟩ := hy; ⟨_, fun _ ht => (ha _ ht).ap (hb _ ht)⟩

end MapsOn

theorem BdOn.comp (hB : BdOn T v u B D) (hA : BdOn T w v A C) :
    BdOn T w u (fun t => B t ∘ₗ A t) (D*C) :=
  fun _ ht => (hB _ ht).comp (hA _ ht)

theorem BdOn.ap (h : BdOn T w v A C) (hy : BallOn T w y r) :
    BallOn T v (instant A y) (C*r) :=
  fun _ ht => (h _ ht).ap (hy _ ht)

/-! ## WP on subintervals -/

structure WPOn (q : ℝ → Gauge (Arr I)) (T : Set ℝ) (L : TrajOp I I) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  wp {a b : ℝ} : a ≤ b → Icc a b ⊆ T → WP q a b L C

variable {q : ℝ → Gauge (Arr I)} {L : TrajOp I I}
variable {a b c t : ℝ} {x : Arr I}

namespace WPOn
variable (h : WPOn q T L C)
include h

theorem mono (hle : C ≤ D) : WPOn q T L D :=
  ⟨h.nonneg.trans hle, fun hab hs => (h.wp hab hs).mono hle⟩

theorem restrict (hs : S ⊆ T) : WPOn q S L C :=
  ⟨h.nonneg, fun hab ht => h.wp hab (ht.trans hs)⟩

theorem flow_self (ha : a ∈ T) (hx : (q a).mem x) :
    wpFlow q a a L x = x := by
  have g := h.wp (le_refl a) (by simpa using ha)
  exact (g.solve hx g.pgValid.zero_mem).init

theorem flow_eq (hs : Icc a b ⊆ T)
    (hy : TrajSol q a b L x 0 y) (ht : t ∈ Icc a b) : wpFlow q a t L x = y t := by
  have hs' : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  rw [← hy.init]
  exact (h.wp ht.1 (hs'.trans hs)).flow_eq (hy.restrict hs')

theorem flow_comp (hab : a ≤ b) (hbc : b ≤ c) (hs : Icc a c ⊆ T)
    (hx : (q a).mem x) : wpFlow q b c L (wpFlow q a b L x) = wpFlow q a c L x := by
  have g := h.wp (hab.trans hbc) hs
  have hsol := g.solve hx g.pgValid.zero_mem
  have hu : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  rw [h.flow_eq hs hsol ⟨hab,hbc⟩]
  exact (h.wp hbc (hu.trans hs)).flow_eq (hsol.restrict hu)

end WPOn

theorem WP.flow_bd (h : WP (fixedQ w) a b L C) :
    Bd w w (wpFlow (fixedQ w) a b L) C :=
  ⟨h.nonneg, fun hx => h.flow_bound hx⟩

theorem TrajSol.wmono {f} (hy : TrajSol (fixedQ w) a b L x f y) (hle : w' ≤ w) :
    TrajSol (fixedQ w') a b L x f y :=
  ⟨wpg_mem_mono hy.mem hle, hy.init, hy.deriv⟩

variable {G : ℝ → Op I I}

theorem TrajSol.congr_instant {f f'} (hy : TrajSol q a b (instant G) x f y)
    (hab : a ≤ b) (hf : EqOn f f' (Icc a b)) (he : EqOn y z (Icc a b)) :
    TrajSol q a b (instant G) x f' z where
  mem := pg_congr hy.mem he
  init := (he (left_mem_Icc.mpr hab)).symm.trans hy.init
  deriv := hy.deriv.congr he fun t ht =>
    congrArg₂ (· + ·) (congrArg (G t) (he ht)) (hf ht)

theorem WPOn.flow_sol (h : WPOn q T (instant G) C)
    (hab : a ≤ b) (hs : Icc a b ⊆ T) (hx : (q a).mem x) :
    TrajSol q a b (instant G) x 0 (fun t => wpFlow q a t (instant G) x) :=
  let g := h.wp hab hs
  let hsol := g.solve hx g.pgValid.zero_mem
  hsol.congr_instant hab (fun _ _ => rfl) (fun _ ht => (h.flow_eq hs hsol ht).symm)

theorem WP.flow_eq_of_le (h : WP (fixedQ w) a b L C) (g : WP (fixedQ w') a b L D)
    (hle : w' ≤ w) (hx : Fits w x) :
    wpFlow (fixedQ w') a b L x = wpFlow (fixedQ w) a b L x :=
  g.flow_eq ((h.solve hx h.pgValid.zero_mem).wmono hle)

theorem fixedQ_good (T : Set ℝ) (w : Wt I) : PathGood T (fixedQ w) where
  valid _ _ := wg_valid w
  smul _ _ c _ _ hx := Ball.smul hx c
  closed _ _ _ := isClosed_ball w _
  coord i := ⟨(w i)⁻¹, fun _ _ _ _ hx => (Ball.coord_le hx i).trans_eq
    (div_eq_inv_mul ..)⟩

/-! ## Mean value -/

variable {ι : Type*} {l : Filter ι}

theorem pathDerivOn_iff : PathDerivOn T y y' ↔
    ∀ t ∈ T, Tendsto (slope y t) (𝓝[T \ {t}] t) (𝓝 (y' t)) := by
  simp only [PathDerivOn, hasDerivWithinAt_iff_tendsto_slope, tendsto_pi_nhds]
  exact ⟨fun h t ht i => h i t ht, fun h i t ht => h t ht i⟩

namespace PathDerivOn

variable (h : PathDerivOn T y y')
include h

theorem slope_lim (ht : t ∈ T) : Tendsto (slope y t) (𝓝[T \ {t}] t) (𝓝 (y' t)) :=
  pathDerivOn_iff.mp h t ht

theorem pairFin (hx : FinSupp x) (ht : t ∈ T) :
    HasDerivWithinAt (fun s => pair x (y s)) (pair x (y' t)) T t := by
  simp only [hx.pair_eq_sum_left]
  exact .fun_sum fun i _ => (h i _ ht).const_mul _

variable (hT : Convex ℝ T)
include hT

theorem mean (h' : BallOn T w y' r) (ha : a ∈ T) (hb : b ∈ T) :
    Ball w (y b - y a) (r * |b-a|) := by
  refine .of_dual fun x hx gx => ?_
  rw [pair_sub_right]
  exact hT.norm_image_sub_le_of_norm_hasDerivWithin_le (fun _ ht => h.pairFin hx ht)
    (fun _ ht => (gx.pair_le (h' _ ht)).trans_eq (one_mul _)) ha hb

theorem slope_ball (h' : BallOn T w y' r) (ha : a ∈ T) (hb : b ∈ T) :
    Ball w (slope y a b) r := by
  by_cases he : b = a
  · simp only [he, slope_same]
    exact Ball.zero.mono (h' _ ha).nonneg
  rw [slope_def_module]
  have hz := (h.mean hT h' ha hb).rsmul (b-a)⁻¹
  rwa [abs_inv, mul_comm r, inv_mul_cancel_left₀ (abs_ne_zero.mpr (sub_ne_zero.mpr he))] at hz

theorem wtendsto (h' : FitsOn T w y') {f : ι → ℝ} (hf : Tendsto f l (𝓝 a))
    (ha : a ∈ T) (hmem : ∀ᶠ i in l, f i ∈ T) :
    WTendsto w (fun i => y (f i)) l (y a) := by
  obtain ⟨r,hr⟩ := h'
  refine .of_ball (ρ := fun i => r * |f i - a|) ?_
    (hmem.mono fun _ ht => h.mean hT hr ha ht)
  simpa using ((hf.sub_const a).abs.const_mul r)

theorem slope_eventually (h' : BallOn T w y' r) (ht : t ∈ T) :
    ∀ᶠ s in 𝓝[T \ {t}] t, Ball w (slope y t s) r :=
  mem_of_superset self_mem_nhdsWithin fun _ hs => h.slope_ball hT h' ht hs.1

/-- Asymmetric version, allowing different weights. -/
theorem pair' (g : PathDerivOn T z z') (hy' : FitsOn T w y') (hz' : FitsOn T w' z')
    (ht : t ∈ T) (hy : Fits w'⁻¹ (y t)) (hz : Fits w⁻¹ (z t))
    (hc : WTendsto w'⁻¹ y (𝓝[T \ {t}] t) (y t)) :
    HasDerivWithinAt (fun s => pair (y s) (z s))
      (pair (y' t) (z t) + pair (y t) (z' t)) T t := by
  obtain ⟨_,h1⟩ := hy'
  obtain ⟨_,h2⟩ := hz'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine ((hz.tendsto_pair' (h.slope_lim ht) (h.slope_eventually hT h1 ht)).add
    (hc.pair_weak hy (g.slope_lim ht) (g.slope_eventually hT h2 ht))).congr ?_
  intro s
  rw [slope_def_module, slope_def_module, slope_def_module, pair_rsmul_left,
    pair_rsmul_right, pair_sub_left, pair_sub_right, ← mul_add, Complex.real_smul]
  congr 1
  exact sub_add_sub_cancel' ..

theorem pair (g : PathDerivOn T z z') (hy' : FitsOn T w⁻¹ y') (hz' : FitsOn T w z')
    (ht : t ∈ T) (hy : Fits w⁻¹ (y t)) (hz : Fits w (z t)) :
    HasDerivWithinAt (fun s => pair (y s) (z s))
      (pair (y' t) (z t) + pair (y t) (z' t)) T t :=
  h.pair' hT g hy' hz' ht hy (by rwa [inv_inv])
    (h.wtendsto hT hy' nhdsWithin_le_nhds ht
      (mem_of_superset self_mem_nhdsWithin sdiff_subset))

end PathDerivOn

theorem FitsOn.weight (hy : FitsOn T w y) :
    FitsOn T 1 (fun t => weightOp w (y t)) :=
  let ⟨_,h⟩ := hy; ⟨_, fun _ ht => (h _ ht).weight⟩

theorem PathDerivOn.weight (h : PathDerivOn T y y') (w : Wt I) :
    PathDerivOn T (fun t => weightOp w (y t)) (fun t => weightOp w (y' t)) :=
  fun i _ ht => (h i _ ht).const_mul _

theorem PathDerivOn.wpair (h : PathDerivOn T y y') (hT : Convex ℝ T)
    (g : PathDerivOn T z z') (hy' : FitsOn T w y') (hz' : FitsOn T w z')
    (ht : t ∈ T) (hy : Fits w (y t)) (hz : Fits w (z t)) :
    HasDerivWithinAt (fun s => wpair w (y s) (z s))
      (wpair w (y' t) (z t) + wpair w (y t) (z' t)) T t :=
  (h.weight w).pair hT (g.weight w) (by simpa using hy'.weight) hz'.weight ht
    (by simpa using hy.weight) hz.weight

theorem deriv_re {f : ℝ → ℂ} {d : ℂ} (h : HasDerivWithinAt f d T t) :
    HasDerivWithinAt (fun s => (f s).re) d.re T t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h

theorem sub_le_integral {f f' d : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hd : ContinuousOn d (Icc a b)) (hle : ∀ t ∈ Icc a b, f' t ≤ d t) :
    f b - f a ≤ ∫ u in a..b, d u :=
  intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => ((hf t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (hd.integrableOn_Icc) (fun t ht => hle t (Ioo_subset_Icc_self ht))

theorem PathDerivOn.mean_integral {d : ℝ → ℝ} (h : PathDerivOn (Icc a b) y y')
    (hab : a ≤ b) (hd : ContinuousOn d (Icc a b))
    (hb : ∀ t ∈ Icc a b, Ball w (y' t) (d t)) :
    Ball w (y b - y a) (∫ u in a..b, d u) := by
  refine .of_dual_re fun x hx gx => ?_
  rw [pair_sub_right, Complex.sub_re]
  exact sub_le_integral hab (fun _ ht => deriv_re (h.pairFin hx ht)) hd
    (fun t ht => (Complex.re_le_norm _).trans
      ((gx.pair_le (hb t ht)).trans_eq (one_mul _)))

theorem PathDerivOn.energy (h : PathDerivOn T y y') (hT : Convex ℝ T)
    (hy' : FitsOn T w y') (ht : t ∈ T) (hy : Fits w (y t)) :
    HasDerivWithinAt (fun s => (Micro.wpair w (y s) (y s)).re)
      (2 * (Micro.wpair w (y t) (y' t)).re) T t := by
  have := deriv_re (h.wpair hT h hy' hy' ht hy hy)
  rwa [Complex.add_re, ← conj_wpair _ _ (y' t), Complex.conj_re, ← two_mul] at this

/-! ## Subdivision -/

/-- If WP holds globally, the estimate is controlled by WP costs
on intervals of length ≤ δ. -/
theorem WP.subdivide (h : WP q a b L D) (hC : 1 ≤ C) {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ u v, u ≤ v → Icc u v ⊆ Icc a b → v-u ≤ δ → WP q u v L C)
    {n : ℕ} (hn : b-a ≤ n * δ) :
    WP q a b L (C ^ n) where
  le := h.le
  good := h.good
  ex := h.ex
  nonneg := zero_le_one.trans (one_le_pow₀ hC)
  est := by
    intro x f y r t d hy hf hx ht hd hf'
    replace hn := (sub_le_sub_right ht.2 a).trans hn
    induction n generalizing t with
    | zero =>
      have : t = a := le_antisymm (by simpa using hn) ht.1
      simpa only [this, hy.init, pow_zero, one_mul, intervalIntegral.integral_same,
        add_zero] using hx
    | succ n ih =>
      let u := max a (t-δ)
      have hau : a ≤ u := le_max_left ..
      have hut : u ≤ t := max_le ht.1 (sub_le_self _ hδ)
      have hshort : t-u ≤ δ := sub_le_comm.mp (le_max_right ..)
      have hlen : u-a ≤ n * δ := by
        rw [sub_le_iff_le_add]
        refine max_le (le_add_of_nonneg_left (by positivity)) ?_
        rw [Nat.cast_succ, add_mul, one_mul] at hn
        linarith only [hn]
      have su : Icc a u ⊆ Icc a t := Icc_subset_Icc_right hut
      have ut : Icc u t ⊆ Icc a t := Icc_subset_Icc_left hau
      have ut' : Icc u t ⊆ Icc a b := Icc_subset_Icc hau ht.2
      have hu := ih ⟨hau,hut.trans ht.2⟩ (hd.mono su) (fun _ hv => hf' _ (su hv)) hlen
      have g := hs u t hut ut' hshort
      refine (h.valid ht).mono (g.est (hy.restrict ut') (pg_mono hf ut') hu g.right
        (hd.mono ut) (fun _ hv => hf' _ (ut hv))) ?_
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hd.mono su).intervalIntegrable_of_Icc hau)
        ((hd.mono ut).intervalIntegrable_of_Icc hut),
        ← add_assoc r, pow_succ', mul_assoc]
      apply mul_le_mul_of_nonneg_left _ g.nonneg
      rw [mul_add _ (r + _)]
      exact add_le_add le_rfl (le_mul_of_one_le_left
        (intervalIntegral.integral_nonneg hut
          (fun _ hv => (g.valid hv).nonneg (hf' _ (ut hv)))) (one_le_pow₀ hC))

/-! ## Limits -/

theorem deriv_of_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ι → ℝ → E} {g : ℝ → E} {g' : E} [l.NeBot]
    (hT : Convex ℝ T) (ht : t ∈ T)
    (hd : ∀ᶠ i in l, ∀ s ∈ T, HasDerivWithinAt (f i) (f' i s) T s)
    (hf : ∀ s ∈ T, Tendsto (fun i => f i s) l (𝓝 (g s)))
    (hf' : Tendsto (fun p : ι × ℝ => f' p.1 p.2) (l ×ˢ 𝓝[T] t) (𝓝 g')) :
    HasDerivWithinAt g g' T t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp hf' c hc)
  obtain ⟨r,hr,hVr⟩ := Metric.mem_nhdsWithin_iff.mp hV
  refine Metric.mem_nhdsWithin_iff.mpr ⟨r,hr,fun s hs => ?_⟩
  apply le_of_tendsto (((hf s hs.2).sub (hf t ht)).sub_const _).norm
  filter_upwards [hd, hU] with i hi hiU
  have bound : ∀ z ∈ Metric.ball t r ∩ T, ‖f' i z - g'‖ ≤ c := by
    intro z hz
    rw [← dist_eq_norm]
    exact le_of_lt (h (a := (i,z)) ⟨hiU,hVr hz⟩)
  rw [sub_smul, sub_sub_sub_comm]
  refine ((convex_ball t r).inter hT).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f i z - z • g') (fun z hz => ?_) bound ⟨Metric.mem_ball_self hr,ht⟩ hs
  apply HasDerivWithinAt.sub ((hi z hz.2).mono inter_subset_right)
  simpa only [one_smul, id_eq] using (hasDerivWithinAt_id z _).smul_const g'

theorem PathDerivOn.of_joint [l.NeBot] {f f' : ι → Traj I} (hT : Convex ℝ T)
    (hd : ∀ᶠ k in l, PathDerivOn T (f k) (f' k))
    (hf : ∀ s ∈ T, Tendsto (fun k => f k s) l (𝓝 (y s)))
    (hf' : ∀ t ∈ T, Tendsto (fun p : ι × ℝ => f' p.1 p.2)
      (l ×ˢ 𝓝[T] t) (𝓝 (y' t))) :
    PathDerivOn T y y' :=
  fun i t ht => deriv_of_joint hT ht (hd.mono fun _ hk => hk i)
    (fun s hs => tendsto_pi_nhds.mp (hf s hs) i)
    (tendsto_pi_nhds.mp (hf' t ht) i)

theorem PathDerivOn.joint {f f' : ι → Traj I} (hT : Convex ℝ T)
    (hd : ∀ᶠ k in l, PathDerivOn T (f k) (f' k))
    (hb : ∀ᶠ k in l, BallOn T w (f' k) C) (ht : t ∈ T)
    (hf : Tendsto (fun k => f k t) l (𝓝 x)) :
    Tendsto (fun p : ι × ℝ => f p.1 p.2) (l ×ˢ 𝓝[T] t) (𝓝 x) := by
  have h : WTendsto w (fun p : ι × ℝ => f p.1 p.2 - f p.1 t) (l ×ˢ 𝓝[T] t) 0 := by
    have hs : Tendsto Prod.snd (l ×ˢ 𝓝[T] t) (𝓝 t) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    refine .of_ball (ρ := fun p => C * |p.2-t|) ?_ ?_
    · simpa using (hs.sub_const t).abs.const_mul C
    · filter_upwards [tendsto_fst.eventually hd, tendsto_fst.eventually hb,
        tendsto_snd self_mem_nhdsWithin] with p hp hp' hs
      rw [sub_zero]
      exact hp.mean hT hp' ht hs
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    h.tendsto.add (hf.comp tendsto_fst)

/-! ## Operator paths -/

namespace EntryContinuousOn

theorem column (h : EntryContinuousOn T A) (i : I) :
    ContinuousOn (fun t => A t (unit i)) T :=
  continuousOn_pi.mpr fun j => h j i

theorem of_column (h : ∀ i, ContinuousOn (fun t => A t (unit i)) T) :
    EntryContinuousOn T A :=
  fun j i => continuousOn_pi.mp (h i) j

theorem const (P : Op I J) : EntryContinuousOn T (fun _ => P) :=
  fun _ _ => continuousOn_const

theorem add (h : EntryContinuousOn T A) (g : EntryContinuousOn T A') :
    EntryContinuousOn T (A + A') :=
  fun j i => (h j i).add (g j i)

theorem neg (h : EntryContinuousOn T A) : EntryContinuousOn T (-A) :=
  fun j i => (h j i).neg

theorem sub (h : EntryContinuousOn T A) (g : EntryContinuousOn T A') :
    EntryContinuousOn T (A - A') :=
  fun j i => (h j i).sub (g j i)

theorem congr (h : EntryContinuousOn T A)
    (he : ∀ t ∈ T, mat (A t) = mat (A' t)) :
    EntryContinuousOn T A' :=
  fun j i => (h j i).congr fun t ht => congrFun (congrFun (he t ht).symm j) i

theorem smul {f : ℝ → ℂ} (hf : ContinuousOn f T) (h : EntryContinuousOn T A) :
    EntryContinuousOn T (fun t => f t • A t) :=
  fun j i => hf.mul (h j i)

theorem rsmul {f : ℝ → ℝ} (hf : ContinuousOn f T) (h : EntryContinuousOn T A) :
    EntryContinuousOn T (fun t => f t • A t) :=
  fun j i => hf.smul (h j i)

theorem apFin (h : EntryContinuousOn T A) (hx : FinSupp x) :
    ContinuousOn (fun t => A t x) T := by
  refine continuousOn_pi.mpr fun j => ?_
  simp only [hx.apply_eq_sum]
  exact continuousOn_finsetSum _ fun i _ => (h j i).mul continuousOn_const

theorem comp_finite {P : Op I J} (h : EntryContinuousOn T B)
    (hP : ∀ i, FinSupp (P (unit i))) :
    EntryContinuousOn T (fun t => B t ∘ₗ P) :=
  .of_column fun i => h.apFin (hP i)

theorem comp_continuous {P : Op J K} (h : EntryContinuousOn T A) (hP : Continuous P) :
    EntryContinuousOn T (fun t => P ∘ₗ A t) :=
  .of_column fun i => hP.comp_continuousOn (h.column i)

end EntryContinuousOn

namespace EntryDerivOn

theorem column (h : EntryDerivOn T A A') (i : I) :
    PathDerivOn T (fun t => A t (unit i)) (fun t => A' t (unit i)) :=
  fun j => h j i

theorem of_column (h : ∀ i, PathDerivOn T (fun t => A t (unit i)) (fun t => A' t (unit i))) :
    EntryDerivOn T A A' :=
  fun j i => h i j

theorem const (P : Op I J) : EntryDerivOn T (fun _ => P) 0 :=
  .of_column fun _ => .const _ _

theorem apFin (h : EntryDerivOn T A A') (hx : FinSupp x) :
    PathDerivOn T (fun t => A t x) (fun t => A' t x) := by
  intro j t ht
  simp only [hx.apply_eq_sum]
  exact .fun_sum fun i _ => (h j i t ht).mul_const _

variable {F F' : ℝ → Op I J}

theorem add (h : EntryDerivOn T A A') (g : EntryDerivOn T F F') :
    EntryDerivOn T (A + F) (A' + F') :=
  .of_column fun i => (h.column i).add (g.column i)

theorem neg (h : EntryDerivOn T A A') : EntryDerivOn T (-A) (-A') :=
  .of_column fun i => (h.column i).neg

theorem sub (h : EntryDerivOn T A A') (g : EntryDerivOn T F F') :
    EntryDerivOn T (A - F) (A' - F') :=
  .of_column fun i => (h.column i).sub (g.column i)

theorem congr (h : EntryDerivOn T A A')
    (he : ∀ t ∈ T, mat (A t) = mat (F t)) (he' : ∀ t ∈ T, mat (A' t) = mat (F' t)) :
    EntryDerivOn T F F' :=
  .of_column fun i => (h.column i).congr
    (fun t ht => funext fun j => congrFun (congrFun (he t ht) j) i)
    (fun t ht => funext fun j => congrFun (congrFun (he' t ht) j) i)

theorem rsmul {f f' : ℝ → ℝ} (hf : ∀ t ∈ T, HasDerivWithinAt f (f' t) T t)
    (h : EntryDerivOn T A A') :
    EntryDerivOn T (fun t => f t • A t) (fun t => f t • A' t + f' t • A t) :=
  .of_column fun i => (h.column i).smul hf

theorem mean (h : EntryDerivOn T A A') (hT : Convex ℝ T)
    (ha : MapsOn T w v A) (hd : BdOn T w v A' C)
    (ha' : a ∈ T) (hb : b ∈ T) :
    Bd w v (A b - A a) (C * |b-a|) := by
  refine ⟨mul_nonneg (hd _ ha').nonneg (abs_nonneg _), ?_⟩
  intro x r hx
  refine .of_tendsto (hx.fits.tendsto_proj.map
    ((ha.maps hb).sub (ha.maps ha'))).tendsto (.of_forall fun S => ?_)
  rw [mul_right_comm]
  exact (h.apFin (.proj_finset S x)).mean hT (fun _ ht =>
    (hd _ ht).ap (hx.proj S)) ha' hb

theorem slope_bd (h : EntryDerivOn T A A') (hT : Convex ℝ T)
    (ha : MapsOn T w v A) (hd : BdOn T w v A' C)
    (ha' : a ∈ T) (hb : b ∈ T) :
    Bd w v (slope A a b) C := by
  by_cases he : b = a
  · rw [he, slope_same]
    exact Bd.zero.mono (hd _ ha').nonneg
  rw [slope_def_module]
  have hz := (h.mean hT ha hd ha' hb).rsmul (b-a)⁻¹
  rwa [abs_inv, mul_comm C, inv_mul_cancel_left₀ (abs_ne_zero.mpr (sub_ne_zero.mpr he))] at hz

end EntryDerivOn

theorem Maps.cont {P : Op I J} (hp : Maps w v P) (hy : (wpg T w).mem y) :
    ContinuousOn (fun t => P (y t)) T :=
  let ⟨_,h⟩ := hy
  fun t ht => hp.tendsto (h.cont t ht)
    (mem_of_superset self_mem_nhdsWithin fun _ hs => h.bound _ hs)

theorem Maps.wpg_mem {P : Op I J} (hp : Maps w v P) (hy : (wpg T w).mem y) :
    (wpg T v).mem (fun t => P (y t)) :=
  ((MapsOn.const hp).ap (wpg_fitsOn hy)).wpg_mem (hp.cont hy)

namespace EntryContinuousOn

theorem tendsto (h : EntryContinuousOn T A) (ha : MapsOn T w v A)
    {s : ι → ℝ} {f : ι → Arr I} (ht : t ∈ T) (hs : Tendsto s l (𝓝[T] t))
    (hx : Fits w x) (hf : WTendsto w f l x) :
    Tendsto (fun k => A (s k) (f k)) l (𝓝 (A t x)) :=
  let ⟨_,hbd⟩ := ha
  tendsto_apply_entries
    (mem_of_superset (hs self_mem_nhdsWithin) fun _ hk => hbd _ hk)
    (ha.maps ht).byRows
    (fun j i => Tendsto.comp (h j i t ht) hs) hf hx

theorem cont (h : EntryContinuousOn T A) (ha : MapsOn T w v A)
    (hw : CompactWt w' w) (hy : (wpg T w').mem y) :
    ContinuousOn (instant A y) T :=
  let ⟨_,g⟩ := hy
  fun t ht => h.tendsto ha ht tendsto_id
    (hw.maps.ap (pg_eval hy ht))
    (hw.tendsto (g.cont t ht)
      (mem_of_superset self_mem_nhdsWithin fun _ hs => g.bound _ hs))

theorem cont_const (h : EntryContinuousOn T A) (ha : MapsOn T w v A)
    (hx : Fits w x) :
    ContinuousOn (fun t => A t x) T :=
  fun _ ht => h.tendsto ha ht tendsto_id hx .const

theorem comp_const (h : EntryContinuousOn T B) (hb : MapsOn T v u B)
    {P : Op I J} (hp : ∀ i, Fits v (P (unit i))) :
    EntryContinuousOn T (fun t => B t ∘ₗ P) :=
  .of_column fun i => h.cont_const hb (hp i)

end EntryContinuousOn

theorem MapsOn.column (ha : MapsOn T w v A) (i : I) :
    FitsOn T v (fun t => A t (unit i)) :=
  ha.ap (.const (ball_unit w i).fits)

theorem MapsOn.column_mem (ha : MapsOn T w v A) (h : EntryContinuousOn T A) (i : I) :
    (wpg T v).mem (fun t => A t (unit i)) :=
  (ha.column i).wpg_mem (h.column i)

theorem Maps.comp_entry {P : Op J K} (hp : Maps v u P)
    (h : EntryContinuousOn T A) (ha : MapsOn T w v A) :
    EntryContinuousOn T (fun t => P ∘ₗ A t) :=
  .of_column fun i => hp.cont (ha.column_mem h i)

theorem EntryContinuousOn.comp (g : EntryContinuousOn T B)
    (h : EntryContinuousOn T A)
    (hb : MapsOn T v u B) (ha : MapsOn T w v' A) (hv : CompactWt v' v) :
    EntryContinuousOn T (fun t => B t ∘ₗ A t) :=
  .of_column fun i => g.cont hb hv (ha.column_mem h i)

namespace EntryDerivOn

variable (h : EntryDerivOn T A A') (hT : Convex ℝ T)
variable (ha : MapsOn T w v A) (hd : MapsOn T w v A')
include h hT ha hd

/-- With bounded derivative, can pair even against bounded weakly
convergent input (without weight slack). -/
theorem tendsto {s : ι → ℝ} {f : ι → Arr I}
    (ht : t ∈ T) (hs : Tendsto s l (𝓝[T] t))
    (hf : Tendsto f l (𝓝 x)) (hb : ∀ᶠ k in l, Ball w (f k) r) :
    Tendsto (fun k => A (s k) (f k)) l (𝓝 (A t x)) := by
  obtain ⟨c,hc⟩ := hd
  have hz : WTendsto v (fun k => A (s k) (f k) - A t (f k)) l 0 := by
    refine .of_ball (ρ := fun k => (c * |s k-t|) * r) ?_ ?_
    · simpa using (((hs.mono_right nhdsWithin_le_nhds).sub_const t).abs.const_mul c).mul_const r
    · filter_upwards [hs self_mem_nhdsWithin, hb] with k hk hfk
      rw [sub_zero]
      exact (h.mean hT ha hc ht hk).ap hfk
  simpa using hz.tendsto.add ((ha.maps ht).tendsto hf hb)

theorem continuousOn (hy : (wpg T w).mem y) : ContinuousOn (instant A y) T :=
  let ⟨_,g⟩ := hy
  fun t ht => h.tendsto hT ha hd ht tendsto_id (g.cont t ht)
    (mem_of_superset self_mem_nhdsWithin fun _ hs => g.bound _ hs)

theorem wpg_mem (hy : (wpg T w).mem y) :
    (wpg T v).mem (instant A y) :=
  (ha.ap (wpg_fitsOn hy)).wpg_mem (h.continuousOn hT ha hd hy)

theorem slope_lim {f : ℝ → Arr I}
    (ht : t ∈ T) (hx : Fits w x) (hf : WTendsto w f (𝓝[T \ {t}] t) x) :
    Tendsto (fun s => slope A t s (f s)) (𝓝[T \ {t}] t) (𝓝 (A' t x)) :=
  let ⟨_,hc⟩ := hd
  tendsto_apply_entries
    (mem_of_superset self_mem_nhdsWithin fun _ hs => h.slope_bd hT ha hc ht hs.1)
    (hd.maps ht).byRows
    (fun j i => hasDerivWithinAt_iff_tendsto_slope.mp (h j i t ht)) hf hx

theorem apply_const (hx : Fits w x) :
    PathDerivOn T (fun t => A t x) (fun t => A' t x) :=
  pathDerivOn_iff.mpr fun _ ht => h.slope_lim hT ha hd ht hx .const

theorem apply' (g : PathDerivOn T y y')
    (hy : ∀ t ∈ T, Fits w (y t))
    (hc : ∀ t ∈ T, WTendsto w y (𝓝[T \ {t}] t) (y t))
    (hy' : FitsOn T w' y') (ha' : MapsOn T w' v' A) :
    PathDerivOn T (instant A y) (instant A' y + instant A y') := by
  refine pathDerivOn_iff.mpr fun t ht => ?_
  obtain ⟨_,hr⟩ := hy'
  refine ((h.slope_lim hT ha hd ht (hy t ht) (hc t ht)).add
    ((ha'.maps ht).tendsto (g.slope_lim ht) (g.slope_eventually hT hr ht))).congr ?_
  intro s
  rw [slope_def_module, slope_def_module, slope_def_module, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.map_smul_of_tower, map_sub, ← smul_add,
    sub_add_sub_cancel]
  rfl

theorem apply (g : PathDerivOn T y y')
    (hy : FitsOn T w y) (hy' : FitsOn T w y') :
    PathDerivOn T (instant A y) (instant A' y + instant A y') :=
  h.apply' hT ha hd g (fun _ ht => hy.fits ht)
    (fun _ ht => g.wtendsto hT hy' nhdsWithin_le_nhds ht
      (mem_of_superset self_mem_nhdsWithin sdiff_subset)) hy' ha

/-- Differentiate inverse, assuming identities only on gauge domains. -/
theorem inv {E : ℝ → Op J I} (he : MapsOn T v w E)
    (hle : ∀ t ∈ T, ∀ z, Fits w z → E t (A t z) = z)
    (hri : ∀ t ∈ T, ∀ z, Fits v z → A t (E t z) = z) :
    EntryDerivOn T E (fun t => -(E t ∘ₗ A' t ∘ₗ E t)) := by
  obtain ⟨C,hC⟩ := hd
  obtain ⟨D,hD⟩ := he
  refine .of_column fun i => pathDerivOn_iff.mpr fun t ht => ?_
  have hx := ball_unit v i
  have hid : ∀ s ∈ T, E t ((A s - A t) (E s (unit i))) =
      E t (unit i) - E s (unit i) := by
    intro s hs
    rw [LinearMap.sub_apply, map_sub, hri _ hs _ hx.fits,
      hle _ ht _ ((hD _ hs).ap hx).fits]
  have hf : WTendsto w (fun s => E s (unit i)) (𝓝[T \ {t}] t) (E t (unit i)) := by
    refine .of_ball (ρ := fun s => D * (C * |s-t| * (D * v i))) ?_ ?_
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      have hh : Tendsto id (𝓝 t) (𝓝 t) := tendsto_id
      simpa using (((hh.sub_const t).abs.const_mul C).mul_const (D * v i)).const_mul D
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← neg_sub, ← hid s hs.1]
      exact ((hD _ ht).ap ((h.mean hT ha hC ht hs.1).ap ((hD _ hs.1).ap hx))).neg

  refine ((hD _ ht).maps.tendsto (h.slope_lim hT ha hC.mapsOn ht
    ((hD _ ht).ap hx).fits hf)
    (mem_of_superset self_mem_nhdsWithin fun s hs =>
      (h.slope_bd hT ha hC ht hs.1).ap ((hD _ hs.1).ap hx))).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_module, LinearMap.smul_apply, LinearMap.map_smul_of_tower, hid s hs.1,
    ← smul_neg, neg_sub, slope_def_module]

end EntryDerivOn

theorem Maps.path {P : Op I J} (hp : Maps w v P)
    (h : PathDerivOn T y y') (hT : Convex ℝ T) (hy' : FitsOn T w y') :
    PathDerivOn T (fun t => P (y t)) (fun t => P (y' t)) := by
  obtain ⟨_,g⟩ := hy'
  refine pathDerivOn_iff.mpr fun _ ht =>
    (hp.tendsto (h.slope_lim ht) (h.slope_eventually hT g ht)).congr ?_
  intro s
  rw [slope_def_module, LinearMap.map_smul_of_tower, map_sub, slope_def_module]

theorem EntryDerivOn.comp (g : EntryDerivOn T B B') (h : EntryDerivOn T A A')
    (hT : Convex ℝ T)
    (hb : MapsOn T v u B) (hd : MapsOn T v u B')
    (ha : MapsOn T w v A) (ha' : MapsOn T w v A') :
    EntryDerivOn T (fun t => B t ∘ₗ A t)
      (fun t => B' t ∘ₗ A t + B t ∘ₗ A' t) :=
  .of_column fun i => g.apply hT hb hd (h.column i) (ha.column i) (ha'.column i)

theorem EntryDerivOn.comp_entry
    (g : EntryDerivOn T B B') (h : EntryContinuousOn T A)
    (hT : Convex ℝ T) (hb : MapsOn T v u B) (hd : MapsOn T v u B')
    (ha : MapsOn T w v A) :
    EntryContinuousOn T (fun t => B t ∘ₗ A t) :=
  .of_column fun i => g.continuousOn hT hb hd (ha.column_mem h i)

theorem EntryContinuousOn.comp_deriv
    (g : EntryContinuousOn T B) (h : EntryDerivOn T A A')
    (hT : Convex ℝ T) (hb : MapsOn T v u B)
    (ha : MapsOn T w v A) (hd : MapsOn T w v A') :
    EntryContinuousOn T (fun t => B t ∘ₗ A t) :=
  .of_column fun i _ ht =>
    g.tendsto hb ht tendsto_id ((ha.column i).fits ht)
      ((h.column i).wtendsto hT (hd.column i) nhdsWithin_le_nhds ht self_mem_nhdsWithin)

/-! ## Duhamel -/

variable {f : Traj I}

theorem WP.sub_flow (h : WP q a b L C)
    (hy : TrajSol q a b L x f y) (hf : PathBall (Icc a b) q f r) :
    q b (y b - wpFlow q a b L x) (C * ((b-a) * r)) := by
  have hx : (q a).mem x := hy.init ▸ pg_eval hy.mem h.left
  have hz := hy.sub h.good (h.solve hx h.pgValid.zero_mem)
  rw [sub_self, sub_zero] at hz
  simpa only [zero_add, wpFlow_apply, Pi.sub_apply] using (h.bound hz h.initValid.zero hf).bound b h.right

theorem WPOn.sub_flow_flow (h : WPOn q T L C)
    (hab : a ≤ b) (hbc : b ≤ c) (hs : Icc a c ⊆ T)
    (hy : TrajSol q a b L x f y) (hf : PathBall (Icc a b) q f r) :
    q c (wpFlow q b c L (y b) - wpFlow q a c L x) (C * (C*r) * (b-a)) := by
  have g := h.wp hab ((Icc_subset_Icc_right hbc).trans hs)
  have hx : (q a).mem x := hy.init ▸ pg_eval hy.mem g.left
  have he : C * (C*r) * (b-a) = C * (C * ((b-a) * r)) := by ring
  rw [← h.flow_comp hab hbc hs hx, ← map_sub, he]
  exact (h.wp hbc ((Icc_subset_Icc_left hab).trans hs)).flow_bound (g.sub_flow hy hf)

namespace WPOn
variable {hi lo : Wt I}
variable (h : WPOn (fixedQ lo) T (instant G) C)

local notation:max "φ" a:max b:max => wpFlow (fixedQ lo) a b (instant G)
include h

private theorem lip {s} (hs : Icc a b ⊆ T)
    (hy : TrajSol (fixedQ lo) a b (instant G) x f y)
    (ht : t ∈ Icc a b) (hs' : s ∈ Icc a b)
    (hf : PathBall (uIcc t s) (fixedQ lo) f r) :
    Ball lo (φ s b (y s) - φ t b (y t)) (C * (C * r) * |s-t|) := by
  rcases le_total t s with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [uIcc_of_le hle] at hf
    exact h.sub_flow_flow hle hs'.2 ((Icc_subset_Icc_left ht.1).trans hs)
      (hy.restrict (Icc_subset_Icc ht.1 hs'.2)) hf
  · rw [← neg_sub (φ t b _), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [uIcc_of_ge hle] at hf
    exact Ball.neg (h.sub_flow_flow hle ht.2 ((Icc_subset_Icc_left hs'.1).trans hs)
      (hy.restrict (Icc_subset_Icc hs'.1 ht.2)) hf)

private theorem rem {s} (hs : Icc a b ⊆ T)
    (hy : TrajSol (fixedQ lo) a b (instant G) x f y)
    (ht : t ∈ Icc a b) (hs' : s ∈ Icc a b)
    {v} (hv : Fits lo v)
    (hf : PathBall (uIcc t s) (fixedQ lo)
      (fun u => f u - v + (u-s) • G u v) r) :
    Ball lo (φ s b (y s) - φ t b (y t) - (s-t) • φ t b v)
      (C * (C * r) * |s-t|) := by
  let z (u : ℝ) := (u-s) • v
  have zd : PathDerivOn (Icc a b) z (fun _ => v) := by
    refine (PathDerivOn.smul (p := (· - s)) (p' := fun _ => 1)
      (fun u _ => (hasDerivWithinAt_id u _).sub_const s)
      (.const (Icc a b) v)).congr_deriv (fun u _ => ?_)
    simp only [Pi.zero_apply, smul_zero, one_smul, zero_add]
  have zm : (wpg (Icc a b) lo).mem z := by
    obtain ⟨r,hr⟩ := hv
    refine FitsOn.wpg_mem ⟨(b-a) * r, fun u hu =>
      (hr.rsmul (u-s)).mono (mul_le_mul_of_nonneg_right ?_ hr.nonneg)⟩ zd.continuousOn
    exact abs_sub_le_iff.mpr ⟨sub_le_sub hu.2 hs'.1, sub_le_sub hs'.2 hu.1⟩
  have g : TrajSol (fixedQ lo) a b (instant G) ((y-z) a)
      (fun u => f u - v + (u-s) • G u v) (y-z) := by
    refine .of_deriv ((wpg_valid ..).sub_mem hy.mem zm)
      ((hy.deriv.sub zd).congr_deriv fun u _ => ?_)
    change G u (y u) + f u - v =
      G u (y u - (u-s) • v) + (f u - v + (u-s) • G u v)
    rw [map_sub, LinearMap.map_smul_of_tower]
    abel
  have := h.lip hs g ht hs' hf
  simpa only [Pi.sub_apply, z, sub_self, zero_smul, sub_zero, map_add,
    LinearMap.map_smul_of_tower, ← neg_sub s t, neg_smul,
    sub_neg_eq_add, ← sub_sub] using this

variable (hw : CompactWt hi lo) (hg : MapsOn T hi lo G)
variable (hc : EntryContinuousOn T G)
include hw hg hc

omit h in
private theorem small (hs : Icc a b ⊆ T) (hf : (wpg (Icc a b) hi).mem f)
    (ht : t ∈ Icc a b) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[Icc a b] t, PathBall (uIcc t s) (fixedQ lo)
      (fun u => f u - f t + (u-s) • G u (f t)) r := by
  have hv : Fits hi (f t) := pg_eval hf ht
  obtain ⟨R,hR⟩ := hg.ap (.const hv)
  obtain ⟨_,hf⟩ := hf
  have hf' := hw.tendsto (hf.cont t ht)
    (mem_of_superset self_mem_nhdsWithin fun _ hu => hf.bound _ hu)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhdsWithin_iff.mp (hf' _ (half_pos hr))
  have hc' : Tendsto (fun s => dist t s * R) (𝓝[Icc a b] t) (𝓝 0) := by
    have hs' : Tendsto (fun s => s) (𝓝[Icc a b] t) (𝓝 t) := nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := t)).dist hs').mul_const R
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ),
    hc'.eventually (gt_mem_nhds (half_pos hr))] with s hs' hδ' hsR
  have sub := uIcc_subset_Icc ht hs'
  refine ⟨hr.le, ((hf.cont.mono sub).sub continuousOn_const).add
    ((continuousOn_id.sub continuousOn_const).smul
      ((hc.cont_const hg hv).mono (sub.trans hs))), ?_⟩
  intro u hu
  have ud : dist u t < δ := by
    rw [dist_comm]
    exact (Real.dist_left_le_of_mem_uIcc hu).trans_lt
      (by rw [dist_comm]; exact hδ')
  have hu1 : Ball lo (f u - f t) (r/2) := h ⟨ud, sub hu⟩
  have hu2 := hR u (hs (sub hu))
  refine (hu1.add ((hu2.rsmul (u-s)).mono ?_)).mono (add_halves r).le
  rw [← Real.dist_eq]
  exact (mul_le_mul_of_nonneg_right (Real.dist_right_le_of_mem_uIcc hu)
    hu2.nonneg).trans (le_of_lt hsR)

/-- Duhamel identity, differential form. The residual trial trajectory
subtracts `(u-s) • f t`, leaving source small in low norm. -/
theorem duhamel (hs : Icc a b ⊆ T)
    (hy : TrajSol (fixedQ lo) a b (instant G) x f y)
    (hf : (wpg (Icc a b) hi).mem f) :
    PathDerivOn (Icc a b)
      (fun s => φ s b (y s)) (fun s => φ s b (f s)) := by
  intro i t ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hpos
  have hr : Tendsto (fun r => C * (C*r)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hh.const_mul C).const_mul C
  obtain ⟨r,hr0,hr'⟩ : ∃ r, 0 < r ∧ C * (C*r) < lo i * c :=
    (eventually_mem_nhdsWithin.and
      (hr.eventually (gt_mem_nhds (mul_pos (lo.pos i) hpos)))).exists
  filter_upwards [self_mem_nhdsWithin, small hw hg hc hs hf ht hr0] with s hs' hf'
  have he := h.rem hs hy ht hs' (hw.maps.ap (pg_eval hf ht)) hf'
  apply le_of_mul_le_mul_left _ (lo.pos i)
  rw [← mul_assoc]
  exact (he.coord i).trans (mul_le_mul_of_nonneg_right hr'.le (abs_nonneg _))

variable (hd : ∀ a b, a ≤ b → Icc a b ⊆ T → Bd hi hi (wpFlow (fixedQ lo) a b (instant G)) D)
include hd

private theorem upgrade_est (hs : Icc a b ⊆ T)
    (hy : TrajSol (fixedQ lo) a b (instant G) x f y)
    (hf : (wpg (Icc a b) hi).mem f)
    (hx : Ball hi x r) (ht : t ∈ Icc a b)
    {d : ℝ → ℝ} (hc' : ContinuousOn d (Icc a t))
    (hf' : ∀ u ∈ Icc a t, Ball hi (f u) (d u)) :
    Ball hi (y t) (D * (r + ∫ u in a..t, d u)) := by
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have sub' := sub.trans hs
  have he := (h.duhamel hw hg hc sub' (hy.restrict sub)
    (pg_mono hf sub)).mean_integral ht.1 (d := fun u => D * d u)
    (continuousOn_const.mul hc')
    (fun u hu => (hd u t hu.2 ((Icc_subset_Icc_left hu.1).trans sub')).ap (hf' u hu))
  rw [h.flow_self (hs ht) (pg_eval hy.mem ht), hy.init,
    intervalIntegral.integral_const_mul] at he
  have := ((hd a t ht.1 sub').ap hx).add he
  rwa [add_sub_cancel, ← mul_add] at this

/-- WP upgrade from homogeneous flow estimates. -/
theorem upgrade (hD : 0 ≤ D) : WPOn (fixedQ hi) T (instant G) D where
  nonneg := hD
  wp {a b} hab hs := {
    le := hab
    nonneg := hD
    good := fixedQ_good _ _
    est := fun hy hf hx ht hc' => h.upgrade_est hw hg hc hd hs
      ⟨hw.maps.wpg_mem hy.mem, hy.init, hy.deriv⟩ hf hx ht hc'
    ex := by
      intro x f hx hf
      obtain ⟨y,hy⟩ := (h.wp hab hs).ex (hw.maps.ap hx) (hw.maps.wpg_mem hf)
      refine ⟨y, ⟨FitsOn.wpg_mem ?_ (pg_cont hy.mem), hy.init, hy.deriv⟩⟩
      obtain ⟨r,hx⟩ := hx
      obtain ⟨s,hf⟩ := hf
      refine ⟨D * (r + (b-a) * s), fun t ht => ?_⟩
      have he := h.upgrade_est hw hg hc hd hs hy hf.mem hx ht continuousOn_const
        (fun u hu => hf.bound _ (Icc_subset_Icc_right ht.2 hu))
      rw [intervalIntegral.integral_const, smul_eq_mul] at he
      exact he.mono (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hf.nonneg)) hD)
  }

omit hd in
theorem upgrade_fin (hD : 0 ≤ D)
    (hb : ∀ a b, a ≤ b → Icc a b ⊆ T → ∀ x, FinSupp x → ∀ r,
      Ball hi x r → Ball hi (φ a b x) (D*r)) :
    WPOn (fixedQ hi) T (instant G) D := by
  refine h.upgrade hw hg hc (fun a b hab hs => ⟨hD, ?_⟩) hD
  intro x r hx
  exact .of_tendsto (hx.fits.tendsto_proj.map
    ((h.wp hab hs).flow_bd.maps.comp hw.maps)).tendsto
    (.of_forall fun S => hb a b hab hs _ (.proj_finset S x) r (hx.proj S))

end WPOn

/-! ## Kernel invariance -/

/-- Evolution respects the family of homogeneous constraints R t
(e.g. vanishing on spatial subdomain). -/
def LocalSol (w : Wt I) (a b : ℝ) (L : TrajOp I I)
    (R : ℝ → Arr I → Prop) : Prop :=
  ∀ ⦃x f y⦄, TrajSol (fixedQ w) a b L x f y →
    (wpg (Icc a b) w).mem f →
    R a x → (∀ t ∈ Icc a b, R t (f t)) → ∀ t ∈ Icc a b, R t (y t)

def LocalFlow (w : Wt I) (a b : ℝ) (L : TrajOp I I)
    (R : ℝ → Arr I → Prop) : Prop :=
  ∀ ⦃x⦄, Fits w x → R a x → R b (wpFlow (fixedQ w) a b L x)

/-- On the space at weight w, R is the kernel of P. -/
structure IsKernel (w : Wt I) (R : Arr I → Prop) (P : Op I I) : Prop where
  maps : Maps w w P
  iff {x : Arr I} : Fits w x → (R x ↔ P x = 0)

variable {R : ℝ → Arr I → Prop}

theorem LocalSol.mono (h : LocalSol w a b L R) (hle : w ≤ w') :
    LocalSol w' a b L R :=
  fun _ _ _ hy hf => h (hy.wmono hle) (wpg_mem_mono hf hle)

theorem LocalSol.flow (h : LocalSol w a b L R)
    (g : WP (fixedQ w) a b L C) (h0 : ∀ t ∈ Icc a b, R t 0) :
    LocalFlow w a b L R := by
  intro x hx hx'
  rw [wpFlow_apply]
  exact h (g.solve hx g.pgValid.zero_mem) g.pgValid.zero_mem hx' h0 b g.right

theorem LocalFlow.lower {hi lo : Wt I} (h : LocalFlow hi a b L R)
    (hle : lo ≤ hi)
    (gh : WP (fixedQ hi) a b L C) (gl : WP (fixedQ lo) a b L D)
    {P Q : Op I I} (ha : IsKernel lo (R a) P) (hb : IsKernel lo (R b) Q)
    (hP : Maps hi hi P) (hp : ∀ x, Fits hi x → R a (x - P x)) :
    LocalFlow lo a b L R := by
  intro x hx rx
  have px := (ha.iff hx).mp rx
  have hz := hx.tendsto_proj.sub (hx.tendsto_proj.map ha.maps)
  rw [px, sub_zero] at hz
  have g := gl.flow_bd.maps
  refine (hb.iff (g.ap hx)).mpr (tendsto_nhds_unique
    ((hz.map g).map hb.maps).tendsto (tendsto_const_nhds.congr ?_))
  intro S
  have hu := (FinSupp.proj_finset S x).fits hi
  have hv := hu.sub (hP.ap hu)
  refine ((hb.iff (g.ap (hv.wmono hle))).mp ?_).symm
  rw [gh.flow_eq_of_le gl hle hv]
  exact h hv (hp _ hu)

theorem PathDerivOn.eq_of_zero (h : PathDerivOn T y y') (hT : Convex ℝ T)
    (ha : a ∈ T) (hb : b ∈ T) (hz : ∀ t ∈ T, y' t = 0) : y a = y b := by
  have h' : BallOn T 1 y' 0 := fun t ht => hz t ht ▸ Ball.zero
  have he := h.mean hT h' hb ha
  rw [zero_mul] at he
  exact sub_eq_zero.mp he.eq_zero

theorem WPOn.localSol {hi lo : Wt I} (h : WPOn (fixedQ lo) T (instant G) C)
    (hw : CompactWt hi lo) (hg : MapsOn T hi lo G) (hc : EntryContinuousOn T G)
    (hk : ∀ t ∈ T, ∃ P, IsKernel lo (R t) P)
    (hl : ∀ a b, a ≤ b → Icc a b ⊆ T → LocalFlow lo a b (instant G) R)
    (hs : Icc a b ⊆ T) :
    LocalSol hi a b (instant G) R := by
  intro x f y hy hf rx rf t ht
  obtain ⟨P,hP⟩ := hk t (hs ht)
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have sub' := sub.trans hs
  have g := h.wp ht.1 sub'
  have hy' : TrajSol (fixedQ lo) a b (instant G) x f y :=
    ⟨hw.maps.wpg_mem hy.mem,hy.init,hy.deriv⟩
  have hd := h.duhamel hw hg hc sub' (hy'.restrict sub) (pg_mono hf sub)
  obtain ⟨r,hf'⟩ := hw.maps.wpg_mem (pg_mono hf sub)
  have hzero {s z} (hs : s ∈ Icc a t) (hz : Fits lo z) (rz : R s z) :
      P (wpFlow (fixedQ lo) s t (instant G) z) = 0 :=
    let hs' := (Icc_subset_Icc_left hs.1).trans sub'
    (hP.iff ((h.wp hs.2 hs').flow_bd.maps.ap hz)).mp (hl s t hs.2 hs' hz rz)
  have hd' := hP.maps.path hd (convex_Icc ..)
    ⟨C*r, fun s hs => (h.wp hs.2 ((Icc_subset_Icc_left hs.1).trans sub')).flow_bound
      (hf'.bound s hs)⟩
  have he := hd'.eq_of_zero (convex_Icc ..) g.right g.left (fun s hs =>
    hzero hs (pg_eval hf'.mem hs) (rf s (sub hs)))
  have ht' := pg_eval hy'.mem ht
  have ha := pg_eval hy'.mem (sub g.left)
  rw [h.flow_self (hs ht) ht', hzero g.left ha (hy.init.symm ▸ rx)] at he
  exact (hP.iff ht').mpr he

def cutGauge (w : Wt I) (r : Arr I → Prop) : Gauge (Arr I) :=
  ⟨fun x c => Ball w x c ∧ r x⟩

abbrev cutQ (w : Wt I) (R : ℝ → Arr I → Prop) : ℝ → Gauge (Arr I) :=
  fun t => cutGauge w (R t)

namespace IsKernel
variable {P : Op I I} {r : Arr I → Prop} (h : IsKernel w r P)
include h

theorem zero : r 0 := (h.iff .zero).mpr (map_zero _)

theorem add {z} (hx : Fits w x) (hz : Fits w z) (rx : r x) (rz : r z) : r (x+z) := by
  rw [h.iff (hx.add hz), map_add, (h.iff hx).mp rx, (h.iff hz).mp rz, add_zero]

theorem valid : (cutGauge w r).Valid where
  nonneg _ _ hx := hx.1.nonneg
  mono _ _ _ hx he := ⟨hx.1.mono he, hx.2⟩
  closed _ _ hx := ⟨(wg_valid w).closed (fun _ hs => (hx _ hs).1),
    (hx _ (lt_add_one _)).2⟩
  zero := ⟨.zero, h.zero⟩
  add _ _ _ _ hx hy := ⟨hx.1.add hy.1, h.add hx.1.fits hy.1.fits hx.2 hy.2⟩
  smul c _ _ hx := by
    refine ⟨hx.1.rsmul c, (h.iff (hx.1.rsmul c).fits).mpr ?_⟩
    rw [LinearMap.map_smul_of_tower, (h.iff hx.1.fits).mp hx.2, smul_zero]

theorem closed (C : ℝ) : IsClosed {x | cutGauge w r x C} := by
  rw [isClosed_iff_forall_filter]
  intro x l _ hl hx
  have hx' : Tendsto (fun z => z) l (𝓝 x) := hx
  have hr := le_principal_iff.mp hl
  have hb : ∀ᶠ z in l, Ball w z C := mem_of_superset hr (fun _ hz => hz.1)
  have bx := Ball.of_tendsto hx' hb
  exact ⟨bx, (h.iff bx.fits).mpr (tendsto_nhds_unique (h.maps.tendsto hx' hb)
    (tendsto_const_nhds.congr' (mem_of_superset hr
      (fun _ hz => ((h.iff hz.1.fits).mp hz.2).symm))))⟩

end IsKernel

theorem cutQ_good (hk : ∀ t ∈ T, ∃ P, IsKernel w (R t) P) :
    PathGood T (cutQ w R) where
  valid t ht := (hk t ht).choose_spec.valid
  smul t ht c _ _ hx := by
    obtain ⟨P,hP⟩ := hk t ht
    refine ⟨hx.1.smul c, (hP.iff (hx.1.smul c).fits).mpr ?_⟩
    rw [map_smul, (hP.iff hx.1.fits).mp hx.2, smul_zero]
  closed t ht := (hk t ht).choose_spec.closed
  coord i :=
    let ⟨_,hc⟩ := (fixedQ_good T w).coord i
    ⟨_, fun t ht _ _ hx => hc t ht hx.1⟩

theorem pg_cut_mem :
    (pg T (cutQ w R)).mem y ↔ (wpg T w).mem y ∧ ∀ t ∈ T, R t (y t) := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨⟨r, h.nonneg, h.cont, fun t ht => (h.bound t ht).1⟩, fun t ht => (h.bound t ht).2⟩
  · rintro ⟨⟨r,h⟩,g⟩
    exact ⟨r, h.nonneg, h.cont, fun t ht => ⟨h.bound t ht, g t ht⟩⟩

theorem TrajSol.of_cut (hy : TrajSol (cutQ w R) a b L x f y) :
    TrajSol (fixedQ w) a b L x f y :=
  ⟨(pg_cut_mem.mp hy.mem).1, hy.init, hy.deriv⟩

theorem WP.cut (h : WP (fixedQ w) a b L C)
    (hk : ∀ t ∈ Icc a b, ∃ P, IsKernel w (R t) P)
    (hl : LocalSol w a b L R) :
    WP (cutQ w R) a b L C where
  le := h.le
  nonneg := h.nonneg
  good := cutQ_good hk
  est := fun hy hf hx ht hd hf' =>
    ⟨h.est hy.of_cut (pg_cut_mem.mp hf).1 hx.1 ht hd (fun t ht => (hf' t ht).1),
      (pg_cut_mem.mp hy.mem).2 _ ht⟩
  ex := by
    rintro x f ⟨_,hx,rx⟩ hf
    obtain ⟨hf,rf⟩ := pg_cut_mem.mp hf
    obtain ⟨y,hy⟩ := h.ex hx.fits hf
    exact ⟨y, pg_cut_mem.mpr ⟨hy.mem, hl hy hf rx rf⟩, hy.init, hy.deriv⟩

theorem WP.localSol (h : WP (fixedQ w) a b L C)
    (g : WP (cutQ w R) a b L D) : LocalSol w a b L R := by
  rintro x f y hy hf rx rf t ht
  obtain ⟨_,hx⟩ : Fits w x := hy.init ▸ pg_eval hy.mem h.left
  obtain ⟨z,hz⟩ := g.ex ⟨_, hx, rx⟩ (pg_cut_mem.mpr ⟨hf,rf⟩)
  exact h.unique hz.of_cut hy ht ▸ (pg_cut_mem.mp hz.mem).2 t ht

theorem LocalSol.perturb (hl : LocalSol w a b L R) (h : WP (fixedQ w) a b L C)
    (hk : ∀ t ∈ Icc a b, ∃ P, IsKernel w (R t) P)
    (hb : MapsOn (Icc a b) w w G)
    (hc : ∀ y, (wpg (Icc a b) w).mem y → ContinuousOn (instant G y) (Icc a b))
    (hg : ∀ t ∈ Icc a b, ∀ x, Fits w x → R t x → R t (G t x)) :
    LocalSol w a b (L + instant G) R := by
  obtain ⟨D,hD,hb⟩ := hb.pos_bound
  refine (h.perturb (.of_instant hD.le (fun t ht _ _ hx => (hb t ht).ap hx) hc)).localSol
    ((h.cut hk hl).perturb (.of_instant hD.le ?_ ?_))
  · exact fun t ht _ _ hx => ⟨(hb t ht).ap hx.1, hg t ht _ hx.1.fits hx.2⟩
  · exact fun y hy => hc y (pg_cut_mem.mp hy).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
