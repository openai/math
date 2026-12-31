module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Skew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Principal data off the characteristic and on it

We construct the elliptic supplement of the solver (V.D2). At a given
spacetime covector, we want to solve an inhomogeneous principal equation
in first-order form. The permission to solve using both signs of the
covector for real forcing, and the auxiliary forcing that can be generated
by half-wave evolution defect, make this underdetermined elliptic.
We implement it with a determinant weighting for the two signs.
Then we prove estimates for all the principal data, also the on-shell
frames and solvers, as functions of metric, gauge data and frequencies.
To facilitate their Taylor variations we give estimates using the chord
twice. Finally some elementary real/complex linear algebra of the system
and the Taylor comparison with shifted metric for its coefficient blocks,
to be used in recovering accurate subprincipal data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

local notation "G" => Ten ℝ

public section
open scoped Ultra.Grow

namespace Rim

open Chief Bichar Render.Gravity

/-! ## Two-sign Gram construction -/

@[expose] public section

abbrev Part := ℝ × Lift ℝ × M

/-- Success solving one part (the first component) of the source.
Second component: elliptic supplement for the synthesis.
Third component: the evolution defect in the natural coordinates. -/
def Fits (g : G) (b : Block) (ρ : ℝ) (κ : T) (p : Part) : Prop :=
  K (linA g b) ρ κ * p.2.1 + Q ρ * J g b ρ (sp κ) * p.2.2 = p.1 • feed

def scale (a : ℝ) (p : Part) : Part :=
  (p.1, (a^2)⁻¹ • (spin a * p.2.1), (√a)⁻¹ • p.2.2)

/-- The extra columns need only be used near the cone. -/
def score (g : G) (κ : T) : ℝ := (sp κ ⬝ᵥ sp κ) - quadChar g κ ^ 2

def cut (g : G) (κ : T) : ℝ := Real.smoothTransition (score g κ)

def matK (g : G) (b : Block) (ρ : ℝ) (κ : T) : Square ℝ :=
  K (linA g b) ρ κ

def extra (g : G) (b : Block) (ρ : ℝ) (κ : T) : Lift ℝ :=
  cut g κ • (Q ρ * J g b ρ (sp κ))

def gram (g : G) (b : Block) (ρ : ℝ) (κ : T) : Square ℝ :=
  let k := matK g b ρ κ
  let e := extra g b ρ κ
  k * kᵀ + e * eᵀ

variable (g : G) (b : Block) (ρ : ℝ) (κ : T)

def wt : ℝ := (gram g b ρ κ).det

def total : ℝ := wt g b ρ κ ^ 2 + wt g b ρ (-κ) ^ 2

def rhs : Lift ℝ :=
  (wt g b ρ κ / total g b ρ κ) • ((gram g b ρ κ).adjugate * feed)

def rawPart : Part :=
  let z := rhs g b ρ κ
  (wt g b ρ κ ^ 2 / total g b ρ κ, (matK g b ρ κ)ᵀ * z,
    cut g κ • ((extra g b ρ κ)ᵀ * z))

/-- Homogeneous solver supplement at the covector κ. Spatial frequency
for the frame is implicitly `sp κ`. -/
def part : Part := scale (rad κ) (rawPart g b ρ (dir κ))

end

private theorem gram_ne {k : Square ℝ} {e : Lift ℝ}
    {u : Square ℝ} {v : Matrix SymIx JetIx ℝ}
    (h : k * u + e * v = 1) :
    (k * kᵀ + e * eᵀ).det ≠ 0 := by
  intro hn
  obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr hn
  have he' := congrArg (x ⬝ᵥ ·) he
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    dotProduct_mulVec x, mulVec_transpose, mulVec_transpose, dotProduct_zero] at he'
  have pos {ι : Type} [Fintype ι] (y : ι → ℝ) : 0 ≤ y ⬝ᵥ y :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [add_eq_zero_iff_of_nonneg (pos _) (pos _), dotProduct_self_eq_zero,
    dotProduct_self_eq_zero] at he'
  apply hx
  rw [← vecMul_one x, ← h, vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul,
    he'.1, he'.2, zero_vecMul, zero_vecMul, add_zero]

variable {g : G} {b : Block} {ρ : ℝ} {κ : T}

theorem vertical (hs : Sliced (EAlg.mat g)) (hn : κ ≠ 0)
    (hs0 : sp κ = 0) : score g κ < 0 := by
  have hq : quadChar g κ ≠ 0 := fun e => hs.sp_ne_zero_of_null e hn hs0
  rw [score, hs0, dotProduct_zero]
  exact sub_neg.mpr (sq_pos_of_ne_zero hq)

section

variable [PolarBase]

private theorem wt_ne (h : GoodPair g b) (hr : ρ ≠ 0) (hn : κ ≠ 0)
    (hle : ((EAlg.mat g)⁻¹ *ᵥ κ) 0 ≤ 0) : wt g b ρ κ ≠ 0 := by
  by_cases hq : quadChar g κ = 0
  case neg =>
    obtain ⟨u, hu⟩ := elliptic h hr hn hq
    exact gram_ne (u := u) (v := 0) (by rw [Matrix.mul_zero, add_zero]; exact hu)
  have hk := h.sliced.sp_ne_zero_of_null hq hn
  have hc : cut g κ ≠ 0 := by
    refine (Real.smoothTransition.pos_of_pos ?_).ne'
    rw [score, hq, ← rad_sq, sq 0, zero_mul, sub_zero]
    exact pow_pos ((norm_pos_iff.mpr hk).trans_le (norm_le_rad _)) _
  have hs := (span h hr hk).solve
  rw [wav_eq, h.sliced.minCov_sp_of_null hq hle] at hs
  refine gram_ne (u := S g b ρ (sp κ)) (v := (cut g κ)⁻¹ • (-L g b ρ (sp κ))) ?_
  rw [matK, hs, extra, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hc,
    Matrix.mul_neg, add_neg_cancel_right]

theorem total_ne (h : GoodPair g b) (hr : ρ ≠ 0) (hn : κ ≠ 0) : total g b ρ κ ≠ 0 := by
  rw [total]
  rcases le_total (((EAlg.mat g)⁻¹ *ᵥ κ) 0) 0 with hle | hge
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (wt_ne h hr hn hle)) (sq_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (wt_ne h hr
      (neg_ne_zero.mpr hn) (by rw [mulVec_neg, Pi.neg_apply]; exact neg_nonpos.mpr hge)))).ne'

end

theorem fits_raw (g : G) (b : Block) (ρ : ℝ) (κ : T) : Fits g b ρ κ (rawPart g b ρ κ) := by
  dsimp only [Fits, rawPart]
  rw [Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.add_mul]
  change gram g b ρ κ * rhs g b ρ κ = _
  rw [rhs, Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, wt, sq, div_mul_eq_mul_div]

theorem raw_zero (b : Block) (ρ : ℝ) (hv : score g κ ≤ 0) :
    (rawPart g b ρ κ).2.2 = 0 := by
  dsimp only [rawPart, cut]
  rw [Real.smoothTransition.zero_of_nonpos hv, zero_smul]

theorem scale_mul {a r : ℝ} (ha : 0 ≤ a) (p : Part) :
    scale (a*r) p = scale a (scale r p) := by
  have hh : spin (a*r) = spin a * spin r := by
    refine pick_ext fun d => ?_
    rw [pick_spin, ← Matrix.mul_assoc, pick_spin, Matrix.smul_mul, pick_spin, smul_smul, mul_pow]
  dsimp only [scale]
  rw [Matrix.mul_smul, smul_smul, smul_smul, mul_pow, mul_inv, Real.sqrt_mul ha, mul_inv,
    hh, Matrix.mul_assoc]

theorem part_scale (g : G) (b : Block) (ρ : ℝ) (κ : T) {a : ℝ} (ha : 0 < a) :
    part g b ρ (a • κ) = scale a (part g b ρ κ) := by
  rw [part, part, dir_smul ha, rad_smul, abs_of_pos ha, scale_mul ha.le]

theorem part_zero (b : Block) (ρ : ℝ) (hv : score g (dir κ) ≤ 0) :
    (part g b ρ κ).2.2 = 0 := by
  dsimp only [part, scale]
  rw [raw_zero b ρ hv, smul_zero]

private theorem dir_ne (hn : κ ≠ 0) : dir κ ≠ 0 := fun he =>
  hn ((rad_smul_dir κ).symm.trans (by rw [he, smul_zero]))

section

variable [PolarBase]

theorem Fits.smul {p : Part} (hf : Fits g b ρ κ p) (h : GoodPair g b)
    (hv : sp κ = 0 → p.2.2 = 0) {a : ℝ} (ha : 0 < a) :
    Fits g b ρ (a • κ) (scale a p) := by
  have he :
      Q ρ * J g b ρ (a • sp κ) * ((√a)⁻¹ • p.2.2) =
      (a^2)⁻¹ • (twirl a * (Q ρ * J g b ρ (sp κ) * p.2.2)) := by
    by_cases hk : sp κ = 0
    · simp only [hv hk, smul_zero, Matrix.mul_zero]
    rw [J_scale h hk ha, ← Matrix.mul_assoc (twirl a), ← Matrix.mul_assoc (twirl a), Q_spin]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]
    rw [← mul_inv, Real.mul_self_sqrt ha.le, sq, mul_inv, mul_assoc, inv_mul_cancel₀ ha.ne',
      mul_one]
  dsimp only [Fits, scale]
  rw [sp_smul, he, Matrix.mul_smul, ← Matrix.mul_assoc, K_spin, Matrix.mul_assoc,
    ← smul_add, ← Matrix.mul_add]
  unfold Fits at hf
  rw [hf, Matrix.mul_smul, twirl_feed, smul_comm, inv_smul_smul₀ (pow_ne_zero _ ha.ne')]

theorem fits_part (h : GoodPair g b) (hn : κ ≠ 0) :
    Fits g b ρ κ (part g b ρ κ) := by
  have hf := (fits_raw g b ρ (dir κ)).smul h
    (fun hs => raw_zero b ρ (vertical h.sliced (dir_ne hn) hs).le) (rad_pos_iff.mpr hn)
  rw [rad_smul_dir] at hf
  exact hf

theorem split_part (h : GoodPair g b) (hr : ρ ≠ 0) (hn : κ ≠ 0) :
    (part g b ρ κ).1 + (part g b ρ (-κ)).1 = 1 := by
  dsimp only [part, scale, rawPart]
  have he : total g b ρ (-dir κ) = total g b ρ (dir κ) := by
    rw [total, total, neg_neg, add_comm]
  rw [dir_neg, he, ← add_div]
  exact div_self (total_ne h hr (dir_ne hn))

end

end Rim

namespace Rim
open SmoothBranching.Extensions

open Chief

/-! ## Smoothness of elliptic supplement -/

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : Z} {g : Z → G} {b : Z → Block} {ρ : Z → ℝ} {κ : Z → T}
  (hg : ContDiffAt ℝ ∞ g x) (hb : ContDiffAt ℝ ∞ b x)
  (hr : ContDiffAt ℝ ∞ ρ x) (hk : ContDiffAt ℝ ∞ κ x)
  (h : GoodPair (g x) (b x)) (hr0 : ρ x ≠ 0) (hn : κ x ≠ 0)

-- Keeping the index types general lets the checker use smoothness of the
-- adjugate without expanding its entries for a concrete matrix size.

private theorem weighted_adjugate_cd {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m]
    {a : Z → ℝ} {q : Z → Matrix ι ι ℝ} (f : Matrix ι m ℝ)
    (ha : ContDiffAt ℝ ∞ a x) (hq : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun y => a y • ((q y).adjugate * f)) x :=
  ha.smul ((contDiff_adjugate.contDiffAt.comp x hq).matrix_mul contDiffAt_const)

include hg hk h

theorem score_cd : ContDiffAt ℝ ∞ (fun y => score (g y) (κ y)) x :=
  (hk.sp.dotProduct hk.sp).sub ((quadChar_cd hg hk h.regular).pow _)

private theorem cut_cd : ContDiffAt ℝ ∞ (fun y => cut (g y) (κ y)) x :=
  Real.smoothTransition.contDiff.contDiffAt.comp x (score_cd hg hk h)

include hb hr

private theorem matK_cd : ContDiffAt ℝ ∞ (fun y => matK (g y) (b y) (ρ y) (κ y)) x :=
  K_cd (A_cd hg hb h) hr hk

variable [PolarBase]
include hn

private theorem extra_cd : ContDiffAt ℝ ∞ (fun y => extra (g y) (b y) (ρ y) (κ y)) x := by
  by_cases hs : sp (κ x) = 0
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(score_cd hg hk h).continuousAt.eventually (gt_mem_nhds
      (vertical h.sliced hn hs))] with y hy
    rw [extra, cut, Real.smoothTransition.zero_of_nonpos (le_of_lt hy), zero_smul]
  · exact (cut_cd hg hk h).smul ((Q_cd hr).matrix_mul (J_cd hg hb hr hk.sp h hs))

private theorem gram_cd : ContDiffAt ℝ ∞ (fun y => gram (g y) (b y) (ρ y) (κ y)) x :=
  have hm := matK_cd hg hb hr hk h
  have he := extra_cd hg hb hr hk h hn
  (hm.matrix_mul hm.matrix_transpose).add (he.matrix_mul he.matrix_transpose)

include hr0

private theorem rawPart_cd :
    ContDiffAt ℝ ∞ (fun y => rawPart (g y) (b y) (ρ y) (κ y)) x := by
  have q := gram_cd hg hb hr hk h hn
  have w := q.matrix_det
  have t : ContDiffAt ℝ ∞ (fun y => total (g y) (b y) (ρ y) (κ y)) x :=
    (w.pow _).add
      (((gram_cd hg hb hr hk.neg h (neg_ne_zero.mpr hn)).matrix_det).pow _)
  have tn := total_ne h hr0 hn
  have r : ContDiffAt ℝ ∞ (fun y => rhs (g y) (b y) (ρ y) (κ y)) x :=
    weighted_adjugate_cd feed (w.div t tn) q
  exact ((w.pow _).div t tn).prodMk
    (((matK_cd hg hb hr hk h).matrix_transpose.matrix_mul r).prodMk
      ((cut_cd hg hk h).smul ((extra_cd hg hb hr hk h hn).matrix_transpose.matrix_mul r)))

theorem part_cd : ContDiffAt ℝ ∞ (fun y => part (g y) (b y) (ρ y) (κ y)) x := by
  have p := rawPart_cd hg hb hr ((contDiffAt_dir hn).comp x hk) h hr0 (dir_ne hn)
  have ha := (contDiffAt_rad hn).comp x hk
  have hn := rad_pos_iff.mpr hn
  exact p.fst.prodMk
    ((((ha.pow _).inv (pow_ne_zero _ hn.ne')).smul
      ((spin_cd ha).matrix_mul p.snd.fst)).prodMk
      (((ha.sqrt hn.ne').inv (Real.sqrt_pos.mpr hn).ne').smul p.snd.snd))

attribute [irreducible] part

end Rim

/-! ## Joint estimates -/

open Chief

@[expose] public section

abbrev Point (n : ℕ) := ((G × Block) × ℝ) × V n

variable {n : ℕ}

def coords (g : G) (b : Block) (ρ : ℝ) (κ : V n) : Point n := (((g, b), ρ), κ)

def domain (n : ℕ) : Set (Point n) :=
  ({p | GoodPair p.1 p.2} ×ˢ {ρ | ρ ≠ 0}) ×ˢ {κ | κ ≠ 0}

def stretch (a : ℝ) (p : Point n) : Point n := (p.1, a • p.2)

/-- Tuple of all principal choices for evolution, including the lifted
covector. -/
abbrev Compass := T × (Lift ℝ × M) × (Matrix SymIx JetIx ℝ × Square ℝ)

def orient (p : Point 3) : Compass :=
  let g := p.1.1.1
  let b := p.1.1.2
  let ρ := p.1.2
  let k := p.2
  (Bichar.wav (EAlg.mat g) k, (J g b ρ k, P g b k), L g b ρ k, S g b ρ k)

/-- Elliptic supplement data. -/
def splitOff (p : Point 4) : Rim.Part :=
  Rim.part p.1.1.1 p.1.1.2 p.1.2 p.2

structure Located (b : Budget) (p : Hy (Point n)) : Prop where
  lo : sharp ≤ b
  pair : Halo 2 {z | GoodPair z.1 z.2} p.1.1
  rho : Halo 2 {r | r ≠ 0} p.1.2
  freq : ‖p.2‖ ≐[b] 1

end

private def rescale (a : ℝ) (p : Compass) : Compass :=
  (a • p.1,
   ((√a)⁻¹ • (spin a * p.2.1.1), p.2.1.2),
   (√a * a) • (p.2.2.1 * twirl a⁻¹),
   spin a * p.2.2.2 * twirl a⁻¹)

section

variable [PolarBase]

theorem orient_cd (p : Point 3) (hp : p ∈ domain 3) :
    ContDiffAt ℝ ∞ orient p := by
  obtain ⟨⟨h, hr⟩, hn⟩ := hp
  have hi : ContDiffAt ℝ ∞ (fun q => q) p := contDiffAt_id
  have hg := hi.fst.fst.fst
  have hb := hi.fst.fst.snd
  have ht := hi.fst.snd
  have hk := hi.snd
  exact (wav_cd hg hk hn h.sliced).prodMk
    (((J_cd hg hb ht hk h hn).prodMk (P_cd hg hb hk h hn)).prodMk
      ((L_cd hg hb ht hk h hr hn).prodMk (S_cd hg hb ht hk h hr hn)))

theorem splitOff_cd (p : Point 4) (hp : p ∈ domain 4) :
    ContDiffAt ℝ ∞ splitOff p :=
  have hi : ContDiffAt ℝ ∞ (fun q => q) p := contDiffAt_id
  Rim.part_cd hi.fst.fst.fst hi.fst.fst.snd hi.fst.snd hi.snd hp.1.1 hp.1.2 hp.2

private theorem orient_stretch (a : ℝ) (ha : 0 < a) (p : Point 3) (hp : p ∈ domain 3) :
    orient (stretch a p) = rescale a (orient p) := by
  have h : GoodPair _ _ := hp.1.1
  dsimp only [orient, stretch, rescale]
  rw [PolarBase.wav_smul h.sliced hp.2 ha, J_scale h hp.2 ha, P_scale h hp.2 ha,
    L_scale h hp.2 ha, S_scale h hp.2 ha]

theorem open_domain (n : ℕ) : IsOpen (domain n) :=
  (PolarBase.open_pair.prod isOpen_ne).prod isOpen_ne

end

variable {b : Budget} {n : ℕ} {p : Hy (Point n)}

theorem radial (ξ : Hy (V n)) : rad ξ ≐ ‖ξ‖ := by
  have h : Ev (‖ξ‖ ≤ rad ξ ∧ rad ξ ≤ Real.sqrt n * ‖ξ‖) :=
    .of_forall ⟨norm_le_rad ξ, rad_le ξ⟩
  ugrow [h]

theorem Located.perturb (hp : Located b p) {q : Hy (Point n)}
    (hq : dist q p ≺[b] 1) : Located b q := by
  have hi : Ev (0 ≤ dist q.1.1 p.1.1 ∧ 0 ≤ dist q.1.2 p.1.2 ∧
      dist q.1.1 p.1.1 ≤ dist q p ∧ dist q.1.2 p.1.2 ≤ dist q p ∧ dist q.2 p.2 ≤ dist q p) := by
    refine .of_forall (fun [_] => ⟨dist_nonneg, dist_nonneg, ?_⟩)
    rw [Prod.dist_eq (x := q), Prod.dist_eq (x := q.1)]
    exact ⟨(le_max_left ..).trans (le_max_left ..), (le_max_right ..).trans (le_max_left ..),
      le_max_right ..⟩
  refine ⟨hp.lo, hp.pair.perturb ?_, hp.rho.perturb ?_, ?_⟩
  · ugrow [hq, hp.lo, hi]
  · ugrow [hq, hp.lo, hi]
  · have h : Ev (|‖q.2‖ - ‖p.2‖| ≤ dist q.2 p.2) :=
      .of_forall (by intro; rw [dist_eq_norm]; exact abs_norm_sub_norm_le ..)
    ugrow [hp.freq, hq, h, hi]

theorem Located.norm (hp : Located b p) : ‖p‖ ≲[b] 1 := by
  have hi : Ev (‖p‖ ≤ ‖p.1‖ + ‖p.2‖) := by
    refine .of_forall ?_
    intro
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h : ‖p.1‖ ≲[sharp] 1 := (hp.pair.prod hp.rho).bound
  ugrow [h, hp.freq, hp.lo, hi]

theorem Located.ne (hp : Located b p) : Ev (p.2 ≠ 0) :=
  (by ugrow [hp.freq] : Ev (0 < ‖p.2‖)).mono fun h => norm_pos_iff.mp h

theorem Located.mem [PolarBase] (hp : Located b p) : Ev (p ∈ domain n) :=
  ((hp.pair.mem PolarBase.open_pair).and (hp.rho.mem isOpen_ne)).and hp.ne

theorem Located.rad (hp : Located b p) :
    Ev (0 < SmoothBranching.rad p.2) ∧ SmoothBranching.rad p.2 ≐[b] 1 :=
  ⟨hp.ne.mono (fun h => rad_pos_iff.mpr h), by ugrow [hp.freq, radial p.2]⟩

theorem Located.halo (hp : Located b p) :
    Halo 2 (domain n) (p.1, dir p.2) := by
  have h : ‖dir p.2‖ ≐[sharp] 1 := by
    ugrow [radial (dir p.2), hp.ne.mono (fun h => rad_dir h)]
  exact (hp.pair.prod hp.rho).prod ((Halo.univ_of_norm h.1).punctured h.2)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smul_soft {a : Hy ℝ} (ha : a ≲[b] 1)
    {f : Hy (Point n → E)} (hf : AllJetAt b 1 f p) :
    AllJetAt b 1 (fun q => a • f q) p := by
  simpa only [one_mul] using hf.const_smul ha

private theorem transport [PolarBase] (hp : Located b p)
    (f : Point n → E) (S : ℝ → E → E)
    (hf : ∀ p ∈ domain n, ContDiffAt ℝ ∞ f p)
    (hs : ∀ a, 0 < a → ∀ p ∈ domain n, f (stretch a p) = S a (f p))
    (hj : ∀ {a : Hy ℝ} {g : Hy (Point n → E)}, Ev (0 < a) → a ≐[b] 1 →
      AllJetAt b 1 g p → AllJetAt b 1 (fun q => S a (g q)) p) :
    AllJetAt b 1 f p := by
  let r : Hy ℝ := rad p.2
  have hr : Ev (0 < r) ∧ r ≐[b] 1 := hp.rad
  have hh : Halo 2 (domain n) (stretch r⁻¹ p) := hp.halo
  have hi := AllJetAt.id hp.norm
  have ht : AllJetAt b 1 (stretch r⁻¹) p :=
    hi.fst.prodMk (smul_soft (a := r⁻¹) (by ugrow [hr]) hi.snd)
  refine (hj hr.1 hr.2 (ht.comp_left ((hh.allJetAt hf).mono_budget hp.lo))).congr ?_
  filter_upwards [hr.1, hh.mem (open_domain n)] with i hr hmem
  have hcont : Continuous (stretch (n := n) r⁻¹) :=
    by unfold stretch; fun_prop
  filter_upwards [hcont.continuousAt ((open_domain n).mem_nhds hmem)] with q hq
  rw [← hs r hr (stretch r⁻¹ q) hq, show stretch r (stretch r⁻¹ q) = q by
    simp only [stretch, smul_inv_smul₀ hr.ne']]

end

private theorem mat_soft {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    {f : Hy (Point n → Matrix ι κ ℝ)} {g : Hy (Point n → Matrix κ μ ℝ)}
    (hf : AllJetAt b 1 f p) (hg : AllJetAt b 1 g p) :
    AllJetAt b 1 (fun q => f q * g q) p := by
  simpa only [one_mul] using!
    hf.bilinear isBoundedBilinearMap_matrix_mul.toContinuousLinearMap hg

private theorem diag_soft {a : Hy ℝ} (ha : a ≲[b] 1)
    (k : DiffSlot → ℕ) :
    AllJetAt b 1 (fun _ => (pack fun d => a ^ k d • pick d : Square ℝ)) p := by
  let L : (DiffSlot → Matrix SymIx JetIx ℝ) →ₗ[ℝ] Square ℝ :=
    { toFun := pack, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h : AllJetAt b 1 (fun _ d => a ^ k d • pick (R := ℝ) d) p :=
    AllJetAt.pi fun d =>
      smul_soft (a := a ^ k d) (by simpa only [one_pow] using ha.pow (k d))
        (AllJetAt.const (.const _))
  exact h.map L.toContinuousLinearMap

section

variable [PolarBase]

theorem Located.orient_jet {p : Hy (Point 3)} (hp : Located b p) :
    AllJetAt b 1 orient p := by
  refine transport hp _ _ orient_cd orient_stretch ?_
  intro a g ha ha' hg
  have hs : AllJetAt b 1 (fun _ => spin a) p :=
    diag_soft ha'.1 DiffSlot.order
  have ht : AllJetAt b 1 (fun _ => twirl a⁻¹) p :=
    diag_soft (a := a⁻¹) (by ugrow [ha, ha']) grade
  have hr : √a ≐[b] 1 := by ugrow [ha, ha']
  refine (smul_soft ha'.1 hg.fst).prodMk (.prodMk (.prodMk ?_ hg.snd.fst.snd) (.prodMk ?_ ?_))
  · exact smul_soft (a := (√a)⁻¹) (by ugrow [hr]) (mat_soft hs hg.snd.fst.fst)
  · exact smul_soft (a := √a * a) (by ugrow [hr, ha']) (mat_soft hg.snd.snd.fst ht)
  · exact mat_soft (mat_soft hs hg.snd.snd.snd) ht

theorem Located.splitOff_jet {p : Hy (Point 4)} (hp : Located b p) :
    AllJetAt b 1 splitOff p := by
  refine transport hp _ Rim.scale splitOff_cd (fun _ ha _ _ => Rim.part_scale _ _ _ _ ha) ?_
  intro a g ha ha' hg
  have hs : AllJetAt b 1 (fun _ => spin a) p :=
    diag_soft ha'.1 DiffSlot.order
  refine hg.fst.prodMk (.prodMk ?_ ?_)
  · exact smul_soft (a := (a^2)⁻¹) (by ugrow [ha, ha']) (mat_soft hs hg.snd.fst)
  · exact smul_soft (a := (√a)⁻¹) (by ugrow [ha, ha']) hg.snd.snd

omit [PolarBase] in
theorem Located.vertical {p : Hy (Point 4)} (hp : Located b p)
    (hs : ‖sp p.2‖ ≺[b] 1) :
    Ev (∀ᶠ q in 𝓝 p, (splitOff q).2.2 = 0) := by
  have hz : Halo 2 {k | k = 0} (sp (dir p.2)) := by
    refine (Halo.const (a := 0) (s := {k | k = 0}) rfl).perturb ?_
    simp only [dist_zero_right, dir, sp_smul, norm_smul]
    ugrow [hp.rad, hp.lo, hs]
  have he := hp.halo.preimage (f := fun q => sp q.2)
    (fun _ _ => (continuous_sp.comp continuous_snd).continuousAt) hz
  let test (q : Point 4) := Rim.score q.1.1.1 q.2
  have hlt : Ev (∀ᶠ q in 𝓝 (p.1, dir p.2), test q < 0) := by
    refine (hp.halo.inter he).ev (p := fun z => ∀ᶠ q in 𝓝 z, test q < 0) fun x hx => ?_
    rw [eventually_eventually_nhds]
    have hi : ContDiffAt ℝ ∞ (fun y => y) x := contDiffAt_id
    have h : GoodPair _ _ := hx.1.1.1
    have ht : ContDiffAt ℝ ∞ test x :=
      Rim.score_cd (b := fun y => y.1.1.2) hi.fst.fst.fst hi.snd h
    exact ht.continuousAt.eventually (gt_mem_nhds (Rim.vertical h.sliced hx.1.2 hx.2))
  filter_upwards [hlt, hp.ne] with i hlt hn
  have ht : ContinuousAt (fun q => (q.1, dir q.2)) p :=
    continuousAt_fst.prodMk (((contDiffAt_dir (k := ∞) hn).comp p contDiffAt_snd).continuousAt)
  filter_upwards [ht.eventually hlt] with q hq
  exact Rim.part_zero _ _ hq.le

end

/-! ## Taylor estimates -/

section

variable {E F Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Order-zero jets throughout a budget's infinitesimal neighborhood. -/
@[expose] def Booth (b : Budget) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ y : Hy E, dist y x ≺[b] 1 → AllJetAt b 1 f y

namespace Booth

variable {x : Hy E} {f : Hy (E → F)}

theorem of_halo (hb : sharp ≤ b) {s : Set E} (hx : Halo 2 s x) (g : E → F)
    (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g x) : Booth b g x :=
  fun _ hy => ((hx.perturb (by ugrow [hb, hy])).allJetAt hg).mono_budget hb

theorem jet (h : Booth b f x) : AllJetAt b 1 f x :=
  h _ (by simp only [dist_self]; ugrow [])

protected theorem fderiv (h : Booth b f x) : Booth b (fderiv ℝ f) x :=
  fun _ hy => (h _ hy).fderiv

theorem segment_jet (h : Booth b f x) {y z w : Hy E}
    (hy : dist y x ≺[b] 1) (hz : dist z x ≺[b] 1) (hw : Ev (w ∈ segment ℝ y z)) :
    AllJetAt b 1 f w := by
  have hd : Ev (0 ≤ dist w x ∧ dist w x ≤ dist y x + dist z x) :=
    hw.mono fun hw => ⟨dist_nonneg, (convex_closedBall x _).segment_subset
      (Metric.mem_closedBall.mpr (le_add_of_nonneg_right dist_nonneg))
      (Metric.mem_closedBall.mpr (le_add_of_nonneg_left dist_nonneg)) hw⟩
  exact h _ (by ugrow [hy, hz, hd])

private theorem chord_booth (h : Booth b f x) : Booth b (chord f) (x,x) := by
  intro y hy
  have hfst : dist y.1 x ≺[b] 1 := by
    have hi : Ev (0 ≤ dist y.1 x ∧ dist y.1 x ≤ dist y (x,x)) := .of_forall
      ⟨dist_nonneg, (Prod.dist_eq (x := y)).symm ▸ le_max_left ..⟩
    ugrow [hy, hi]
  have hsnd : dist y.2 x ≺[b] 1 := by
    have hi : Ev (0 ≤ dist y.2 x ∧ dist y.2 x ≤ dist y (x,x)) := .of_forall
      ⟨dist_nonneg, (Prod.dist_eq (x := y)).symm ▸ le_max_right ..⟩
    ugrow [hy, hi]
  exact AllJetAt.chord fun _ => h.segment_jet hfst hsnd

variable [CompleteSpace F] {z : Hy Z} {g d : Hy (Z → E)} {A : Hy ℝ}

theorem comp_sub (h : Booth b f (g z))
    (hg : AllJetAt b 1 g z) (hd : AllJetAt b A d z) (ha : A ≺[b] 1) :
    AllJetAt b A (fun y => f (g y + d y) - f (g y)) z := by
  have hy : dist (g z + d z) (g z) ≺[b] 1 := by
    simp only [dist_eq_norm, add_sub_cancel_left]; ugrow [ha, hd.val]
  simpa only [one_mul] using
    AllJetAt.comp_sub (h := f) (A := A) (B := 1) (by simpa only [add_sub_cancel_left])
      (hg.add (hd.mono (by ugrow [ha]))) hg
      (fun _ => h.segment_jet hy (by simp only [dist_self]; ugrow []))

theorem taylor (h : Booth b f (g z))
    (hg : AllJetAt b 1 g z) (hd : AllJetAt b A d z) (ha : A ≺[b] 1) :
    AllJetAt b (A^2) (fun y => f (g y) + (fderiv ℝ f (g y)) (d y) - f (g y + d y)) z := by
  have hw := h.chord_booth.comp_sub (g := fun y => (g y, g y)) (hg.prodMk hg) (hd.prodMk AllJetAt.zero) ha
  simp only [Prod.mk_add_mk, add_zero, chord_diag] at hw
  have hy : dist (g z + d z) (g z) ≺[b] 1 := by
    simp only [dist_eq_norm, add_sub_cancel_left]; ugrow [ha, hd.val]
  have hs : Ev (∀ w ∈ segment ℝ (g z + d z) (g z), ContDiffAt ℝ 1 f w) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hw => by
      have hw := ((h.segment_jet hy (by simp only [dist_self]; ugrow []) hw) 1).cd
      simpa only [Nat.cast_one] using hw
  simp only [sq]
  refine (hw.clm_apply hd).neg.congr ?_
  filter_upwards [hs, (hg 0).cd, (hd 0).cd] with i hs hg hd
  have hc : ContinuousAt (fun y => (g y + d y, g y)) z :=
    (hg.continuousAt.add hd.continuousAt).prodMk_nhds hg.continuousAt
  filter_upwards [hc.eventually (eventually_chord_apply_sub hs)] with y hy
  rw [add_sub_cancel_left] at hy
  rw [_root_.sub_apply, hy]
  abel

omit [CompleteSpace F] in
theorem image [Freq] {y : Hy E} (h : Booth subpow f x) (hy : Tiny (dist x y)) :
    Tiny (dist (f x) (f y)) :=
  hy.image_jet fun z hz => (h z (by fgrow [hz, subpow_le_poly])).mono_budget subpow_le_poly

end Booth

theorem Located.orient_booth [PolarBase] {p : Hy (Point 3)} (hp : Located b p) :
    Booth b orient p :=
  fun _ hq => (hp.perturb hq).orient_jet

theorem Located.splitOff_booth [PolarBase] {p : Hy (Point 4)} (hp : Located b p) :
    Booth b splitOff p :=
  fun _ hq => (hp.perturb hq).splitOff_jet

end

/-! ## Row Taylor recovery -/

section

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

@[expose] def finite₂ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] H) : E →L[ℝ] F →L[ℝ] H :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

@[expose] def contract₂ [FiniteDimensional ℝ E] :
    (JetIx → E) →L[ℝ] Jets ℝ →L[ℝ] E :=
  finite₂ (LinearMap.mk₂ ℝ contract add_contract smul_contract contract_add
    (fun a c w => contract_smul c a w))

end

/-- Remainder used away from the value slot. -/
@[expose] def gapRow (g w : Jets ℝ) : C1 :=
  einLin g + fderiv ℝ einLin g w - einLin (g + w) +
    (3 : ℝ) • contract (contract (cubic g) w) w

theorem gap_eq [Render.Gravity.API] {r : RowArg} (h : r.Regular)
    {w : Jets ℝ} (hw : (r.shift w).Regular) :
    insertLin r w =
      lin (r.shift w) + gapRow r.g w + ((r.shift w).stressPart - r.stressPart) := by
  rw [insertLin, gapRow, fderiv_einLin h.reg]
  have e := lin_shift h hw
  rw [add_assoc, ← eq_sub_iff_add_eq] at e
  rw [e]
  abel

theorem gap_jet
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Hy Z} {g w : Hy (Z → Jets ℝ)} {A : Hy ℝ}
    (hb : sharp ≤ b) (hh : Halo 2 {g : Jets ℝ | g.Regular} (g x))
    (hg : AllJetAt b 1 g x) (hw : AllJetAt b A w x) (ha : A ≺[b] 1) :
    AllJetAt b (A^2) (fun y => gapRow (g y) (w y)) x := by
  have h := Booth.of_halo hb hh einLin (fun _ h => (einLin_cd h).of_le le_top)
  have hc := Booth.of_halo hb hh cubic (fun _ h => (cubic_cd h).of_le le_top)
  have ht := ((hg.comp_left hc.jet).bilinear contract₂ hw).bilinear contract₂ hw
  refine (h.taylor hg hw ha).add ?_
  exact (ht.const_smul (.const (3:ℝ))).mono (by ugrow [])

/-! ## Real and complex matrices -/

section

open scoped ComplexConjugate

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

@[expose] public section

def cx : Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℂ :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

def bar : Matrix ι κ ℂ →L[ℝ] Matrix ι κ ℂ :=
  Complex.conjCLE.toContinuousLinearMap.toLinearMap.mapMatrix.toContinuousLinearMap

def real : Matrix ι κ ℂ →L[ℝ] Matrix ι κ ℝ :=
  Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap

def imag : Matrix ι κ ℂ →L[ℝ] Matrix ι κ ℝ :=
  Complex.imCLM.toLinearMap.mapMatrix.toContinuousLinearMap

variable {E : Type} [RCLike E]

def tr : Matrix ι κ E →L[ℝ] Matrix κ ι E :=
  (transposeLinearEquiv _ _ ℝ _).toLinearMap.toContinuousLinearMap

def dot : Matrix ι κ E →L[ℝ] Matrix κ μ E →L[ℝ] Matrix ι μ E :=
  finite₂ (LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul (fun _ _ _ => Matrix.smul_mul ..)
    Matrix.mul_add (fun _ _ _ => Matrix.mul_smul ..))

theorem tr_apply (a : Matrix ι κ E) : tr a = aᵀ := rfl

theorem dot_apply (a : Matrix ι κ E) (b : Matrix κ μ E) : dot a b = a * b := rfl

end

theorem cx_apply (a : Matrix ι κ ℝ) (i : ι) (k : κ) : cx a i k = a i k := rfl

theorem cx_mul (a : Matrix ι κ ℝ) (b : Matrix κ μ ℝ) : cx (a*b) = cx a * cx b :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem cx_one [DecidableEq ι] : cx (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

theorem cx_transpose (a : Matrix ι κ ℝ) : cx aᵀ = (cx a)ᵀ := rfl

theorem bar_apply (a : Matrix ι κ ℂ) (i : ι) (k : κ) : bar a i k = conj (a i k) := rfl

theorem bar_mul (a : Matrix ι κ ℂ) (b : Matrix κ μ ℂ) : bar (a*b) = bar a * bar b :=
  Matrix.map_mul (f := conj)

theorem bar_smul (z : ℂ) (a : Matrix ι κ ℂ) : bar (z • a) = conj z • bar a :=
  Matrix.ext fun _ _ => map_mul conj _ _

theorem bar_transpose (a : Matrix ι κ ℂ) : bar aᵀ = (bar a)ᵀ := rfl

theorem adjoint_eq (a : Matrix ι κ ℂ) : aᴴ = (bar a)ᵀ := rfl

theorem bar_cx (a : Matrix ι κ ℝ) : bar (cx a) = cx a :=
  Matrix.ext fun _ _ => Complex.conj_ofReal _

theorem real_cx (a : Matrix ι κ ℝ) : real (cx a) = a := rfl

theorem imag_cx (a : Matrix ι κ ℝ) : imag (cx a) = 0 := rfl

theorem cx_parts (a : Matrix ι κ ℂ) :
    cx (real a) + Complex.I • cx (imag a) = a :=
  Matrix.ext fun i k => by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact Complex.re_add_im _

theorem real_bar (a : Matrix ι κ ℂ) : real (bar a) = real a := rfl

theorem imag_bar (a : Matrix ι κ ℂ) : imag (bar a) = -imag a := rfl

theorem real_transpose (a : Matrix ι κ ℂ) : real aᵀ = (real a)ᵀ := rfl

theorem imag_transpose (a : Matrix ι κ ℂ) : imag aᵀ = (imag a)ᵀ := rfl

theorem real_I (a : Matrix ι κ ℂ) : real (Complex.I • a) = -imag a :=
  Matrix.ext fun _ _ => Complex.I_mul_re _

theorem imag_I (a : Matrix ι κ ℂ) : imag (Complex.I • a) = real a :=
  Matrix.ext fun _ _ => Complex.I_mul_im _

end

theorem Skew.cx_correct (P r : M) :
    cx (correct P r) = correct (cx P) (cx r) := by
  rw [correct, map_sub, cx_mul, map_sub, cx_one, cx_transpose, correct]

theorem Chief.Span.cx {K Q : Square ℝ} {J : Lift ℝ} {P : M}
    {L : Matrix SymIx JetIx ℝ} {S : Square ℝ}
    (h : Span K Q J P L S) : Span (cx K) (cx Q) (cx J) (cx P) (cx L) (cx S) :=
  h.map Complex.ofRealHom

theorem cx_pick (d : DiffSlot) : cx (pick d) = pick d := by
  ext
  simp [pick, cx_apply, apply_ite Complex.ofReal]

theorem pick_cx {ι : Type} [Fintype ι] (d : DiffSlot) (a : Rows ι ℝ) :
    pick d * cx a = cx (pick d * a) := by rw [cx_mul, cx_pick]

theorem cx_feed : cx feed = feed := by
  refine pick_ext fun d => ?_
  rw [pick_cx, feed, pick_pack, feed, pick_pack]
  cases d
  · exact cx_one
  · exact map_zero _
  · exact map_zero _

theorem cx_post (i : Ix) : cx (post i) = post i := by
  refine pick_ext fun d => ?_
  rw [pick_cx, post, pick_pack, post, pick_pack]
  cases d <;> dsimp only
  · exact map_zero _
  · split
    · exact cx_pick _
    · exact map_zero _
  · split
    · exact cx_pick _
    · exact map_zero _

/-! ## Panel decomposition

Into real blocks of different parities; the first two give the leading
and lower blocks used in the frame algebra. -/

namespace Panel

local notation "W" => Matrix SymIx JetIx ℝ

@[expose] public section

/-- Slot selector (a column block), extended by zeros to
the entire jet space. -/
def column (d : DiffSlot) : C1 →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => c.slot d * pick d
      map_add' := fun x y => by
        change (x.slot d + y.slot d) * pick d = _
        rw [Matrix.add_mul]
      map_smul' := fun a x => by
        change (a • x.slot d) * pick d = a • _
        rw [Matrix.smul_mul] }

def land : W →L[ℝ] Square ℝ := dot feed

def land₀ : C1 →L[ℝ] Square ℝ := land.comp (column .val)

def land₁ : C1 →L[ℝ] Square ℝ := land.comp (-(∑ i, column (.grad i)))

def land₂ : C1 →L[ℝ] Square ℝ := land.comp (-(∑ i, ∑ j, column (.hess i j)))

end

theorem column_apply (d : DiffSlot) (c : C1) :
    column d c = c.slot d * pick d := rfl

theorem land_apply (a : W) : land a = feed * a := rfl

theorem land₀_apply (c : C1) :
    land₀ c = land (c.slot .val * pick .val) := rfl

theorem land₁_apply (c : C1) :
    land₁ c = land (-∑ i, c.slot (.grad i) * pick (.grad i)) := by
  simp only [land₁, ContinuousLinearMap.comp_apply, _root_.neg_apply, _root_.sum_apply,
    column_apply]

theorem land₂_apply (c : C1) :
    land₂ c = land (-∑ i, ∑ j, c.slot (.hess i j) * pick (.hess i j)) := by
  simp only [land₂, ContinuousLinearMap.comp_apply, _root_.neg_apply, _root_.sum_apply,
    column_apply]

@[expose] def low : ((Ix → M) × T) →L[ℝ] Square ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => lower x.1 x.2
      map_add' := fun x y => by
        refine pick_ext fun d => ?_
        rw [Matrix.mul_add, lower, lower, lower, pick_pack, pick_pack, pick_pack]
        cases d <;>
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mul, add_smul,
            Finset.sum_add_distrib, add_zero, neg_add]
      map_smul' := fun a x => by
        refine pick_ext fun d => ?_
        rw [RingHom.id_apply, Matrix.mul_smul, lower, lower, pick_pack, pick_pack]
        cases d <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_mul, smul_assoc,
            Finset.smul_sum, smul_zero, smul_neg] }

theorem low_apply (B : Ix → M) (v : T) : low (B,v) = lower B v := rfl

open scoped ComplexConjugate

theorem seat_blocks (c : C1) :
    feed * seat c =
      cx (land₀ c) + (-Complex.I) • cx (land₁ c) + cx (land₂ c) := by
  rw [land₀_apply, land₁_apply, land₂_apply, land_apply, land_apply, land_apply,
    cx_mul, cx_mul feed, cx_mul feed, cx_feed, ← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.mul_add]
  congr 1
  rw [seat]
  change (∑ d, Complex.I ^ d.order • (cx (c.slot d) * pick d)) = _
  rw [DiffSlot.sum_split]
  simp only [map_neg, map_sum, cx_mul, cx_pick, DiffSlot.order, DiffSlot.list, List.length_nil,
    List.length_cons, Nat.reduceAdd, pow_zero, pow_one, Complex.I_sq, one_smul, neg_smul, smul_neg, neg_neg,
    Finset.smul_sum, Finset.sum_neg_distrib]

theorem block_form (c : C1) (v : T) (δ : ℂ) :
    block c (fun i => v i • δ) = feed * seat c + cx (top 0) + δ • cx (low (0,v)) := by
  refine pick_ext fun d => ?_
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, feed, pick_pack,
    block, pick_pack, pick_cx, pick_cx, low_apply, lower, top, pick_pack, pick_pack]
  cases d with
  | val =>
    simp only [Matrix.one_mul, Pi.zero_apply, Matrix.zero_mul, Finset.sum_const_zero, map_zero,
      smul_zero, add_zero]
  | grad =>
    simp only [Matrix.zero_mul, zero_add, map_neg, cx_pick, map_zero, smul_zero, add_zero]
  | hess =>
    simp only [Matrix.zero_mul, zero_add, map_neg, map_smul, cx_pick, smul_neg]
    rw [sub_eq_add_neg, smul_assoc, smul_comm δ]

section
variable (c : C1) (μ : ℝ)

theorem land₀_weight : land₀ (weight₁ μ c) = μ^2 • land₀ c := by
  rw [land₀_apply, C1.slot_weight, Matrix.smul_mul, map_smul, land₀_apply]
  rfl

theorem land₁_weight : land₁ (weight₁ μ c) = μ • land₁ c := by
  simp only [land₁_apply, C1.slot_weight, Matrix.smul_mul, DiffSlot.order, DiffSlot.list,
    List.length_cons]
  rw [← Finset.smul_sum, ← smul_neg, map_smul]
  change μ ^ 1 • _ = _
  rw [pow_one]

theorem land₂_weight : land₂ (weight₁ μ c) = land₂ c := by
  simp only [land₂_apply, C1.slot_weight, DiffSlot.order, DiffSlot.list, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.reduceSub, pow_zero, one_smul]

variable (r : RowArg)

theorem land₁_stress : land₁ r.stressPart = 0 := by
  simp only [land₁_apply, RowArg.stressPart, C1.slot_build, Matrix.zero_mul,
    Finset.sum_const_zero, neg_zero, map_zero]

theorem land₂_stress : land₂ r.stressPart = 0 := by
  simp only [land₂_apply, RowArg.stressPart, C1.slot_build, Matrix.zero_mul,
    Finset.sum_const_zero, neg_zero, map_zero]

theorem land₂_lin : land₂ (lin r) + top 0 = top r.A := by
  simp only [land₂_apply, slot_lin_hess, Matrix.neg_mul, Finset.sum_neg_distrib, neg_neg]
  refine pick_ext fun d => ?_
  rw [Matrix.mul_add, land_apply, ← Matrix.mul_assoc, feed, pick_pack, top, top,
    pick_pack, pick_pack]
  cases d <;>
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, Pi.zero_apply,
      Finset.sum_const_zero, add_zero]

theorem land₁_lin : land₁ (lin r) = low (r.B,0) := by
  simp only [land₁_apply, slot_lin_grad, Matrix.neg_mul, Finset.sum_neg_distrib, neg_neg]
  refine pick_ext fun d => ?_
  rw [land_apply, ← Matrix.mul_assoc, feed, pick_pack, low_apply, lower, pick_pack]
  cases d <;>
    simp only [Matrix.one_mul, Matrix.zero_mul, Pi.zero_apply, zero_smul, neg_zero]

end

/-- Expansion upon inserting the perturbation. The remainder in
`gapRow` is quadratic-small (`gap_jet`). -/
theorem expansion [Gravity.API] {r : RowArg} (h : r.Regular)
    {w : Jets ℝ} (hw : (r.shift w).Regular)
    (μ : ℝ) (v : T) :
    let δ := μ • (-Complex.I)
    block (weight₁ μ (insertLin r w)) (fun i => v i • δ) =
      cx (top (r.shift w).A) + δ • cx (lower (r.shift w).B v) +
        cx (land₂ (gapRow r.g w)) + δ • cx (land₁ (gapRow r.g w)) +
        μ^2 • cx (land₀ (insertLin r w)) := by
  have h₂ : land₂ (insertLin r w) =
      top (r.shift w).A - top 0 + land₂ (gapRow r.g w) := by
    rw [gap_eq h hw, map_add, map_sub, land₂_stress, land₂_stress, sub_self, add_zero, map_add,
      ← land₂_lin, add_sub_cancel_right]
  have h₁ : land₁ (insertLin r w) =
      lower (r.shift w).B v - low (0,v) + land₁ (gapRow r.g w) := by
    rw [gap_eq h hw, map_add, map_sub, land₁_stress, land₁_stress, sub_self, add_zero, map_add,
      land₁_lin, ← low_apply, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
  dsimp only
  rw [block_form, seat_blocks, land₀_weight, land₁_weight, land₂_weight, map_smul, map_smul,
    smul_comm (-Complex.I), ← smul_assoc, h₂, h₁]
  simp only [map_add, map_sub, smul_add, smul_sub]
  abel

theorem weight_mul (a b : ℝ) (c : C1) :
    weight₁ (a*b) c = weight₁ a (weight₁ b c) := by
  funext i
  simp only [weight₁, mul_pow, mul_smul]

theorem shift_scale (s : ℝ) (r : RowArg) (w : Jets ℝ) :
    (r.scale s).shift (w.scale s) = (r.shift w).scale s := by
  simp only [RowArg.scale, RowArg.shift, RowArg.g, RowArg.b, RowArg.η, RowArg.s, Jets.scale_add]

section

variable [Gravity.API] {r : RowArg} {p μ s : ℝ}
    (hε : p⁻¹ = μ * s)
include hε

theorem low_scale (h : r.Regular) (v : T) :
    ih p • cx (lower r.B v) =
      (μ • (-Complex.I)) • cx (lower (r.scale s).B (s • v)) := by
  rw [ih, hε, mul_comm, mul_smul, smul_assoc, smul_comm s (μ • (-Complex.I)),
    h.B_scale, ← low_apply _ (s • v)]
  change _ = _ • cx (low (s • (r.B,v)))
  rw [map_smul, map_smul, low_apply]

theorem zoom [Gravity.StressAPI] (h : r.Regular) {w : Jets ℝ} (hw : (r.shift w).Regular)
    (v : T) :
    let rs := r.scale s
    let ws := w.scale s
    let g := gapRow rs.g ws
    block (weight₁ p⁻¹ (insertLin r w)) (fun i => v i • ih p) =
      cx (top (r.shift w).A) + ih p • cx (lower (r.shift w).B v) +
        cx (land₂ g) + (μ • (-Complex.I)) • cx (land₁ g) +
        μ^2 • cx (land₀ (insertLin rs ws)) := by
  dsimp only
  have hw' : ((r.scale s).shift (w.scale s)).Regular := by rw [shift_scale]; exact hw.scale s
  have hv (i) : v i • ih p = (s • v) i • μ • (-Complex.I) := by
    rw [ih, hε, mul_comm, mul_smul, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]
  rw [hε, weight_mul, weight_insertLin h, funext hv,
    expansion (h.scale s) hw', shift_scale, RowArg.A_scale, low_scale hε hw]

end

end Panel

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
