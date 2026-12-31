module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune.GeoExitBefore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoExitDiagonal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice.GeoVoiceSync

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Placing exterior estimates on the diagonal

* `Display`: matching the reversed wall data. We read the
  second-order contact to the marked vacuum in the archive;
  no estimate in time is needed for this identity.
* `Manifest`: comparison estimates. The test windows are
  particularly convenient for all-time statements, using
  focus through the periods and rendering the windowed symbolic
  fields as-is.

Time increases to the future unless otherwise indicated (`Display`
allows going both ways; its `twist` is as used after reversal).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix KArith

/-!
# Recognizing the marked wall
-/

section

open Ultra Canvas Align
open Align.Map.Delay (massDiag)
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

open Passage
open Filter
open scoped Topology
sb_fix_matrix

namespace Display
open SmoothBranching.Extensions
variable {p : V 4}

/-! ## Rotation convention -/

lemma ortho (z) : (turn z)ᵀ * turn z = 1 := by
  have u : (Ax.rotM z)ᵀ * Ax.rotM z = 1 := by
    rw [Ax.transpose_rotM, ← Ax.rotM_add, neg_add_cancel, Ax.rotM_zero]
  ext i j
  have o : Ax.rotM z 0 i.succ = 0 := by fin_cases i <;> rfl
  have a := Matrix.ext_iff.mpr u i.succ j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, o, zero_mul, zero_add,
    Matrix.one_apply] at a
  simp only [Fin.succ_inj] at a
  rw [Matrix.one_apply]
  exact a

lemma derivative (z) : HasDerivAt turn (turn z * rotGen) z := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j
  · change HasDerivAt _ (_ * 0 + _ * 1 + _ * 0) _
    rw [mul_zero, mul_one, mul_zero, zero_add, add_zero]
    fin_cases i
    · exact Real.hasDerivAt_cos z
    · exact Real.hasDerivAt_sin z
    · exact hasDerivAt_const z 0
  · change HasDerivAt _ (_ * -1 + _ * 0 + _ * 0) _
    rw [mul_neg_one, mul_zero, mul_zero, add_zero, add_zero]
    fin_cases i
    · exact (Real.hasDerivAt_sin z).neg
    · exact Real.hasDerivAt_cos z
    · exact neg_zero (G:=ℝ) ▸ hasDerivAt_const z 0
  · change HasDerivAt _ (_ * 0 + _ * 0 + _ * 0) _
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    fin_cases i
    · exact hasDerivAt_const z 0
    · exact hasDerivAt_const z 0
    · exact hasDerivAt_const z 1

variable (w : Drum ℝ)

def twist : Twist where
  clock t := w.rate * t
  rot t := turn (-(w.spin * t))

lemma good (h : 0 < w.rate) : (twist w).Good where
  smooth_clock := contDiff_const.mul contDiff_id
  smooth_rot := turn_smooth.comp ((contDiff_const.mul contDiff_id).neg)
  bijective := ⟨fun _ _ => mul_left_cancel₀ h.ne',
    fun y => ⟨y/w.rate, mul_div_cancel₀ y h.ne'⟩⟩
  pos x := by
    change 0 < deriv (fun t => w.rate * t) x
    rwa [deriv_const_mul_field, deriv_id'', mul_one]
  ortho _ := ortho _

/-! ## The co-rotating tangent frame -/

def R (p : V 4) := (twist w).rot (p 0)

def tangent (p v : V 4) : V 3 :=
  sp v - v 0 • (w.turn *ᵥ sp p)

lemma smooth : ContDiff ℝ ∞ (twist w).map :=
  have a : ContDiff ℝ ∞ (fun p : V 4 => p 0) := contDiff_pi.mp contDiff_id _
  (contDiff_const.mul a).tx ((turn_smooth.comp ((contDiff_const.mul a).neg)).matrix_mulVec contDiff_sp)

lemma jac (p v) :
    jacmat (twist w).map p *ᵥ v =
      tx (w.rate * v 0) (R w p *ᵥ tangent w p v) := by
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let T := w.rate • t
  let A := -(w.spin • t)
  have e := (derivative (A p)).hasFDerivAt.comp p A.hasFDerivAt
  have f := (mulVecB.hasFDerivAt.comp p e).clm_apply (spCLM 3).hasFDerivAt
  have g := (txCLE 3).hasFDerivAt.comp p (T.hasFDerivAt.prodMk f)
  rw [jacmat_mulVec]
  refine (DFunLike.congr_fun g.fderiv v).trans (congrArg (tx (w.rate * v 0)) ?_)
  change R w p *ᵥ sp v + ((-(w.spin * v 0)) • (R w p * rotGen)) *ᵥ sp p = _

  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, tangent, Drum.turn, Matrix.mulVec_sub,
    Matrix.mulVec_smul, smul_smul, mul_comm w.spin (v 0)]
  rw [neg_smul, sub_eq_add_neg]

lemma adjoint {m n : ℕ} (x : V n) (a : Mat m n) (y : V m) :
    x ⬝ᵥ (aᵀ *ᵥ y) = (a *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

lemma inner (p v u) : (R w p *ᵥ v) ⬝ᵥ (R w p *ᵥ u) = v ⬝ᵥ u := by
  rw [← adjoint, Matrix.mulVec_mulVec,
    show (R w p)ᵀ * R w p = 1 from ortho _, Matrix.one_mulVec]

lemma skew (v) : v ⬝ᵥ w.turn *ᵥ v = 0 := by
  rw [Drum.turn, Matrix.smul_mulVec, dotProduct_smul]
  suffices v ⬝ᵥ rotGen *ᵥ v = 0 by rw [this, smul_zero]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotGen]
  karith

def ray (p v : V 4) := dir (sp p) ⬝ᵥ sp v

lemma radial (p v) : dir (sp p) ⬝ᵥ tangent w p v = ray p v := by
  rw [tangent, dotProduct_sub, dotProduct_smul, ray, dir, smul_dotProduct,
    smul_dotProduct, skew, smul_zero, smul_zero, sub_zero]

def L (p : V 4) := w.dangleAlg (rad (sp p)) (dir (sp p))

lemma split (r n v) :
    w.dangleAlg r n *ᵥ v = v 0 • (w.turn *ᵥ n) +
      r⁻¹ • ((1-Matrix.vecMulVec n n) *ᵥ sp v) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine congrArg₂ _ (mul_comm ..) ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Drum.dangleAlg, Matrix.of_apply, Fin.cons_succ, div_eq_inv_mul, mul_assoc]
  rfl

lemma angle (p v) :
    L w p *ᵥ timeFlip v = (rad (sp p))⁻¹ •
      (tangent w p v - ray p v • dir (sp p)) := by
  rw [L, split, timeFlip_coord, sp_timeFlip, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, tangent, ray, dir, Matrix.mulVec_smul,
    smul_comm (-v 0), ← smul_add, neg_smul, ← add_sub_assoc,
    neg_add_eq_sub]

lemma angle_pair (h : 0 < rad (sp p)) (v u) :
    (L w p *ᵥ timeFlip v) ⬝ᵥ (L w p *ᵥ timeFlip u) =
      (rad (sp p))⁻¹ ^ 2 * (tangent w p v ⬝ᵥ tangent w p u - ray p v * ray p u) := by
  have unit := rad_eq_one.mp (rad_dir (rad_pos_iff.mp h))
  simp only [angle, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, unit, dotProduct_comm (tangent w p v) (dir _), radial]
  karith

lemma dr (p v) : Ax.dr p ⬝ᵥ timeFlip v = ray p v := by
  rw [Ax.dr, dotProduct, Fin.sum_univ_succ, tx_zero, zero_mul, zero_add, ray]
  rw [← sp_timeFlip v]
  exact Finset.sum_congr rfl (fun i _ => by rw [tx_succ]; rfl)

lemma clock (v) : w.dtime ⬝ᵥ timeFlip v = -(w.rate * v 0) := by
  simp [Drum.dtime, dotProduct, Fin.sum_univ_four]

lemma pull_bil (g a : Mat 4 4) (v u) :
    bil (pull g a) v u = bil g (a *ᵥ v) (a *ᵥ u) := by
  simp only [bil, pull, ← Matrix.mulVec_mulVec, adjoint]

def form (p v u) :=
  -(w.rate * v 0 * (w.rate * u 0)) + ray p v * ray p u +
    (Real.sin (rad (sp p)) / rad (sp p))^2 *
      (tangent w p v ⬝ᵥ tangent w p u - ray p v * ray p u)

lemma from_blank (h : 0 < rad (sp p)) (v u) :
    bil (rev w.blankR p) v u = form w p v u := by
  rw [rev, pull_bil, Drum.blankR, Ax.srad, sp_timeFlip,
    show Ax.dr (timeFlip p) = Ax.dr p by simp [Ax.dr, Ax.srad],
    show sp (Ax.dr p) = dir (sp p) by rw [Ax.dr, sp_tx]; rfl]
  change bil (_ - _ + _ • ((L w p)ᵀ * L w p)) (timeFlip v) (timeFlip u) = _
  simp only [bil, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, adjoint, smul_eq_mul,
    dotProduct_comm (timeFlip v) (Ax.dr p), dotProduct_comm (timeFlip v) w.dtime,
    dr, clock, angle_pair w h, form, div_eq_mul_inv]
  karith

def mark := Coord.pullback (twist w).map emptyMetric

variable [EmptyAPI]

lemma from_mark (h : 0 < rad (sp p)) (v u) :
    bil (mark w p) v u = form w p v u := by
  have a : sp ((twist w).map p) = R w p *ᵥ sp p := Twist.sp_map ..
  have r : rad (R w p *ᵥ sp p) = rad (sp p) := by rw [rad, inner]; rfl
  have d : dir (R w p *ᵥ sp p) = R w p *ᵥ dir (sp p) := by
    rw [dir, r, dir, Matrix.mulVec_smul]
  rw [mark, Coord.pullback, pull_bil]

  simp only [EmptyAPI.bil_eq, jac, a, r, d, sp_tx, tx_zero, inner, radial, form,
    Real.sinc_of_ne_zero h.ne']
  karith

lemma agree (h : 0 < rad (sp p)) : rev w.blankR p = mark w p := by
  ext i j
  have b := (from_blank w h (Pi.single i 1) (Pi.single j 1)).trans (from_mark w h _ _).symm
  simpa [bil] using b

/-! ## Smoothness and matching through the wall -/

omit [EmptyAPI] in
lemma collar (h : 0 < rad (sp p)) : ∀ᶠ q in 𝓝 p, 0 < rad (sp q) :=
  (continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds h)

lemma paper : ContDiff ℝ ∞ (mark w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have j := (smooth w).contDiffAt (x := p) |>.jacmat (r := ∞) (by decide)
  exact (j.matrix_transpose.matrix_mul
    (EmptyAPI.smooth.comp (smooth w)).contDiffAt).matrix_mul j

lemma match_back (h : 0 < rad (sp p)) : w.blankR p = rev (mark w) p := by
  have b : 0 < rad (sp (timeFlip p)) := by rwa [sp_timeFlip]
  refine (congrFun (rev_rev _) p).symm.trans ?_
  rw [rev, agree w b]
  rfl

lemma nice (h : 0 < rad (sp p)) : Cal.SmoothNear w.blankR p := by
  have a : ContDiff ℝ ∞ (rev (mark w)) :=
    image.contDiff.comp ((paper w).comp flip.contDiff)
  exact (collar h).mono fun _ y => a.contDiffAt.congr_of_eventuallyEq
    ((collar y).mono (fun _ z => match_back w z))

end Display

namespace Display

open Cal (SmoothNear)

variable {p : V 4} {g b : V 4 → Mat 4 4}

/-- Matching vacuum jets in the archive implies matching C². -/
lemma match_jet (s : SmoothNear g p) (t : SmoothNear b p)
    (e : WAction.jet g p = WAction.jet b p) :
    Jet 2 0 (g-b) p := by
  have m := Cal.niceM_real.mpr s
  have n := Cal.niceM_real.mpr t

  have cd : ContDiffAt ℝ ((2:ℕ) : ℕ∞ω) (g-b) p :=
    (s.contDiffAt.sub t.contDiffAt).of_le (by decide)
  refine ⟨cd, (jnorm_le_of_pds (M:=0) cd ?_).trans_eq (mul_zero _)⟩
  intro l h
  have le : (l.length : ℕ∞ω) ≤ ∞ :=
    (Nat.cast_le.mpr h).trans (by decide)
  rw [pds_sub (s.contDiffAt.of_le le) (t.contDiffAt.of_le le),
    norm_le_zero_iff, sub_eq_zero]
  rw [WAction.jet, WAction.jet, Prod.mk.injEq, Prod.mk.injEq] at e
  match l with
  | [] => exact e.1
  | [i] =>
    simpa only [EE.Spot.dm_real m, EE.Spot.dm_real n] using! congrFun e.2.1 i
  | [i, j] =>
    simpa only [EE.Spot.ddm_real m, EE.Spot.ddm_real n] using! congrFun (congrFun e.2.2 i) j
  | _ :: _ :: _ :: _ => simp at h

variable [EmptyAPI]

lemma aligned {u : Seed ℝ} (f : u.Filed) (e : u.Exact) :
    (twist u.drum).Aligned (rev u.g) := by
  refine ⟨good _ (lt_of_lt_of_le (by karith) f.ticks.rate_mem.1), ?_⟩
  intro p h
  have k : Ax.srad (timeFlip p) = Real.pi/2 := by rwa [Ax.srad, sp_timeFlip]
  have hp : 0 < rad (sp p) := h.symm ▸ half_pos Real.pi_pos
  have a := reverse (match_jet (.of_contDiff (Tune.Surface.surface f))
    (nice _ (by rwa [sp_timeFlip]))
    (sub_eq_zero.mp (e.wall _ k)))
  rw [mul_zero, rev_sub] at a
  apply le_antisymm _ (jnorm_nonneg ..)
  refine le_trans (jnorm_congr ((collar hp).mono (fun q hq => ?_))).le a.2
  exact congrArg (_ - ·) (agree _ hq).symm

end Display

end

/-!
# Transporting all-time estimates onto the diagonal
-/

section
namespace Tune

open ZoomCalc Ultra Screen AxK
open Wave Wave.Pr Weave G.Launch
open Archive hiding dt
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
open scoped FastAdd
sb_fix_matrix

namespace Manifest
open scoped ZoomCalc.KGrow

open G.Passage Launch.Passage
open Align (win)
open Filter
variable [Request] [Design] [Block]
variable {x : KV 4} {p : Hy (V 4)} {k : ℕ} {ρ : ℝ}

/-- Sufficient absolute allowance (in the internal test), for
a term at price u. -/
def Allows (b : Hy ℝ) (u : ℝ) : Prop :=
  ∃ B : K, Reads B b ∧ 0 < B ∧ ∃ q < u, Low q B

section
variable {f : KV 4 → KMat 4 4} {g : Hy (V 4 → Mat 4 4)}
variable {b : Hy ℝ} {u : ℝ}

lemma render [TransferTheory] (d : DrawsAt f g x) (p₀ : Reads x p)
    (a : Allows b u)
    (h : ∀ (n : ℕ), n ≤ k → ∀ v, Price 0 v → Price u (iterZ n f x v)) :
    Ev (Jet k b g p) := by
  obtain ⟨B, r, pos, _, lt, l⟩ := a
  obtain ⟨_, near, m, t⟩ := d
  simp only [Jet, jnorm_le_iff]
  refine (t near.mem p₀ k).1.and ?_
  refine (eventually_all_finite (Set.finite_Iic k)).mpr fun n le => ?_
  have e := (t near.mem p₀ n).2.reads
  have z := e.price_iff.mpr ((TransferTheory.price_iter_iff m t near p₀).mpr (h n le))
  exact (e.ev_lt r (by kgrow [z, l, lt, pos])).mono (fun y => y.le)

/-- Jet in window coordinates. Takes an arbitrary time offset, so
all-time comparison estimates are as easy as local ones. -/
lemma window [TransferTheory] {t : Hy ℝ}
    (H : Frame ρ x) (s : Reads x (p - Archive.dt t)) (r : Reads (srad x) (rad (sp p)))
    (d : Focus x (Archive.dt t) f g) (a : Allows b u)

    (h : ∀ (n : ℕ), n ≤ k → ∀ v, (∀ i, Probe ρ (v i)) → Price u (iterZ n f x v)) :
    Ev (Jet k b (g ∘ win p) 0) := by
  let w := fun y => x + srad x • y
  have wz : w 0 = x := by simp [w]
  have o := d.draw
  rw [← wz] at o
  have l : DrawsAt w (fun y => p - Archive.dt t + rad (sp p) • y) 0 :=
    (.add (.const s) (.smul (.const r) .id))
  refine render ((o.comp l).congr_raw (fun _ _ => .of_forall (by
    intro
    rw [Function.comp_apply, win, add_right_comm _ (_ • _) _, sub_add_cancel])))
    Reads.zero a ?_
  intro n le v c
  rw [iterZ_change (w := fun i => srad x • v i), wz]
  · refine h n le _ (fun i => ?_)
    have z := H.exact.price.smul (c.apply i)
    rw [add_zero] at z
    exact ⟨(z.apply 0).mono H.nonneg, z.ksp⟩
  · intro i y k
    dsimp [w]
    rw [smul_add, smul_comm _ k, add_assoc]

end

/-! ## Costs across slots -/

lemma reads_d : Reads (mon 1) d :=
  (T.mon_reads 1).congr (.of_forall (Real.rpow_one _))

lemma coarse : Allows d D :=
  ⟨_, reads_d, mon_pos _, 1, by eprice [], (ExactPrice.mon _).low⟩

lemma reads_h (n : ℕ) : Reads (mon (-((s 400 : ℝ) * n))) (h⁻¹ ^ n) :=
  (T.mon_reads _).congr (.of_forall (by
    intro
    rw [Real.rpow_neg d_pos.le, Real.rpow_mul_natCast d_pos.le,
      inv_pow]
    rfl))

lemma reads_start : Reads (2 * rc * size) start :=
  ((Reads.ofNat 2).mul (reads_h _)).mul reads_size

def take (a : ℝ) (k : ℕ) := a - fee - k*fee

lemma cover {a : ℝ} {B : K} {b : Hy ℝ} (l : Low a B) (u : 0 < B)
    (e : Reads B b) (k) : Allows (loss k * b) (take a k) := by
  refine ⟨_, (reads_h _).mul e, mul_pos (mon_pos _) u, _, ?_, (ExactPrice.mon _).low.mul l⟩
  have f : fee < s 400 * (c 170 : ℝ) := by eprice []
  rw [take, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  karith [mul_lt_mul_of_pos_right f (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos)]

lemma radius_budget (e : Frame ρ x) (r : Reads (srad x) (rad (sp p))) :
    Allows (loss k * (m + (m / rad (sp p)) ^ 2)) (take (amp ρ) k) := by
  have z := (size_ex.div e.exact).pow 2

  refine cover ?_ (add_pos_of_pos_of_nonneg size_pos (sq_nonneg _))
    (reads_size.add ((reads_size.div r e.deck.pos.ne').pow 2)) k
  rw [amp]
  cases min_choice E (2 * (E - ρ)) with
  | inl h => rw [h]; kgrow [size_pos, size_ex, sq_nonneg (size / srad x)]
  | inr h => rw [h]; kgrow [size_pos, z, sq_nonneg (size / srad x)]

/-! ## Fields on view -/

lemma short (a : Ev (rad (sp p) ≤ Real.pi/2)) (b : Ev (|p 0| ≤ 0.6)) :
    ∃ x : KV 4, Reads x p := by
  refine ⟨fun i => K.of (p i), fun i => Moderate.reads ?_⟩
  refine Fin.cases (mod_of_abs (.const _) b) (fun j => ?_) i
  refine mod_of_abs (.const _) (a.mono fun y => le_trans ?_ y)
  exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (sp p) j)).trans (norm_le_rad _)

structure Ring (x : KV 4) : Prop where
  floor : 6*size ≤ srad x
  top : srad x ≤ K.pi/2

lemma reads_top : Reads (K.pi/2) (Real.pi/2) :=
  (Reads.real Real.pi).div (.ofNat 2) two_ne_zero

variable {t : Hy ℝ}

-- Shared context for the construction.

set_option linter.unusedSectionVars false
variable [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [Aurora] [Beacon] [Voice] [Loom] [Dress] [Seat]
  [Tide.GaugeTheory] [Aurora.Sound] [Aurora.OK] [Voice.OK]
  [Lens] [DressBasic] [Wire] [WireCore]

variable [Shade] [Spoke] [GenericAPI.SizeTheory] [TransferTheory] [FilterTheory]
attribute [local instance] aria

variable [Tor.Actual] [Orb.Chart] [Tor.Actual.OK]

attribute [local instance] nest
variable [Foundry] [Foundry.Final] [Foundry.Minted]
attribute [local instance] outer keel donor

/-- Full exterior coverage on the ring. -/
lemma domain (e : Ring x) : x ∈ Aria.realm := by
  rw [realm]
  have l : mark ≤ 6 := by rw [mark]; karith [show Aurora.gap ≤ 0.1 by kgrow [exact_gap]]
  exact ⟨by karith [size_pos*l, e.floor], by karith [e.top, mon_pos hall]⟩

lemma find_frame (e : Ring x) : ∃ ρ, Frame ρ x := (platform (domain e)).frame

lemma six (e : Ring x) : 6 ≤ r x := (le_div_iff₀ size_pos).mpr e.floor

lemma sun (e : Ring x) (a : Plate forged haul t) :
    Focus x (Archive.dt t) suit Outer.g :=
  ⟨a.gFocus.draw.congr (Nominal.suit_germ (domain e)).symm⟩

lemma haul_m : Ev (haul.m = m) := timings.mono fun y => congrArg Ticks.m y

lemma screen (e : Ring x) :
    Focus x (Archive.dt t) forged.sch model := by
  have w : Forecast.Range forged x :=
    ⟨size_pos, show 3*size ≤ _ from by karith [e.floor, size_pos]⟩
  exact (Forecast.sch_focus imprint w).congr fun _ _ =>
    haul_m.mono (fun eq => by rw [Ticks.schR, eq]; rfl)

/-- Comparison to the spherical reference. Here there is no time restriction. -/
lemma compare (hk : k ≤ s 210) (l : Ev (6*m ≤ rad (sp p)))
    (u : Ev (rad (sp p) ≤ Real.pi/2)) :
    Ev (Jet k d ((Outer.g - model) ∘ win p) 0) := by
  obtain ⟨t, x, a, z⟩ := imprint.find (.const _) u
  have e : Ring x :=
    ⟨((Reads.ofNat 6).mul reads_size).le z.radius l, z.radius.le reads_top u⟩
  obtain ⟨ρ, H⟩ := find_frame e
  exact window H z.reads z.radius ((sun e a).sub (screen e)) coarse
    (fun _ le => H.compare (six e) _ rfl (le.trans hk))

lemma mass : Reads Beacon.pilot.mass Outer.mass := Salvage.dial.mass

open Align.Map.Delay (massDiag ds) in
lemma mass_diag (a : 0 < srad x) :
    Focus x (Archive.dt t) Voice.massDiag (massDiag Outer.mass) := by
  have e : ds = Ax.dt := ext4 rfl rfl rfl rfl
  refine (((Focus.const mass).div ((radiusFocus a).div (.const reads_size) size_pos.ne')
    (div_pos a size_pos).ne').smul (Focus.two.smul
      (Forecast.tt_focus.add (Forecast.rr_focus a)))).congr fun _ _ => .of_forall ?_
  intro
  rw [massDiag, e, smul_smul _ 2, div_div_eq_mul_div]
  congr 1
  rw [mul_div_assoc]
  karith

/-! ## Fill and wall clock -/

variable [TraceData] [Voice.Sync]

theorem marker : TraceMarker where
  reads_rate := by rw [Voice.Sync.rate]; exact Salvage.dial.rate
  reads_spin := by rw [Voice.Sync.spin]; exact Salvage.dial.spin

variable [Trace] [TraceReads]

local notation "ink" => (Canvas.rev Trace.fill)

lemma fill (e : Ring x) :
    Focus x (Archive.dt 0) Voice.fill ink := by
  have n : NearZ x (KCanvas.band (s 390)) := by
    refine ⟨s 390, ?_⟩
    intro y h
    rcases le_total (srad y) (K.pi/2) with g|g
    · exact .inl g
    have a : High (s 390) (srad y - srad x) :=
      let ⟨_, lt, p⟩ := h
      ⟨_, lt, price_srad_sub p⟩
    exact .inr (a.of_abs_le (by
      rw [abs_of_nonneg (sub_nonneg.mpr g)]
      karith [e.top, le_abs_self (srad y - srad x)]))

  constructor
  simp only [Archive.dt_zero, add_zero, ← Voice.Sync.fill]
  exact ⟨_, n, TraceReads.models, TraceReads.tame⟩

/-! ## Tests involving the fill -/

lemma takes {a : ℝ} {n} (le : n ≤ k) :
    take a k ≤ a-fee-n*fee :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) fee_pos.le) _

open Align.Map.Delay (massDiag) in
lemma leading (l : Ev (start ≤ rad (sp p)))
    (u : Ev (rad (sp p) ≤ 0.2)) (time : Ev (|p 0| ≤ 0.6)) :
    Ev (Jet k (loss k * (m + (m / rad (sp p)) ^ 2))
      ((Canvas.phys 1 Outer.g - Canvas.phys 1 ink - massDiag Outer.mass) ∘ win p) 0) := by
  have o : Ev (rad (sp p) ≤ Real.pi / 2) := u.mono (fun a => by karith [a, Real.two_le_pi])
  obtain ⟨x, p₀⟩ := short o time
  have z := Archive.Spot.zero p₀
  have hi : srad x ≤ 0.2 := z.radius.le (dec ..) u
  have lo := reads_start.le z.radius l
  have e : Ring x := ⟨le_trans (by
    gcongr
    · exact size_pos.le
    · kgrow [rc_ex, rc_pos]) lo, z.radius.le reads_top o⟩
  obtain ⟨ρ, H⟩ := find_frame e
  have h : OuterFrame ρ x :=
    ⟨H, (le_div_iff₀ size_pos).mpr (by karith [lo, rc_pos*size_pos])⟩
  have a := Vista.factor (t:=0) H.deck.pos (by karith [hi, pi_l])

  exact window (f := tail_phys) H z.reads z.radius
    (((a.smul (sun e imprint.plate)).sub (a.smul (fill e))).sub (mass_diag H.deck.pos))
    (radius_budget H z.radius)
    (fun _ le v w => ((h.leading_phys hi).jet v w).mono (takes le))

lemma far (l : Ev (0.1 ≤ rad (sp p))) (u : Ev (p ∈ Canvas.tube 0.6)) :
    Ev (Jet k (loss k * m) (Outer.g - ink) p) := by
  obtain ⟨x, p₀⟩ := short u.left u.right
  have r := (Archive.Spot.zero p₀).radius
  have lo : 0.1 ≤ srad x := (dec ..).le r l
  have e : Ring x := ⟨le_trans (by kgrow [size_ex]) lo, r.le reads_top u.left⟩
  obtain ⟨ρ, H⟩ := find_frame e
  have eq : ρ = 0 := by kgrow [H.nonneg, H.exact, lo]
  subst ρ
  refine render (f:=suit - Voice.fill) ?_ p₀ (cover size_ex.low size_pos reads_size k)
    (fun _ le v h => ((rise_wall H).jet v
      (fun i => ⟨(h.apply i).apply 0, (h.apply i).ksp⟩)).mono (takes le))
  simpa only [Archive.dt_zero, add_zero] using! ((sun e imprint.plate).sub (fill e)).draw

/-! ## Internal record -/

lemma trio {a b c r : Hy Prop} (f : ∀ [UIdx], a → b → c → r)
    (ha : Ev a) (hb : Ev b) (hc : Ev c) : Ev r :=
  (ha.and (hb.and hc)).mono fun i => f i.1 i.2.1 i.2.2

lemma tests : Ev (∀ k ≤ S 210, Tests k Outer.g ink Outer.mass) := by
  refine (eventually_all_finite (Set.finite_Iic (s 210))).mpr fun k hk =>
    trio Tests.mk ?_ ?_ ?_
  all_goals simp only [ev_forall, ev_imp]
  · exact fun _ => compare hk
  · exact fun _ => leading
  · exact fun _ => far

lemma mass_near : Ev (|Outer.mass-1| ≤ d) :=
  ((mass.sub .one).abs.ev_lt reads_d
    (by kgrow [mass_price])).mono (fun h => h.le)

lemma small {x : K} {a : Hy ℝ} (r : Reads x a) (p : Price (0.436 * s 600) x) :
    Ev (|a| ≤ M ^ (0.435:ℝ)) := by
  have t : Reads (mon (s 600 * 0.435)) (M ^ (0.435:ℝ)) :=
    (T.mon_reads _).congr (.of_forall (Real.rpow_mul d_pos.le _ _))
  refine (r.abs.ev_lt t (by kgrow [p])).mono (fun h => h.le)

lemma sill : Ev (Outer.sill < 6) := by
  have g : Reads Aurora.gap Outer.clearance := T.mon_reads W
  filter_upwards [g.ev_lt (dec 1 true 1) (show Aurora.gap < 0.1 by kgrow [exact_gap])]
    with _ h
  rw [Outer.sill]
  karith [h]

theorem fin [Canvas.API] [Canvas.EmptyAPI] [WAction.Theory] : OuterFin := by
  have wall : Ev (Outer.twist.Aligned (Canvas.rev Outer.g)) :=
    (hauled.filed.and fixed).mono fun e => Display.aligned e.1 e.2
  have t : Ev (|Outer.rate-1| ≤ M ^ (0.435:ℝ)) :=
    small (Salvage.dial.rate.sub .one) perf.rate
  have w : Ev (|Outer.spin| ≤ M ^ (0.435:ℝ)) :=
    small Salvage.dial.spin perf.spin
  constructor
  filter_upwards [mass_near, t, w, Surface.solution, wall, tests, sill] with _ a b c d e f l
  exact ⟨a, b, c, fun _ lo => d _ (by karith [lo, m_pos*l]), e, f⟩

end Manifest

end Tune
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.Manifest.marker

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tune.Manifest.fin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
