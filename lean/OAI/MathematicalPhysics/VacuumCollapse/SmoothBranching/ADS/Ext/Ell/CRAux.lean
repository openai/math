module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllCRTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllKerrBLAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedWeak
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Auxiliary tools for compact response

Some operator transfer lemmas. Also a bound on the belt, comparing
raw solutions to Schwarzschild.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## CRTools -/

namespace Auxiliary

open ZoomCalc Ultra AxK

section
variable [Zoom]

section
open scoped ZoomCalc.ZRead
variable [AxK.Theory]

section
variable {A R : Type} [Reps A R]
variable {f : KV 4 → A} {g : Hy (V 4 → R)}

omit [AxK.Theory] in
lemma val (m : ModelsOn f g Set.univ) (x : KV 4) :
    Reads (f x) (g (rep x)) :=
  m.reads (Set.mem_univ _) (.rep x)

lemma time (m : ModelsOn f g Set.univ) (x : KV 4)
    (h : Ev (Ax.StationaryAt g (rep x))) :
    StationaryAt f x := by
  intro t
  have r := model_shiftT.reads (Set.mem_univ _) ((Reads.rep t).pair (.rep x))
  exact (m.reads (Set.mem_univ _) r).eq (val m x) (h.mono fun a => a _)

lemma axial (m : ModelsOn f g Set.univ) (x : KV 4) (z : K) :
    Reads (f (rot z x)) (g (Ax.rot (rep z) (rep x))) :=
  m.reads (Set.mem_univ _) (model_rot.reads (Set.mem_univ _) ((Reads.rep z).pair (.rep x)))

lemma reverse (m : ModelsOn f g Set.univ) (x : KV 4) :
    Reads (f (rev x)) (g (Ax.rev (rep x))) :=
  m.reads (Set.mem_univ _) (val model_rev x)

end

lemma symM {f : KFieldM} {g : Hy FieldM} (m : ModelsOn f g Set.univ)
    (h : Ev (SymM g)) : KSymM f where
  symm x := by
    refine Reads.eq ?_ (val m x) (h.mono fun a => a.symm _)
    exact fun i j => val m x j i
  toric x := by
    refine ⟨time m x (h.mono fun a => (a.toric _).time), fun z => ?_⟩
    refine (axial m x z).eq ?_ (h.mono fun a => (a.toric _).axial _)
    zread [model_rotM.reads (Set.mem_univ _) (.rep z), val m x]
  rev x := by
    refine (reverse m x).eq ?_ (h.mono fun a => a.rev _)
    zread [reads_revM, val m x]

lemma symV {f : KFieldV} {g : Hy FieldV} (m : ModelsOn f g Set.univ)
    (h : Ev (SymV g)) : KSymV f where
  time x := time m x (h.mono fun a => a.time _)
  axial z x := by
    refine (axial m x z).eq ?_ (h.mono fun a => a.axial _ _)
    zread [model_rotM.reads (Set.mem_univ _) (.rep z), val m x]
  rev x := by
    refine (reverse m x).eq ?_ (h.mono fun a => a.rev _)
    zread [reads_revM, val m x]

end

variable {g bg : KFieldM} {G B : Hy FieldM} {v : KFieldV} {V' : Hy FieldV}
variable {x : KV 4}

lemma half : Reads (EE.half : K) EE.half := by
  simp only [EE.half, map_inv₀, map_ofNat]
  exact (Reads.ofNat 2).inv two_ne_zero

lemma trace {c : KV 4 → Fin 4 → Fin 4 → Fin 4 → K}
    {C : Hy (V 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)}
    (hg : DrawsAt g G x) (hc : DrawsAt c C x) :
    DrawsAt (fun y => DeT.trace (g y) (c y)) (fun y => DeT.trace (G y) (C y)) x :=
  .pi fun k => .sum fun i _ => .sum fun j _ =>
    (hg.entry i j).mul (((hc.apply k).apply i).apply j)

variable [TransferTheory]

lemma w (hg : DrawsAt g G x) (hb : DrawsAt bg B x) (ng : (g x).det ≠ 0) (nb : (bg x).det ≠ 0) :
    DrawsAt (DeT.w g bg) (DeT.w G B) x := by
  have h := hg.mulVec (trace (hg.matrix_inv ng) ((hg.spot_christ ng).sub (hb.spot_christ nb)))
  exact h

lemma symD (hg : DrawsAt g G x) (hv : DrawsAt v V' x) (ng : (g x).det ≠ 0) :
    DrawsAt (DeT.symD g v) (DeT.symD G V') x := by
  have h := hg.spot_nablaCov ng hv
  apply DrawsAt.matrix
  intro i j
  have t := (DrawsAt.const half).mul (((h.apply i).apply j).add ((h.apply j).apply i))
  exact t

lemma gaugeDen {μ : KV 4 → K} {M : Hy (V 4 → ℝ)}
    (hg : DrawsAt g G x) (hv : DrawsAt v V' x) (hm : DrawsAt μ M x) (ng : (g x).det ≠ 0) :
    DrawsAt (DeT.gaugeDen μ g v) (DeT.gaugeDen M G V') x := by
  have u := hg.matrix_inv ng
  have h := u.raise_ee (hg.rev_ee u (symD hg hv ng))
  have t := ((DrawsAt.const (Reads.ofNat 2)).mul hm).smul h
  exact t

end

public theorem provider [AxK.Theory] [TransferTheory] : CRToolsTheory where
  symM := symM
  symV := symV
  w := w
  symD := symD
  gaugeDen := gaugeDen
  red hg hb hv ng nb := by
    have t := (hg.spot_ricci ng).sub (symD hg ((w hg hb ng nb).sub hv) ng)
    exact t
  redDen hg hb hv hl hm ng nb := by
    have t := (hg.spot_density ng hl hm).sub (gaugeDen hg ((w hg hb ng nb).sub hv) hm ng)
    exact t

end Auxiliary

/-! ## A smallness estimate

We first treat a smooth stationary family vanishing at one parameter.
Uniform Lipschitz bounds on derivatives suffice: we allow a small loss in
the power of h to pay the Hölder quotient.
-/

namespace LocalEstimate

open Ax Cal Filter
open scoped Topology ContDiff

def interval : Set ℝ := Set.Icc (-1/2) (1/2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Family (f : ℝ → V 4 → E) : Prop where
  vanishes : f 0 = 0
  time : ∀ a x, StationaryAt (f a) x
  smooth : ∀ a ∈ interval, ∀ x ∈ belt, ContDiffAt ℝ ω (Function.uncurry f) (a, x)

variable {f : ℝ → V 4 → E}

lemma Family.der (hf : Family f) (i : Fin 4) :
    Family (fun a => D i (f a)) where
  vanishes := by ext; simp [hf.vanishes, D_real]
  time a x t := by
    have e : (fun y => f a (y + t • dt)) = f a :=
      funext fun y => by rw [← shiftT_eq_add_smul]; exact hf.time a y t
    rw [D_real, D_real, shiftT_eq_add_smul, ← fderiv_comp_add_right, e]
  smooth a ha x hx := by
    have h : ContDiffAt ℝ ω (Function.uncurry (fun z : ℝ × V 4 => f z.1)) ((a, x), x) :=
      (hf.smooth a ha x hx).comp (f := fun z => (z.1.1, z.2)) ((a, x), x)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have d := ContDiffAt.fderiv (g := Prod.snd) (x₀ := (a, x)) (m := ω)
      h contDiffAt_snd le_top
    exact d.clm_apply (contDiffAt_const (c := Pi.single i 1))

def snap (x : V 4) := shiftT (-x 0) x

def slice : Set (V 4) := Metric.closedBall 0 6 ∩ belt

lemma snap_zero (x : V 4) : snap x 0 = 0 :=
  add_neg_cancel _

lemma snap_dist (x y : V 4) : dist (snap x) (snap y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  cases i using Fin.cases with
  | zero => simp [snap_zero]
  | succ i => exact dist_le_pi_dist x y i.succ

lemma compact : IsCompact slice :=
  (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage continuous_srad)

variable {x : V 4}

lemma bound (x : V 4) (i : Fin 3) : |x i.succ| ≤ srad x := by
  rw [← sq_le_sq₀ (abs_nonneg _) (srad_nonneg _), sq_abs, srad_sq]
  have a := sq_nonneg (x 1)
  have b := sq_nonneg (x 2)
  have c := sq_nonneg (x 3)
  fin_cases i
  · exact (le_add_of_nonneg_right b).trans (le_add_of_nonneg_right c)
  · exact (le_add_of_nonneg_left a).trans (le_add_of_nonneg_right c)
  · exact le_add_of_nonneg_left (add_nonneg a b)

lemma snap_mem (hx : x ∈ belt) : snap x ∈ slice := by
  constructor
  · refine (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 6)).mpr fun i => ?_
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    cases i using Fin.cases with
    | zero => simp [snap_zero]
    | succ i => exact (bound _ i).trans (by
        rw [snap, srad_shiftT]
        exact hx.2.trans (by norm_num))
  · change _ ≤ srad (snap x) ∧ _
    rwa [snap, srad_shiftT]

lemma Family.lip (hf : Family f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ interval, ∀ x ∈ belt,
      ‖f a x‖ ≤ C * |a| ∧ ∀ y ∈ belt, ‖f a x - f a y‖ ≤ C * dist x y := by
  have l : LocallyLipschitzOn (interval ×ˢ slice) (Function.uncurry f) := by
    intro z hz
    obtain ⟨C, U, u, g⟩ := ((hf.smooth _ hz.1 _ hz.2.2).of_le le_top).exists_lipschitzOnWith
    exact ⟨C, U, mem_nhdsWithin_of_mem_nhds u, g⟩
  obtain ⟨C, H⟩ := l.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod compact)
  refine ⟨C, C.coe_nonneg, fun a ha x hx => ?_⟩
  have z : (0:ℝ) ∈ interval := by constructor <;> norm_num
  have s (x) : f a (snap x) = f a x := hf.time a _ _
  constructor
  · have h := H.dist_le_mul _ (Set.mk_mem_prod ha (snap_mem hx)) _ (Set.mk_mem_prod z (snap_mem hx))
    simpa [Prod.dist_eq, Function.uncurry, hf.vanishes, s] using h
  · intro y hy
    have h := H.dist_le_mul _ (Set.mk_mem_prod ha (snap_mem hx)) _
      (Set.mk_mem_prod ha (snap_mem hy))
    apply le_trans _ (mul_le_mul_of_nonneg_left (snap_dist x y) C.coe_nonneg)
    simpa [Prod.dist_eq, Function.uncurry, s, ← dist_eq_norm_sub] using h

lemma cost {r s : ℝ} (C : ℝ) (hs : s < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C * h ^ r ≤ h ^ s := by
  have p := tendsto_nhdsWithin_of_tendsto_nhds
    (continuousAt_id.rpow_const (p := r-s) (Or.inr (sub_nonneg.mpr hs.le)))
    (a := (0:ℝ)) (s := Set.Ioi 0)
  have t : Tendsto (fun h : ℝ => C * h ^ (r-s)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_ne_zero.mpr hs.ne')] using p.const_mul C
  filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds zero_lt_one)]
    with h (hh : 0 < h) (he : C * h ^ (r-s) < 1)
  rw [Real.rpow_sub hh, ← mul_div_assoc] at he
  exact ((div_lt_one (by positivity)).mp he).le

lemma small :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a : ℝ, |a| ≤ h ^ (0.01:ℝ) → a ∈ interval := by
  filter_upwards [cost 2 (by norm_num : (0:ℝ) < 0.01)] with h hh a ha
  rw [Real.rpow_zero] at hh
  rw [abs_le] at ha
  constructor <;> linarith

lemma Family.bound (hf : Family f) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a : ℝ, |a| ≤ h ^ (0.01:ℝ) →
      ∀ x ∈ belt, ‖f a x‖ ≤ h ^ (0.009:ℝ) := by
  obtain ⟨C, c, F⟩ := hf.lip
  filter_upwards [small, cost C (by norm_num : (0.009:ℝ) < 0.01)] with h hs he a ha x hx
  exact (F a (hs a ha) x hx).1.trans ((mul_le_mul_of_nonneg_left ha c).trans he)

lemma rad {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (hx : x ∈ belt) :
    radius h x ∈ Set.Icc (0:ℝ) 16 := by
  have e := Real.rpow_le_one hh.le hu (by norm_num : (0:ℝ) ≤ 0.9)
  have b : |srad x - 3| ≤ 3 := by
    rw [abs_le]
    constructor
    · linarith only [hx.1]
    · linarith only [hx.2]
  have c : |x 3| ≤ 5.05 := (bound _ 2).trans hx.2
  unfold radius
  exact ⟨by positivity, by linarith⟩

/-- Interpolate smallness and Lipschitz to pay a low Hölder exponent. -/
lemma interp {h C d z : ℝ} (hh : 0 < h) (c : 0 ≤ C) (hd : 0 ≤ d)
    (hs : z ≤ C * h ^ (0.01:ℝ)) (hl : z ≤ C * d) :
    z ≤ C * h ^ (0.0099:ℝ) * d ^ (0.01:ℝ) := by
  rw [mul_assoc]
  have mul : ∀ w : ℝ, 0 ≤ w → w = w ^ (0.99:ℝ) * w ^ (0.01:ℝ) := by
    intro w hw
    rw [← Real.rpow_add_of_nonneg hw (by norm_num) (by norm_num)]
    norm_num
  rw [show (0.0099:ℝ) = 0.01 * 0.99 by norm_num, Real.rpow_mul hh.le]
  rcases le_total d (h ^ (0.01:ℝ)) with i|i
  · refine hl.trans (mul_le_mul_of_nonneg_left ((mul _ hd).le.trans ?_) c)
    gcongr
  · refine hs.trans (mul_le_mul_of_nonneg_left ((mul _ (by positivity)).le.trans ?_) c)
    gcongr

lemma Family.y (hf : Family f) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a : ℝ, |a| ≤ h ^ (0.01:ℝ) →
      Y 0.01 h (h ^ (0.009:ℝ)) (f a) := by
  obtain ⟨C, c, F⟩ := hf.lip
  filter_upwards [small,
      cost (√16*C) (by norm_num : (0.009:ℝ) < 0.01),
      cost ((16:ℝ) ^ (0.5 + (0.01:ℝ)) * (C+C)) (by norm_num : (0.009:ℝ) < 0.0099),
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with h hs cb ch (hh : 0 < h) (hu : h < 1) a ha
  have L := F a (hs a ha)
  have b (x) (hx : x ∈ belt) : ‖f a x‖ ≤ C * h ^ (0.01:ℝ) :=
    (L x hx).1.trans (mul_le_mul_of_nonneg_left ha c)
  constructor
  · intro x hx
    rw [mul_assoc] at cb
    exact (mul_le_mul (Real.sqrt_le_sqrt (rad hh hu.le hx).2) (b x hx)
      (norm_nonneg _) (Real.sqrt_nonneg _)).trans cb
  · intro x hx y hy
    have rx := rad hh hu.le hx
    have ry := rad hh hu.le hy
    apply le_trans _ (mul_le_mul_of_nonneg_right ch (by positivity))
    rw [mul_assoc _ (C+C), mul_assoc _ ((C+C) * _)]
    refine mul_le_mul (Real.rpow_le_rpow (le_min rx.1 ry.1)
      (min_le_of_left_le rx.2) (by norm_num)) ?_ (norm_nonneg _) (by positivity)
    apply interp hh (add_nonneg c c) dist_nonneg
    · rw [add_mul]
      exact (norm_sub_le ..).trans (add_le_add (b x hx) (b y hy))
    · exact ((L x hx).2 y hy).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right c) dist_nonneg)

lemma Family.y1 (hf : Family f) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a : ℝ, |a| ≤ h ^ (0.01:ℝ) →
      Y1 0.01 h (h ^ (0.009:ℝ)) (f a) := by
  filter_upwards [hf.bound, eventually_all.mpr fun i => (hf.der i).y] with h b d a ha
  exact ⟨b a ha, fun i => d i a ha⟩

lemma Family.beltX (hf : Family f) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a : ℝ, |a| ≤ h ^ (0.01:ℝ) →
      X 0.01 h (h ^ (0.009:ℝ)) (f a) := by
  filter_upwards [hf.bound, eventually_all.mpr fun i => (hf.der i).y1] with h b d a ha
  exact ⟨b a ha, fun i => d i a ha⟩

/-! ### Apply to the Kerr family -/

variable {a : ℝ}

lemma zero_mem : (0:ℝ) ∈ interval := by constructor <;> norm_num

variable [Kerr.BLTheory]

lemma cd (ha : a ∈ interval) (hx : x ∈ belt) :
    ContDiffAt ℝ ω (Function.uncurry Kerr.bl) (a, x) :=
  Kerr.contDiffAt_bl
    (abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num) ha.1, ha.2.trans_lt (by norm_num)⟩)
    ((Kerr.rplus_le _).trans_lt (lt_of_lt_of_le (by norm_num) hx.1))

lemma family : Family (fun a => Kerr.bl a - Kerr.bl 0) where
  vanishes := sub_self _
  time a x t := congrArg₂ (· - ·) ((Kerr.toric_bl _ _).time t) ((Kerr.toric_bl _ _).time t)
  smooth a ha x hx := by
    have z := (cd zero_mem hx).comp (f := fun y : ℝ × V 4 => ((0:ℝ), y.2)) (a, x)
      (contDiffAt_const.prodMk contDiffAt_snd)
    exact (cd ha hx).sub z

lemma nice (ha : a ∈ interval) : BeltNice (Kerr.bl a) := by
  intro y hy
  have j := (cd ha hy).comp (f := fun x : V 4 => (a, x)) y
    (contDiffAt_const.prodMk contDiffAt_id)
  exact (j.eventually (by simp)).mono fun _ ey => ey.of_le le_top

omit [Kerr.BLTheory] in
lemma nice_cr [Respond] {h Λ : ℝ} {S H} (w : RawOK h) (hs : Safe h a Λ S H) :
    BeltNice (cr h a Λ S H) :=
  fun x hx => niceM_real.mp ((w.sol hs).metric x hx).nice

public theorem provider : SchwCloseTheory where
  close := by
    filter_upwards [family.beltX, small, cost 2 (by norm_num : (0.008:ℝ) < 0.009)]
      with h bound l c
    intro _ w a Λ S H hs
    have z : Safe h a 0 0 0 :=
      ⟨.zero, .zero, hs.spin, abs_zero.trans_le hs.nonneg,
        Y.zero.mono hs.nonneg, Y1.zero.mono hs.nonneg⟩
    have e := w.lip hs z (d := h ^ (0.01:ℝ)) (by rw [sub_zero]; exact hs.cosmo)
      (by rw [sub_zero]; exact hs.boundS) (by rw [sub_zero]; exact hs.boundH)
    have j := nice_cr w hs
    have ba := nice (l a hs.spin)
    have d := j.sub ba
    have e := e.congr (fun x hx => congrArg (cr h a Λ S H x - ·) (w.zero a hs.spin hx))
      (j.sub (nice_cr w z)) d
    change X _ _ _ (cr h a Λ S H - Kerr.bl a) at e
    have v := e.add (bound a hs.spin) d (ba.sub (nice zero_mem))
    rw [sub_add_sub_cancel, ← Real.rpow_add w.pos,
      show (-0.001:ℝ)+0.01=0.009 by norm_num, ← two_mul] at v
    exact v.mono c

end LocalEstimate

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Auxiliary.provider
  SmoothBranching.ADS.Ext.Ell.LocalEstimate.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
