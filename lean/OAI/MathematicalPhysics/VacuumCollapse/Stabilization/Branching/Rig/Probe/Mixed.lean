module
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Detect
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe

/-!
# Pair correction

Effective gravitational stress and mixed error; second Bianchi and elliptic de Donder correction.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Gaussian
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Carrier

local notation "J" => Jet2 (Ten ℝ)
local notation "CJ" => Jet2 (Ten ℂ)
def eh (z : J) := fderiv ℝ (fderiv ℝ (ein 0)) z

def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.gravHess (g u v : Fabric) : Fabric :=
  puncture fun x => eh (rj2 g x) (rj2 u x) (rj2 v x)

lemma eh_cd {z : J} (d : (mat z.1.1).det ≠ 0) (k) : ContDiffAt ℝ k eh z :=
  (Gravity.ein_fderiv_cd (k := k + 1) contDiffAt_id d).fderiv_right le_rfl

section
variable {g u v : Fabric} {x : V 4} (hx : x ∈ X)
  (hg : ContDiffAt ℝ 3 g x) (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x)
  (d : (mat (g x)).det ≠ 0)

include hx hg in
private lemma rd : DifferentiableAt ℝ (rj2 g) x :=
  (rj2_cd hx hg (l := 1) le_rfl).differentiableAt (by decide)

include hg hu in
private lemma rl (t : ℝ) : rj2 (g + t • u) x = rj2 g x + t • rj2 u x := by
  refine (rj2_add (g := t • u) (hg.of_le (by decide))
    ((hu.const_smul t).of_le (by decide))).trans ?_
  rw [rj2_linear.smul]
  rfl

private def mj (a : J × J) := fderiv ℝ (ein 0) a.1 a.2

private lemma mj_cd {a : J × J} (h : (mat a.1.1.1).det ≠ 0) :
    ContDiffAt ℝ 2 mj a :=
  (Gravity.ein_fderiv_cd contDiffAt_fst h).clm_apply contDiffAt_snd

private lemma mj_deriv {a b : J} (h : (mat a.1.1).det ≠ 0) (u) :
    fderiv ℝ mj (a, b) (u, 0) = eh a u b := by
  have k := Varies.line a u
  have s := (k.prodMk (.const b)).map ((mj_cd (a := (a, b)) h).differentiableAt (by decide))
  have d : DifferentiableAt ℝ (fderiv ℝ (ein 0)) a :=
    (Gravity.ein_fderiv_cd (x := a) (k := 1) contDiffAt_id h).differentiableAt (by decide)
  exact s.unique ((k.map d).apply_const b)

include hx hg hu hv d

private lemma grav_var :
    Varies (fun t => j1 (gravLin (g + t • u) v) x) (j1 (gravLin g v) x)
      (j1 (gravHess g u v) x) := by
  let q (g : Fabric) y := (rj2 g y, rj2 v y)
  let w y : J × J := (rj2 u y, 0)
  have dq {f} (h : ContDiffAt ℝ 3 f x) : DifferentiableAt ℝ (q f) x :=
    (rd hx h).prodMk (rd hx hv)
  have dw : DifferentiableAt ℝ w x := (rd hx hu).prodMk (differentiableAt_const _)
  have a (t : ℝ) : q (g + t • u) =ᶠ[𝓝 x] q g + t • w := by
    filter_upwards [hg.eventually (by decide), hu.eventually (by decide)] with y h i
    simp [q, w, rl h i]
  have b := (Varies.j1_line_of_eventuallyEq (dq hg) dw a).j1_map
    (.of_forall fun t => dq (hg.add (hu.const_smul t))) (dq hg) dw (mj_cd (a := q g x) d)
  have e (f) : j1 (gravLin f v) x = j1 (fun y => mj (q f y)) x := by
    refine j1_congr ?_
    filter_upwards [isOpen_X.mem_nhds hx] with y hy
    rw [gravLin, puncture_eq _ hy]; rfl
  simp_rw [e]
  have z : gravHess g u v =ᶠ[𝓝 x] fun y => fderiv ℝ mj (q g y) (w y) := by
    filter_upwards [isOpen_X.mem_nhds hx, eventually_det_ne hg.continuousAt d] with y hy dy
    rw [gravHess, puncture_eq _ hy]; exact (mj_deriv (a := rj2 g y) dy _).symm
  rw [j1_congr z]; exact b

lemma mixed_bianchi [GeometryAPI] (vac : grav g x = 0) :
    divertLin g u (gravLin g v) x + divert g (gravHess g u v) x +
    divertLin g v (gravLin g u) x = 0 := by
  let p (t : ℝ) := g + t • u
  have a : Varies (fun t => rj2 (p t) x) (rj2 g x) (rj2 u x) :=
    (Varies.line _ _).congr (.of_forall fun t => (rl hg hu t).symm)
  have ce : ContDiffAt ℝ 1 (ein 0) (rj2 g x) := ein_cd contDiffAt_const contDiffAt_id d
  have b : Varies (fun t => grav (p t) x) 0 (gravLin g u x) := by
    rw [← vac]; simp only [grav, gravLin, puncture_eq _ hx]
    exact a.map (ce.differentiableAt (by decide))
  have cc : ContDiffAt ℝ 2 chr (rj1 g x) := chr_cd contDiffAt_id d
  have c : Varies (fun t => divertLin (p t) v (grav (p t)) x)
    0 (divertLin g v (gravLin g u) x) := by
    simp only [divertLin, puncture_eq _ hx]
    have dc := (cc.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
    simpa only [mulVec_zero, zero_add] using! ((a.fst.map dc).apply_const (rj1 v x)).mv b
  have e : Varies (fun t => divert (p t) (gravLin (p t) v) x)
    (divert g (gravLin g v) x)
    (divertLin g u (gravLin g v) x + divert g (gravHess g u v) x) := by
    simp only [divert_eq hx, divertLin, puncture_eq _ hx]
    rw [← add_assoc]
    have f := grav_var hx hg hu hv d
    refine ((a.fst.map (cc.differentiableAt (by decide))).mv f.fst).add (Varies.sum fun i => ?_)
    have z := (Varies.const (q i)).mv
      (((f.snd.apply i).const_smul (rad x)).sub (f.fst.const_smul (2 * dir x i)))
    simpa only [zero_mulVec, zero_add] using! z
  refine (e.add c).unique ((Varies.const 0).congr ?_)
  filter_upwards [eventually_det_ne a.fst.fst.tendsto d] with t dt
  exact (local_bianchi hx (hg.add (hu.const_smul t)) hv dt).symm

lemma gravHess_diff : DifferentiableAt ℝ (gravHess g u v) x := by
  have z := (((eh_cd (z := rj2 g x) d 1).differentiableAt (by decide)).comp x (rd hx hg))
  refine ((z.clm_apply (rd hx hu)).clm_apply (rd hx hv)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_X.mem_nhds hx] with y hy using puncture_eq _ hy

end

def red (f : CField) : Fabric := fun x => realPart (f x)
def blue (f : CField) : Fabric := fun x => imagPart (f x)

/-- Effective source. -/
def stress (g : Fabric) (u v : CField) : CField :=
  fun x => packC (
    gravHess g (red u) (red v) x - gravHess g (blue u) (blue v) x,
    gravHess g (blue u) (red v) x + gravHess g (red u) (blue v) x)

section

variable [Zoom] [Depth] [Early] [Slow] {g : Hy Fabric} {u v : Hy CField} {x : Hy (V 4)}

private lemma divertLin_tiny (s : Scale r x) (hg : Background g) {a f : Hy Fabric}
    (h : Grade r 1 a x) (k : TinyJet f x) : TinyJet (divertLin g a f) x := by
  have dc : Grade r 1 (fun y => fderiv ℝ chr (rj1 g y)) x :=
    (hg.grade₁ s).post_kept (hg.kept₁ s.mem) fun _ h =>
      (chr_cd (n := ∞) contDiffAt_id h.det_ne).fderiv_right (by simp)
  have z : TinyJet (fun y => fderiv ℝ chr (rj1 g y) (rj1 a y) *ᵥ f y) x := by
    refine TinyJet.of_r s.mem fun p => ?_
    bjet [dc, h.rj1 s, k.small s (p + 1), pitch]
  refine z.congr ?_
  filter_upwards [s.mem] with j hx
  exact (isOpen_X.eventually_mem hx).mono fun y hy => by rw [divertLin, puncture_eq _ hy]

private def Leaks (g : Hy Fabric) (x : Hy (V 4)) (f : Hy Fabric) : Prop :=
  Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ TinyJet (divert g f) x

variable (s : Scale r x)
include s
omit [Early] [Slow] in
private lemma Leaks.add {a b : Hy Fabric} (h : Leaks g x a) (k : Leaks g x b) :
    Leaks g x (fun y => a y + b y) := by
  constructor
  · filter_upwards [h.1, k.1] with j a b using (a.and b).mono fun _ t => t.1.add t.2
  refine (h.2.add k.2).congr ?_
  filter_upwards [h.1, k.1, s.mem] with j a b hx
  filter_upwards [a, b, isOpen_X.mem_nhds hx] with y a b hy
  simp only [divert_eq hy, mulVec_add, D_add a b, smul_add,
    add_sub_add_comm, Finset.sum_add_distrib]
  exact add_add_add_comm ..

omit [Early] [Slow] in
private lemma Leaks.neg {a : Hy Fabric} (h : Leaks g x a) : Leaks g x (-a) := by
  constructor
  · filter_upwards [h.1] with j a using a.mono fun _ t => t.neg
  refine h.2.neg.congr ?_
  filter_upwards [h.1, s.mem] with t h hx
  filter_upwards [h, isOpen_X.mem_nhds hx] with y h hy
  have n i : D i (-a) y = -D i a y := D_map (-.id ℝ _) h
  simp only [divert_eq hy, n, Pi.neg_apply, smul_neg, ← neg_sub',
    mulVec_neg, Finset.sum_neg_distrib,
    neg_add]

variable [GeometryAPI] (hg : Background g) (vac : Ev (grav g =ᶠ[𝓝 x] 0))
include hg vac

private lemma leaks_h {a b : Hy Fabric} (ha : Grade r 1 a x) (hb : Grade r 1 b x)
    (ta : TinyJet (gravLin g a) x) (tb : TinyJet (gravLin g b) x) :
    Leaks g x (gravHess g a b) := by
  have e : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (gravHess g a b) y ∧
    divert g (gravHess g a b) y = -divertLin g b (gravLin g a) y - divertLin g a (gravLin g b) y)
      := by
    filter_upwards [(hg.grade s).cd s 3, ha.cd s 3, hb.cd s 3,
      hg.near_det s.mem, vac] with t g a b k v
    filter_upwards [g.eventually (by decide), a.eventually (by decide),
      b.eventually (by decide), k, v] with y g a b k v
    exact ⟨gravHess_diff k.1 g a b k.2,
      (eq_sub_iff_add_eq'.mpr (eq_neg_of_add_eq_zero_left (mixed_bianchi k.1 g a b k.2 v)))⟩
  exact ⟨e.mono fun he => he.mono fun _ h => h.1,
    ((divertLin_tiny s hg hb ta).neg.sub (divertLin_tiny s hg ha tb)).congr
      (e.mono fun he => he.mono fun _ h => h.2)⟩

omit [Slow] in
private lemma leaks_l {a : Hy Fabric} (ha : Grade r 1 a x) :
    Leaks g x (gravLin g a) := by
  constructor
  · filter_upwards [(hg.grade s).cd s 3, ha.cd s 3, hg.near_det s.mem] with t g a k
    filter_upwards [g.eventually (by decide), a.eventually (by decide), k] with y g a k
    rw [gravLin]
    have z := Gravity.ein_fderiv_cd (rj2_cd k.1 g (l := 1) le_rfl) k.2
    refine ((z.differentiableAt (by decide)).clm_apply (rd k.1 a)).congr_of_eventuallyEq ?_
    exact (isOpen_X.eventually_mem k.1).mono fun _ hx => puncture_eq _ hx
  apply TinyJet.of_zero
  filter_upwards [(hg.grade s).cd s 3, ha.cd s 3, hg.near_det s.mem, vac] with t g a k v
  filter_upwards [g.eventually (by decide), a.eventually (by decide), k, v] with y g a k v
  simpa only [divertLin, puncture_eq _ k.1, v, Pi.zero_apply, mulVec_zero,
    add_zero] using local_bianchi k.1 g a k.2

omit s hg vac in
def mixed (g : Fabric) (u v w : CField) : CField := stress g u v + gravC g w

omit s hg vac [Zoom] [Depth] [Early] [Slow] [GeometryAPI] in
lemma mixed_red (g : Fabric) (u v w : CField) :
    red (mixed g u v w) = gravHess g (red u) (red v) - gravHess g (blue u)
      (blue v) + gravLin g (red w) := by
  funext x
  simp only [red, mixed, Pi.add_apply, map_add]; rfl

omit s hg vac [Zoom] [Depth] [Early] [Slow] [GeometryAPI] in
lemma mixed_blue (g : Fabric) (u v w : CField) :
    blue (mixed g u v w) = gravHess g (blue u) (red v) + gravHess g (red u)
      (blue v) + gravLin g (blue w) := by
  funext x
  simp only [blue, mixed, Pi.add_apply, map_add]; rfl

omit hg vac [Early] [Slow] [GeometryAPI] in
private lemma leaks_pair (a : Leaks g x (red u)) (b : Leaks g x (blue u)) :
    TinyJet (divC g u) x := by
  have t : TinyJet (fun y => packC (divert g (red u) y, divert g (blue u) y)) x := by
    intro n
    bjet [a.2 n, b.2 n]
  refine t.congr ?_
  filter_upwards [s.mem, a.1, b.1] with t hx a b
  filter_upwards [isOpen_X.mem_nhds hx, a, b] with y hy a b
  have d : DifferentiableAt ℝ u y :=
    (packC (ι := Fin 10)).differentiableAt.comp y (a.prodMk b)
  exact parts_ext (real_div hy d) (imag_div hy d)

lemma mixed_tiny {w : Hy CField} (hu : Grade r 1 u x) (hv : Grade r 1 v x) (hw : Grade r 1 w x)
    (tu : TinyJet (gravC g u) x) (tv : TinyJet (gravC g v) x) :
    TinyJet (divC g (mixed g u v w)) x := by
  have ur : Grade r 1 (red u) x := hu.map realPart
  have ui : Grade r 1 (blue u) x := hu.map imagPart
  have vr : Grade r 1 (red v) x := hv.map realPart
  have vi : Grade r 1 (blue v) x := hv.map imagPart
  apply leaks_pair s
  · simp_rw [mixed_red, sub_eq_add_neg]
    exact Leaks.add s (Leaks.add s
      (leaks_h s hg vac ur vr (tu.map realPart) (tv.map realPart))
      (Leaks.neg s (leaks_h s hg vac ui vi (tu.map imagPart) (tv.map imagPart))))
      (leaks_l s hg vac (hw.map realPart))
  · simp_rw [mixed_blue]
    exact Leaks.add s (Leaks.add s
      (leaks_h s hg vac ui vr (tu.map imagPart) (tv.map realPart))
      (leaks_h s hg vac ur vi (tu.map realPart) (tv.map imagPart)))
      (leaks_l s hg vac (hw.map imagPart))

end

/-! ## Scaled quadratic sources -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E][NormedSpace ℝ F]

def fourTimes (L : E→L[ℝ] F) : (Ix → E) →L[ℝ] (Ix → F) :=
  .pi fun i => L.comp (.proj i)

def mapJ (L : E→L[ℝ] F) : Jet2 E →L[ℝ] Jet2 F :=
  (L.prodMap (fourTimes L)).prodMap (fourTimes (fourTimes L))

def snap (r : ℝ) (h : V 4 → E) (x : V 4) := scaleJet2 r (rj2 h x)

lemma snap_eq (r : ℝ) (h : V 4 → E) (x : V 4) : snap r h x =
    ((h x, fun i => r • D i h x), fun i j => r ^ 2 • D2 i j h x) := rfl

lemma snap_map {h : V 4 → E} {x} (k : ContDiffAt ℝ 2 h x) (L : E→L[ℝ] F) (r : ℝ) :
    snap r (fun y => L (h y)) x = mapJ L (snap r h x) := by
  simp only [snap_eq, D_map L (k.differentiableAt (by decide)), D2_map L k, ← map_smul]
  rfl

end

def reJ : CJ →L[ℝ] J := mapJ realPart
def imJ : CJ →L[ℝ] J := mapJ imagPart

lemma reJ_smul (c : ℂ) (u : CJ) :
    reJ (c • u) = c.re • reJ u - c.im • imJ u := by
  ext <;> exact Complex.mul_re ..

lemma imJ_smul (c : ℂ) (u : CJ) :
    imJ (c • u) = c.re • imJ u + c.im • reJ u := by
  ext <;> exact Complex.mul_im ..

section
variable {m : Type} [Fintype m] (Q : J →L[ℝ] J →L[ℝ] (m → ℝ))

def polarize (u v : CJ) : m → ℂ :=
  packC (Q (reJ u) (reJ v) - Q (imJ u) (imJ v),
    Q (imJ u) (reJ v) + Q (reJ u) (imJ v))

lemma pack_smul (c : ℂ) (a b : m → ℝ) :
    c • packC (a, b) = packC (c.re • a - c.im • b, c.re • b + c.im • a) :=
  funext fun _ => Complex.ext (Complex.mul_re ..) (Complex.mul_im ..)

lemma polarize_left (u v : CJ) (c : ℂ) :
    polarize Q (c • u) v = c • polarize Q u v := by
  simp only [polarize, pack_smul, reJ_smul, imJ_smul, map_sub, map_add, map_smul,
    _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    smul_add, smul_sub]
  exact congrArg packC (Prod.ext (by dsimp; abel) (by dsimp; abel))

lemma polarize_right (u v : CJ) (c : ℂ) :
    polarize Q u (c • v) = c • polarize Q u v := by
  simp only [polarize, pack_smul, reJ_smul, imJ_smul, map_sub,
    map_add, map_smul, smul_add, smul_sub]
  exact congrArg packC (Prod.ext (by dsimp; abel) (by dsimp; abel))

lemma polarize_sub (u v u' v' : CJ) :
    polarize Q u v - polarize Q u' v' =
    polarize Q (u - u') v + polarize Q u' (v - v') := by
  simp only [polarize, map_sub, _root_.sub_apply]
  rw [← map_sub, ← map_add]
  exact congrArg packC (Prod.ext (by dsimp; abel) (by dsimp; abel))

end

lemma eh_scale (r : ℝ) {z : J} (d : (mat z.1.1).det ≠ 0) (u v : J) :
    eh (scaleJet2 r z) (scaleJet2 r u) (scaleJet2 r v) = r ^ 2 • eh z u v := by
  have a := Varies.line z u
  have b : Varies (fun t => scaleJet2 r (z + t • u)) (scaleJet2 r z) (scaleJet2 r u) :=
    (a.fst.fst.prodMk (a.fst.snd.const_smul r)).prodMk (a.snd.const_smul _)
  have e {x : J} (h : (mat x.1.1).det ≠ 0) : DifferentiableAt ℝ (fderiv ℝ (ein 0)) x :=
    (Gravity.ein_fderiv_cd (k := 1) contDiffAt_id h).differentiableAt (by decide)
  have p := (b.map (e (x := scaleJet2 r z) d)).apply_const (scaleJet2 r v)
  exact p.unique ((((a.map (e d)).apply_const v).const_smul _).congr (by
    filter_upwards [eventually_det_ne a.fst.fst.tendsto d] with t dt
    exact (Gravity.ein_fderiv_scale r dt v).symm))

lemma stress_scale (r : ℝ) {g : Fabric} {u v : CField} {x} (hx : x ∈ X) (d : (mat (g x)).det ≠ 0)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    r ^ 2 • stress g u v x = polarize (eh (snap r g x)) (snap r u x) (snap r v x) := by
  simp only [stress, gravHess, puncture_eq _ hx, polarize, reJ, imJ, ← snap_map hu, ← snap_map hv]
  simp only [snap, eh_scale r (z := rj2 g x) d, ← smul_add, ← smul_sub]
  rw [← map_smul]; rfl

def foil (r : ℝ) (φ : V 4 → ℂ) (a : CField) (x : V 4) : CJ :=
  ((a x, fun i => Complex.I • D i φ x • a x + r • D i a x),
    fun i j => -(D i φ x * D j φ x) • a x +
      r • Complex.I • (D i φ x • D j a x + D j φ x • D i a x + D2 i j φ x • a x) +
      r ^ 2 • D2 i j a x)

lemma snap_wave {r : ℝ} (hr : r ≠ 0) {φ : V 4 → ℂ} {a : CField} {x} (hx : x ∈ X)
    (p : ContDiffAt ℝ 2 φ x) (m : ContDiffAt ℝ 2 a x) :
    snap r (wave r φ a) x = cis r (φ x) • foil r φ a x := by
  have e : r • slope r = Complex.I := by
    rw [slope, Complex.real_smul]
    have hz : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    field_simp
  have k : r ^ 2 • slope r ^ 2 = (-1 : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_pow, ← mul_pow, ← Complex.real_smul, e]
    simp
  simp only [snap_eq, wave_apply, D2_wave hx p m, D_wave (p.differentiableAt (by decide))
    (m.differentiableAt (by decide))]
  refine Prod.ext (Prod.ext rfl (funext fun _ => ?_)) (funext fun _ => funext fun _ => ?_)
  · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, foil]
    rw [smul_comm r, smul_add r, ← smul_assoc r, e]
  · simp only [Prod.smul_snd, Pi.smul_apply, foil]
    have v : r ^ 2 • slope r = r • Complex.I := by rw [sq, mul_smul, e]
    rw [smul_comm (r ^ 2), smul_add (r ^ 2), smul_add (r ^ 2),
      ← smul_assoc (r ^ 2), k, neg_one_smul, neg_smul,
      ← smul_assoc (r ^ 2), v, smul_assoc r]

def stressAmp (r : ℝ) (g : Fabric) (φ ψ : V 4 → ℂ) (a b : CField) (x : V 4) :=
  polarize (eh (snap r g x)) (foil r φ a x) (foil r ψ b x)

lemma stress_wave {r : ℝ} (hr : r ≠ 0) {g : Fabric} {φ ψ : V 4 → ℂ} {a b : CField} {x} (hx : x ∈ X)
    (d : (mat (g x)).det ≠ 0)
    (p : ContDiffAt ℝ 2 φ x) (q : ContDiffAt ℝ 2 ψ x)
    (m : ContDiffAt ℝ 2 a x) (n : ContDiffAt ℝ 2 b x) :
    r ^ 2 • stress g (wave r φ a) (wave r ψ b) x =
    wave r (φ + ψ) (stressAmp r g φ ψ a b) x := by
  rw [stress_scale r hx d (wave_cd p m) (wave_cd q n), snap_wave hr hx p m, snap_wave hr hx q n,
    polarize_left, polarize_right, smul_smul, ← cis_add]; rfl

lemma cd_scale : ContDiff ℝ ∞ (fun z : ℝ × J => scaleJet2 z.1 z.2) :=
  (contDiff_snd.fst.fst.prodMk (contDiff_fst.smul contDiff_snd.fst.snd)).prodMk
    ((contDiff_fst.pow 2).smul contDiff_snd.snd)

section
variable [Zoom] [Depth] [Slow] {δ B : Hy ℝ} {x : Hy (V 4)}
    {φ ψ : Hy (V 4 → ℂ)} {a b : Hy CField} {g : Hy Fabric}

omit [Depth] [Slow] in
lemma Grade.prodMk {E F : Type} [NormedAddCommGroup E][NormedAddCommGroup F]
    [NormedSpace ℝ E][NormedSpace ℝ F] {u : Hy (V 4 → E)} {v : Hy (V 4 → F)}
    (hu : Grade δ B u x) (hv : Grade δ B v x) :
    Grade δ B (fun y => (u y, v y)) x := hu.jet.prodMk hv

lemma grade_foil [Early] (s : Scale δ x) (l : r≲[subp]δ)
    (p : Grade 1 1 φ x) (m : Grade δ B a x) :
    Grade δ B (foil r φ a) x := by
  have h i : Grade δ 1 (D i φ) x := (grade_zeta s p).apply i
  unfold foil
  refine Grade.prodMk (Grade.prodMk m (Grade.pi fun i => ?_))
    (Grade.pi fun i => Grade.pi fun j => ?_)
  · bjet [m, h i, m.D s i, l, s.pos]
  · have k : Grade δ 1 (D2 i j φ) x :=
      (by simpa using p.D2 (.one s.mem) i j : Grade 1 1 (D2 i j φ) x).shrink (.one s.mem) s.bound
    bjet [m, h i, h j, k, m.D s i, m.D s j, m.D2 s i j, l, s.pos, pitch]

variable [Early]

lemma kept_r : Kept r (fun _ => True) :=
  Kept.of_bound (by ugrow [pitch])

lemma Background.grade_eh (hg : Background g) (s : Scale δ x) :
    Grade δ 1 (fun y => eh (snap r g y)) x := by
  have z : Grade δ 1 (fun y => (r, rj2 g y)) x := by bjet [hg.grade₂ s, pitch]
  exact z.post_kept (kept_r.prodMk (hg.kept₂ s.mem)) (k := fun z => eh (scaleJet2 z.1 z.2))
    fun z h => (eh_cd (z := scaleJet2 z.1 z.2) h.2.det_ne _).comp
      (f := fun z => scaleJet2 z.1 z.2)  z cd_scale.contDiffAt

omit [Early] [Depth] [Slow] in
lemma grade_polarize {m : Type} [Fintype m]
    {Q : Hy (V 4 → J →L[ℝ] J →L[ℝ] (m → ℝ))} {u v : Hy (V 4 → CJ)} {A : Hy ℝ}
    (q : Grade δ 1 Q x) (a : Grade δ A u x) (b : Grade δ B v x) :
    Grade δ (A * B) (fun y => polarize (Q y) (u y) (v y)) x := by
  unfold polarize
  bjet [q, a, b]

lemma grade_stressAmp (s : Scale δ x) (hg : Background g) (l : r≲[subp]δ)
    (p : Grade 1 1 φ x) (q : Grade 1 1 ψ x) (m : Grade δ 1 a x) (n : Grade δ 1 b x) :
    Grade δ 1 (stressAmp r g φ ψ a b) x := by
  exact (grade_polarize (hg.grade_eh s) (grade_foil s l p m) (grade_foil s l q n)).mono
    (by ugrow [])

end

/-! ## Elliptic pair iteration -/

/-- **Negative** quasi-inverse; correct a residual by adding. -/
def invert (g : Ten ℝ) (z : Vec) : MatC := -(quad g z)⁻¹ • dedon g

lemma invert_eq {g : Ten ℝ} {z : Vec} (d : (mat g).det ≠ 0) (h : quad g z ≠ 0) (v : Ten ℂ) :
    v + Carrier.principal g z *ᵥ (invert g z *ᵥ v) =
    (quad g z)⁻¹ • ((lor g z)ᵀ *ᵥ ((gauge z)ᵀ *ᵥ v)) := by
  rw [mulVec_mulVec, invert, Matrix.mul_smul, principal_dedon d,
    smul_mulVec, sub_mulVec, smul_mulVec,
    one_mulVec, neg_smul, smul_sub, inv_smul_smul₀ h, mulVec_mulVec]
  abel

structure Pair where
  g : Fabric
  ψ : V 4 → ℂ
  u : CField
  v : CField

deriving Inhabited

namespace Pair

section
variable (d : Pair)

def symbol (x : V 4) := invert (d.g x) (zeta d.ψ x)
def gap (x : V 4) := quad (d.g x) (zeta d.ψ x)
def source (r : ℝ) := wave r (-d.ψ) (stress d.g d.u d.v)

def leading (r : ℝ) (x : V 4) := d.symbol x *ᵥ (r ^ 2 • stress d.g d.u d.v x)

def result (r : ℝ) (a : CField) := wave r d.ψ a
def error (w : CField) := mixed d.g d.u d.v w

def res (r : ℝ) (a : CField) := wave r (-d.ψ) (d.error (d.result r a))

def fixup (r : ℝ) (a : CField) (x : V 4) := r ^ 2 • (d.symbol x *ᵥ d.res r a x)

def next (r : ℝ) (a : CField) := a + d.fixup r a

def draft (r : ℝ) : ℕ → CField
    | 0 => 0
    | n + 1 => d.next r (draft r n)

lemma result_zero (r) : d.result r 0 = 0 := by funext; simp [result, wave_apply]

lemma res_zero (r) : d.res r 0 = d.source r := by
  rw [res, result_zero, error, mixed]
  have : gravC d.g 0 = 0 := by simp
  rw [this, add_zero]; rfl

lemma result_one (r) : d.result r (d.draft r 1) = d.leading r := by
  rw [draft, draft, next, zero_add]
  funext x
  rw [result, wave_apply, fixup, res_zero, source, wave_apply, mulVec_smul,
    smul_comm (cis ..) (r ^ 2), smul_smul, ← cis_add]
  simp [cis, leading, mulVec_smul]

/-- Subprincipal action. -/
def subprincipal (r : ℝ) (a : CField) (x : V 4) :=
  -slope r • rawTransport d.g d.ψ a x + gravC d.g a x

def action (r : ℝ) (a : CField) (x : V 4) :=
  (r ^ 2)⁻¹ • (Carrier.principal (d.g x) (zeta d.ψ x) *ᵥ a x) + d.subprincipal r a x

lemma res_add [Gravity.API] {x} (hx : x ∈ X) (hg : (mat (d.g x)).det ≠ 0)
    (cp : ContDiffAt ℝ 2 d.ψ x)
    {a b : CField} (ca : ContDiffAt ℝ 2 a x) (cb : ContDiffAt ℝ 2 b x) (r) :
    d.res r (a + b) x = d.res r a x + d.action r b x := by
  have e : d.result r (a + b) = d.result r a + d.result r b := by
    funext y; simp [result, wave_apply]
  simp only [res, e, wave_apply, error, mixed, Pi.add_apply]
  unfold result
  have k : gravC d.g (wave r d.ψ b) x = cis r (d.ψ x) • d.action r b x := by
    rw [grav_wave hx hg cp cb, action, subprincipal, neg_smul, ← add_assoc]
    rfl
  rw [gravC_add d.g (wave_cd cp ca) (wave_cd cp cb), k, ← add_assoc, smul_add, smul_smul, ← cis_add]
  simp [cis]

lemma res_next [Gravity.API] {x} (hx : x ∈ X) (hg : (mat (d.g x)).det ≠ 0)
    (cp : ContDiffAt ℝ 2 d.ψ x)
    (h : d.gap x ≠ 0) {r} (hr : r ≠ 0)
    {a : CField} (ca : ContDiffAt ℝ 2 a x) (cf : ContDiffAt ℝ 2 (d.fixup r a) x) :
    d.res r (d.next r a) x =
      (d.gap x)⁻¹ • ((lor (d.g x) (zeta d.ψ x))ᵀ *ᵥ ((gauge (zeta d.ψ x))ᵀ *ᵥ d.res r a x)) +
        d.subprincipal r (d.fixup r a) x := by
  rw [next, d.res_add hx hg cp ca cf, action, fixup, mulVec_smul, inv_smul_smul₀ (pow_ne_zero _ hr),
    ← add_assoc, symbol, invert_eq hg h]; rfl

end

section
variable [Zoom] [Depth] {d : Hy Pair} {x : Hy (V 4)}

local notation "δ" => r ^ (0.6 : ℝ)
local notation "gain" => r ^ (0.4 : ℝ)

/-- Estimates needed where the supports meet. -/
structure Meet (d : Hy Pair) (x : Hy (V 4)) : Prop where
  mem : Ev (x ∈ X)
  bg : Background d.g
  phase : Grade 1 1 d.ψ x
  im : Ev ((d.ψ x).im = 0)
  gap : 1 ≲[subp] ‖d.gap x‖
  src : Grade δ ((r ^ 2)⁻¹) (d.source r) x

structure InVac (d : Hy Pair) (x : Hy (V 4)) : Prop extends Meet d x where
  left : Grade r 1 d.u x
  right : Grade r 1 d.v x
  tl : TinyJet (gravC d.g d.u) x
  tr : TinyJet (gravC d.g d.v) x
  vac : Ev (grav d.g =ᶠ[𝓝 x] 0)

variable [Early] [Slow] {B : Hy ℝ} {a : Hy CField}

lemma smaller : r ≲[subp] δ := by ugrow [pitch]

namespace Meet

variable (h : Meet d x)
include h

lemma scale : Scale δ x := ⟨by ugrow [pitch], by ugrow [pitch], h.mem⟩

lemma z : Grade δ 1 (zeta d.ψ) x := grade_zeta h.scale h.phase

lemma gap_jet : Grade δ 1 d.gap x := grade_quad h.z h.scale h.bg

lemma gap_inv : Grade δ 1 (fun y => (d.gap y)⁻¹) x := by
  have : 1 ≲[subp] ‖d.gap (x + (δ * rad x) • (0 : V 4))‖ := by simpa using h.gap
  bjet [h.gap_jet, this]

lemma gap_ne : Ev (∀ᶠ y in 𝓝 x, d.gap y ≠ 0) := by
  have : Ev (0 < ‖d.gap x‖) := by ugrow [h.gap]
  filter_upwards [this, h.gap_jet.diff h.scale] with t a b using b.continuousAt.eventually_ne
    (norm_pos_iff.mp a)

lemma symbol_jet : Grade δ 1 d.symbol x := by
  change Grade δ 1 (fun y => -(d.gap y)⁻¹ • dedon (d.g y)) x
  bjet [h.gap_inv, grade_dedon h.scale h.bg]

lemma lor_jet : Grade δ 1 (fun y => lor (d.g y) (zeta d.ψ y)) x := by
  unfold lor
  refine Grade.sum fun i => ?_
  have k : Grade δ 1 (fun y => lorenz (d.g y) (basis i)) x :=
    (h.bg.grade h.scale).post_kept (h.bg.kept h.mem) (k := fun g => lorenz g (basis i))
      fun _ t => lorenz_cd contDiffAt_id contDiffAt_const t.det_ne
  bjet [h.z.apply i, k]

lemma result_jet (m : Grade δ B a x) : Grade r B (d.result r a) x :=
  grade_wave h.phase h.mem (h.im.mono fun e => le_of_eq e.symm) (m.shrink h.scale smaller)

lemma error_jet (f : Grade δ B (d.res r a) x) :
    Grade r B (d.error (d.result r a)) x := by
  simpa only [result, res, wave_flip] using h.result_jet f

lemma fixup_jet (f : Grade δ B (d.res r a) x) :
    Grade δ (r ^ 2 * B) (d.fixup r a) x := by
  unfold fixup
  bjet [h.symbol_jet, f]

variable [Gravity.API]

lemma sub_jet (m : Grade δ B a x) : Grade δ (B / r ^ 2 * gain) (d.subprincipal r a) x := by
  unfold subprincipal slope
  bjet [grade_rawTransport h.scale h.bg h.phase m, grade_grav h.scale h.bg m, pitch]

lemma res_jet (m : Grade δ 1 a x) :
    Grade δ ((r ^ 2)⁻¹) (d.res r a) x := by
  have k : Grade δ ((r ^ 2)⁻¹) (d.action r a) x := by
    unfold action
    bjet [grade_principal h.scale h.bg h.z, m, h.sub_jet m, pitch]
  refine (h.src.add k).congr ?_
  filter_upwards [h.bg.near_det h.mem, h.phase.cd (.one h.mem) 2, m.cd h.scale 2] with t d' p m
  filter_upwards [d', p.eventually (by decide), m.eventually (by decide)] with y k p m
  rw [← res_zero, ← res_add (a := 0) _ k.1 k.2 p contDiffAt_const m, zero_add]

lemma draft_jet (n : ℕ) : Grade δ 1 (d.draft r n) x := by
  induction n with
  | zero => simp only [draft]; exact Grade.zero
  | succ n ih =>
    simp only [draft, next]
    exact ih.add ((h.fixup_jet (h.res_jet ih)).mono (by ugrow []))

end Meet

namespace InVac

variable [Gravity.API] [GeometryAPI] (h : InVac d x)
include h

lemma det_tiny (m : Grade δ 1 a x) :
    TinyJet (detect r d.g d.ψ (d.res r a)) x := by
  have q := Scale.r_small h.mem
  have c : Grade r 1 (fun y => cis r (-d.ψ y)) x := by
    refine (h.phase.neg.wave_factor h.mem).mono ?_
    simp only [Complex.neg_im]
    have e : Ev (Real.exp (- -(d.ψ x).im / r) = 1) := h.im.mono fun z => by simp [z]
    ugrow [e]
  have v : TinyJet (divC d.g (d.error (d.result r a))) x :=
    mixed_tiny q h.bg h.vac h.left h.right (h.result_jet m) h.tl h.tr
  have w : TinyJet (fun y => detectScale r • (cis r (-d.ψ y) • divC d.g (d.error (d.result r a)) y))
    x := by
    refine TinyJet.of_r h.mem fun p => ?_
    unfold detectScale
    bjet [v.small q p, c, pitch]
  refine w.congr ?_
  filter_upwards [h.phase.cd (.one h.mem) 1, (h.res_jet m).cd h.scale 1, pitch.1] with t p m r₀
  filter_upwards [p.eventually (by decide), m.eventually (by decide)] with y p m
  rw [detect_eq r₀.ne' (p.differentiableAt (by decide))
    (m.differentiableAt (by decide)), res, wave_flip]

lemma improve (m : Grade δ 1 a x) {p : ℝ} (f : Grade δ (r ^ p) (d.res r a) x) :
    Grade δ (r ^ (p + 0.4)) (d.res r (d.next r a)) x := by
  have t := detect_gain h.scale h.bg f ((h.det_tiny m).small h.scale (p + 0.4)) (by ugrow [pitch])
  have k : Grade δ (r ^ (p + 0.4))
    (fun y => (d.gap y)⁻¹ •
      ((lor (d.g y) (zeta d.ψ y))ᵀ *ᵥ ((gauge (zeta d.ψ y))ᵀ *ᵥ d.res r a y)) +
      d.subprincipal r (d.fixup r a) y) x := by
    bjet [t, h.gap_inv, h.lor_jet, h.sub_jet (h.fixup_jet f), pitch]
  refine k.congr ?_
  filter_upwards [h.phase.cd (.one h.mem) 2, m.cd h.scale 2, (h.fixup_jet f).cd h.scale 2,
    h.bg.near_det h.mem, h.gap_ne, pitch.1] with t p m b hg gap r₀
  filter_upwards [p.eventually (by decide), m.eventually (by decide), b.eventually (by decide),
    hg, gap] with y p m b hg gap using res_next _ hg.1 hg.2 p gap r₀.ne' m b

lemma improved (n : ℕ) : Grade δ (r ^ (0.4 * n - 2 : ℝ)) (d.res r (d.draft r n)) x := by
  induction n with
  | zero => exact (h.res_jet (h.draft_jet 0)).mono (by push_cast; ugrow [pitch])
  | succ n ih =>
    simp only [draft]
    refine (h.improve (h.draft_jet _) ih).mono ?_
    push_cast; ugrow [pitch]

lemma leading_jet (n : ℕ) : Grade r gain (d.result r (d.draft r (n + 1)) - d.leading r) x := by
  induction n with
  | zero => simp only [Nat.zero_add, result_one, sub_self]; exact Grade.zero
  | succ n ih =>
    have z : Grade r gain (d.result r (d.fixup r (d.draft r (n + 1)))) x :=
      (h.result_jet (h.fixup_jet (h.improved (n + 1)))).mono
        (by push_cast; ugrow [pitch, pitch_mono (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    refine (ih.add z).congr (.of_forall (Eventually.of_forall fun _ => ?_))
    rw [draft, next]
    simp only [result, Pi.sub_apply, wave_apply, Pi.add_apply, smul_add]
    rw [add_sub_right_comm]

end InVac
end

end Pair

section
variable {x : V 4}

lemma hess_congr {g u v u' v' : Fabric} (a : u =ᶠ[𝓝 x]u') (b : v =ᶠ[𝓝 x]v') :
    gravHess g u v x = gravHess g u' v' x := by
  by_cases e : x = 0
  · subst x; simp [gravHess]
  simp only [gravHess, puncture_eq _ e, rj2_congr a, rj2_congr b]

lemma stress_congr {g : Fabric} {u v u' v' : CField} (a : u =ᶠ[𝓝 x]u') (b : v =ᶠ[𝓝 x]v') :
    stress g u v x = stress g u' v' x := by
  have p : red u =ᶠ[𝓝 x]red u' := a.fun_comp _
  have q : blue u =ᶠ[𝓝 x]blue u' := a.fun_comp _
  have p' : red v =ᶠ[𝓝 x]red v' := b.fun_comp _
  have q' : blue v =ᶠ[𝓝 x]blue v' := b.fun_comp _
  simp only [stress, hess_congr p p', hess_congr p q', hess_congr q p', hess_congr q q']

lemma mixed_congr {g : Fabric} {u v w u' v' w' : CField} (a : u =ᶠ[𝓝 x]u')
    (b : v =ᶠ[𝓝 x]v') (c : w =ᶠ[𝓝 x]w') :
    mixed g u v w x = mixed g u' v' w' x :=
  congrArg₂ (· + ·) (stress_congr a b) (gravC_congr g c)

lemma stress_zero (g : Fabric) (u : CField) :
    stress g u 0 = 0 ∧ stress g 0 u = 0 := by
  have p : red 0 = 0 := rfl
  have q : blue 0 = 0 := rfl
  have z : rj2 (0 : Fabric) = 0 := by simpa using rj2_linear.smul 0 (0 : Fabric)
  constructor <;> funext x <;> simp [stress, p, q, gravHess, z, puncture] <;> rfl
end

namespace Pair

section
variable (d : Pair)

def site := tsupport d.u ∩ tsupport d.v

lemma closed_site : IsClosed d.site := (isClosed_tsupport _).inter (isClosed_tsupport _)

variable {d} {x : V 4}

lemma stress_not (h : x ∉ d.site) : stress d.g d.u d.v x = 0 := by
  by_cases a : x ∈ tsupport d.u
  · have b : x∉tsupport d.v := fun b => h ⟨a, b⟩
    rw [stress_congr .rfl (notMem_tsupport_iff_eventuallyEq.mp b), (stress_zero ..).1]; rfl
  rw [stress_congr (notMem_tsupport_iff_eventuallyEq.mp a) .rfl, (stress_zero ..).2]; rfl

lemma leading_not (h : x∉d.site) (r) : d.leading r =ᶠ[𝓝 x] 0 := by
  filter_upwards [d.closed_site.isOpen_compl.mem_nhds h] with y h
  simp [leading, stress_not h]

lemma error_not {w : CField} (h : x ∉ d.site) (e : w =ᶠ[𝓝 x] 0) :
    d.error w =ᶠ[𝓝 x] 0 := by
  filter_upwards [d.closed_site.isOpen_compl.mem_nhds h, e.eventually_nhds] with y h e
  simp [error, mixed, stress_not h, gravC_congr _ e]

lemma support (d : Pair) (r n) : tsupport (d.result r (d.draft r n)) ⊆ d.site := by
  intro x
  contrapose
  intro h
  apply notMem_tsupport_iff_eventuallyEq.mpr
  induction n with
  | zero => rw [draft, result_zero]
  | succ n ih =>
    have z := error_not h ih
    filter_upwards [z, ih] with y z e
    rw [draft, next, result, wave_apply, Pi.add_apply, smul_add]
    rw [result, wave_apply] at e
    rw [e, fixup, res, wave_apply, z]
    simp
end

section
open scoped SmoothBranching.Ultra.Plateau.Tac
variable [Zoom] [Depth]

structure Ready (d : Hy Pair) (α : Hy ℝ) : Prop where
  meet {x : Hy (V 4)} : Ev (x ∈ d.site) → Meet d x
  vac {x : Hy (V 4)} : Ev (x ∈ d.site) → Ev (x ∈ region α) → InVac d x

structure Fine (d : Hy Pair) (α : Hy ℝ) (w : Hy CField) : Prop where
  supp : Ev (tsupport w ⊆ d.site)
  jet {x : Hy (V 4)} : Grade r 1 w x
  near {x : Hy (V 4)} : Ev (x ∈ region α) → Grade r (r ^ (0.4 : ℝ)) (w - d.leading r) x

structure Good (d : Hy Pair) (α : Hy ℝ) (w : Hy CField) : Prop extends Fine d α w where
  residual {x : Hy (V 4)} : Ev (x ∈ region α) → TinyJet (d.error w) x

variable [Early]

lemma plat_fine {ι : Type} (d : Hy (ι → Pair)) (α : Hy (ι → ℝ)) (w : Hy (ι → CField)) :
    Plateau (fun i : Hy ι => Fine (d i) (α i) (w i)) := by plateau [plat_grade]

lemma plat_good {ι : Type} (d : Hy (ι → Pair)) (α : Hy (ι → ℝ)) (w : Hy (ι → CField)) :
    Plateau (fun i : Hy ι => Good (d i) (α i) (w i)) := by plateau [plat_fine, plat_tiny]

variable [Slow] [Gravity.API] [GeometryAPI]

lemma Ready.solve {d : Hy Pair} {α : Hy ℝ} (h : Ready d α) :
    ∃ w : Hy CField, Good d α w := by
  have p (j : ℕ) : Plateau (fun w : Hy CField => Fine d α w ∧
    ∀ x : Hy (V 4), Ev (x ∈ region α) → Grade r (r ^ j) (d.error w) x) := by
      plateau [plat_fine, plat_grade]
  obtain ⟨w, t⟩ := Plateau.diag p fun k => by
    let n := 5 + 3 * k
    let w : Hy CField := d.result r (d.draft r (n + 1))
    have s : Ev (tsupport w ⊆ d.site) := .of_forall (fun e => support d _ _ e)
    have away {x : Hy (V 4)} (e : ¬Ev (x ∈ d.site)) : Ev (w =ᶠ[𝓝 x] 0) := by
      filter_upwards [ev_not.mpr e, s] with i e s using
        notMem_tsupport_iff_eventuallyEq.mp (mt (@s x) e)
    refine ⟨w, fun j le => ⟨⟨s, ?_, ?_⟩, ?_⟩⟩
    · intro x
      by_cases e : Ev (x ∈ d.site)
      · exact (h.meet e).result_jet ((h.meet e).draft_jet _)
      exact Grade.of_zero (away e)
    · intro x hx
      by_cases e : Ev (x ∈ d.site)
      · exact (h.vac e hx).leading_jet _
      apply Grade.of_zero
      filter_upwards [ev_not.mpr e, away e] with i e z
      simpa using z.sub (leading_not e r)
    · intro x hx
      by_cases e : Ev (x ∈ d.site)
      · refine ((h.meet e).error_jet ((h.vac e hx).improved _)).mono ?_
        have l : (j : ℝ) ≤ 0.4 * (n + 1 : ℕ) - 2 := by
          unfold n; push_cast; linarith only [show (j : ℝ) ≤ k by exact_mod_cast le]
        simp_rw [← Real.rpow_natCast]
        ugrow [pitch, pitch_mono l]
      apply Grade.of_zero
      filter_upwards [ev_not.mpr e, away e] with i e z using error_not e z
  exact ⟨w, (t 0).1, fun hx => TinyJet.of_r_nat (hx.mono fun k => k.1) fun j => (t j).2 _ hx⟩

lemma solve_family (α : Hy ℝ) : ∃ w : Hy (Pair → CField),
    ∀ d : Hy Pair, Ready d α → Good d α (w d) := by
  obtain ⟨w, t⟩ := Plateau.select (α := Pair) (β := CField) (p := fun d w => Good d α w)
    (plat_good Prod.fst (fun _ => α) Prod.snd)
  exact ⟨w, fun d h => t d h.solve⟩

end

end Pair

/-! ## Interface for applications -/

def realPhase (φ : V 4 → ℂ) (y : V 4) : ℂ := (φ y).re

def carrierSum (φ ψ : V 4 → ℂ) := realPhase φ + realPhase ψ

def duo (g : Fabric) (φ ψ : V 4 → ℂ) (u v : CField) : Pair :=
  ⟨g, carrierSum φ ψ, u, v⟩

def denominator (g : Fabric) (φ ψ : V 4 → ℂ) (x : V 4) :=
  quad (g x) (zeta (carrierSum φ ψ) x)

/-- Leading pair amplitude. The phase is the complex sum; only in choosing
the quasi-inverse we use the real phase. -/
def beatAmp (r : ℝ) (g : Fabric) (φ ψ : V 4 → ℂ) (a b : CField) (x : V 4) :=
  invert (g x) (zeta (carrierSum φ ψ) x) *ᵥ stressAmp r g φ ψ a b x

variable [Zoom] [Depth]
local notation "δ" => r ^ (0.6 : ℝ)
local notation "gain" => r ^ (0.4 : ℝ)

/-- Single-sheet estimates for pair correction. -/
structure SheetSpec (g : Hy Fabric) (α : Hy ℝ) (φ : Hy (V 4 → ℂ)) (u : Hy CField) : Prop where
  mem : Ev (tsupport u ⊆ X)
  phase {x : Hy (V 4)} : Ev (x ∈ tsupport u) → Grade 1 1 φ x
  profile {x : Hy (V 4)} : Ev (x ∈ tsupport u) → Grade δ 1 (demod r φ u) x
  jet {x : Hy (V 4)} : Ev (x ∈ X) → Grade r 1 u x
  residual {x : Hy (V 4)} : Ev (x ∈ region α) → TinyJet (gravC g u) x

variable {g : Hy Fabric} {α : Hy ℝ} {φ ψ : Hy (V 4 → ℂ)} {u v : Hy CField} {x : Hy (V 4)}

omit [Depth] in
lemma Grade.phase (p : Grade 1 1 φ x) : Grade 1 1 (realPhase φ) x :=
  p.map (Complex.ofRealCLM.comp Complex.reCLM)

omit [Zoom][Depth] in
lemma source_eq {r : ℝ} (hr : r ≠ 0) {g : Fabric} {φ ψ : V 4 → ℂ} {u v : CField} {x} (hx : x ∈ X)
    (d : (mat (g x)).det ≠ 0)
    (p : ContDiffAt ℝ 2 (realPhase φ) x) (q : ContDiffAt ℝ 2 (realPhase ψ) x)
    (a : ContDiffAt ℝ 2 (demod r φ u) x) (b : ContDiffAt ℝ 2 (demod r ψ v) x) :
    (duo g φ ψ u v).source r x = (r ^ 2)⁻¹ • stressAmp r g (realPhase φ) (realPhase ψ)
      (demod r φ u) (demod r ψ v) x := by
  have h := stress_wave hr hx d p q a b
  change r ^ 2 • stress g (wave r (realPhase φ) (wave r (-(realPhase φ)) u))
    (wave r (realPhase ψ) (wave r (-(realPhase ψ)) v)) x = _ at h
  rw [wave_flip, wave_flip] at h
  rw [eq_inv_smul_iff₀ (pow_ne_zero _ hr)]
  simp only [duo, Pair.source, carrierSum, wave_apply]
  rw [smul_comm (r ^ 2), h, wave_apply, smul_smul, ← cis_add]; simp [cis]

variable [Early] [Slow]

lemma ready (hg : Background g) (vac : Ev (Cap α (grav g)))
    (a : SheetSpec g α φ u) (b : SheetSpec g α ψ v)
    (gap : ∀x : Hy (V 4),
      Ev (x ∈ tsupport u) → Ev (x ∈ tsupport v) → 1 ≲[subp] ‖denominator g φ ψ x‖) :
    Pair.Ready (duo g φ ψ u v) α := by
  let d : Hy Pair := duo g φ ψ u v
  have k {x : Hy (V 4)} (e : Ev (x ∈ d.site)) : Pair.Meet d x := by
    have u₀ : Ev (x ∈ tsupport u) := e.mono fun k => k.1
    have v₀ : Ev (x ∈ tsupport v) := e.mono fun k => k.2
    have hx : Ev (x ∈ X) := by filter_upwards [u₀, a.mem] with t u k using k u
    have p := (a.phase u₀).phase
    have q := (b.phase v₀).phase
    refine ⟨hx, hg, p.add q, .of_forall (by simp [d, duo, carrierSum, realPhase]), gap x u₀ v₀, ?_⟩
    have s := Scale.one hx
    have s' : Scale δ x := Scale.rpow hx (by norm_num)
    have m := a.profile u₀
    have n := b.profile v₀
    have h := grade_stressAmp s' hg Pair.smaller p q m n
    refine Grade.congr (f := fun y => (r ^ 2)⁻¹ • stressAmp r g (realPhase φ) (realPhase ψ)
      (demod r φ u) (demod r ψ v) y) (by bjet [h]) ?_
    filter_upwards [p.cd s 2, q.cd s 2, m.cd s' 2, n.cd s' 2,
      hg.near_det hx, pitch.1] with t p q m n k hr
    filter_upwards [p.eventually (by decide), q.eventually (by decide), m.eventually (by decide),
      n.eventually (by decide), k] with y p q m n k using source_eq hr.ne' k.1 k.2 p q m n
  refine ⟨k, fun {x} e hx => ?_⟩
  have j := k e
  refine ⟨j, a.jet j.mem, b.jet j.mem, a.residual hx, b.residual hx, ?_⟩
  filter_upwards [hx, vac] with t hx v using
    (isOpen_region.eventually_mem hx).mono fun y hy => v y hy

/-- Better estimate on one patch. -/
structure Model (x : Hy (V 4)) (φ : Hy (V 4 → ℂ)) (a u : Hy CField) : Prop where
  mem : Ev (x ∈ X)
  slow : Grade 1 1 φ x
  im : Ev (0 ≤ (φ x).im)
  amp : Grade 1 1 a x
  err : Grade r gain (u - wave r φ a) x

omit [Early] [Slow] in
lemma Model.congr {a : Hy CField} (h : Model x φ a u) (e : Ev (v =ᶠ[𝓝 x]u)) :
    Model x φ a v :=
  ⟨h.mem, h.slow, h.im, h.amp, h.err.congr (e.mono fun k => k.sub .rfl)⟩

namespace Model

variable {a b : Hy CField} (h : Model x φ a u) (l : Model x ψ b v)

include h

lemma wave_jet : Grade r 1 (wave r φ a) x :=
  grade_wave h.slow h.mem h.im (h.amp.shrink (.one h.mem) (by ugrow [pitch]))

lemma jet : Grade r 1 u x := by
  have k : Grade r 1 (u - wave r φ a) x := h.err.mono (by ugrow [pitch])
  simpa only [Pi.sub_apply, sub_add_cancel] using k.add h.wave_jet

omit h in
lemma snap_jet {B : Hy ℝ} (hx : Ev (x ∈ X)) (m : Grade r B u x) : Grade r B (snap r u) x := by
  show Grade r B (fun y => snap r u y) x
  simp_rw [snap_eq]
  refine Grade.prodMk (Grade.prodMk m (Grade.pi fun i => ?_))
    (Grade.pi fun i => Grade.pi fun j => ?_)
  · bjet [m.D (.r_small hx) i]
  · bjet [m.D2 (.r_small hx) i j]

omit [Zoom][Depth][Early][Slow] h in
lemma snap_add {u v : CField} {x} (m : ContDiffAt ℝ 2 u x) (n : ContDiffAt ℝ 2 v x) (r : ℝ) :
    snap r (u + v) x = snap r u x + snap r v x := by
  unfold snap
  have e : rj2 (u + v) x = _ := rj2_add m n
  rw [e]
  simp [scaleJet2, scaleJet1, smul_add]

lemma snap_diff : Grade r gain (snap r u - snap r (wave r φ a)) x := by
  refine (snap_jet h.mem h.err).congr ?_
  have s := Scale.r_small h.mem
  filter_upwards [h.err.cd s 2, h.wave_jet.cd s 2] with t m n
  filter_upwards [m.eventually (by decide), n.eventually (by decide)] with y m n
  rw [Pi.sub_apply, sub_eq_iff_eq_add, ← snap_add m n, sub_add_cancel]

lemma foil_jet : Grade 1 1 (foil r φ a) x :=
  grade_foil (.one h.mem) (by ugrow [pitch]) h.slow h.amp

lemma snap_model :
    Grade r gain (fun y => snap r u y - cis r (φ y) • foil r φ a y) x := by
  refine h.snap_diff.congr ?_
  have s := Scale.one h.mem
  filter_upwards [h.mem, pitch.1, h.slow.cd s 2, h.amp.cd s 2] with t hx hr p m
  filter_upwards [isOpen_X.mem_nhds hx, p.eventually (by decide),
    m.eventually (by decide)] with y hy p m
  rw [Pi.sub_apply, snap_wave hr.ne' hy p m]

lemma cis_jet : Grade r 1 (fun y => cis r (φ y)) x := by
  refine (h.slow.wave_factor h.mem).mono ?_
  have e : Ev (0 < Real.exp (-(φ x).im / r) ∧ Real.exp (-(φ x).im / r) ≤ 1) := by
    filter_upwards [h.im, pitch.1] with t k hr using ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k) hr.le)⟩
  ugrow [e]

include l

lemma cross {m : Type} [Fintype m] {Q : Hy (V 4 → J →L[ℝ] J →L[ℝ] (m → ℝ))} (hq : Grade r 1 Q x) :
    Grade r gain (fun y => polarize (Q y) (snap r u y) (snap r v y) -
      cis r (φ y + ψ y) • polarize (Q y) (foil r φ a y) (foil r ψ b y)) x := by
  have e (Q) (u v a b : CJ) (z w : ℂ) (r : ℝ) :
    (polarize Q u v : m → ℂ) - cis r (z + w) • polarize Q a b =
      polarize Q (u - cis r z • a) v + polarize Q (cis r z • a) (v - cis r w • b) := by
        rw [← polarize_sub, polarize_left, polarize_right, smul_smul, ← cis_add]
  simp_rw [e]
  refine Grade.add ?_ ?_
  · exact (grade_polarize hq h.snap_model (snap_jet h.mem l.jet)).mono (by ugrow [])
  · have k : Grade r 1 (fun y => cis r (φ y) • foil r φ a y) x := by
      bjet [h.cis_jet, h.foil_jet.shrink (.one h.mem) (Scale.r_small h.mem).bound]
    exact (grade_polarize hq k l.snap_model).mono (by ugrow [])

lemma pair (hg : Background g) (gap : 1 ≲[subp] ‖denominator g φ ψ x‖) {w : Hy CField}
    (near : Grade r gain (w - (duo g φ ψ u v).leading r) x) :
    Model x (φ + ψ) (beatAmp r g φ ψ a b) w := by
  have s := Scale.one h.mem
  have t := Scale.r_small h.mem
  have z : Grade 1 1 (zeta (carrierSum φ ψ)) x :=
    grade_zeta s (h.slow.phase.add l.slow.phase)
  have q : Grade 1 1 (denominator g φ ψ) x := grade_quad z s hg
  have i : Grade 1 1 (fun y => invert (g y) (zeta (carrierSum φ ψ) y)) x := by
    have e : 1 ≲[subp] ‖denominator g φ ψ (x + (1 * rad x) • (0 : V 4))‖ := by simpa
    change Grade 1 1 (fun y => -(denominator g φ ψ y)⁻¹ • dedon (g y)) x
    bjet [q, e, grade_dedon s hg]
  refine ⟨h.mem, h.slow.add l.slow, ?_, ?_, ?_⟩
  · filter_upwards [h.im, l.im] with _ a b using add_nonneg a b
  · unfold beatAmp
    bjet [i, grade_stressAmp s hg t.bound h.slow l.slow h.amp l.amp]
  have k : Grade r gain
    ((duo g φ ψ u v).leading r - wave r (φ + ψ) (beatAmp r g φ ψ a b)) x := by
    refine Grade.congr (f := fun y => invert (g y) (zeta (carrierSum φ ψ) y) *ᵥ
      (polarize (eh (snap r g y)) (snap r u y) (snap r v y) -
        cis r (φ y + ψ y) • polarize (eh (snap r g y)) (foil r φ a y) (foil r ψ b y))) ?_ ?_
    · bjet [i.shrink s t.bound, h.cross l (hg.grade_eh t)]
    filter_upwards [hg.near_det h.mem, h.jet.cd t 2, l.jet.cd t 2] with j n a b
    filter_upwards [n, a.eventually (by decide), b.eventually (by decide)] with y n a b
    rw [Pi.sub_apply, Pair.leading, wave_apply, mulVec_sub,
      mulVec_smul (invert _ _), ← stress_scale _ n.1 n.2 a b]
    rfl
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! near.add k

end Model
end Gaussian

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe
