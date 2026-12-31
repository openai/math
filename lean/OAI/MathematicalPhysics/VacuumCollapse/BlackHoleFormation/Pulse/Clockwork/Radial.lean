module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork.Reserve
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Solving for energy, angle by angle

A partial change of coordinates between
* a flat level `[y, φ] = I(φ)`,
* a round level `I(v) = I(o)`.

The change is by adding multiples of φ; the multiple depends on angle.
Here we just care about energy and memory; the finite readings may change
and we'll have to compensate later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork

set_option autoImplicit false

noncomputable section

open Set Filter SNews
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching.News

/-- Properties of a radial change and its inverse. We move
* flat to round, `y ↦ y + cut y` for y in Zone;
* round to flat, `v ↦ v - ray v`, when we know the positive branch applies.
-/
public structure Radial (o φ : SNews) (s : Set ℝ) (cut ray : SNews → SNews) (Zone Pos : Set SNews)
    : Prop where
  smooth : Morph cut univ
  smooth_ray : Morph ray univ
  support (y) : cut y ∈ window s
  memory (y) : D (cut y) = 0
  open_zone : IsOpen Zone
  open_pos : IsOpen Pos
  center {y} : I y = I o → y ∈ Zone ∧ cut y = 0
  depends {y w} : I y = I w → cut y = cut w
  flat (v) : B φ (v - ray v) = I φ
  bend {y} : y ∈ Zone → B φ y = I φ →
    y + cut y ∈ Pos ∧ I (y + cut y) = I o ∧ ray (y + cut y) = cut y
  force {v} : v ∈ Pos → I v = I o → v - ray v ∈ Zone → cut (v - ray v) = ray v

namespace Radial
open SmoothBranching SmoothBranching.Extensions

variable {o φ y v w : SNews} {a b : V 3 → ℝ} {N : V 3}

lemma ne (h : N ∈ sky) : N ≠ 0 := by
  rintro rfl
  exact zero_ne_one (rad_zero.symm.trans h)

def Probe (f : SNews → V 3 → ℝ) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {n : X → SNews} {x : X} {N},
    PlotOn n U → IsOpen U → x ∈ U → N ∈ sky →
    ContDiffAt ℝ ∞ (fun z => f (n z.1) z.2) (x, N)

def raw (φ : SNews) (a : V 3 → ℝ) : News :=
  fun p => a (dir (sp p)) • φ.val p

def Scale (φ : SNews) (a : V 3 → ℝ) (v : SNews) : Prop := v.val = raw φ a

lemma Probe.isOpen {f} (h : Probe f) (r : ℝ) :
    IsOpen {v | ∀ N ∈ sky, r < f v N} := by
  have hc v N (hN : N ∈ sky) : ContinuousAt (Function.uncurry f) (v, N) :=
    cont_via_curve₂ fun _ hc _ => (h hc isOpen_univ trivial hN).continuousAt
  refine isOpen_iff_mem_nhds.mpr fun v hv => ?_
  obtain ⟨U, V, hU, -, sU, sV, sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := v)) (show IsCompact sky from isCompact_rad_eq _)
    (isOpen_interior (s := Function.uncurry f ⁻¹' Ioi r))
    (by
      rintro ⟨w, N⟩ ⟨rfl : w = _, hN⟩
      exact mem_interior_iff_mem_nhds.mpr (hc _ _ hN (isOpen_Ioi.mem_nhds (hv _ hN))))
  filter_upwards [hU.mem_nhds (sU rfl)] with w hw
  exact fun N hN => @interior_subset _ _ _ (w, N) (sub ⟨hw, sV hN⟩)

lemma Probe.scale {f} (h : Probe f) (hs : φ.val.CompactTime) :
    ∃ F, Morph F univ ∧ ∀ v, Scale φ (f v) (F v) := by
  have family {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {U : Set X} {n : X → SNews} (ho : IsOpen U) (hn : PlotOn n U) :
      PulseFamily U (fun x => raw φ (f (n x))) := by
    have cd x (hx : x ∈ U) p (hp : p ∈ NP.cyl) :
        ContDiffAt ℝ ∞ (fun z => raw φ (f (n z.1)) z.2) (x, p) := by
      have hg : ContDiffAt ℝ ∞ (fun z => dir (sp z.2)) (x, p) :=
        (contDiffAt_dir (ne hp)).comp (x, p) contDiffAt_snd.sp
      have hc := (h hn ho hx (rad_dir (ne hp))).comp (x, p) (contDiffAt_fst.prodMk hg)
      exact hc.smul ((φ.schwartz.angular _ hp).cd.comp _ contDiffAt_snd)
    obtain ⟨R, hR⟩ := hs
    refine ⟨fun x hx => ⟨?_, ?_, ?_⟩, cd,
      R, fun _ _ p hp => by rw [raw, hR p hp, smul_zero]⟩
    · intro p hp
      have hg := (φ.schwartz.angular _ hp).smul (f (n x) (dir (sp p)))
      exact ⟨(cd x hx p hp).comp _ (contDiffAt_const.prodMk contDiffAt_id),
        hg.symm, hg.tangent, hg.trace⟩
    · intro p
      rw [raw, raw, sp_tx, dir_dir, φ.schwartz.degree p]
    · intro t; rw [raw, φ.schwartz.zero, smul_zero]
  let F (v : SNews) : SNews := ⟨_, (family isOpen_univ (.const v)).schwartz (mem_univ (0 : ℝ))⟩
  exact ⟨F, morph isOpen_univ (fun ho hn _ => plotOn (family ho hn) ho), fun _ => rfl⟩

lemma Scale.eq (hv : Scale φ a v) (hw : Scale φ b w) (h : ∀ N ∈ sky, a N = b N) : v = w := by
  apply val_injective
  rw [hv, hw]
  funext p
  by_cases hp : sp p = 0
  · have e : φ.val p = 0 := by simpa [hp, φ.schwartz.zero] using φ.schwartz.degree p
    simp [raw, e]
  rw [raw, raw, h _ (rad_dir hp)]

lemma Scale.support (h : Scale φ a v) {s} (hs : φ ∈ window s) : v ∈ window s :=
  fun p hp => by rw [h, raw, hs p hp, smul_zero]

open MeasureTheory in
lemma Scale.memory (h : Scale φ a v) (hm : D φ = 0) : D v = 0 := by
  change News.memory φ.val = 0 at hm
  funext N
  change News.memory v.val N = 0
  rw [h]
  simp only [News.memory, raw, sp_tx, integral_smul]
  rw [← News.memory, hm, Pi.zero_apply, smul_zero]

open MeasureTheory in
lemma Scale.bracket (h : Scale φ a v) (y : SNews) :
    B v y N = a (dir N) * B φ y N := by
  change News.bracket y.val v.val N = _ * News.bracket y.val φ.val N
  rw [h]
  simp only [News.bracket, raw, sp_tx, pair_smul_right, integral_const_mul]

/-- Smooth cut-off square root. -/
def root (x : ℝ) : ℝ :=
  Real.sqrt (1 + Real.smoothTransition (2*x) * (x-1))

lemma root_eq {x : ℝ} (hx : 1/2 < x) : root x = Real.sqrt x := by
  rw [root, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

lemma root_cd : ContDiff ℝ ∞ root := by
  refine (contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul (contDiff_id.sub contDiff_const))).sqrt ?_
  intro x
  change 1 + Real.smoothTransition (2*x) * (x-1) ≠ 0
  rcases le_or_gt x 0 with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    exact one_ne_zero
  · apply ne_of_gt
    have := Real.smoothTransition.pos_of_pos (show 0 < 2*x from by positivity)
    nlinarith [Real.smoothTransition.le_one (2*x)]

variable (o φ)

/-- The radicand for y, given target energy I(o). -/
def disc (y : SNews) (N : V 3) := 1 + (I o N - I y N) / I φ N

def coeff (v : SNews) (N : V 3) := B φ v N / I φ N

variable {o φ}
variable (hp : ∀ N ∈ sky, 0 < I φ N)
include hp

lemma disc_probe : Probe (disc o φ) :=
  fun hn ho hx hN => contDiffAt_const.add
    ((((PlotOn.const o).energy ho hx (ne hN)).sub (hn.energy ho hx (ne hN))).div
      ((PlotOn.const φ).energy ho hx (ne hN)) (hp _ hN).ne')

lemma coeff_probe : Probe (coeff φ) :=
  fun hn ho hx hN => (hn.bracket (.const φ) ho hx (ne hN)).div
    ((PlotOn.const φ).energy ho hx (ne hN)) (hp _ hN).ne'

/-- Radial change with prescribed angular coefficient. -/
lemma step (hy : B φ y = I φ) (hw : Scale φ (fun N => a N - 1) w) (hN : N ∈ sky) :
    coeff φ (y+w) N = a N ∧
    (I (y+w) N = I o N ↔ (a N)^2 = disc o φ y N) := by
  have hwa (v) : B w v N = (a N - 1) * B φ v N := by
    simpa only [dir_eq hN] using hw.bracket (N := N) v
  have e : B φ w N = (a N - 1) * I φ N := by
    rw [B_comm]; exact hwa φ
  constructor
  · rw [coeff, div_eq_iff (hp _ hN).ne', map_add, hy, Pi.add_apply, e]; ring
  · rw [disc, I_add, show I w = B w w from rfl, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hwa, hwa, e, hy, ← sub_eq_iff_eq_add', eq_div_iff (hp _ hN).ne']
    constructor <;> intro h <;> linarith

lemma back_flat (h : Scale φ (fun N => coeff φ v N - 1) w) :
    B φ (v - w) = I φ := by
  refine B_eq fun N hN => ?_
  rw [map_sub, Pi.sub_apply, B_comm φ w, h.bracket, dir_eq hN, coeff]
  change B φ v N - (B φ v N / I φ N - 1) * I φ N = I φ N
  rw [sub_mul, div_mul_cancel₀ _ (hp _ hN).ne', one_mul, sub_sub_cancel]

/-- Cut with `a = sqrt(disc)-1`, recover with `coeff - 1`. -/
public lemma make (o : SNews) {lo hi : ℝ} (hs : φ ∈ window (Icc lo hi)) (hm : D φ = 0) :
    ∃ cut ray Zone Pos, Radial o φ (Icc lo hi) cut ray Zone Pos := by
  let k y N := root (disc o φ y N)
  have kc : Probe (fun y N => k y N - 1) :=
    fun hn ho hx hN => (root_cd.contDiffAt.comp _
      (disc_probe hp hn ho hx hN)).sub contDiffAt_const
  have rc : Probe (fun v N => coeff φ v N - 1) :=
    fun hn ho hx hN => (coeff_probe hp hn ho hx hN).sub contDiffAt_const
  obtain ⟨cut, cs, hc⟩ := kc.scale (compact hs)
  obtain ⟨ray, rs, hr⟩ := rc.scale (compact hs)
  have flat (v) := back_flat hp (hr v)
  refine ⟨cut, ray, _, _, cs, rs, fun y => (hc y).support hs, fun y => (hc y).memory hm,
    Probe.isOpen (disc_probe (o := o) hp) (1/2), Probe.isOpen (coeff_probe hp) 0, ?_, ?_, flat, ?_, ?_⟩
  · intro y hy
    have e N : disc o φ y N = 1 := by simp [disc, hy]
    have h0 : Scale φ (fun _ => 0) 0 := by ext p : 1; simp [raw]
    refine ⟨fun N _ => by rw [e]; norm_num, (hc y).eq h0 fun N _ => ?_⟩
    dsimp only [k]
    rw [e, root_eq (by norm_num), Real.sqrt_one, sub_self]
  · intro y w he
    exact (hc y).eq (hc w) (fun N _ => by dsimp only [k, disc]; rw [he])
  · intro y hz hy
    have eq N (hN : N ∈ sky) := step (o := o) hp hy (hc y) hN
    have pos N (hN : N ∈ sky) : 0 < disc o φ y N := lt_trans (by norm_num) (hz _ hN)
    refine ⟨fun N hN => ?_, I_eq fun N hN => (eq _ hN).2.mpr ?_,
      (hr _).eq (hc y) fun N hN => congrArg (· - 1) (eq N hN).1⟩
    · rw [(eq N hN).1]
      dsimp only [k]
      rw [root_eq (hz N hN)]
      exact Real.sqrt_pos.2 (pos _ hN)
    · dsimp only [k]
      rw [root_eq (hz N hN), Real.sq_sqrt (pos N hN).le]
  · intro v hv he hz
    refine (hc _).eq (hr _) fun N hN => ?_
    have p := (step (o := o) hp (flat v) (hr v) hN).2.mp (by rw [sub_add_cancel, he])
    dsimp only [k]
    rw [root_eq (hz N hN), ← p, Real.sqrt_sq (hv N hN).le]

end Radial

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork
