module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHeGlyph
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Observable test atoms

We show that for the He robustness criterion, it suffices to use
the work identity for observables in the span of certain atoms.
These use even angular monomials, arbitrary smooth spacetime
Hermitian fibers, and one normalized root or angular coordinate.

The proof approximates transported tests through first derivatives,
using the angular diagonal lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Atoms

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow
open Set Filter MeasureTheory Micro Ultra
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Joint C¹ convergence at a test. -/
structure First (x : Hy X) (x₀ : X) (f : Hy (X → E)) (f₀ : X → E) : Prop where
  val : Near (𝓝 (f₀ x₀)) (f x)
  diff : Ev (DifferentiableAt ℝ f x)
  refdiff : DifferentiableAt ℝ f₀ x₀
  der : Near (𝓝 (fderiv ℝ f₀ x₀)) (fderiv ℝ f x)

namespace First

variable {x : Hy X} {x₀ : X} {f g : Hy (X → E)} {f₀ g₀ : X → E}

theorem fixed (a : Near (𝓝 x₀) x) (c : ContDiffAt ℝ 1 f₀ x₀) :
    First x x₀ f₀ f₀ :=
  ⟨a.map_nhds c.continuousAt,
    (a.tendsto.eventually (c.eventually (by decide))).mono fun _ c => c.differentiableAt one_ne_zero,
    c.differentiableAt one_ne_zero,a.map_nhds (c.continuousAt_fderiv one_ne_zero)⟩

theorem pair {h : Hy (X → F)} {h₀ : X → F}
    (p : First x x₀ f f₀) (q : First x x₀ h h₀) :
    First x x₀ (fun s => (f s,h s)) (fun s => (f₀ s,h₀ s)) := by
  refine ⟨p.val.tendsto.prodMk_nhds q.val.tendsto,
    (filter_all _ => (¡p.diff).prodMk ¡q.diff),p.refdiff.prodMk q.refdiff,?_⟩
  rw [(p.refdiff.hasFDerivAt.prodMk q.refdiff.hasFDerivAt).fderiv]
  exact (((ContinuousLinearMap.prodL ℝ).continuous.tendsto _).comp
    (p.der.tendsto.prodMk_nhds q.der.tendsto)).congr'
      (filter_all _ => ((¡p.diff).hasFDerivAt.prodMk (¡q.diff).hasFDerivAt).fderiv.symm)

theorem comp {h : Hy (E → F)} {h₀ : E → F}
    (p : First x x₀ f f₀) (q : First (f x) (f₀ x₀) h h₀) :
    First x x₀ (h ∘ f) (h₀ ∘ f₀) := by
  refine ⟨q.val,(filter_all _ => (¡q.diff).comp x ¡p.diff),q.refdiff.comp x₀ p.refdiff,?_⟩
  rw [fderiv_comp x₀ q.refdiff p.refdiff]
  exact (((continuous_fst.clm_comp continuous_snd).tendsto _).comp
    (q.der.tendsto.prodMk_nhds p.der.tendsto)).congr'
      (filter_all _ => (fderiv_comp x ¡q.diff ¡p.diff).symm)

theorem post {h : E → F} (p : First x x₀ f f₀) (c : ContDiffAt ℝ 1 h (f₀ x₀)) :
    First x x₀ (h ∘ f) (h ∘ f₀) :=
  p.comp (fixed p.val c)

theorem add (p : First x x₀ f f₀) (q : First x x₀ g g₀) :
    First x x₀ (f+g) (f₀+g₀) :=
  (p.pair q).post (contDiffAt_fst.add contDiffAt_snd)

end First

open scoped Convolution
variable [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure (volume (α := X))]

def moll (φ : ContDiffBump (0 : X)) (f : X → E) :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

theorem moll_cd {f : X → E} (c : Continuous f) (φ : ContDiffBump (0 : X)) :
    ContDiff ℝ ∞ (moll φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed c.locallyIntegrable

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem moll_der {f : X → E} (c : ContDiff ℝ 1 f) (φ : ContDiffBump (0 : X)) (x : X) :
    fderiv ℝ (moll φ f) x = moll φ (fderiv ℝ f) x := by
  let w := φ.normed volume
  have cw : Continuous w := φ.continuous_normed
  have kw : HasCompactSupport w := φ.hasCompactSupport_normed
  have cc := c.continuous_fderiv one_ne_zero
  obtain ⟨M,e⟩ := ((isCompact_closedBall x 1).prod kw).exists_bound_of_continuousOn
    (cc.comp (continuous_fst.sub continuous_snd)).continuousOn
  have ca (s) : Continuous (fun y => w y • f (s-y)) :=
    cw.smul (c.continuous.comp (continuous_const.sub continuous_id))
  apply (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun s y => w y • f (s-y)) (F' := fun s y => w y • fderiv ℝ f (s-y))
    (Metric.closedBall_mem_nhds x zero_lt_one) (.of_forall fun s => (ca s).aestronglyMeasurable)
    ((ca x).integrable_of_hasCompactSupport kw.smul_right)
    (cw.smul (cc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    ?_ (φ.integrable_normed.norm.mul_const M) ?_).fderiv
  · refine .of_forall fun y s hs => ?_
    change _ ≤ ‖w y‖ * M
    rw [norm_smul]
    by_cases hy : w y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left (e (s,y) ⟨hs,subset_closure hy⟩) (norm_nonneg _)
  · exact .of_forall fun y s _ =>
      ((c.differentiable one_ne_zero _).hasFDerivAt.comp s
        ((hasFDerivAt_id s).sub_const y)).const_smul _

theorem moll_near {φ : Hy (ContDiffBump (0 : X))} (z : Near (𝓝 0) φ.rOut)
    {x : Hy X} {x₀ : X} (n : Near (𝓝 x₀) x)
    {f : X → E} (c : Continuous f) : Near (𝓝 (f x₀)) (moll φ f x) :=
  ContDiffBump.convolution_tendsto_right (g := fun _ => f) z.tendsto
    (.of_forall fun _ => c.aestronglyMeasurable) ((c.tendsto x₀).comp tendsto_snd) n.tendsto

theorem moll_first {φ : Hy (ContDiffBump (0 : X))} (z : Near (𝓝 0) φ.rOut)
    {x : Hy X} {x₀ : X} (n : Near (𝓝 x₀) x)
    {f : X → E} (c : ContDiff ℝ 1 f) : First x x₀ (moll φ f) f :=
  ⟨moll_near z n c.continuous,.of_forall ((moll_cd c.continuous φ).differentiable (by decide) x),
    c.differentiable one_ne_zero x₀,(moll_near z n (c.continuous_fderiv one_ne_zero)).congr
      (.of_forall (moll_der c φ x).symm)⟩

end

local notation "Y" => V 3
local notation "Z" => PS 3
local notation "X" => ℝ × PS 3

open Hodge

theorem dir_sq {y : Y} (n : y ≠ 0) : ∑ j, dir y j ^ 2 = 1 := by
  simpa only [rad_dir n,one_mul,dotProduct,pow_two] using (rad_sq (dir y)).symm

def moment (l : Word) (y : Y) := Angular.mono l (dir y)

theorem moment_neg (l : Word) (y : Y) : moment l (-y) = moment l y := by
  simp only [moment,dir_neg,Angular.mono_neg]

variable {k : ℕ}

theorem hrad : HClass k (-1) (fun z : Z => (rad z.2)⁻¹) := by
  rw [show (fun z : Z => (rad z.2)⁻¹) = freqRad (-1) from funext fun z => by
    rw [freqRad, Real.rpow_neg (rad_nonneg _),Real.rpow_one]]
  exact HClass.freqRad _

theorem dir_class (j : Fin 3) : HClass k 0 (fun z : Z => dir z.2 j) :=
  (hrad.smul (HClass.coord j)).order (neg_add_cancel _)

theorem moment_class (l : Word) : HClass k 0 (fun z : Z => moment l z.2) := by
  induction l using Multiset.induction with
  | empty =>
    simp only [moment, Angular.mono_zero]
    exact HClass.const _
  | cons t l h =>
    simp only [moment, Angular.mono_cons]
    exact (((dir_class t.1).smul (dir_class t.2)).smul h).order (by ring)

/-! ## The slots

For `p` the positive polarization Hamiltonian (output here
`p = -D-H`, where `H` is the root half-gap), use `(-p,ξ)`.
The sum of the time slots at opposite directions never vanishes.
-/

variable {T : Set ℝ} {p : ℝ → Z → ℝ}

def gain (p : ℝ → Z → ℝ) : Fin 4 → ℝ → Z → ℝ :=
  Fin.cons (fun t z => -2 * ((rad z.2)⁻¹ * p t z))
    (fun j _ z => 2 * dir z.2 j)

theorem g_time (t : ℝ) (z : Z) : gain p 0 t z = -2 * ((rad z.2)⁻¹ * p t z) := rfl

theorem g_space (j : Fin 3) (t : ℝ) (z : Z) :
    gain p j.succ t z = 2 * dir z.2 j := by simp [gain]

theorem gain_path (h : HPath T k 1 p) (i) :
    HPath T k 0 (gain p i) := by
  cases i using Fin.cases with
  | zero =>
    exact ((hrad.path.smul h).order (neg_add_cancel _)).const_smul (-2 : ℝ)
  | succ j =>
    simp only [gain,Fin.cons_succ]
    exact (dir_class j).path.const_smul (2 : ℝ)

def rev (z : Z) : Z := (z.1, -z.2)

theorem rev_eq (z : Z) : rev z = dilPhase (-1) z := by simp [dilPhase, rev]

def flip₀ (p : ℝ → Z → ℝ) (t : ℝ) (z : Z) := gain p 0 t (rev z)

def den (p : ℝ → Z → ℝ) (t : ℝ) (z : Z) :=
  gain p 0 t z + flip₀ p t z

def cof (p : ℝ → Z → ℝ) : Fin 4 → ℝ → Z → ℝ :=
  Fin.cons (fun _ _ => 1) (fun j t z => dir z.2 j * (2⁻¹ * flip₀ p t z))

theorem flip_path (h : HPath T k 1 p) : HPath T k 0 (flip₀ p) := by
  unfold flip₀
  simp only [rev_eq]
  exact (gain_path h 0).comp_dil (by norm_num)

theorem den_path (h : HPath T k 1 p) : HPath T k 0 (den p) :=
  (gain_path h 0).add (flip_path h)

theorem cof_path (h : HPath T k 1 p) (i) : HPath T k 0 (cof p i) := by
  cases i using Fin.cases
  · exact HPath.const _
  · simp only [cof,Fin.cons_succ]
    exact ((dir_class _).path.smul ((flip_path h).const_smul (2⁻¹:ℝ))).order (zero_add _)

theorem adjugate (p : ℝ → Z → ℝ) (t : ℝ) (z : Z) (n : z.2 ≠ 0) :
    (∑ i, gain p i t z * cof p i t z) = den p t z ∧
    (∑ i, gain p i t z * cof p i t (rev z)) = 0 := by
  have e : flip₀ p t (rev z) = gain p 0 t z := by simp [flip₀,rev]
  have d : dir (rev z).2 = -dir z.2 := dir_neg _
  simp only [Fin.sum_univ_succ (n := 3),g_space,cof,Fin.cons_zero,Fin.cons_succ,mul_one,
    den,e,d,Pi.neg_apply]
  constructor
  · congr 1
    conv_rhs => rw [← one_mul (flip₀ p t z),← dir_sq n,Finset.sum_mul]
    apply Finset.sum_congr rfl; intros; ring
  · rw [← eq_neg_iff_add_eq_zero, eq_comm,neg_eq_iff_eq_neg]
    conv_rhs => rw [← one_mul (-_),← dir_sq n,Finset.sum_mul]
    apply Finset.sum_congr rfl; intros; ring

variable {I : Type} [Fintype I]
local notation "M" => Matrix I I ℂ

/-- Smooth Hermitian slot coefficient. -/
structure Color (b : ℝ × Y → M) : Prop where
  cd : ContDiff ℝ ∞ b
  per : ∀ t, TPer (fun y => b (t,y))
  sym : ∀ t, (b t)ᴴ = b t

def atom (p : ℝ → Z → ℝ) (i : Fin 4) (l : Word) (b : ℝ × Y → M) (s : X) :=
  gain p i s.1 s.2 • moment l s.2.2 • b (s.1,s.2.1)

/-- Admissible approximants for He. -/
def palette (p : ℝ → Z → ℝ) : Submodule ℝ (X → M) :=
  Submodule.span ℝ {J | ∃ i l b, Color b ∧ J = atom p i l b}

theorem color_mem (p : ℝ → Z → ℝ) i l {b : ℝ × Y → M} (c : Color b) :
    atom p i l b ∈ palette p :=
  Submodule.subset_span ⟨i,l,b,c,rfl⟩

theorem path {J : X → M} (m : J ∈ palette p) (h : HPath T k 1 p) :
    HPath T k 0 (Function.curry J) ∧ ∀ s, (J s)ᴴ = J s := by
  induction m using Submodule.span_induction with
  | mem J hJ =>
    obtain ⟨i,l,b,c,rfl⟩ := hJ
    have cd : HPath T k 0 (fun t (z : Z) => b (t,z.1)) :=
      ⟨fun {_} _ {_} _ =>
        ((c.cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_fst.prodMk contDiff_snd.fst)).contDiffAt,
       fun {_} _ {_} _ {_} _ => by simp [dilPhase],
       fun {_} _ {_} _ i => c.per _ _ i⟩
    exact ⟨((gain_path h i).smul ((moment_class l).path.smul cd)).order (by ring),
      fun s => by simp [atom,c.sym]⟩
  | zero => exact ⟨.const 0,by simp⟩
  | add _ _ _ _ x y => exact ⟨x.1.add y.1,fun s => by simp [x.2,y.2]⟩
  | smul r _ _ x => exact ⟨x.1.const_smul r,fun s => by simp [x.2]⟩

/-! ## Dual-slot polynomial sampling -/

def spt (s : X) (y : Y) : X := (s.1,(s.2.1,y))
def axis (s : X) : Y := dir s.2.2

def herm : M →L[ℝ] M :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + cmatStarL)

theorem herm_adj (A : M) : (herm A)ᴴ = herm A := by
  change ((2⁻¹ : ℝ) • (A + Aᴴ))ᴴ = (2⁻¹ : ℝ) • (A + Aᴴ)
  simp [add_comm]

theorem herm_fix {A : M} (h : Aᴴ = A) : herm A = A := by
  change (2⁻¹ : ℝ) • (A + Aᴴ) = A
  rw [h,← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

/-- Slot coefficient bundle. -/
abbrev Pigment (I : Type) := X → Fin 4 → Matrix I I ℂ

def row (p : ℝ → Z → ℝ) (B : Pigment I) (s : X × Y) : M :=
  ∑ i, gain p i s.1.1 s.1.2 • herm (B (spt s.1 s.2) i)

def live (T : Set ℝ) : Set X := {s | s.1 ∈ T ∧ s.2.2 ≠ 0}

theorem axis_cd {s : X} (n : s.2.2 ≠ 0) : ContDiffAt ℝ 1 axis s :=
  (contDiffAt_dir n).comp s (f := fun z => z.2.2) contDiffAt_snd.snd

def render (p : ℝ → Z → ℝ) (a : X × (Fin 4 → M)) : M :=
  ∑ i, gain p i a.1.1 a.1.2 • herm (a.2 i)

theorem render_cd (h : HPath T 1 1 p) {a : X × (Fin 4 → M)} (l : a.1 ∈ live T) :
    ContDiffAt ℝ 1 (render p) a := by
  unfold render
  refine ContDiffAt.sum fun i _ => ?_
  have c : ContDiffAt ℝ 1 (Function.uncurry (gain p i)) a.1 :=
    (gain_path h i).cd l.1 l.2
  exact (c.comp a contDiffAt_fst).smul ((herm (I := I)).contDiff.contDiffAt.comp a
    ((contDiff_apply ℝ M i).contDiffAt.comp a contDiffAt_snd))

def picture (p : ℝ → Z → ℝ) (B : Pigment I) :=
  Angular.Good.diagonal (row p B) axis

theorem picture_first (h : HPath T 1 1 p)
    {B : Hy (Pigment I)} {B₀ : Pigment I}
    (b : ∀ s₀ (s : Hy X), Near (𝓝 s₀) s → First s s₀ B B₀)
    {s₀ : X} {s : Hy X} (n : Near (𝓝 s₀) s) (l : s₀ ∈ live T) :
    First s s₀ (picture p B) (picture p B₀) := by
  have part {d : X → Y} (c : ContDiffAt ℝ 1 d s₀) :
      First s s₀ (fun x => row p B (x,d x)) (fun x => row p B₀ (x,d x)) := by
    have f := First.fixed n (show ContDiffAt ℝ 1 (fun x => spt x (d x)) s₀ from
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk c))
    exact ((First.fixed n contDiffAt_id).pair (f.comp (b _ _ f.val))).post (render_cd h l)
  exact (part (axis_cd l.2)).add (part (axis_cd l.2).neg)

def Lives (B : Pigment I) : Prop :=
  (∀ t y, TPer (fun x => B (t,(x,y)))) ∧ ∃ R : ℝ, ∀ s : X, R < ‖s.2.2‖ → B s = 0

theorem approx_picture {K : Set X} (compact : IsCompact K) (sub : K ⊆ live T)
    (h : HPath T 1 1 p) {B : Pigment I} (c : ContDiff ℝ ∞ B) (b : Lives B)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ J ∈ palette p, ∀ s ∈ K, ‖picture p B s - J s‖ ≤ ε ∧
       ‖fderiv ℝ (picture p B) s - fderiv ℝ J s‖ ≤ ε := by
  have g : Angular.Good K (row p B) := by
    obtain ⟨R,e⟩ := b.2
    refine ⟨fun s hs y => ?_,?_⟩
    · let z : X × Y → X := fun w => spt w.1 w.2
      have d : ContDiff ℝ 1 z :=
        contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)
      rw [show row p B = render p ∘ (fun w => (w.1,(B ∘ z) w)) from by
        unfold row render z; simp only [Function.comp_def]]
      apply ContDiffAt.comp
      · exact render_cd h (sub hs)
      · exact (contDiff_fst.prodMk ((c.of_le (by decide)).comp d)).contDiffAt
    refine ⟨_,isCompact_closedBall 0 R,fun s _ y hy => ?_⟩
    have a : ∀ᶠ w in 𝓝 (s,y), R < ‖w.2‖ :=
      continuous_snd.norm.continuousAt.eventually (lt_mem_nhds (by simpa using hy))
    filter_upwards [a] with w hw
    simp [row,e (spt w.1 w.2) hw]
  refine let ⟨J,m,_,q⟩ := g.approx_even (fun _ hs => axis_cd (sub hs).2) (palette p)
             ?_ compact pos; ⟨J,m,q⟩
  intro l y
  let D i (v : ℝ × Y) := herm (B (v.1,(v.2,y)) i)
  have a (i) : Color (D i) :=
    ⟨(herm (I := I)).contDiff.comp ((contDiff_apply ℝ M i).comp (c.comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := y)))))),
      fun t => (b.1 t y).map (fun z => herm (z i)),fun _ => herm_adj _⟩
  have m : ∑ i, atom p i l (D i) ∈ palette p :=
    Submodule.sum_mem _ (fun i _ => color_mem p i l (a i))
  rw [(show (fun s => Angular.mono l (axis s) • row p B (s,y)) =
      ∑ i, atom p i l (D i) from funext fun s => by
    simp only [row,Finset.smul_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl; intros; exact smul_comm ..)]
  exact m

theorem Lives.mollify {B : Pigment I} (b : Lives B) (φ : ContDiffBump (0 : X)) :
    Lives (moll φ B) := by
  constructor
  · intro t y x j
    change ∫ a, φ.normed volume a • B ((t,(x + grid j,y)) - a) =
      ∫ a, φ.normed volume a • B ((t,(x,y)) - a)
    refine integral_congr_ae (.of_forall fun a => ?_)
    change _ • B (t-a.1,(x + grid j - a.2.1,y-a.2.2)) = _
    rw [add_sub_right_comm]
    exact congrArg (_ • ·) (b.1 _ _ _ j)
  · obtain ⟨R,e⟩ := b.2
    refine ⟨R+φ.rOut,fun s hs => ?_⟩
    have ss := e s (lt_trans (lt_add_of_pos_right R φ.rOut_pos) hs)
    refine (φ.normed_convolution_eq_right ?_).trans ss
    intro x hx
    rw [ss]
    apply e
    have l : dist s.2.2 x.2.2 < φ.rOut :=
      calc _ ≤ dist s.2 x.2 := le_max_right _ _
           _ ≤ dist s x := le_max_right _ _
           _ < φ.rOut := by rwa [dist_comm]
    rw [dist_eq_norm] at l
    linarith [norm_le_insert' s.2.2 x.2.2]

theorem vanishing_bump : ∃ φ : Hy (ContDiffBump (0 : X)), Near (𝓝 0) φ.rOut := by
  obtain ⟨r,n⟩ := Ultra.exists_near (𝓝[>] (0 : ℝ))
  let φ : Hy (ContDiffBump (0 : X)) :=
    if h : 0 < r then ⟨r/2,r,half_pos h,half_lt_self h⟩ else ⟨1,2,zero_lt_one,one_lt_two⟩
  have e : Ev (r = φ.rOut) := by
    filter_upwards [n.tendsto.eventually self_mem_nhdsWithin] with _ h
    simp [φ,(show 0 < r from h)]
  exact ⟨φ,(n.tendsto.mono_right nhdsWithin_le_nhds).congr' e⟩

theorem cloud {K : Set X} (compact : IsCompact K) (sub : K ⊆ live T)
    (h : HPath T 1 1 p) {B : Pigment I} (c : ContDiff ℝ 1 B) (b : Lives B) :
    ∃ J : Hy (X → M), Ev (J ∈ palette p) ∧
      ∀ s₀ ∈ K, ∀ s : Hy X, Ev (s ∈ K) → Near (𝓝 s₀) s → First s s₀ J (picture p B) := by
  have : (volume : Measure X).IsAddLeftInvariant :=
    ⟨fun s => ((measurePreserving_add_left volume s.1).prod
      ((measurePreserving_add_left volume s.2.1).prod (measurePreserving_add_left volume s.2.2))).map_eq⟩
  have : (volume : Measure X).IsAddHaarMeasure := .mk
  obtain ⟨φ,z⟩ := vanishing_bump
  obtain ⟨J,q⟩ := ev_exists.mp (show Ev _ from .of_forall
    (approx_picture compact sub h (moll_cd c.continuous φ) (b.mollify φ) φ.rOut_pos))
  obtain ⟨m,q⟩ := ev_and.mp q
  refine ⟨J,m,fun s₀ hs₀ s hs n => ?_⟩
  have w := picture_first h (fun _ _ d => moll_first z d c) n (sub hs₀)
  have e := (show Ev _ from filter_all _ => (¡q) s ¡hs)
  refine ⟨w.val.trans_dist ?_, ?_,w.refdiff,w.der.trans_dist ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z.tendsto
      (.of_forall fun _ => dist_nonneg)
      (e.mono fun d => by rw [dist_eq_norm]; exact d.1)
  · filter_upwards [m,hs] with _ m hs
    exact ((path m h).1.cd (sub hs).1 (sub hs).2).differentiableAt (by decide)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z.tendsto
      (.of_forall fun _ => dist_nonneg)
      (e.mono fun d => by rw [dist_eq_norm]; exact d.2)

theorem cut {s D : Set (ℝ × Y)} (cs : IsClosed s) (op : IsOpen D) (sub : s ⊆ D) :
    ∃ χ : ℝ × Y → ℝ, ContDiff ℝ 1 χ ∧ EqOn χ 1 s ∧ tsupport χ ⊆ D := by
  obtain ⟨u,ou,su,ud⟩ := normal_exists_closure_subset cs op sub
  obtain ⟨f,ef,cf,p⟩ := ou.exists_contDiff_support_eq (n := 1)
  obtain ⟨g,eg,cg,q⟩ := cs.isOpen_compl.exists_contDiff_support_eq (n := 1)
  refine ⟨fun x => f x / (f x + g x),cf.div (cf.add cg) ?_,?_,(closure_mono ?_).trans ud⟩
  · intro x he
    have a := (p (mem_range_self x)).1
    have b := (q (mem_range_self x)).1
    have : x ∈ s := not_not.mp fun h => (show g x ≠ 0 from eg.symm.subset h) (by linarith)
    exact (show f x ≠ 0 from ef.symm.subset (su this)) (by linarith)
  · intro x hx
    have e : g x = 0 := by
      apply Function.notMem_support.mp
      rwa [eg,mem_compl_iff,not_not]
    simp only [e,add_zero, div_self (show f x ≠ 0 from ef.symm.subset (su hx)), Pi.one_apply]
  · rw [← ef]
    exact fun x h e => h (by simp only [e,zero_div])

def dual (p : ℝ → Z → ℝ) (H : ℝ → Z → M) (s : X) i :=
  cof p i s.1 s.2 • (den p s.1 s.2)⁻¹ • H s.1 s.2

def unit : Set Y := {y | rad y = 1}

theorem unit_closed : IsClosed unit := isClosed_eq continuous_rad continuous_const

variable {A : ℝ} {H : ℝ → Z → Matrix I I ℂ}

structure Target (A : ℝ) (T : Set ℝ) (p : ℝ → Z → ℝ) (H : ℝ → Z → M) : Prop where
  open_dom : IsOpen T
  sub : Icc 0 A ⊆ T
  phase : HPath T 1 1 p
  gap : ∀ t ∈ T, ∀ z : Z, z.2 ≠ 0 → den p t z ≠ 0
  target : HPath T 1 0 H
  sym : ∀ t ∈ Icc 0 A, ∀ z : Z, z.2 ≠ 0 → (H t z)ᴴ = H t z

namespace Target
variable (h : Target A T p H)
include h

theorem pigment :
    ∃ B : Pigment I, Lives B ∧ ContDiff ℝ 1 B ∧
      ∀ s : X, s.1 ∈ Icc 0 A → s.2.2 ∈ unit → B s = dual p H s := by
  obtain ⟨χ,c,e,k⟩ := cut (isClosed_Icc.prod unit_closed)
    (h.open_dom.prod (isOpen_Ioo.preimage continuous_rad))
    (show Icc 0 A ×ˢ unit ⊆ T ×ˢ (rad ⁻¹' Ioo 0 2) from prod_mono h.sub
      (fun _ hs => by rw [mem_preimage,hs]; exact ⟨zero_lt_one,one_lt_two⟩))
  refine ⟨fun s => χ (s.1,s.2.2) • dual p H s,⟨?_,2,?_⟩,?_,?_⟩
  · intro t y x j
    by_cases d : (t,y) ∈ tsupport χ
    · obtain ⟨tT,m⟩ := k d
      have z : (x,y).2 ≠ 0 := rad_pos_iff.mp m.1
      simp only
      congr 1
      funext i
      change cof _ _ _ (deckPhase j (x,y)) • (den _ _ (deckPhase j (x,y)))⁻¹ •
        H t (deckPhase j (x,y)) = _
      rw [(cof_path h.phase i).deck tT z,(den_path h.phase).deck tT z,h.target.deck tT z]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport d]
  · intro s d
    have n : (s.1,s.2.2) ∉ tsupport χ := fun e => (not_lt_of_ge (d.le.trans (norm_le_rad _))) (k e).2.2
    simp [image_eq_zero_of_notMem_tsupport n]
  · refine contDiff_iff_contDiffAt.mpr fun s => ?_
    have a : ContDiff ℝ 1 (fun s : X => (s.1,s.2.2)) :=
      contDiff_fst.prodMk contDiff_snd.snd
    by_cases d : (s.1,s.2.2) ∈ tsupport χ
    · obtain ⟨tT,m⟩ := k d
      have z : s.2.2 ≠ 0 := rad_pos_iff.mp m.1
      exact (c.comp a).contDiffAt.smul (contDiffAt_pi.mpr fun i =>
        ((cof_path h.phase i).cd tT z).smul ((((den_path h.phase).cd tT z).inv
          (h.gap _ tT _ z)).smul (h.target.cd tT z)))
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [a.continuous.continuousAt.eventually
        ((isClosed_tsupport _).isOpen_compl.mem_nhds d)] with _ d
      rw [image_eq_zero_of_notMem_tsupport d,zero_smul]
  · intro s t u
    simp only [@e (s.1,s.2.2) ⟨t,u⟩, Pi.one_apply,one_smul]

theorem exact_picture :
    ∃ B : Pigment I, Lives B ∧ ContDiff ℝ 1 B ∧
      EqOn (picture p B) (Function.uncurry H) (live (Icc 0 A)) := by
  obtain ⟨B,b,c,d⟩ := h.pigment
  refine ⟨B,b,c,?_⟩
  rintro ⟨t,z⟩ ⟨ht,n⟩
  change t ∈ _ at ht
  change z.2 ≠ 0 at n
  let y := dir z.2
  let u : Z := (z.1,y)
  have tT := h.sub ht
  have eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Z → E}
      (g : HPath T 1 0 f) : f t u = f t z := by
    rw [show u = dilPhase (rad z.2)⁻¹ z from rfl, g.dil tT n (inv_pos.mpr (rad_pos_iff.mpr n))]
    simp
  have eval (v : Y) (hv : v ∈ unit) :
      row p B ((t,z),v) =
        (∑ i, gain p i t u * cof p i t (z.1,v)) • herm ((den p t (z.1,v))⁻¹ • H t (z.1,v)) := by
    unfold row
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    change gain p i t z • herm (B (t,(z.1,v)) i) = _
    rw [eq (gain_path h.phase i), d _ ht hv, dual, map_smul,smul_smul]
  obtain ⟨r,s⟩ := adjugate p t u (dir_eq_zero.not.mpr n)
  change row p B ((t,z),y) + row p B ((t,z),-y) = H t z
  have v : -y ∈ unit := by simpa [unit,y] using rad_dir n
  rw [eval y (rad_dir n),eval (-y) v,show ((z.1,y):Z) = u from rfl,
    show ((z.1,-y):Z) = rev u from rfl,r,s,zero_smul,add_zero,← map_smul,
    smul_inv_smul₀ (h.gap t tT u (dir_eq_zero.not.mpr n)),eq h.target,herm_fix (h.sym _ ht _ n)]

theorem dense {K : Set X} (compact : IsCompact K) (sub : K ⊆ live (Icc 0 A))
    (pos : 0 < A) :
    ∃ J : Hy (X → M), Ev (J ∈ palette p) ∧
      ∀ s₀ ∈ K, ∀ s : Hy X, Ev (s ∈ K) → Near (𝓝 s₀) s →
        First s s₀ J (Function.uncurry H) := by
  obtain ⟨B,b,c,e⟩ := h.exact_picture
  obtain ⟨J,m,a⟩ := cloud compact (fun _ hs => ⟨h.sub (sub hs).1,(sub hs).2⟩) h.phase c b
  refine ⟨J,m,fun s₀ hs₀ s hs n => ?_⟩
  have u : UniqueDiffOn ℝ (live (Icc 0 A)) := by
    have z : UniqueDiffOn ℝ {s : X | s.1 ∈ Icc 0 A} :=
      uniqueDiffOn_convex (fun {_} hx {_} hy a b ha hb k => convex_Icc 0 A hx hy ha hb k)
        ⟨(A/2,0),mem_interior_iff_mem_nhds.mpr (continuous_fst.continuousAt
          (Icc_mem_nhds (half_pos pos) (half_lt_self pos)))⟩
    exact z.inter (isOpen_ne_fun continuous_snd.snd continuous_const)
  have l := sub hs₀
  have d : DifferentiableAt ℝ (Function.uncurry H) s₀ :=
    (h.target.cd (h.sub l.1) l.2).differentiableAt (by decide)
  obtain ⟨v,t,g,z⟩ := a _ hs₀ _ hs n
  rw [(u _ l).eq g.hasFDerivAt.hasFDerivWithinAt
    (d.hasFDerivAt.hasFDerivWithinAt.congr e (e l))] at z
  rw [e l] at v
  exact ⟨v,t,d,z⟩

end Target

/-! ## Application to the cost criterion -/

open He

variable [DecidableEq I] {w : ℝ → WC 3 I}

structure Weather (A : ℝ) (w : ℝ → WC 3 I) : Prop where
  good : ∃ T, Icc 0 A ⊆ T ∧ WC.Region T 200000 w ∧
    HPath T 40000 1 (ham w) ∧ HPath T 40000 0 (rate w 1)

namespace Weather
open Ultra.Extensions

variable (hw : Weather A w)
include hw

theorem regular : He.Regular A w :=
  let ⟨_,s,r,_⟩ := hw.good
  ⟨_,s,r⟩

theorem sign : HPath (Icc 0 A) 40000 1 (ham w) :=
  let ⟨_,s,_,p,_⟩ := hw.good; p.restrict s

theorem speed : HPath (Icc 0 A) 40000 0 (rate w 1) :=
  let ⟨_,s,_,_,l⟩ := hw.good; l.restrict s

theorem test {J : X → M} (m : J ∈ palette (ham w)) :
    He.Test A 20000 (Function.curry J) := by
  obtain ⟨_,s,r,p,_⟩ := hw.good
  obtain ⟨j,e⟩ := path m p
  exact ⟨⟨_,s,r.isOpen,j.of_le (by decide)⟩,fun {t} _ {z} _ => e (t,z)⟩

theorem target (g : Transported A w H) :
    ∃ T, Target A T (ham w) H := by
  obtain ⟨T₀,s₀,r,p,_⟩ := hw.good
  obtain ⟨T₁,s₁,o₁,h⟩ := g.path
  refine ⟨_,r.isOpen.inter o₁,subset_inter s₀ s₁,
    (p.restrict inter_subset_left).of_le (by decide), fun t ht z n => ?_,
    (h.restrict inter_subset_right).of_le (by decide),fun _ t _ => g.herm t⟩
  obtain ⟨_,m⟩ := r.hyp ht.1
  have e : rad (rev z).2 = rad z.2 := by simp [rev]
  rw [den,flip₀,g_time,g_time,e,rev_eq]
  have g : ham w t (dilPhase (-1) z) = -1 * (w t).p true z :=
    WC.p_pol' (w t) true z
  rw [g]
  have r : (w t).p true z - ham w t z = 2 * (1 * (w t).H z) :=
    WC.p_sub (w t) false z
  convert (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (inv_pos.mpr (rad_pos_iff.mpr n)))
    (m.H_pos n)).ne' using 1
  linear_combination 2 * (rad z.2)⁻¹ * r

theorem flux_path (pos : 0 < A) (h : HPath (Icc 0 A) 1 0 H) :
    HPath (Icc 0 A) 0 0 (He.flux w H) := by
  have l := hw.speed.of_le (Nat.zero_le _)
  have j := h.of_le (Nat.zero_le _)
  exact (h.hTime (uniqueDiffOn_Icc pos)).add
    ((((hw.sign.of_le (by decide)).hamApply h).order (by ring)).add
      ((j.mmul l).order (zero_add _)) |>.add ((l.conjTranspose.mmul j).order (zero_add _)))

omit hw in
theorem flux_eq {s : X} (d : DifferentiableAt ℝ (Function.uncurry H) s) :
    He.flux w H s.1 s.2 = fderiv ℝ (Function.uncurry H) s (1, hamVF (ham w s.1) s.2) +
      H s.1 s.2 * rate w 1 s.1 s.2 + (rate w 1 s.1 s.2)ᴴ * H s.1 s.2 := by
  obtain ⟨t,z⟩ := s
  rw [fderiv_hTime d]
  simp only [He.flux,hamFlux,hamApply,add_assoc]

theorem vector {s : X} (l : s ∈ live (Icc 0 A)) :
    ContinuousAt (fun s : X => hamVF (ham w s.1) s.2) s := by
  have d := ((hw.sign.of_le (show 0+1 ≤ _ by decide)).cd_fderiv l.1 l.2).continuousAt
  exact (continuousAt_pi.mpr fun _ => d.clm_apply continuousAt_const).prodMk
    (continuousAt_pi.mpr fun _ => (d.clm_apply continuousAt_const).neg)

theorem flux_near {s₀ : X} (l : s₀ ∈ live (Icc 0 A)) {s : Hy X} (n : Near (𝓝 s₀) s)
    {J : Hy (X → M)} (g : First s s₀ J (Function.uncurry H)) :
    Near (𝓝 (He.flux w H s₀.1 s₀.2)) (He.flux w (Function.curry J) s.1 s.2) := by
  have r := (n.map_nhds (hw.speed.cd l.1 l.2).continuousAt).tendsto
  rw [flux_eq g.refdiff]
  have v := (tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds (n.map_nhds (hw.vector l)).tendsto
  have d := ((continuous_fst.clm_apply continuous_snd).tendsto _).comp
    (g.der.tendsto.prodMk_nhds v)
  exact ((d.add (g.val.tendsto.mul r)).add (r.star.mul g.val.tendsto)).congr'
    (g.diff.mono fun h => (flux_eq (H := Function.curry J) h).symm)

theorem approx (pos : 0 < A) (g : Transported A w H) {δ : ℝ} (hp : 0 < δ) :
    ∃ J ∈ palette (ham w), ∀ t ∈ Icc 0 A, ∀ z : Z, z.2 ≠ 0 →
      ‖He.flux w (Function.curry J) t z‖ ≤ δ ∧ ‖H t z - J (t,z)‖ ≤ δ := by
  obtain ⟨_,h⟩ := hw.target g
  let K := Icc 0 A ×ˢ He.reps 0 1
  have k : IsCompact K := isCompact_Icc.prod (compact_reps ..)
  have l : K ⊆ live (Icc 0 A) := fun _ hs => ⟨hs.1, nz_reps zero_lt_one hs.2⟩
  obtain ⟨J,m,a⟩ := h.dense k l pos
  have d : Ev (∀ s ∈ K, ‖He.flux w (Function.curry J) s.1 s.2‖ ≤ δ ∧
      ‖H s.1 s.2 - J s‖ ≤ δ) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun b => ?_
    obtain ⟨s₀,hs₀,n⟩ := k.exists_near b
    have i := l hs₀
    have c := h.target.cd (h.sub i.1) i.2
    have f := a _ hs₀ _ b n
    have t := (hw.flux_near i n f).tendsto.norm
    rw [g.zero i.1 i.2,norm_zero] at t
    have v := ((n.map_nhds c.continuousAt).tendsto.sub f.val.tendsto).norm
    rw [sub_self,norm_zero] at v
    exact (t.eventually (ge_mem_nhds hp)).and (v.eventually (ge_mem_nhds hp))
  apply ev_const.mp
  filter_upwards [m,d] with _ m d
  refine ⟨J,m,fun t ht z n => ?_⟩
  obtain ⟨u,k,e⟩ := (sky_image_reps 0 zero_lt_one).symm.subset (He.live n)
  have j := (path m hw.sign).1
  have f := hw.flux_path pos (j.of_le (by decide))
  rw [← (descends_hclass (f.slice ht)).eq n e,
    ← (descends_hclass (h.target.slice (h.sub ht))).eq n e]
  have je : J (t,u) = J (t,z) := (descends_hclass (j.slice ht)).eq n e
  rw [← je]
  exact d (t,u) ⟨ht,k⟩

end Weather

local notation "Wv" => FSeq 3 (Bool × I)

def testWork (J : X → M) (f y : ℝ → Wv) (t : ℝ) :=
  work (Function.curry J t) (f t) (y t)

omit [DecidableEq I] in
theorem testWork_add (J K : X → M) (f y : ℝ → Wv) (t) :
    testWork (J+K) f y t = testWork J f y t + testWork K f y t := by
  have e : meter (Function.curry (J+K) t) = meter (Function.curry J t) + meter (Function.curry K t) := by
    unfold meter pen oriented
    rw [← map_add,sdiag_add]
    rfl
  unfold testWork work
  rw [e, LinearMap.add_apply,pair_add_right,Complex.add_re]

omit [DecidableEq I] in
theorem testWork_smul (J : X → M) (r : ℝ) (f y : ℝ → Wv) (t) :
    testWork (r • J) f y t = r * testWork J f y t := by
  have e : meter (Function.curry (r • J) t) = (r : ℂ) • meter (Function.curry J t) := by
    rw [← Complex.coe_smul]
    unfold meter pen oriented
    rw [← map_smul,sdiag_smul]
    rfl
  unfold testWork work
  rw [e, LinearMap.smul_apply,pair_smul_right,Complex.re_ofReal_mul]

def FreeTest (A : ℝ) (f y : Hy (ℝ → Wv)) (J : X → M) :=
  (∫ t in (0:ℝ)..A, testWork J f y t) ≺ 1

theorem Weather.sends [CostAPI] (hw : Weather A w)
    {G : Hy (ℝ → FOp 3 (Bool × I) (Bool × I))} {f y : Hy (ℝ → Wv)}
    (ha : 1 ≤ A) (g : TrialSign A w G f y)
    (free : ∀ i l (b : ℝ × Y → M), Color b → FreeTest A f y (atom (ham w) i l b)) :
    Sends A w (y 0) (y A) := by
  have pos := lt_of_lt_of_le zero_lt_one ha
  have c {J : X → M} (m : J ∈ palette (ham w)) :
      Ev (IntervalIntegrable (testWork J f y) volume 0 A) :=
    filter_all _ => (CostAPI.work_cont (hw.test m) ¡g.force ¡g.fits ¡g.cont
      (¡g.deriv).continuousOn).intervalIntegrable_of_Icc pos.le
  suffices span : ∀ J ∈ palette (ham w), FreeTest A f y J by
    apply CostAPI.sends ha hw.regular g
    intro H h δ hp
    obtain ⟨J,m,d⟩ := hw.approx pos h hp
    exact ⟨Function.curry J, hw.test m,d,span J m⟩
  intro J m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨i,l,b,c,rfl⟩ := m
    exact free i l b c
  | zero =>
    rw [← zero_smul ℝ (0 : X → M)]
    simp only [FreeTest,testWork_smul,zero_mul,intervalIntegral.integral_zero]
    ugrow []
  | smul _ _ _ h =>
    unfold FreeTest at *
    simp only [testWork_smul,intervalIntegral.integral_const_mul]
    ugrow [h]
  | add J K j k h g =>
    unfold FreeTest at *
    simp only [testWork_add]
    ugrow [h,g,(show Ev _ from filter_all _ =>
      intervalIntegral.integral_add ¡(c j) ¡(c k))]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Atoms
