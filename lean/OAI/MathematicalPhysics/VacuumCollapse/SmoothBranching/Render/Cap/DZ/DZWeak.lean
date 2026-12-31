module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Energy.RenderKorn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tools for gauge energy

* `LL`: boundedness or smallness in local Lebesgue norms.
* `Faint`: weakness tested against compactly supported tests.
* `Local.balance`: energy identities on compacts, for gauge energy and for its
  differentiated version. See the section “Local balance” below for an overview.
* `korn_grad`: if a field is small and has small symmetric gradient,
  then it has small gradient, locally in L².

Used with energy identities whose errors are weak in this sense,
including to handle second derivatives in an oscillatory regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Energy Energy.Size EAlg EAlg.Weak Ultra Cyl _root_.Matrix MeasureTheory _root_.Set Metric _root_.Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
open scoped FastInstances.Elementwise Topology ENNReal

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ
local notation "N" => Mat 10 10
local notation "U" => Mat 4 10
local notation "vol" s:max => volume.restrict s

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def LL (a : Size) (p : ℝ≥0∞) (f : Hy (T → E)) : Prop :=
  ∀ K, IsCompact K → K ⊆ X → LP a (vol K) p f

section
variable {a b : Size} {p r s : ℝ≥0∞} {I J : Type} [Fintype I] [Fintype J] {f g : Hy (T → E)}

namespace LL

theorem bound (h : LL a p f) : LL big p f := fun K hk hs => (h K hk hs).bound

theorem fixed {f : T → E} (p) (h : ContinuousOn f X) : LL big p f :=
  fun _ hk hs => .compact hk (h.mono hs) _

theorem reg [NormedSpace ℝ E] {f : T → E} (p) {k} (h : Weak.Reg k X f) : LL big p f :=
  fixed p fun x hx => (h x hx).continuousAt.continuousWithinAt

theorem const (p) (v : E) : LL big p (fun _ => v) := fixed _ continuousOn_const

theorem add (hf : LL a p f) (hg : LL a p g) : LL a p (fun x => f x + g x) :=
  fun K hk hs => (hf K hk hs).add (hg K hk hs)

theorem neg (h : LL a p f) : LL a p (fun x => -f x) :=
  fun K hk hs => (h K hk hs).neg

theorem sub (hf : LL a p f) (hg : LL a p g) : LL a p (fun x => f x - g x) :=
  fun K hk hs => (hf K hk hs).sub (hg K hk hs)

theorem congr (h : LL a p f) (e : Ev (∀ x : T, x ≠ 0 → g x = f x)) : LL a p g :=
  fun K hk hs => (h K hk hs).eqOn hk.measurableSet (e.mono fun h x hx => h x (hs hx))

theorem lower (h : LL a p f) (hle : r ≤ p) : LL a r f := by
  intro K hk hs
  have : IsFiniteMeasure (vol K) := ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  exact (h K hk hs).lower hle

theorem global {K} (h : LL a p f) (hk : IsCompact K) (hs : K ⊆ X)
    (e : Ev (Function.support f ⊆ K)) : LP a volume p f :=
  (h K hk hs).whole hk.measurableSet e

theorem sum {v : Hy (T → I → E)} (h : ∀ i, LL a p (fun x => v x i)) :
    LL a p (fun x => ∑ i, v x i) :=
  fun K hk hs => .sum fun i _ => h i K hk hs

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem map (L : E →L[ℝ] F) (h : LL a p f) : LL a p (fun x => L (f x)) :=
  fun K hk hs => (h K hk hs).map L

theorem scale {c : Hy ℝ} (h : LL a p f) (hc : Cost b c) :
    LL (b.mul a) p (fun x => c • f x) :=
  fun K hk hs => (h K hk hs).scale hc

theorem smul [p.HolderTriple r s] {c : Hy (T → ℝ)} (hc : LL a p c) (hf : LL b r f) :
    LL (a.mul b) s (fun x => c x • f x) :=
  fun K hk hs => (hc K hk hs).smul (hf K hk hs)

theorem pair {g : Hy (T → F)} (hf : LL a p f) (hg : LL a p g) :
    LL a p (fun x => (f x, g x)) :=
  fun K hk hs => (hf K hk hs).pair (hg K hk hs)

variable {v : Hy (T → I → E)}

theorem app (h : LL a p v) (i : I) : LL a p (fun x => v x i) :=
  fun K hk hs => (h K hk hs).app i

theorem pi (h : ∀ i, LL a p (fun x => v x i)) : LL a p v :=
  fun K hk hs => .pi fun i => h i K hk hs

end

variable {v w : Hy (T → I → ℝ)} {m : Hy (T → Matrix J I ℝ)}

theorem dot [p.HolderTriple r s] (hv : LL a p v) (hw : LL b r w) :
    LL (a.mul b) s (fun x => v x ⬝ᵥ w x) :=
  fun K hk hs => (hv K hk hs).dot (hw K hk hs)

theorem mv [p.HolderTriple r s] (hm : LL a p m) (hv : LL b r v) :
    LL (a.mul b) s (fun x => m x *ᵥ v x) :=
  fun K hk hs => (hm K hk hs).mv (hv K hk hs)

theorem tp (hm : LL a p m) : LL a p (fun x => (m x)ᵀ) :=
  fun K hk hs => (hm K hk hs).transpose

end LL

variable {φ : T → ℝ}

theorem LL.lift [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : LL a 2 f) (hc : Ev (Weak.Reg 1 X f)) (hd : ∀ i, LL a 2 (pd i f)) :
    LL a 4 f := by
  intro K hk hs
  obtain ⟨χ, cχ, kχ, tχ, eχ, -⟩ := cutoff hk isOpen_X hs
  have hi : Inside X χ := ⟨kχ, tχ⟩
  have cs : ContDiff ℝ 1 χ := cχ.of_le (by decide)
  have hh : Ev (ContDiff ℝ 1 (χ • f) ∧ HasCompactSupport (χ • f)) := by
    filter_upwards [hc] with i hc
    have hi' : Inside X (χ • f) := hi.post fun x he => by change χ x • f x = 0; rw [he, zero_smul]
    exact ⟨hi'.contDiff (fun x hx => cs.contDiffAt.smul (hc x hx)), hi'.1⟩
  refine ((sobolev (by simp) hh (μ := volume) (a := a) ?_).restrict K).eqOn hk.measurableSet
    (.of_forall (by intro j x hx; change f x = χ x • f x; rw [eχ x hx, one_smul]))
  apply LP.of_columns
  intro i
  have l : LL a 2 (pd i (χ • f)) := by
    have cd : Continuous (pd i χ) := (cs.pd i (show 0+1 ≤ _ from le_rfl)).continuous
    refine (((LL.fixed ∞ cd.continuousOn).smul h).add
      ((LL.fixed ∞ cs.continuous.continuousOn).smul (hd i))).congr ?_
    exact hc.mono fun hc x hx => pd_smul (cs.differentiable one_ne_zero x)
      ((hc x hx).differentiableAt one_ne_zero)
  apply l.global kχ tχ
  apply Filter.Eventually.of_forall
  intro j
  exact (subset_tsupport _).trans
    ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_smul_subset_left χ f))

/-- Weak testing: extend integration linearly off integrable fields. -/
def test (φ : T → ℝ) : (T → ℝ) →ₗ[ℝ] ℝ :=
  Tube.hamInt volume ∘ₗ LinearMap.mulLeft ℝ φ

theorem test_pd {f : T → ℝ} (hf : Weak.Reg 1 X f) (h : Test 1 X φ) (i) :
    test φ (pd i f) = - test (pd i φ) f := by
  rw [eq_neg_iff_add_eq_zero]
  have hi : Inside X (φ * f) := h.inside.post fun _ he => by rw [Pi.mul_apply, he, zero_mul]
  have hc : ContDiff ℝ 1 (φ * f) := hi.contDiff fun x hx => h.cd.contDiffAt.mul (hf x hx)
  have e : φ * pd i f + pd i φ * f = pd i (φ * f) :=
    by
      funext x
      by_cases hx : x ∈ X
      · exact (add_comm ..).trans (pd_mul (h.cd.differentiable one_ne_zero x)
          ((hf x hx).differentiableAt one_ne_zero)).symm
      · simp [h.inside.off_eq hx, (h.inside.pd i).off_eq hx, (hi.pd i).off_eq hx]
  change Tube.hamInt volume (φ * pd i f) + Tube.hamInt volume (pd i φ * f) = 0
  rw [← map_add, e, Tube.hamInt_of_integrable _ ((hi.pd i).integrable
    (fun _ _ => hc.contDiffAt.pd i (show 0+1 ≤ _ from le_rfl))), integral_pd hc hi.1]

section
variable {f g : Hy (T → ℝ)}

theorem LL.prodTest (hf : LL a 1 f) {k} (h : Test k X φ) :
    LP a volume 1 (φ * f) :=
  (((LL.reg ∞ h.reg).smul hf).global h.inside.1 h.inside.2 (.of_forall
    (by intro i x hx; exact subset_tsupport _ (fun he => hx (by simp [he])))))

theorem LL.tested (hf : LL a 1 f) {k} (h : Test k X φ) : Cost a (test φ f) :=
  (hf.prodTest h).int.congr ((hf.prodTest h).integrable.mono fun h =>
    Tube.hamInt_of_integrable _ h)

def Faint (f : Hy (T → ℝ)) : Prop :=
  ∀ φ : T → ℝ, Test 1 X φ → Cost tiny (test φ f)

theorem LL.faint (hf : LL tiny 1 f) : Faint f := fun _ h => hf.tested h

namespace Faint

theorem add (hf : Faint f) (hg : Faint g) : Faint (fun x => f x + g x) :=
  fun _ h => ((hf _ h).add (hg _ h)).congr (.of_forall (map_add ..))

theorem neg (hf : Faint f) : Faint (fun x => -f x) :=
  fun _ h => (hf _ h).neg.congr (.of_forall (map_neg ..))

theorem sub (hf : Faint f) (hg : Faint g) : Faint (fun x => f x - g x) :=
  fun _ h => ((hf _ h).sub (hg _ h)).congr (.of_forall (map_sub ..))

theorem congr (hf : Faint f) (e : Ev (∀ x : T, x ≠ 0 → g x = f x)) : Faint g := by
  intro φ h
  refine (hf φ h).congr (e.mono ?_)
  intro i he
  change Tube.hamInt volume (φ * g) = Tube.hamInt volume (φ * f)
  congr 1
  funext x
  by_cases hx : x ∈ X
  · simp [he x hx]
  · simp [h.inside.off_eq hx]

theorem sum {v : Hy (T → I → ℝ)} (h : ∀ i, Faint (fun x => v x i)) :
    Faint (fun x => ∑ i, v x i) := by
  classical
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun φ _ => Cost.zero.congr (.of_forall ((test φ).map_zero))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Faint

theorem pd_test (h : Test 1 X φ) (i) : Test 0 X (pd i φ) :=
  ⟨h.cd.pd i le_rfl, h.inside.pd i⟩

theorem LL.pd_faint (hf : LL tiny 1 f) (hc : Ev (Weak.Reg 1 X f)) (i) :
    Faint (pd i f) :=
  fun _ h => (hf.tested (pd_test h i)).neg.congr (hc.mono fun hc => test_pd hc h i)

end

/-! ## Local coercivity -/

theorem test_nonneg {g : Hy (T → ℝ)} (hg : LL big 1 g) (h : Test 1 X φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : Ev (∀ x : T, x ≠ 0 → 0 ≤ g x)) :
    Ev (0 ≤ test φ g) := by
  filter_upwards [(hg.prodTest h).integrable, hn] with i hi hn
  change 0 ≤ Tube.hamInt volume (φ * g)
  rw [Tube.hamInt_of_integrable _ hi]
  apply integral_nonneg
  intro x
  by_cases hx : x ∈ X
  · exact mul_nonneg (hp x) (hn x hx)
  · simp [h.inside.off_eq hx]

theorem LL.energy {g : Hy (T → ℝ)} (hf : LL big 2 f) (hg : LL big 1 g)
    (h : Test 1 X φ) (hp : ∀ x, 0 ≤ φ x) (he : Cost tiny (test φ g))
    {K : Set T} (hk : IsCompact K) (hs : K ⊆ X) (hφ : ∀ x ∈ K, φ x = 1)
    (hn : Ev (∀ x : T, x ≠ 0 → 0 ≤ g x))
    {C : ℝ} (hc : 0 ≤ C) (hco : Ev (∀ x ∈ K, ‖f x‖ ^ 2 ≤ C * g x)) :
    LP tiny (vol K) 2 f := by
  have hk' := hf K hk hs
  have hl : LP big (vol K) 1 (fun x => ‖f x‖ ^ 2) := by
    simpa only [pow_two] using hk'.norm.mul hk'.norm
  refine .two hk'.mem (((Cost.const C).mul he).down (.of_le
    (.of_forall (integral_nonneg fun _ => sq_nonneg _)) ?_))
  filter_upwards [(hg.prodTest h).integrable, hn, hco, (hl.indicator hk.measurableSet).integrable]
    with i hi hn hco hl
  change _ ≤ C * Tube.hamInt volume (φ * g)
  rw [Tube.hamInt_of_integrable _ hi, ← integral_const_mul,
    ← integral_indicator hk.measurableSet]
  refine integral_mono hl (hi.const_mul _) ?_
  intro x
  by_cases hx : x ∈ K
  · simpa [hx, hφ x hx] using hco x hx
  rw [indicator_of_notMem hx]
  by_cases hx' : x ∈ X
  · exact mul_nonneg hc (mul_nonneg (hp x) (hn x hx'))
  · simp [h.inside.off_eq hx']

theorem LL.faint_energy {g : Hy (T → ℝ)} (hf : LL big 2 f) (hg : LL big 1 g)
    (he : Faint g)
    (hco : Ev (∀ x : T, x ≠ 0 → ‖f x‖ ^ 2 ≤ g x)) : LL tiny 2 f := by
  intro K hk hs
  obtain ⟨χ, cχ, kχ, tχ, eχ, hχ⟩ := cutoff hk isOpen_X hs
  have ht : Test 1 X χ := ⟨cχ.of_le (by decide), kχ, tχ⟩
  exact hf.energy hg ht (fun x => (hχ x).1) (he χ ht) hk hs eχ
    (hco.mono fun h x hx => (sq_nonneg _).trans (h x hx)) zero_le_one
    (hco.mono fun h x hx => by simpa using h x (hs hx))

section
variable {B : T → Matrix I I ℝ}

structure Pos (B : T → Matrix I I ℝ) : Prop where
  cont : ContinuousOn B X
  pos : ∀ x : T, x ≠ 0 → (B x).PosDef

namespace Pos

theorem bound (h : Pos B) : LL big ∞ B := .fixed _ h.cont

variable {v : Hy (T → I → ℝ)}

theorem nonneg (h : Pos B) : Ev (∀ x : T, x ≠ 0 → 0 ≤ v x ⬝ᵥ B x *ᵥ v x) :=
  .of_forall (fun x hx => by simpa using (h.pos x hx).posSemidef.dotProduct_mulVec_nonneg (v x))

theorem co (h : Pos B) {K : Set T} (hk : IsCompact K) (hs : K ⊆ X) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ v, ‖v‖^2 ≤ C * (v ⬝ᵥ B x *ᵥ v) := by
  let L := K ×ˢ sphere (0 : I → ℝ) 1
  let q (z : T × (I → ℝ)) := z.2 ⬝ᵥ B z.1 *ᵥ z.2
  have hp (z) (hz : z ∈ L) : 0 < q z := by
    have hn : ‖z.2‖ = 1 := by simpa [mem_sphere] using hz.2
    simpa using (h.pos _ (hs hz.1)).dotProduct_mulVec_pos
      (norm_pos_iff.mp (hn.symm ▸ one_pos))
  have hc : ContinuousOn q L :=
    (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).comp_continuousOn
      ((h.cont.comp continuousOn_fst (fun _ hz => hs hz.1)).prodMk continuousOn_snd)
  obtain ⟨C, hC⟩ := (hk.prod (isCompact_sphere ..)).exists_bound_of_continuousOn
    (hc.inv₀ fun z hz => (hp z hz).ne')
  refine ⟨|C|, abs_nonneg _, fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl|hn
  · simp
  have hv := norm_pos_iff.mpr hn
  have hz : (x, ‖v‖⁻¹ • v) ∈ L :=
    ⟨hx, by simp [norm_smul, hv.ne']⟩
  have hb := (inv_le_iff_one_le_mul₀ (hp _ hz)).mp
    ((le_abs_self _).trans ((hC _ hz).trans (le_abs_self _)))
  simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hb
  field_simp at hb
  linarith

theorem energy (h : Pos B) (hv : LL big 2 v) (ht : Test 1 X φ)
    (hp : ∀ x, 0 ≤ φ x) (he : Cost tiny (test φ (fun x => v x ⬝ᵥ B x *ᵥ v x)))
    {K : Set T} (hk : IsCompact K) (hs : K ⊆ X) (hφ : ∀ x ∈ K, φ x = 1) :
    LP tiny (vol K) 2 v := by
  obtain ⟨C, hc, hc'⟩ := h.co hk hs
  exact hv.energy (hv.dot (h.bound.mv (s := 2) hv)) ht hp he hk hs hφ h.nonneg hc
    (.of_forall fun x hx => hc' x hx _)

theorem faint (h : Pos B) (hv : LL big 2 v)
    (he : Faint (fun x => v x ⬝ᵥ B x *ᵥ v x)) : LL tiny 2 v := by
  intro K hk hs
  obtain ⟨χ, cχ, kχ, tχ, eχ, hχ⟩ := cutoff hk isOpen_X hs
  have ht : Test 1 X χ := ⟨cχ.of_le (by decide), kχ, tχ⟩
  exact h.energy hv ht (fun x => (hχ x).1) (he _ ht) hk hs eχ

end Pos
end

/-! ## Exchange and Korn -/

theorem LL.bil [NormedSpace ℝ E] [NormedSpace ℝ F] {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [p.HolderTriple r s]
    (L : E →L[ℝ] F →L[ℝ] H) {g : Hy (T → F)}
    (hf : LL a p f) (hg : LL b r g) : LL (a.mul b) s (fun x => L (f x) (g x)) :=
  fun K hk hs => LP.bil L (hf K hk hs) (hg K hk hs)

/-- Null Lagrangian: only need two derivatives on one factor. -/
theorem exchange [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F →L[ℝ] ℝ)
    {g : Hy (T → F)} (cf : Ev (Weak.Reg 1 X f)) (cg : Ev (Weak.Reg 2 X g))
    (hf : LL tiny 2 f) (hg : ∀ i, LL big 2 (pd i g)) (i j : Ix) :
    Faint (fun x => L (pd i f x) (pd j g x) - L (pd j f x) (pd i g x)) := by
  have hp (i j : Ix) := (hf.bil L (hg j)).pd_faint
    ((cf.and cg).mono fun ⟨h, k⟩ x hx =>
      (L.contDiff.comp_contDiffAt x (h x hx)).clm_apply ((k x hx).pd j le_rfl)) i
  refine ((hp i j).sub (hp j i)).congr ?_
  filter_upwards [cf, cg] with n cf cg x hx
  have df := (cf x hx).differentiableAt one_ne_zero
  have dg j := ((cg x hx).pd j (show (1)+1 ≤ _ from le_rfl)).differentiableAt one_ne_zero
  rw [pd_bilinear L df (dg j), pd_bilinear L df (dg i), pd_comm (cg x hx), add_sub_add_right_eq_sub]

/-- Flat negative symmetric gradient. -/
def k (y : VField) (x : T) : G :=
  -(∑ i, (q i)ᵀ *ᵥ pd i y x)

theorem k_ix (y : VField) (x : T) (i j : Ix) :
    k y x (ix i j) = -((pd i y x j + pd j y x i)/2) := by
  simpa [k, killing] using killing_ix 0 (0, fun i => pd i y x) i j

theorem korn_grad {y : Hy VField} (cy : Ev (Weak.Reg 2 X y))
    (hy : LL tiny 2 y) (hd : ∀ i, LL big 2 (pd i y)) (hk : LL tiny 2 (k y))
    (i : Ix) : LL tiny 2 (pd i y) := by
  refine .pi fun j => ?_
  let L : T →L[ℝ] T →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).flip.comp (ContinuousLinearMap.proj i)).flip.comp
      (ContinuousLinearMap.proj j)
  have h1 : Faint (fun x => pd i y x j * pd j y x i - pd j y x j * pd i y x i) :=
    exchange L (cy.mono fun h => h.of_le (by decide)) cy hy hd i j
  refine ((hd i).app j).faint_energy (((hd i).app j).smul ((hd i).app j)) ?_
    (.of_forall fun _ _ => by simp [sq_abs, ← pow_two])
  refine ((((hk.app (ix j j)).smul ((hd i).app i)).faint.sub h1).sub
    (((hk.app (ix i j)).scale (.const 2)).smul ((hd i).app j)).faint).congr ?_
  exact .of_forall fun _ _ => by simp only [k_ix, smul_eq_mul]; ring

/-! ## Local balance

In physical coordinates, writing the gauge error as `r y`, the
homogeneous equation `D Z = 0` becomes
`D(g, s)=0`, where the physical stress is

  `s = B(k y + C y)`.

Here `B` and `C` are gauge block and (transposed) block connection.
`B` is positive definite in the limit, while `C` becomes the transpose
of a limiting connection; hence in the limit
`k y + C y` is the corresponding Killing operator. We allow the connection
to be tilted away from that of the metric, as for a weighted divergence.

Under the rough assumptions below, this suffices to recover the local
energy identity in weak form: energy density equals (up to a weak
error) minus the divergence of the `current`. For this we have to
handle an error term of type

  `y • (δ ∂P) s`

with `δ` a small constant and `P` uniformly locally bounded, **without**
assuming even L² control on the differentiated factor. To integrate
by parts we first prove `δ ∂s` small in L². This uses a differentiated
energy argument (with `exchange`).
-/

section
variable {y : VField} {x : T}

def B (b : BlockField) (x : T) : N := (b x).B

def C (b : BlockField) (x : T) : Mat 10 4 := (rad x)⁻¹ • (b x).gammaᵀ

def strain (b : BlockField) (y : VField) (x : T) : G :=
  C b x *ᵥ y x + k y x

theorem cd_k (hy : ContDiffAt ℝ 2 y x) : ContDiffAt ℝ 1 (k y) x :=
  (ContDiffAt.sum fun i _ => contDiffAt_const.matrix_mulVec (hy.pd i le_rfl)).neg

theorem pd_k (hy : ContDiffAt ℝ 2 y x) (i : Ix) :
    pd i (k y) x = k (pd i y) x := by
  have d j := (hy.pd j (show (1)+1 ≤ _ from le_rfl)).differentiableAt one_ne_zero
  unfold k
  rw [pd_fun_neg, pd_fun_sum fun j _ => (differentiableAt_const _).matrix_mulVec (d j)]
  simp only [pd_matrix_mulVec (differentiableAt_const _) (d _), pd_const, zero_mulVec, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [pd_comm hy]
end

def d (s : Tensor) (x : T) : T := ∑ i, q i *ᵥ pd i s x

def current (y : VField) (s : Tensor) (i : Ix) (x : T) : ℝ :=
  q i *ᵥ s x ⬝ᵥ y x

structure Soft [NormedSpace ℝ E] (δ : Hy ℝ) (f₀ : T → E) (f : Hy (T → E)) : Prop where
  limit : ContinuousOn f₀ X
  diff : LL tiny ∞ (fun x => f x - f₀ x)
  reg : Ev (Weak.Reg 1 X f)
  der (i : Ix) : LL tiny ∞ (fun x => δ • pd i f x)

theorem Soft.bound [NormedSpace ℝ E] {δ : Hy ℝ} {f₀ : T → E} (h : Soft δ f₀ f) :
    LL big ∞ f := by
  simpa using h.diff.bound.add (.fixed ∞ h.limit)

/-- Connection error of the form small in L⁴ plus a divergence.
After scaling down by δ the connection is uniformly small. -/
structure Mild (δ : Hy ℝ) (g₀ : Connection) (g : Hy Connection) : Prop where
  scaleDown : LL tiny ∞ (fun x => δ • g x)
  split : ∃ P : Ix → Hy (T → U),
    (∀ i, Ev (Weak.Reg 1 X (P i))) ∧
    (∀ i, LL big ∞ (P i)) ∧
    LL tiny 4 (fun x => g x - g₀ x - ∑ i, δ • pd i (P i) x)

structure Bounds (a : Size) (δ : Hy ℝ) (y : Hy VField) : Prop where
  zero : LL a 2 y
  one (i : Ix) : LL a 2 (pd i y)
  two (i j : Ix) : LL a 2 (fun x => δ • pd j (pd i y) x)

def pull [NormedSpace ℝ E] (l : ℕ) (n : ℤ) (f : T → E) : T → E :=
  ((2 : ℝ)^n)^l • scroll n f

/-- Boundedness (with the natural radial weight) in every shifted frame. -/
def Tempered (p : ℕ) (y : Hy VField) : Prop :=
  LL big 2 y ∧ ∀ i : Hy ℤ, LL big 2 (pull 1 (i*p) y)

/-- Rigidity property for eliminating local energy-zero modes.
A local witness suffices; alternatively one can seek this property
directly using decay forced by temperedness. -/
def Rigid (p : ℕ) (g : Connection) : Prop :=
  ∀ y : Hy VField, Ev (Weak.Reg 1 X y) → Tempered p y →
    LL tiny 2 (killOp g y) → LL tiny 2 y

/-- Reference using the rigidity property instead of a cap witness. -/
structure Basis (p : ℕ) (g : Connection) (b : BlockField) : Prop where
  pos : b.Pos
  C_eq {x : T} : x ≠ 0 → C b x = (g x)ᵀ
  rigid : Rigid p g

structure Local {p : ℕ} {g₀ : Connection} {b₀ : BlockField}
    (hr : Basis p g₀ b₀) (δ : Hy ℝ) (g : Hy Connection) (b : Hy BlockField)
    (y : Hy VField) (s : Hy Tensor) : Prop where
  small : Cost tiny δ
  block : Soft δ (B b₀) (B b)
  lower : Soft δ (C b₀) (C b)
  metric : Mild δ g₀ g
  bounds : Bounds big δ y
  reg : Ev (Weak.Reg 3 X y)
  law : Ev (∀ x : T, x ≠ 0 → s x = B b x *ᵥ strain b y x)
  res : LL tiny 2 (divOp g s)

end

variable {p : ℕ} {g₀ : Connection} {b₀ : BlockField}

theorem LL.k_flat {a : Size} {y : Hy VField} (h : ∀ i, LL a 2 (pd i y)) : LL a 2 (k y) :=
  (LL.sum fun i => (LL.const ∞ _).mv (h i)).neg

namespace Local

variable {hr : Basis p g₀ b₀} {δ : Hy ℝ} {g : Hy Connection}
  {b : Hy BlockField} {y : Hy VField} {s : Hy Tensor} (h : Local hr δ g b y s)
include h

theorem pos : Pos (B b₀) := ⟨h.block.limit, fun _ hx => (hr.pos hx).2⟩

theorem strainBound : LL big 2 (strain b y) :=
  (h.lower.bound.mv h.bounds.zero).add (.k_flat h.bounds.one)

theorem stress : LL big 2 s :=
  (h.block.bound.mv h.strainBound).congr h.law

theorem killingBound : LL big 2 (killOp g₀ y) := by
  refine (((LL.fixed ∞ h.lower.limit).mv h.bounds.zero).add (.k_flat h.bounds.one)).congr
    (.of_forall fun x hx => ?_)
  rw [hr.C_eq hx, k, ← sub_eq_add_neg]
  rfl

theorem strainDiff : LL tiny 2 (fun x => strain b y x - killOp g₀ y x) := by
  refine (h.lower.diff.mv h.bounds.zero).congr (.of_forall fun x hx => ?_)
  rw [hr.C_eq hx, sub_mulVec, strain]
  change _ + k y x - (_ - ∑ i, (q i)ᵀ *ᵥ pd i y x) = _
  rw [k, ← sub_eq_add_neg, sub_sub_sub_cancel_right]

theorem defect : LL tiny 2 (fun x => s x - B b₀ x *ᵥ killOp g₀ y x) := by
  refine ((h.block.diff.mv h.strainBound).add (h.pos.bound.mv h.strainDiff)).congr
    (h.law.mono fun he x hx => ?_)
  rw [he x hx, sub_mulVec, mulVec_sub, sub_add_sub_cancel]

theorem regY : Ev (Weak.Reg 1 X y) := h.reg.mono fun h => h.of_le (by decide)

theorem regStrain : Ev (Weak.Reg 1 X (strain b y)) :=
  (h.lower.reg.and h.reg).mono fun ⟨c, d⟩ x hx =>
    ((c x hx).matrix_mulVec ((d x hx).of_le (by decide))).add
      (cd_k ((d x hx).of_le (by decide)))

theorem regS : Ev (Weak.Reg 1 X s) := by
  filter_upwards [h.block.reg, h.regStrain, h.law] with i c d he x hx
  exact ((c x hx).matrix_mulVec (d x hx)).congr_of_eventuallyEq
    ((isOpen_X.eventually_mem hx).mono he)

theorem currentReg (i : Ix) : Ev (Weak.Reg 1 X (current y s i)) :=
  (h.regS.and h.regY).mono fun ⟨c, d⟩ x hx =>
    (contDiffAt_const.matrix_mulVec (c x hx)).dotProduct (d x hx)

theorem derivReg (i : Ix) : Ev (Weak.Reg 2 X (δ • pd i y)) :=
  h.reg.mono fun h x hx => contDiffAt_const.smul ((h x hx).pd i le_rfl)

theorem hessian (i j : Ix) : LL big 2 (pd j (δ • pd i y)) :=
  (h.bounds.two i j).congr (.of_forall fun _ _ => pd_const_smul _)

theorem low (i : Ix) :
    LL tiny 2 (fun x => δ • pd i (strain b y) x - k (δ • pd i y) x) := by
  refine (((h.lower.der i).mv h.bounds.zero).add
    (h.lower.bound.mv ((h.bounds.one i).scale h.small))).congr ?_
  filter_upwards [h.lower.reg, h.reg] with n c hy x hx
  have d := (c x hx).differentiableAt one_ne_zero
  have e : ContDiffAt ℝ 2 y x := (hy x hx).of_le (by decide)
  have dy := e.differentiableAt (by decide)
  unfold strain
  rw [pd_fun_add (d.matrix_mulVec dy) ((cd_k e).differentiableAt one_ne_zero),
    pd_matrix_mulVec d dy, pd_k e]
  simp only [k, pd_const_smul, mulVec_smul, smul_mulVec, smul_add, smul_neg, Finset.smul_sum]
  exact add_sub_cancel_right ..

theorem high (i : Ix) :
    LL tiny 2 (fun x => pd i (δ • s) x - B b₀ x *ᵥ k (δ • pd i y) x) := by
  refine (((h.block.der i).mv h.strainBound).add
    ((h.block.bound.mv (h.low i)).add (h.block.diff.mv (.k_flat (h.hessian i))))).congr ?_
  filter_upwards [h.block.reg, h.regStrain, h.law] with n c d e x hx
  have he : s =ᶠ[𝓝 x] fun x => B b x *ᵥ strain b y x :=
    (isOpen_X.eventually_mem hx).mono e
  rw [pd_const_smul, he.pd_eq, pd_matrix_mulVec ((c x hx).differentiableAt one_ne_zero)
    ((d x hx).differentiableAt one_ne_zero), smul_add, smul_mulVec, mulVec_sub,
    mulVec_smul, sub_mulVec, sub_add_sub_cancel, add_sub_assoc]

theorem divergence : LL tiny 2 (d (δ • s)) := by
  refine ((h.res.bound.scale h.small).sub (h.metric.scaleDown.mv h.stress)).congr
    (.of_forall fun x _ => ?_)
  change _ = δ • (g x *ᵥ s x + d s x) - _
  simp [smul_add, smul_mulVec, d, pd_const_smul, mulVec_smul, Finset.smul_sum]

/-- Second energy: move a derivative off the stress via exchange.
The differentiated divergence is not needed classically. -/
theorem secondWork (i : Ix) :
    Faint (fun x => pd i (δ • s) x ⬝ᵥ k (δ • pd i y) x) := by
  let w : Hy Tensor := δ • s
  let v : Hy VField := δ • pd i y
  have key (j : Ix) : Faint (fun x =>
      q j *ᵥ pd i w x ⬝ᵥ pd j v x - q j *ᵥ pd j w x ⬝ᵥ pd i v x) := by
    let L : G →L[ℝ] T →L[ℝ] ℝ :=
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
        dotProductBilin ℝ ℝ ∘ₗ (q j).mulVecLin).toContinuousLinearMap
    have hc : Ev (Weak.Reg 1 X w) :=
      h.regS.mono fun h x hx => contDiffAt_const.smul (h x hx)
    exact exchange L hc (h.derivReg i) (h.stress.scale h.small) (h.hessian i) i j
  change Faint (fun x => pd i w x ⬝ᵥ k v x)
  refine ((Faint.sum key).add (h.divergence.dot (h.hessian i i)).faint).neg.congr
    (.of_forall fun x _ => ?_)
  change _ = -((∑ j, _) + d w x ⬝ᵥ pd i v x)
  rw [k, dotProduct_neg, dotProduct_sum, Finset.sum_sub_distrib, d,
    sum_dotProduct, sub_add_cancel]
  simp only [mv_dot]

theorem secondStrain (i : Ix) : LL tiny 2 (k (δ • pd i y)) := by
  have hk := LL.k_flat (h.hessian i)
  refine h.pos.faint hk (((h.secondWork i).sub ((h.high i).dot hk).faint).congr ?_)
  exact .of_forall fun _ _ => by rw [sub_dotProduct, sub_sub_cancel, dotProduct_comm]

theorem secondY (i j : Ix) : LL tiny 2 (fun x => δ • pd j (pd i y) x) :=
  (korn_grad (h.derivReg i) ((h.bounds.one i).scale h.small)
    (h.hessian i) (h.secondStrain i) j).congr (.of_forall fun _ _ => (pd_const_smul _).symm)

theorem secondS (i : Ix) : LL tiny 2 (fun x => δ • pd i s x) :=
  ((h.high i).add (h.pos.bound.mv (h.secondStrain i))).congr
    (.of_forall fun _ _ => by rw [pd_const_smul, sub_add_cancel])

theorem osc (i : Ix) {P : Hy (T → U)} (cP : Ev (Weak.Reg 1 X P)) (hP : LL big ∞ P) :
    Faint (fun x => y x ⬝ᵥ (δ • pd i P x) *ᵥ s x) := by
  have h1 := ((h.bounds.zero.dot (hP.mv (s := 2) h.stress)).scale h.small).pd_faint (by
    filter_upwards [cP, h.regY, h.regS] with n c d e x hx
    exact (contDiffAt_const (c := δ)).smul ((d x hx).dotProduct ((c x hx).matrix_mulVec (e x hx)))) i
  refine ((h1.sub (((h.bounds.one i).dot
    (hP.mv (s := 2) h.stress)).scale h.small).faint).sub
    (h.bounds.zero.dot (hP.mv (s := 2) (h.secondS i))).faint).congr ?_
  filter_upwards [cP, h.regY, h.regS] with n c d e x hx
  have dp := (c x hx).differentiableAt one_ne_zero
  have dy := (d x hx).differentiableAt one_ne_zero
  have ds := (e x hx).differentiableAt one_ne_zero
  rw [pd_fun_const_smul, pd_dotProduct dy (dp.matrix_mulVec ds), pd_matrix_mulVec dp ds,
    dotProduct_add, smul_mulVec, mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_add, smul_add]
  abel

theorem force : Faint (fun x => y x ⬝ᵥ divOp g₀ s x) := by
  obtain ⟨P, cP, hP, he⟩ := h.metric.split
  have hy := h.bounds.zero.lift h.regY h.bounds.one
  refine (((h.bounds.zero.dot h.res).faint.sub
    (hy.dot (he.mv (s := 4/3) h.stress)).faint).sub
    (.sum fun i => h.osc i (cP i) (hP i))).congr (.of_forall fun x _ => ?_)
  change _ ⬝ᵥ (g₀ x *ᵥ s x + d s x) = _ ⬝ᵥ (g x *ᵥ s x + d s x) - _ - _
  simp only [sub_mulVec, sum_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sum]
  abel

theorem balance :
    Faint (fun x => killOp g₀ y x ⬝ᵥ B b₀ x *ᵥ killOp g₀ y x +
      ∑ i, pd i (current y s i) x) := by
  refine (h.force.sub (h.killingBound.dot h.defect).faint).congr ?_
  filter_upwards [h.regY, h.regS] with n c e x hx
  have dy := (c x hx).differentiableAt one_ne_zero
  have ds := (e x hx).differentiableAt one_ne_zero
  have id : (∑ i, pd i (current y s i) x) + killOp g₀ y x ⬝ᵥ s x =
      y x ⬝ᵥ divOp g₀ s x := by
    have e := current_div g₀ ds dy
    rw [dotProduct_comm, dotProduct_comm (s x)] at e
    exact (sub_eq_iff_eq_add.mp e).symm
  rw [← id, dotProduct_sub]
  abel

theorem improve (ht : Tempered p y) (hk : LL tiny 2 (killOp g₀ y)) :
    Bounds tiny δ y := by
  have hy := hr.rigid y h.regY ht hk
  refine ⟨hy, korn_grad (h.reg.mono fun h => h.of_le (by decide)) hy h.bounds.one ?_, h.secondY⟩
  simpa [strain] using ((h.strainDiff.add hk).sub (h.lower.bound.mv hy))

end Local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cap.DZ
