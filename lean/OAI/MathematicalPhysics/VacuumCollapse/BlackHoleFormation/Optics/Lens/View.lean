module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Mixed coordinates

The common picture used both to analyze the generic case (see Legendre)
and to prove a stability theorem (see Stability).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology Function
open scoped ContDiff

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
open SmoothBranching

/-!
## A scalar phase, with one vertical direction

We often use mixed coordinates q with one "vertical" coordinate j, while
the other (horizontal) one is also an endpoint coordinate. This file supplies
elementary one-variable arguments to use along verticals: injectivity tests,
derivative signs for an injection, and isolation in fibers from finite-order
contact. `pd j f` denotes a partial derivative.
-/

def axis (j : Fin 2) : Plane := Pi.single j 1

def pd (j : Fin 2) (f : Plane → ℝ) (q : Plane) : ℝ :=
  fderiv ℝ f q (axis j)

def Vertical (j : Fin 2) (x y : Plane) : Prop :=
  ∀ i, i ≠ j → x i = y i

def VertInj (j : Fin 2) (f : Plane → ℝ) (U : Set Plane) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Vertical j x y → f x = f y → x = y

variable {i j : Fin 2} {x y : Plane} {f : Plane → ℝ} {U : Set Plane}

lemma axis_self (j) : axis j j = 1 := Pi.single_eq_same ..
lemma axis_of_ne (h : i ≠ j) : axis j i = 0 := Pi.single_eq_of_ne h _
lemma axis_ne_zero (j) : axis j ≠ 0 := ne_zero_of_eq_one (axis_self j) ∘ (congrFun · j)

lemma Vertical.ext (h : Vertical j x y) (e : x j = y j) : x = y :=
  funext fun i => if a : i = j then a.symm ▸ e else h i a

lemma Vertical.sub (h : Vertical j x y) : y - x = (y j - x j) • axis j := by
  funext i
  change y i - x i = _ * axis j i
  by_cases e : i = j
  · rw [e, axis_self, mul_one]
  · rw [h i e, sub_self, axis_of_ne e, mul_zero]

lemma Vertical.mvt (h : Vertical j x y) (cv : Convex ℝ U)
    (d : ∀ q ∈ U, DifferentiableAt ℝ f q) (mx : x ∈ U) (my : y ∈ U) :
    ∃ z ∈ U, Vertical j x z ∧
      f y - f x = (y j - x j) * pd j f z ∧
      ∃ t > 0, z j - x j = t * (y j - x j) := by
  let L (t : ℝ) := x + t • (y - x)
  let g (t : ℝ) := fderiv ℝ f (L t) (y - x)
  have dg : ∀ t ∈ Icc 0 1, HasDerivAt (f ∘ L) (g t) t := by
    intro t ht
    have dL : HasDerivAt L (y - x) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (y - x)).const_add x)
    exact (d _ (cv.add_smul_sub_mem mx my ht)).hasFDerivAt.comp_hasDerivAt t dL
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (f ∘ L) g zero_lt_one
    (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
    (fun t ht => dg t (Ioo_subset_Icc_self ht))
  refine ⟨L t, cv.add_smul_sub_mem mx my (Ioo_subset_Icc_self ht), ?_, ?_, t, ht.1,
    add_sub_cancel_left _ _⟩
  · intro i a
    change x i = x i + t * (y i - x i)
    rw [h i a, sub_self, mul_zero, add_zero]
  · have : f y - f x = g t := by simpa [L] using e.symm
    rw [this]; unfold g
    rw [h.sub, map_smul]
    rfl

lemma vertInj_of_ne (cv : Convex ℝ U) (d : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (hne : ∀ q ∈ U, pd j f q ≠ 0) : VertInj j f U := by
  intro x mx y my h e
  obtain ⟨z, mz, -, ez, -⟩ := h.mvt cv d mx my
  rw [e, sub_self] at ez
  exact h.ext (sub_eq_zero.mp ((mul_eq_zero.mp ez.symm).resolve_right (hne z mz))).symm

lemma vertical_axis (j x) (t : ℝ) : Vertical j x (x + t • axis j) := by
  intro i e
  change x i = x i + t * axis j i
  rw [axis_of_ne e, mul_zero, add_zero]

private lemma slope_pd (dx : DifferentiableAt ℝ f x) (j) :
    Tendsto (fun t : ℝ => t⁻¹ * (f (x + t • axis j) - f x)) (𝓝[>] 0) (𝓝 (pd j f x)) :=
  (dx.hasFDerivAt.hasLineDerivAt (axis j)).tendsto_slope_zero_right

/-- On a convex patch the vertical derivative has one weak sign:
if there are two points with opposite strict signs, step them both
vertically a common small positive distance. The resulting secants
have opposite signs; sliding between them contradicts injectivity. -/
lemma VertInj.sign (h : VertInj j f U) (cv : Convex ℝ U) (op : IsOpen U)
    (d : ∀ q ∈ U, DifferentiableAt ℝ f q) :
    (∀ q ∈ U, 0 ≤ pd j f q) ∨ (∀ q ∈ U, pd j f q ≤ 0) := by
  by_contra! both
  obtain ⟨⟨x, mx, hx⟩, ⟨y, my, hy⟩⟩ := both
  obtain ⟨t, ht, tx, ty, n, p⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ x + t • axis j ∈ U ∧ y + t • axis j ∈ U ∧
      t⁻¹ * (f (x + t • axis j) - f x) < 0 ∧
      0 < t⁻¹ * (f (y + t • axis j) - f y) from
    eventually_mem_nhdsWithin.and <|
    ((shift_right x (axis j)).eventually (op.eventually_mem mx)).and <|
    ((shift_right y (axis j)).eventually (op.eventually_mem my)).and <|
    ((slope_pd (d x mx) j).eventually (gt_mem_nhds hx)).and
    ((slope_pd (d y my) j).eventually (lt_mem_nhds hy))).exists
  let V := U ∩ (fun z => z + t • axis j) ⁻¹' U
  have cv' : Convex ℝ V := cv.inter (cv.translate_preimage_left _)
  have cf : ContinuousOn f U := fun z m => (d z m).continuousAt.continuousWithinAt
  have c : ContinuousOn (fun z => t⁻¹ * (f (z + t • axis j) - f z)) V :=
    continuousOn_const.mul ((cf.comp (continuousOn_id.add continuousOn_const)
      (fun _ m => m.2)).sub (cf.mono inter_subset_left))
  obtain ⟨z, mz, e⟩ := cv'.isPreconnected.intermediate_value
    (show x ∈ V from ⟨mx, tx⟩) (show y ∈ V from ⟨my, ty⟩) c ⟨n.le, p.le⟩
  have e' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (inv_ne_zero ht.ne'))
  have ee := h z mz.1 _ mz.2 (vertical_axis j z t) e'.symm
  exact smul_ne_zero ht.ne' (axis_ne_zero j) (add_eq_left.mp ee.symm)

lemma VertInj.critical (h : VertInj j f U) (cv : Convex ℝ U) (op : IsOpen U)
    (d : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (mx : x ∈ U) (e : pd j f x = 0) :
    fderiv ℝ (pd j f) x = 0 := by
  rcases h.sign cv op d with s | s
  · exact IsLocalMin.fderiv_eq_zero
      ((op.eventually_mem mx).mono fun z m => e.trans_le (s z m))
  · exact IsLocalMax.fderiv_eq_zero
      ((op.eventually_mem mx).mono fun z m => (s z m).trans_eq e.symm)

/-- Level is not locally isolated on the vertical line. -/
def VAccum (j : Fin 2) (f : Plane → ℝ) (x : Plane) : Prop :=
  ¬ (∀ᶠ y in 𝓝 x, Vertical j x y → f x = f y → x = y)

/-- Rolle propagation of an accumulation. -/
lemma VAccum.rolle (h : VAccum j f x) (c : ContDiffAt ℝ 1 f x) :
    pd j f x = 0 ∧ VAccum j (pd j f) x := by
  have often : ∃ᶠ y in 𝓝 x, Vertical j x y ∧ pd j f y = 0 ∧ x ≠ y := by
    intro bad
    apply h
    obtain ⟨r, pos, sub⟩ := Metric.eventually_nhds_iff.mp
      ((c.eventually (by decide)).and bad)
    have d : ∀ q ∈ Metric.ball x r, DifferentiableAt ℝ f q :=
      fun q m => (sub m).1.differentiableAt (by decide)
    filter_upwards [Metric.ball_mem_nhds x pos] with y my v e
    rw [← not_ne_iff]
    intro ne
    obtain ⟨z, mz, vz, ez, t, pt, dz⟩ := v.mvt (convex_ball x r) d (Metric.mem_ball_self pos) my
    have dy : y j - x j ≠ 0 := sub_ne_zero.mpr fun a => ne (v.ext a.symm)
    rw [e, sub_self] at ez
    refine (sub mz).2 ⟨vz, (mul_eq_zero.mp ez.symm).resolve_left dy, ?_⟩
    rintro rfl
    exact mul_ne_zero pt.ne' dy (dz.symm.trans (sub_self _))
  have cp : ContinuousAt (pd j f) x :=
    (c.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have e : pd j f x = 0 := by
    by_contra ne
    exact often ((cp.eventually_ne ne).mono fun _ n a => n a.2.1)
  exact ⟨e, fun no => often (no.mono fun _ a b => b.2.2 (a b.1 (e.trans b.2.1.symm)))⟩

variable {n : ℕ∞ω}

lemma cd_pd (m) (h : ContDiffAt ℝ n f x) (j) (hm : m + 1 ≤ n := by decide) :
    ContDiffAt ℝ m (pd j f) x :=
  (h.fderiv_right hm).clm_apply contDiffAt_const

lemma tends_pd {ι : Type*} {l : Filter ι} {g : ι → Plane → ℝ}
    (m) (h : TendsCAt n l g f x) (j) (hm : m + 1 ≤ n := by decide) :
    TendsCAt m l (fun i => pd j (g i)) (pd j f) x :=
  (h.fderiv_right hm).clm_apply tendsCAt_fixed

lemma VAccum.third (h : VAccum j f x) (c : ContDiffAt ℝ 3 f x) :
    pd j f x = 0 ∧ pd j (pd j f) x = 0 ∧ pd j (pd j (pd j f)) x = 0 ∧
    VAccum j (pd j (pd j (pd j f))) x := by
  have c1 := cd_pd 2 c j
  obtain ⟨e0, h⟩ := h.rolle (c.of_le (by decide))
  obtain ⟨e1, h⟩ := h.rolle (c1.of_le (by decide))
  exact ⟨e0, e1, h.rolle (cd_pd 1 c1 j)⟩

end

/-!
## Mixed coordinates

A view represents endpoint angles in mixed coordinates. These retain one
horizontal angle and swap the remaining (vertical) angle for an auxiliary
'pitch'. This will be a slope coordinate in the template. With the other
coordinate untouched we thus get local maps of the form

    (u, v) ↦ (u, shape (u, v)) ,

where v is the pitch and u the horizontal angle. The critical scalar is
`phase`, the vertical derivative of `shape`.
-/

def row (i : Fin 2) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i

open Classical in
def splice (J : Set (Fin 2)) : (Plane × Plane) →L[ℝ] Plane :=
  ContinuousLinearMap.pi fun i => (row i).comp
    (if i ∈ J then ContinuousLinearMap.snd .. else ContinuousLinearMap.fst ..)

variable {s t : Bool} {L : Lens} {J : Set (Fin 2)} {i j : Fin 2}

lemma splice_mem (m : i ∈ J) (z) : splice J z i = z.2 i := by
  simp only [splice, ContinuousLinearMap.pi_apply, ite_eq_left m]; rfl

lemma splice_not_mem (m : i ∉ J) (z) : splice J z i = z.1 i := by
  simp only [splice, ContinuousLinearMap.pi_apply, ite_eq_right m]; rfl

/-- Raw model for mixed coordinates. Both pitch (in source coordinates)
and back (proposed inverse) are data. -/
structure View (L : Lens) (s t : Bool) (j : Fin 2) where
  pitch : Plane → Plane
  back : Plane → Plane

namespace View

variable (v : View L s t j)

def mix (x : Plane) := splice {j} (L.X s t x, v.pitch x)
def shape (q : Plane) := L.X s t (v.back q) j
def phase := pd j v.shape
def edge (q : Plane) : Sky := (chart s).symm (v.back q)

/-- Working in a view near q: mixed coordinates are available. -/
structure Here (q : Plane) : Prop where
  X : ContDiffAt ℝ 3 (L.X s t) (v.back q)
  pitch : ContDiffAt ℝ 3 v.pitch (v.back q)
  back : ContDiffAt ℝ 3 v.back q
  right : ∀ᶠ q' in 𝓝 q, v.mix (v.back q') = q'
  left : ∀ᶠ x in 𝓝 (v.back q), v.back (v.mix x) = x
  target : L.hit (v.edge q) ∈ (chart t).source

variable {v} {q q' : Plane}

namespace Here

lemma mix (h : v.Here q) : ContDiffAt ℝ 3 v.mix (v.back q) :=
  (splice {j}).contDiff.comp_contDiffAt _ (h.X.prodMk h.pitch)

lemma shape (h : v.Here q) : ContDiffAt ℝ 3 v.shape q :=
  (row j).contDiff.comp_contDiffAt _ (h.X.comp q h.back)

lemma phase (h : v.Here q) : ContDiffAt ℝ 2 v.phase q :=
  cd_pd 2 h.shape j

lemma center (h : v.Here q) : v.mix (v.back q) = q := h.right.self_of_nhds

lemma horiz (h : v.Here q) (ij : i ≠ j) : q i = L.X s t (v.back q) i :=
  (congrFun h.center i).symm.trans (splice_not_mem (J := {j}) (i := i) ij
    (L.X s t (v.back q), v.pitch (v.back q)))

lemma angle_iff (h : v.Here q) (h' : v.Here q') :
    L.X s t (v.back q) = L.X s t (v.back q') ↔
     Vertical j q q' ∧ v.shape q = v.shape q' := by
  constructor
  · intro e
    exact ⟨fun i ij => by rw [h.horiz ij, h'.horiz ij, e], congrFun e j⟩
  · rintro ⟨vv, es⟩
    funext i
    by_cases ij : i = j
    · subst i; exact es
    rw [← h.horiz ij, ← h'.horiz ij, vv i ij]

lemma jac (h : v.Here q) (w : Plane) :
    fderiv ℝ v.mix (v.back q) (fderiv ℝ v.back q w) = w := by
  have n : (3 : ℕ∞ω) ≠ 0 := by decide
  have e : v.mix ∘ v.back =ᶠ[𝓝 q] id := h.right
  have de := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q (h.mix.differentiableAt n) (h.back.differentiableAt n), fderiv_id] at de
  exact DFunLike.congr_fun de w

lemma inv (h : v.Here q) :
    (fderiv ℝ v.mix (v.back q)).IsInvertible :=
  inv_of_surj fun w => ⟨_, h.jac w⟩

lemma phase_eq (h : v.Here q) :
    v.phase q = fderiv ℝ (L.X s t) (v.back q) (fderiv ℝ v.back q (axis j)) j := by
  have n : (3 : ℕ∞ω) ≠ 0 := by decide
  have dx := (h.X.differentiableAt n).hasFDerivAt
  have db := (h.back.differentiableAt n).hasFDerivAt
  exact DFunLike.congr_fun ((row j).hasFDerivAt.comp q (dx.comp q db)).fderiv (axis j)

end Here

/-! ### Scalar formula on derivative matrices -/

abbrev MatPair := (Plane →L[ℝ] Plane) × (Plane →L[ℝ] Plane)

def spliced (j : Fin 2) (D : MatPair) :=
  (splice {j}).comp (D.1.prod D.2)

def ratio (j : Fin 2) (D : MatPair) : ℝ :=
  D.1 ((spliced j D).inverse (axis j)) j

lemma matrix_inv (D : MatPair) (h : (spliced j D).IsInvertible) (k) :
    ContDiffAt ℝ k (fun p => (spliced j p).inverse) D := by
  let A : MatPair ≃L[ℝ] (Plane →L[ℝ] Plane × Plane) := ContinuousLinearMap.prodL ℝ
  have cd : ContDiffAt ℝ k (spliced j) D :=
    contDiffAt_const.clm_comp A.contDiff.contDiffAt
  have inv : ContDiffAt ℝ k ContinuousLinearMap.inverse (spliced j D) := by
    obtain ⟨e, he⟩ := h; rw [← he]; exact contDiffAt_map_inverse _
  exact inv.comp D cd

lemma ratio_smooth (D : MatPair) (h : (spliced j D).IsInvertible) (k) :
    ContDiffAt ℝ k (ratio j) D := by
  exact (row j).contDiff.comp_contDiffAt D
    (contDiffAt_fst.clm_apply ((matrix_inv D h k).clm_apply (contDiffAt_const (c := axis j))))

def matrices (v : View L s t j) (x : Plane) : MatPair :=
  (fderiv ℝ (L.X s t) x, fderiv ℝ v.pitch x)

/-- The same phase, computed in source coordinates directly from first
derivatives. Useful for stability. -/
def test (v : View L s t j) (x : Plane) := ratio j (v.matrices x)

namespace Here

lemma mix_deriv (h : v.Here q) :
    fderiv ℝ v.mix (v.back q) = spliced j (v.matrices (v.back q)) :=
  ((splice {j}).hasFDerivAt.comp _ (((h.X.differentiableAt (by decide)).hasFDerivAt).prodMk
    (h.pitch.differentiableAt (by decide)).hasFDerivAt)).fderiv

lemma phase_test (h : v.Here q) : v.phase q = v.test (v.back q) := by
  have e := h.inv.inverse_apply_eq.mpr (h.jac (axis j)).symm
  rw [phase_eq h, test, ratio, ← h.mix_deriv, e]
  rfl

lemma inj_of_ne (h : v.Here q) (ne : v.phase q ≠ 0) :
    Injective (fderiv ℝ (L.X s t) (v.back q)) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ea => ?_
  let D := v.matrices (v.back q)
  let c := D.2 a j
  have ee : fderiv ℝ v.mix (v.back q) a = c • axis j := by
    rw [h.mix_deriv]
    change splice {j} (D.1 a, D.2 a) = c • axis j
    have : D.1 a = 0 := ea
    rw [this]
    funext i
    by_cases ij : i = j
    · subst i
      rw [splice_mem (mem_singleton j), Pi.smul_apply, axis_self, smul_eq_mul, mul_one]
    · rw [splice_not_mem (show i ∉ ({j} : Set _) from ij), Pi.smul_apply, axis_of_ne ij,
        smul_zero]; rfl
  have ra : a = c • fderiv ℝ v.back q (axis j) :=
    h.inv.injective (by rw [ee, map_smul, h.jac])
  have : c * v.phase q = 0 := by
    rw [h.phase_eq]
    exact congrFun (show c • (fderiv ℝ (L.X s t) (v.back q) (fderiv ℝ v.back q (axis j))) = 0 by
      rw [← map_smul, ← ra]; exact ea) j
  rw [ra, (mul_eq_zero.mp this).resolve_right ne, zero_smul]

lemma zero (h : v.Here q)
    (sg : ¬ L.Regular (L.hit (v.edge q)) (v.edge q)) : v.phase q = 0 := by
  by_contra e
  apply sg
  refine ⟨s, t, chart_mem _ _, h.target, ?_⟩
  change Injective (fderiv ℝ _ (chart s ((chart s).symm _)))
  rw [chart_right]
  exact h.inj_of_ne e

end Here
end View

/-! ### Isolated points in a fiber -/

def Isolated (L : Lens) (z : Sky) : Prop :=
  ∀ᶠ z' in 𝓝 z, L.hit z = L.hit z' → z = z'

lemma isolated_chart {z : Sky} (hs : z ∈ (chart s).source)
    (h : ∀ᶠ x in 𝓝 (chart s z), L.X s t (chart s z) = L.X s t x → chart s z = x) :
    L.Isolated z := by
  filter_upwards [(chart s).open_source.eventually_mem hs,
    ((chart s).continuousAt hs).tendsto.eventually h] with z' m e
  rw [X_chart _ hs, X_chart _ m] at e
  exact fun a => (chart s).injOn hs m (e (congrArg (chart t) a))

lemma Regular.isolated {z : Sky} (reg : L.Regular (L.hit z) z)
    (d : L.Sound) (win : L.wins (L.hit z) z) : L.Isolated z := by
  obtain ⟨s, t, hs, ht, r⟩ := reg
  have n := d.near.X _ _ _ (winner_chart win hs ht)
  obtain ⟨U, m, inj⟩ := n.eventually_injOn (by decide) (inv_of_inj r)
  obtain ⟨_, e⟩ := inj.exists
  exact isolated_chart hs (Eventually.mono m fun _ mx => e (mem_of_mem_nhds m) mx)

lemma countable_sky {S : Set Sky}
    (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → x = y) : S.Countable := by
  have lind : IsLindelof S := isLindelof_iff_lindelofSpace.mpr inferInstance
  refine lind.countable_of_isDiscrete (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_)
  obtain ⟨U, sub, op, m⟩ := mem_nhds_iff.mp (h x hx)
  exact ⟨U, op, subset_antisymm (fun _ hy => (sub hy.1 hy.2).symm)
    (singleton_subset_iff.mpr ⟨m, hx⟩)⟩

lemma Sound.countable_isolated (d : L.Sound) (y : Sky) :
    {z | L.wins y z ∧ L.Isolated z}.Countable :=
  countable_sky fun z h => h.2.mono fun w e g => e ((d.hit y z h.1).trans (d.hit y w g.1).symm)

namespace View
variable {v : View L s t j} {q : Plane}

lemma isolated (h : ∀ᶠ r in 𝓝 q, v.Here r) (no : ¬ VAccum j v.shape q) :
    L.Isolated (v.edge q) := by
  have a := h.self_of_nhds
  have cm := a.mix.continuousAt.tendsto
  rw [a.center] at cm
  apply isolated_chart (t := t) (chart_mem s (v.back q))
  rw [chart_right]
  filter_upwards [cm.eventually h, cm.eventually (not_not.mp no), a.left] with x b n e
  intro eq
  obtain ⟨vv, es⟩ := (a.angle_iff b).mp (by rw [e]; exact eq)
  exact (congrArg _ (n vv es)).trans e

variable {U : Set Plane}

lemma vertInj (h : ∀ r ∈ U, v.Here r) (d : L.Sound) (hs : L.Single) :
    VertInj j v.shape U := by
  intro x mx y my vv e
  have a := h x mx
  have b := h y my
  have hit := (chart t).injOn a.target b.target ((a.angle_iff b).mpr ⟨vv, e⟩)
  have eb := congrArg (chart s) (d.hit_injective hs hit)
  rw [edge, edge, chart_right, chart_right] at eb
  exact a.center.symm.trans ((congrArg v.mix eb).trans b.center)

lemma critical (h : ∀ᶠ r in 𝓝 q, v.Here r) (d : L.Sound) (hs : L.Single)
    (e : v.phase q = 0) : fderiv ℝ v.phase q = 0 := by
  obtain ⟨r, pos, hu⟩ := Metric.mem_nhds_iff.mp h
  have here : ∀ x ∈ Metric.ball q r, v.Here x := fun _ m => hu m
  exact (vertInj here d hs).critical (convex_ball ..) Metric.isOpen_ball
    (fun _ m => (here _ m).shape.differentiableAt (by decide)) (Metric.mem_ball_self pos) e

def bend (v : View L s t j) := pd j (pd j v.phase)

lemma inj_of_phase (h : ∀ r ∈ U, v.Here r)
    (cv : Convex ℝ U) (ne : ∀ r ∈ U, v.phase r ≠ 0) :
    InjOn (fun q => L.X s t (v.back q)) U := by
  intro q m q' m' e
  have vi : VertInj j v.shape U :=
    vertInj_of_ne cv (fun _ r => (h _ r).shape.differentiableAt (by decide)) ne
  obtain ⟨vv, se⟩ := ((h _ m).angle_iff (h _ m')).mp e
  exact vi q m q' m' vv se

def grad (v : View L s t j) (q : Plane) : Plane := fun i => pd i v.phase q

/-- Scalar phase and its two first derivatives. -/
def triple (v : View L s t j) (q : Plane) := (v.phase q, v.grad q)

lemma triple_zero (h : ∀ᶠ r in 𝓝 q, v.Here r) (d : L.Sound) (hs : L.Single)
    (sg : ¬ L.Regular (L.hit (v.edge q)) (v.edge q)) :
    v.triple q = 0 := by
  have e := h.self_of_nhds.zero sg
  refine Prod.ext e (funext fun i => ?_)
  change fderiv ℝ v.phase q (axis i) = 0
  rw [critical h d hs e]; rfl

end View

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens
