module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search.EncodeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Effective compactness for fields with jets

For Im3; see `EncodeTheory`.

* Ordinary analysis: mean value test, consistency of jets, and
  sampling of fields satisfying bounds.
* `EffJet`: effective operations on finite jets (in particular,
  computing pullback metrics).
* Effective compactness under the bounds, and `JetBox` construction.
* Effective compactness of candidates. Constructs `CandBox`, the search
  space yielding computability via consensus. Provides `EncodeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open scoped EffTactic

open Set Filter Real
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology Query

@[expose] public section
open SmoothBranching.Extensions

section

/-! ## Closed tests for continuous jets

On a convex domain, a mean value inequality with witness on
each segment tests that a proposed derivative field is correct.
That the parametric existential quantifier is over the *compact*
unit interval makes this closed for the effective argument.
-/

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mean value test for a proposed derivative. -/
def Test (s : Set E) (f : E → F) (d : E → E → F) : Prop :=
  ∀ x y : s, ∃ t : Icc (0 : ℝ) 1,
    ‖f y - f x - d x (y.val - x.val)‖ ≤
      ‖d (AffineMap.lineMap x.val y.val t.val) (y.val - x.val) - d x (y.val - x.val)‖

theorem test_iff {s : Set E} (hs : Convex ℝ s)
    {f : E → F} {d : E → E →L[ℝ] F} (hd : ContinuousOn d s) :
    Test s f (fun x v => d x v) ↔ ∀ x ∈ s, HasFDerivWithinAt f (d x) s x := by
  constructor
  · intro h x hx
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousWithinAt_iff.mp (hd x hx) ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)]
      with y hy hy'
    obtain ⟨t, ht⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
    let z := AffineMap.lineMap x y t.val
    refine ht.trans ?_
    change ‖(d z - d x) (y - x)‖ ≤ _
    refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
    rw [← dist_eq_norm]
    refine (hsmall (hs.mapsTo_lineMap hx hy t.property) ?_).le
    exact (convex_ball x δ).mapsTo_lineMap (Metric.mem_ball_self hδ) hy' t.property
  · rintro hf ⟨x, hx⟩ ⟨y, hy⟩
    let a := d x (y - x)
    let L : ℝ → E := AffineMap.lineMap x y
    let e := fun t => d (L t) (y - x) - a
    have hs' : MapsTo L (Icc 0 1) s := hs.mapsTo_lineMap hx hy
    have hc : ContinuousOn e (Icc 0 1) := by
      have hL : ContinuousOn L (Icc 0 1) :=
        fun _ _ => AffineMap.hasDerivWithinAt_lineMap.continuousWithinAt
      exact ((hd.comp hL hs').clm_apply continuousOn_const).sub continuousOn_const
    obtain ⟨t, ht, he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.norm
    have hd' : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t => f (L t) - f x - t • a) (e u) (Icc 0 1) u := by
      intro u hu
      have h1 := (hf _ (hs' hu)).comp_hasDerivWithinAt u
        AffineMap.hasDerivWithinAt_lineMap hs'
      have h2 := (hasDerivAt_id' u).smul_const a
      rw [one_smul] at h2
      exact (h1.sub_const (f x)).sub h2.hasDerivWithinAt
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment_01' hd'
      (fun u hu => he (Ico_subset_Icc_self hu))
    refine ⟨⟨t, ht⟩, ?_⟩
    change ‖f y - f x - a‖ ≤ ‖e t‖
    simpa only [L, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, one_smul,
      zero_smul, sub_self, sub_zero] using hbound

theorem test_iff_deriv {s : Set ℝ} (hs : Convex ℝ s)
    {f d : ℝ → F} (hd : ContinuousOn d s) :
    Test s f (fun x v => v • d x) ↔ ∀ x ∈ s, HasDerivWithinAt f (d x) s x :=
  test_iff hs (d := fun x => ContinuousLinearMap.smulRightL ℝ ℝ F 1 (d x))
    ((ContinuousLinearMap.smulRightL ℝ ℝ F 1).continuous.comp_continuousOn hd)

section PartialTest
variable {ι : Type} [Fintype ι]
variable {s : Set (ι → ℝ)}

/-- Build a linear map from components. -/
private def combine (v : ι → F) : (ι → ℝ) →L[ℝ] F :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F (ContinuousLinearMap.proj i) (v i)

private theorem combine_apply (v : ι → F) (x : ι → ℝ) :
    combine v x = ∑ i, x i • v i := by
  rw [combine, sum_apply]
  rfl

private theorem combine_contDiffOn {n : ℕ∞ω} {g : ι → (ι → ℝ) → F}
    (h : ∀ i, ContDiffOn ℝ n (g i) s) :
    ContDiffOn ℝ n (fun x => combine fun i => g i x) s := by
  unfold combine
  exact ContDiffOn.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F
      (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn (h i)

def JetTest (n : ℕ) (s : Set (ι → ℝ)) (f : List ι → (ι → ℝ) → F) : Prop :=
  ∀ l : List ι, l.length < n →
    Test s (f l) (fun x v => ∑ i, v i • f (i :: l) x)

variable {n : ℕ} {f : List ι → (ι → ℝ) → F}
variable (ho : IsOpen s) (hs : Convex ℝ s)
variable (hc : ∀ l : List ι, l.length ≤ n → ContinuousOn (f l) s)

include ho hs hc
private theorem jetTest_iff :
    JetTest n s f ↔ ∀ l : List ι, l.length < n →
      ∀ x ∈ s, HasFDerivAt (f l) (combine fun i => f (i :: l) x) x := by
  refine forall_congr' fun l => forall_congr' fun hl => ?_
  have hc' : ContinuousOn (fun x => combine fun i => f (i :: l) x) s :=
    contDiffOn_zero.mp (combine_contDiffOn (fun i => contDiffOn_zero.mpr (hc (i :: l) hl)))
  have h := test_iff hs (f := f l) hc'
  simp only [combine_apply] at h
  refine h.trans (forall_congr' fun x => forall_congr' fun hx => ?_)
  exact ⟨fun h => h.hasFDerivAt (ho.mem_nhds hx), fun h => h.hasFDerivWithinAt⟩

theorem JetTest.contDiff (h : JetTest n s f) :
    ContDiffOn ℝ n (f []) s := by
  have hd := (jetTest_iff ho hs hc).mp h
  suffices ∀ (k : ℕ) (l : List ι), l.length + k ≤ n →
      ContDiffOn ℝ k (f l) s from this n [] (by simp)
  intro k
  induction k with
  | zero =>
    intro l hl
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hc l hl
  | succ k ih =>
    intro l hl
    have hd' := hd l (by omega)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (hd' x hx).differentiableAt.differentiableWithinAt,
      fun hk => by simp at hk, ?_⟩
    exact (combine_contDiffOn (fun i => ih (i :: l) (by rw [List.length_cons]; omega))).congr
      (fun x hx => (hd' x hx).fderiv)

variable [DecidableEq ι]

theorem JetTest.pds (h : JetTest n s f) :
    ∀ l : List ι, l.length ≤ n → EqOn (SmoothBranching.pds l (f [])) (f l) s := by
  have hd := (jetTest_iff ho hs hc).mp h
  intro l
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons i l ih =>
    intro hl
    have hl' : l.length < n := hl
    rw [pds_cons]
    refine ((ih hl'.le).pd ho i).trans ?_
    intro x hx
    rw [pd, (hd l hl' x hx).fderiv, combine_apply]
    simp [Pi.single_apply]

omit hc

theorem jetTest_pds {g : (ι → ℝ) → F} (hg : ContDiffOn ℝ n g s) :
    JetTest n s (fun l => pds l g) := by
  have hc' : ∀ l : List ι, l.length ≤ n → ContinuousOn (pds l g) s :=
    fun l hl => (hg.pds ho l (m := 0) (by rw [zero_add]; exact_mod_cast hl)).continuousOn
  rw [jetTest_iff ho hs hc']
  intro l hl x hx
  have cd := hg.pds ho l (m := 1) (by rw [add_comm]; exact_mod_cast hl)
  have hd := ((cd.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext v
  rw [fderiv_apply_eq_sum_pd, combine_apply]
  rfl

end PartialTest

/-! ## Value and variation bounds; samples on a dense set -/

section
variable {X Y : Type} [PseudoMetricSpace X] [NormedAddCommGroup Y]

def err (w : X → ℝ) (x y : X) : ℝ := max (w x) (w y) * dist x y

lemma continuous_err {w : X → ℝ} (hw : Continuous w) :
    Continuous (fun p : X × X => err w p.1 p.2) :=
  ((hw.comp continuous_fst).max (hw.comp continuous_snd)).mul
    (continuous_fst.dist continuous_snd)

def FieldBox (w : X → ℝ) (f : X → Y) : Prop :=
  (∀ x, ‖f x‖ ≤ w x) ∧ (∀ x y, dist (f x) (f y) ≤ err w x y)

variable {w : X → ℝ}

lemma err_self (x : X) : err w x x = 0 := by simp [err]

theorem FieldBox.continuous {f : X → Y} (h : FieldBox w f)
    (hw : Continuous w) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun y => h.2 y x) ?_)
  rw [← err_self (w := w) x]
  exact ((continuous_err hw).tendsto (x, x)).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

/-- Arbitrary samples satisfying the box conditions have an extension in the box.
Uniqueness follows from continuity. -/
theorem extend_samples [CompleteSpace Y] (hw : Continuous w)
    {ι : Type} {s : ι → X} (hs : DenseRange s) {g : ι → Y}
    (hb : ∀ i, ‖g i‖ ≤ w (s i)) (hd : ∀ i j, dist (g i) (g j) ≤ err w (s i) (s j)) :
    ∃ f : X → Y, FieldBox w f ∧ ∀ i, f (s i) = g i := by
  let l x := comap s (𝓝 x)
  have ne (x : X) : (l x).NeBot := by
    refine comap_neBot_iff.mpr fun t ht => ?_
    obtain ⟨_, hy, i, rfl⟩ := mem_closure_iff_nhds.mp (hs x) t ht
    exact ⟨i, hy⟩
  have hl x : Tendsto s (l x) (𝓝 x) := tendsto_comap
  have he x y : Tendsto (fun p : ι × ι => err w (s p.1) (s p.2)) (l x ×ˢ l y) (𝓝 (err w x y)) :=
    ((continuous_err hw).tendsto (x, y)).comp
      (((hl x).comp tendsto_fst).prodMk_nhds ((hl y).comp tendsto_snd))
  have ex x : ∃ y, Tendsto g (l x) (𝓝 y) := by
    refine cauchy_iff_exists_le_nhds.mp ?_
    rw [cauchy_map_iff, tendsto_uniformity_iff_dist_tendsto_zero]
    exact ⟨ne x, squeeze_zero (fun _ => dist_nonneg) (fun p => hd p.1 p.2)
      ((err_self x) ▸ he x x)⟩
  choose f hf using ex
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · exact fun x => le_of_tendsto_of_tendsto' (hf x).norm ((hw.tendsto x).comp (hl x)) hb
  · intro x y
    refine le_of_tendsto_of_tendsto' (((hf x).comp tendsto_fst).dist
      ((hf y).comp tendsto_snd)) (he x y) (fun p => hd p.1 p.2)
  intro i
  have h : dist (f (s i)) (g i) ≤ err w (s i) (s i) :=
    le_of_tendsto_of_tendsto' ((hf (s i)).dist tendsto_const_nhds)
      (((continuous_err hw).tendsto (s i, s i)).comp
        ((hl (s i)).prodMk_nhds tendsto_const_nhds)) (fun j => hd j i)
  rw [err_self] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

end

end

/-!
## Effective jet calculus

For the Im3 search we need effective operations on finite jets:
taking Christoffel symbols through first partials, curvature, metric
pullbacks. We package a field germ of class C^k at a point, both
depending on an abstract input in some represented space. Each jet
coefficient should be effective in that input; this condition
`EffJet` admits closure operations straightforwardly by calculus.

Also obtains the pullback part of `EncodeTheory`.
-/

section

variable {Z I F : Type} [Rep Z] [Rep I] [Rep F]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m k : ℕ}

structure EffJet (k : ℕ) (x : Z → V n) (f : Z → V n → F) : Prop where
  reg (z) : ContDiffAt ℝ k (f z) (x z)
  eff (l : List (Fin n)) (h : l.length ≤ k) : Eff fun z => pds l (f z) (x z)

namespace EffJet

variable {x : Z → V n} {f g : Z → V n → F}

lemma value (h : EffJet k x f) : Eff fun z => f z (x z) :=
  h.eff [] (Nat.zero_le _)

lemma mono (h : EffJet k x f) {l : ℕ} (hl : l ≤ k) : EffJet l x f where
  reg z := (h.reg z).of_le (by exact_mod_cast hl)
  eff _ hm := h.eff _ (hm.trans hl)

lemma down (h : EffJet (k+1) x f) : EffJet k x f := h.mono (Nat.le_succ _)

lemma congr (h : EffJet k x f) (he : ∀ z, f z =ᶠ[𝓝 (x z)] g z) :
    EffJet k x g where
  reg z := (h.reg z).congr_of_eventuallyEq (he z).symm
  eff _ hm := (h.eff _ hm).congr fun z => (he z).pds_eq

lemma pdJet (h : EffJet (k+1) x f) (i : Fin n) :
    EffJet k x (fun z => pd i (f z)) where
  reg z := (h.reg z).pd _ (by simp)
  eff l hl := by
    have := h.eff (l ++ [i]) (by simpa)
    simpa only [pds_append, pds_cons, pds_nil] using this

lemma mk' (hr : ∀ z, ContDiffAt ℝ k (f z) (x z))
    (he : Eff fun z => f z (x z))
    (hp : ∀ j : ℕ, k = j+1 → ∀ i : Fin n, EffJet j x fun z => pd i (f z)) :
    EffJet k x f where
  reg := hr
  eff l hl := by
    induction l using List.reverseRecOn with
    | nil => exact he
    | append_singleton l i =>
      cases k with
      | zero => simp at hl
      | succ k =>
        simp only [pds_append, pds_cons, pds_nil]
        exact (hp _ rfl i).eff _ (by simpa using hl)

lemma diff_near (h : EffJet (k+1) x f) (z : Z) :
    ∀ᶠ y in 𝓝 (x z), DifferentiableAt ℝ (f z) y := by
  filter_upwards [(h.reg z).eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

section
variable [Fintype I] [EffDiscrete I] {f : Z → V n → I → F}

lemma pi (h : ∀ i, EffJet k x fun z y => f z y i) : EffJet k x f := by
  have hc z := contDiffAt_pi.mpr fun i => (h i).reg z
  refine ⟨hc, fun l hl => Eff.of_pointwise fun i => ?_⟩
  exact ((h i).eff l hl).congr fun z => pds_apply ((hc z).of_le (by exact_mod_cast hl)) i

lemma eval (h : EffJet k x f) (i : I) : EffJet k x (fun z y => f z y i) where
  reg z := contDiffAt_pi.mp (h.reg z) i
  eff l hl :=
    ((h.eff l hl).apps (by effective : Eff fun _ => i)).congr fun z =>
      (pds_apply ((h.mono hl).reg z) i).symm

end

variable {r t : ℕ}

lemma mat {A : Z → V n → Mat r t} (h : ∀ i j, EffJet k x fun z y => A z y i j) :
    EffJet k x A :=
  pi fun i => pi fun j => h i j

lemma entry {A : Z → V n → Mat r t} (h : EffJet k x A) (i : Fin r) (j : Fin t) :
    EffJet k x (fun z y => A z y i j) :=
  (h.eval i).eval j

lemma const {c : Z → F} (h : Eff c) (h0 : Eff (0 : F)) :
    EffJet k x (fun z _ => c z) where
  reg _ := contDiffAt_const
  eff l _ := by
    by_cases hl : l = []
    · subst l; exact h
    simpa only [pds_const hl] using h0.const (X := Z)

lemma scalar {c : ℝ} (h : Eff c) : EffJet k x (fun _ _ => c) :=
  const h.const (by effective)

section

variable {f g : Z → V n → ℝ}

lemma add (hf : EffJet k x f) (hg : EffJet k x g) :
    EffJet k x (fun z y => f z y + g z y) where
  reg z := (hf.reg z).add (hg.reg z)
  eff l hl := by
    simp_rw [pds_fun_add ((hf.mono hl).reg _) ((hg.mono hl).reg _)]
    have := hf.eff l hl
    have := hg.eff l hl
    effective

lemma neg (hf : EffJet k x f) :
    EffJet k x (fun z y => - f z y) where
  reg z := (hf.reg z).neg
  eff l hl := by
    simp_rw [pds_fun_neg]
    have := hf.eff l hl
    effective

lemma sub (hf : EffJet k x f) (hg : EffJet k x g) :
    EffJet k x (fun z y => f z y - g z y) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : EffJet k x f) (hg : EffJet k x g) :
    EffJet k x (fun z y => f z y * g z y) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    refine mk' (fun z => (hf.reg z).mul (hg.reg z)) ?_ ?_
    · have := hf.value; have := hg.value; effective
    rintro j rfl i
    refine ((ih j (by omega) (hf.pdJet i) hg.down).add
      (ih j (by omega) hf.down (hg.pdJet i))).congr fun z => ?_
    filter_upwards [hf.diff_near z, hg.diff_near z] with _ h k
    exact (pd_mul h k).symm

lemma sum {ι : Type} [Fintype ι] {f : ι → Z → V n → ℝ}
    (h : ∀ i, EffJet k x (f i)) :
    EffJet k x (fun z y => ∑ i, f i z y) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using
      (scalar (c := 0) (x := x) (k := k) (by effective))
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

end

lemma comp {f : Z → V n → V m} {g : Z → V m → ℝ}
    (hg : EffJet k (fun z => f z (x z)) g)
    (hf : EffJet k x f) : EffJet k x (fun z y => g z (f z y)) := by
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
    refine mk' (fun z => (hg.reg z).comp _ (hf.reg z)) hg.value ?_
    rintro j rfl i
    refine (sum fun l => ((hf.pdJet i).eval l).mul
      (ih j (by omega) (hg.pdJet l) hf.down)).congr fun z => ?_
    filter_upwards [hf.diff_near z, (hf.reg z).continuousAt.eventually (hg.diff_near z)]
      with y h k
    exact ((pd_comp k h).trans (fderiv_apply_eq_sum_pd ..)).symm

lemma tx_one (hx : Eff x) : EffJet k x (fun _ => tx 1) := by
  refine mk' (fun _ => contDiffAt_const.tx contDiffAt_id) (by effective) ?_
  intro j _ i
  simp_rw [show pd i (tx 1) = fun _ => Pi.single i.succ 1 from funext fun _ => pd_tx_right' ..]
  exact const (by effective) (by effective)

lemma jac {f : Z → V n → V m} (hf : EffJet (k+1) x f) :
    EffJet k x (fun z => jacmat (f z)) :=
  mat fun i j => (hf.pdJet j).eval i

lemma transpose {A : Z → V n → Mat r t} (h : EffJet k x A) :
    EffJet k x (fun z y => (A z y)ᵀ) :=
  mat fun i j => h.entry j i

lemma matMul {A : Z → V n → Mat r t} {B : Z → V n → Mat t m}
    (ha : EffJet k x A) (hb : EffJet k x B) :
    EffJet k x (fun z y => A z y * B z y) :=
  mat fun i j => sum fun l => (ha.entry i l).mul (hb.entry l j)

lemma pullback {f : Z → V n → V m} {g : Z → V m → Mat m m}
    (hf : EffJet (k+1) x f) (hg : EffJet k (fun z => f z (x z)) g) :
    EffJet k x (fun z => Coord.pullback (f z) (g z)) := by
  have h : EffJet k x (fun z y => g z (f z y)) := mat fun i j =>
    (hg.entry i j).comp hf.down
  exact (hf.jac.transpose.matMul h).matMul hf.jac

lemma matNeg {A : Z → V n → Mat m m} (ha : EffJet k x A) :
    EffJet k x (fun z y => -A z y) :=
  mat fun i j => (ha.entry i j).neg

lemma matInv {A : Z → V n → Mat m m} (ha : EffJet k x A)
    (hd : ∀ z, (A z (x z)).det ≠ 0) :
    EffJet k x (fun z y => (A z y)⁻¹) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    refine mk' (fun z => (ha.reg z).matrix_inv (hd z)) ?_ ?_
    · have := ha.value
      effective
      exact hd
    rintro j rfl i
    have inv := ih j (by omega) ha.down
    refine ((inv.matMul (ha.pdJet i)).matMul inv).matNeg.congr fun z => ?_
    filter_upwards [ha.diff_near z, (ha.reg z).continuousAt.matrix_det.eventually_ne (hd z)]
      with y h k
    exact (pd_matrix_inv h k).symm

lemma christ {g : Z → V n → Mat n n} (hg : EffJet (k+1) x g)
    (hd : ∀ z, (g z (x z)).det ≠ 0) :
    EffJet k x (fun z => Coord.christ (g z)) := by
  refine pi fun i => pi fun j => pi fun l =>
    (scalar ?_).mul (sum fun a => ((hg.down.matInv hd).entry i a).mul
      ((((hg.pdJet j).entry l a).add ((hg.pdJet l).entry j a)).sub
        ((hg.pdJet a).entry j l)))
  effective
  norm_num

lemma pd_eff (hf : EffJet (k+1) x f) : Eff fun z i => pd i (f z) (x z) :=
  Eff.of_pointwise fun i => (hf.pdJet i).value

section

variable {g : Z → V n → Mat n n} (hg : EffJet 2 x g)
variable (hd : ∀ z, (g z (x z)).det ≠ 0)
include hg hd

lemma eff_christApply : Eff fun z => Coord.christApply (g z) (x z) := by
  have := (hg.christ hd).value
  unfold Coord.christApply
  effective

lemma eff_riemannUp : Eff fun z => Coord.riemannUp (g z) (x z) := by
  have := (hg.christ hd).value
  have := (hg.christ hd).pd_eff
  unfold Coord.riemannUp
  effective

lemma eff_ricci : Eff fun z => Coord.ricci (g z) (x z) := by
  have := hg.eff_riemannUp hd
  unfold Coord.ricci
  effective

lemma eff_riemannOp : Eff fun z => Coord.riemannOp (g z) (x z) := by
  have := hg.eff_riemannUp hd
  unfold Coord.riemannOp
  effective

end

end EffJet

namespace Query

@[scoped effective] lemma sliceNormal_eff [NeZero n]
    {g : Z → Mat n n} (hg : Eff g) (hs : ∀ z, Sliced (g z)) :
    Eff fun z => sliceNormal (g z) := by
  unfold sliceNormal Matrix.col
  effective
  · exact fun z => (hs z).det_ne
  · exact fun z => (Real.sqrt_pos.mpr (neg_pos.mpr (hs z).inv_neg)).ne'

@[scoped effective] lemma sliceMetric_eff : Eff (@sliceMetric n) := by
  unfold sliceMetric Matrix.submatrix
  effective

end Query

lemma EffJet.eff_sliceData {x : Z → V 3} {g : Z → G}
    (hg : EffJet 2 (fun z => tx 0 (x z)) g)
    (hs : ∀ z, Sliced (g z (tx 0 (x z)))) :
    Eff fun z => Coord.sliceData (g z) 0 (x z) := by
  have := hg.value
  have := hg.eff_christApply (fun z => (hs z).det_ne)
  unfold Coord.sliceData Coord.second Coord.acc Coord.along
  have he (i : Fin 3) : pd i (tx 0) = fun _ => Pi.single i.succ 1 := funext fun _ => pd_tx_right' ..
  simp_rw [he, pd_const]
  effective
  exact fun _ => hs _

namespace Query

scoped instance : Finite (Words n k) := by
  refine Finite.of_surjective (fun p : Σ i : Fin (k+1), Fin i.val → Fin n =>
    (⟨List.ofFn p.2, by simpa using Fin.is_le p.1⟩ : Words n k)) ?_
  rintro ⟨l, h⟩
  exact ⟨⟨⟨_, Nat.lt_succ_iff.mpr h⟩, l.get⟩, Subtype.ext (List.ofFn_get _)⟩

end Query

lemma JetBox.effJet {s : Set (V n)} {w : ℝ → ℝ}
    (b : JetBox F k s w) (ho : IsOpen s)
    {u : Z → b.X} {x : Z → V n} (hu : Eff u) (hx : Eff x) (hmem : ∀ z, x z ∈ s) :
    EffJet k x (fun z => b.f (u z)) where
  reg z := (b.reg _).contDiffAt (ho.mem_nhds (hmem z))
  eff _ hl := by
    effective
    · exact fun _ => hl
    · exact hmem

lemma eff_pull {d : Data} {δ j C : ℝ} (a : CandBox d δ j C)
    {s : Set (V (n+1))} {w : ℝ → ℝ} (b : JetBox (V 4) m s w) (ho : IsOpen s)
    (k : ℕ) (hk : k ≤ 40) (hm : k+1 ≤ m) {u : Z → a.X} {v : Z → b.X}
    (hu : Eff u) (hv : Eff v) {D : Set (V n)} (hs : MapsTo (tx 1) D s)
    (hmem : ∀ z, MapsTo (b.f (v z)) s (cyl δ)) :
    Eff fun z (l : Words n k) (y : D) =>
      pds l.1 (Coord.pullback (fun t => b.f (v z) (tx 1 t)) (a.c (u z)).g) y := by
  let x := fun p : Z × D => (p.2 : V n)
  let f := fun p : Z × D => fun t => b.f (v p.1) (tx 1 t)
  have hb := (b.effJet ho (hv.comp (Eff.fst (Y := D)))
    (x := fun p => tx 1 p.2) (by effective) (fun p => hs p.2.2)).mono hm
  have hf : EffJet (k+1) x f :=
    .pi fun i => (hb.eval i).comp (.tx_one (by effective))
  have hx (p : Z × D) := hmem p.1 (hs p.2.2)
  have hg : EffJet 40 (fun p => f p (x p)) (fun p => (a.c (u p.1)).g) :=
    ⟨fun p => (a.weak _).reg _ (hx p),
     fun _ hl => Query.cand_jet a (hu.comp Eff.fst) (by effective) hf.value (fun _ => hl) hx⟩
  apply Eff.of_pointwise
  exact fun l => Eff.curry ((hf.pullback (hg.mono hk)).eff _ l.2)

end

/-! ## Effective compactness of fields

Scalar sequences with effective, possibly growing, bounds: affine
image of Hilbert cube. Works componentwise. Sample on an effective
dense sequence. The consistency tests between samples are closed,
and if they pass, the extended field is effective in those samples.
-/

section

abbrev Samples (Y : Type) [NormedAddCommGroup Y] (w : ℕ → ℝ) :=
  {f : ℕ → Y // ∀ i, ‖f i‖ ≤ w i}

/-- The needed codomains reduce to reals with products and finite function spaces. -/
class CubeLike (Y : Type) [Rep Y] [NormedAddCommGroup Y] : Prop where
  samples {w : ℕ → ℝ} (hw : Eff w) (hp : ∀ i, 0 < w i) :
    KC (Samples Y w)

instance : CubeLike ℝ where
  samples {w} hw hp := by
    let f (i : ℕ) (u : Icc (0 : ℝ) 1) := 2 * w i * u - w i
    have hf i u : ‖f i u‖ ≤ w i := by
      rw [Real.norm_eq_abs, abs_le]
      unfold f
      constructor <;> nlinarith only [u.2.1, u.2.2, hp i]
    refine KC.surj (fun u : ℕ → Icc (0:ℝ) 1 => ⟨fun i => f i (u i), fun i => hf _ _⟩)
      (by unfold f; effective) fun y => ?_
    have hin i : (y.val i + w i) / (2 * w i) ∈ Icc (0:ℝ) 1 := by
      have p := hp i
      have h := abs_le.mp (y.2 i)
      exact ⟨div_nonneg (by linarith only [h]) (by positivity),
        (div_le_iff₀ (by positivity)).mpr (by linarith only [h])⟩
    refine ⟨(fun i => ⟨_, hin i⟩), Subtype.ext (funext fun i => ?_)⟩
    dsimp only [f]
    have := hp i
    field_simp
    ring

variable {Y Z : Type} [Rep Y] [Rep Z]
variable [NormedAddCommGroup Y] [NormedAddCommGroup Z] [CubeLike Y] [CubeLike Z]

instance : CubeLike (Y × Z) where
  samples {w} hw hp := by
    let : KC (Samples Y w) := CubeLike.samples hw hp
    let : KC (Samples Z w) := CubeLike.samples hw hp
    refine KC.surj (fun y : Samples Y w × Samples Z w =>
      ⟨fun i => (y.1.val i, y.2.val i), fun i => max_le (y.1.2 i) (y.2.2 i)⟩)
      (by effective) fun x => ?_
    exact ⟨(⟨_, fun i => (max_le_iff.mp (x.2 i)).1⟩,
      ⟨_, fun i => (max_le_iff.mp (x.2 i)).2⟩), rfl⟩

variable {I J : Type} [Rep I] [Rep J] [Fintype I] [Fintype J]
  [EffDiscrete I] [EffDiscrete J] [Nonempty I] [Nonempty J]

instance : CubeLike (I → Y) where
  samples {w} hw hp := by
    let : KC (Samples Y w) := CubeLike.samples hw hp
    refine KC.surj (fun y : I → Samples Y w =>
      ⟨fun i j => (y j).val i, fun i =>
        (pi_norm_le_iff_of_nonempty _).mpr fun j => (y j).2 i⟩)
      (by effective) fun x => ?_
    exact ⟨fun j => ⟨_, fun i => (pi_norm_le_iff_of_nonempty _).mp (x.2 i) j⟩, rfl⟩

instance : CubeLike (Matrix I J Y) := inferInstanceAs (CubeLike (I → J → Y))

lemma CubeLike.ball {C : ℝ} (he : Eff C) (hp : 0 < C) :
    KC {x : Y // ‖x‖ ≤ C} := by
  let : KC (Samples Y fun _ => C) := CubeLike.samples he.const fun _ => hp
  exact KC.surj (fun x : Samples Y _ => ⟨x.val 0, x.2 0⟩) (by effective)
    fun y => ⟨⟨fun _ => y.val, fun _ => y.2⟩, rfl⟩

lemma kc_fieldBox [EffMetric Y] [CompleteSpace Y]
    {X : Type} [Rep X] [PseudoMetricSpace X] [EffMetric X] [EffSeparable X]
    {w : X → ℝ} (he : Eff w) (hc : Continuous w) (hp : ∀ x, 0 < w x) :
    KC {f : X → Y // FieldBox w f} := by
  obtain ⟨d, hd, hd'⟩ := EffSeparable.dense (Y := X)
  let S := Samples Y fun i => w (d i)
  let T := {s : S // ∀ i j, dist (s.val i) (s.val j) ≤ err w (d i) (d j)}
  let : KC S := CubeLike.samples (he.comp hd) fun _ => hp _
  let : KC T := KC.subtype (by unfold err; effective)
  choose f hf hfd using fun t : T => extend_samples hc hd' t.val.2 t.2
  refine KC.surj (fun t => ⟨f t, hf t⟩) (Eff.subtype (Eff.curry ?_)) fun g => ?_
  · refine Eff.approx (I := ℕ) (fun p i => p.1.val.val i) (fun p i => err w p.2 (d i))
      (by effective) (by unfold err; effective)
      (fun p i => (hfd p.1 i) ▸ (hf p.1).2 p.2 (d i)) ?_
    intro p ε hε
    have hc' : Continuous (err w p.2) :=
      (continuous_err hc).comp (continuous_const.prodMk continuous_id)
    obtain ⟨_, hy, i, rfl⟩ := mem_closure_iff.mp (hd' p.2) _ (isOpen_lt hc' continuous_const)
      (show err w p.2 p.2 < ε by rwa [err_self])
    exact ⟨i, hy⟩
  · let t : T := ⟨⟨_, fun i => g.2.1 (d i)⟩, fun i j => g.2.2 _ _⟩
    exact ⟨t, Subtype.ext (hd'.equalizer ((hf t).continuous hc) (g.2.continuous hc)
      (funext (hfd t)))⟩

lemma effSeparable_open {X : Type} [TopologicalSpace X] [Rep X] [EffSeparable X]
    {s : Set X} (ho : IsOpen s) (hne : s.Nonempty) (he : Eff fun x => x ∈ s) :
    EffSeparable s := by
  classical
  obtain ⟨d, hd, hd'⟩ := EffSeparable.dense (Y := X)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, h0, i0, rfl⟩ := mem_closure_iff.mp (hd' x) _ ho hx
  obtain ⟨r, hr, h, _⟩ := RE.stages (eff_RE.mp (he.comp hd))
  let v (p : ℕ × ℕ) := if r p then d p.1 else d i0
  have hv : ∀ p, v p ∈ s := by
    rintro ⟨i, j⟩
    unfold v
    split
    · exact (h i).mpr ⟨j, by assumption⟩
    · exact h0
  have he : Eff v :=
    Eff.ite (eff_RE.mpr (RE.prim hr)) (eff_RE.mpr (RE.prim hr.not))
      (hd.comp Eff.fst) (by effective)
  apply EffSeparable.of_dense (he.subtype_mk (P := (· ∈ s)) (h := hv))
  intro y
  refine mem_closure_iff.mpr fun u hu hy => ?_
  obtain ⟨_, hz, i, rfl⟩ := mem_closure_iff.mp (hd' y.1) _
    (ho.isOpenMap_subtype_val u hu) ⟨y, hy, rfl⟩
  obtain ⟨⟨_, hh⟩, hu', rfl⟩ := hz
  obtain ⟨j, hj⟩ := (h i).mp hh
  exact ⟨_, hu', ⟨(i, j), Subtype.ext (ite_eq_left hj)⟩⟩

/-! ## The `JetBox` construction

Full list-indexed fields. Names give the short lists on the domain,
other values are arbitrary. -/

namespace JConstruction

variable {n k : ℕ} {s : Set (V n)} {w : s → ℝ}
variable {F : Type} [NormedAddCommGroup F] [Rep F]

structure Notebook (F : Type) [NormedAddCommGroup F] (k : ℕ)
    (s : Set (V n)) (w : s → ℝ) where
  f : List (Fin n) → V n → F
  bounds (l : List (Fin n)) : l.length ≤ k → FieldBox w (fun x : s => f l x)

omit [Rep F] in
def cap (b : Notebook F k s w) (l : Words n k) : {f : s → F // FieldBox w f} :=
  ⟨_, b.bounds l.1 l.2⟩

instance : Rep (Notebook F k s w) := Rep.via cap

@[local effective] lemma eff_cap : Eff (cap (F := F) (k := k) (s := s) (w := w)) :=
  Eff.via cap

@[local effective] lemma eff_eval {Z : Type} [Rep Z] {b : Z → Notebook F k s w}
    {l : Z → List (Fin n)} {x : Z → V n}
    (hb : Eff b) (hl : Eff l) (hx : Eff x)
    (hlen : ∀ z, (l z).length ≤ k) (hmem : ∀ z, x z ∈ s) :
    Eff fun z => (b z).f (l z) (x z) := by
  change Eff fun z => (cap (b z) ⟨l z, hlen z⟩).val ⟨x z, hmem z⟩
  effective

lemma kc [KC {f : s → F // FieldBox w f}] : KC (Notebook F k s w) := by
  classical
  refine KC.via cap fun g => ?_
  let f l x :=
    if hl : List.length l ≤ k then
      if hx : x ∈ s then (g ⟨l, hl⟩).val ⟨x, hx⟩ else 0
    else 0
  have he l hl : (fun x : s => f l x) = (g ⟨l, hl⟩).val :=
    funext fun x => by simp [f, hl, x.2]
  exact ⟨⟨f, fun l hl => (he l hl).symm ▸ (g ⟨l, hl⟩).2⟩, funext fun l =>
    Subtype.ext (he l.1 l.2)⟩

variable [NormedSpace ℝ F]

lemma negative_test [Overt s] [EffMetric F]
    (hs : Convex ℝ s) (hz : Eff (0 : F))
    (ha : Eff ((· + ·) : F → F → F)) (hneg : Eff ((- ·) : F → F))
    (hm : Eff ((· • ·) : ℝ → F → F)) :
    Eff fun b : Notebook F k s w => ¬ JetTest k s b.f := by
  have hline : Eff fun x y : V n => fun t : ℝ => AffineMap.lineMap x y t := by
    simp_rw [AffineMap.lineMap_apply_module']
    effective
  unfold JetTest Test
  effective_guard
  · exact fun z => z.1.1.1.1.2
  · exact fun z => hs.mapsTo_lineMap z.1.1.1.2.2 z.1.1.2.2 z.1.2.2
  · exact fun z => z.1.1.1.2.2
  · exact fun z => z.1.1.1.2.le
  · exact fun z => z.1.2.2
  · exact fun z => z.1.1.2.2

omit [Rep F] in
lemma box_of_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {w : ℝ → ℝ} (hm : Monotone w)
    {g : E → F} {d : E → E →L[ℝ] F} (hd : ∀ x ∈ s, HasFDerivWithinAt g (d x) s x)
    (hb : ∀ x ∈ s, ‖g x‖ ≤ w ‖x‖) (hb' : ∀ x ∈ s, ‖d x‖ ≤ w ‖x‖) :
    FieldBox (fun x : s => w ‖x.val‖) (fun x => g x) := by
  refine ⟨fun x => hb _ x.2, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  change dist (g x) (g y) ≤ max (w ‖x‖) (w ‖y‖) * dist x y
  rw [dist_eq_norm, dist_eq_norm, ← hm.map_max]
  refine (hs.inter (convex_closedBall 0 (max ‖x‖ ‖y‖))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hd z hz.1).mono inter_subset_left)
    (fun z hz => (hb' z hz.1).trans (hm (mem_closedBall_zero_iff.mp hz.2)))
    ⟨hy, by simp⟩ ⟨hx, by simp⟩

omit [Rep F] in
private lemma notebook_bounds {w : ℝ → ℝ} (hm : Monotone w)
    (ho : IsOpen s) (hc : Convex ℝ s) (g : V n → F) (hr : ContDiffOn ℝ (k+1) g s)
    (hb : ∀ y ∈ s, jnorm (k+1) g y ≤ w ‖y‖) (l : List (Fin n)) (hl : l.length ≤ k) :
    FieldBox (fun x : s => w ‖x.val‖) (fun x => pds l g x) := by
  have hi : (1 : ℕ∞ω) + l.length ≤ k + 1 := by rw [add_comm]; exact_mod_cast Nat.succ_le_succ hl
  have hp := hr.pds ho l hi
  have ha (x) (hx : x ∈ s) : jnorm 1 (pds l g) x ≤ w ‖x‖ := by
    refine (jnorm_pds ((hr.contDiffAt (ho.mem_nhds hx)).of_le ?_)).trans
      ((jnorm_mono (by omega)).trans (hb x hx))
    simpa using hi
  exact box_of_deriv hc hm (fun x hx =>
    ((hp.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => (norm_le_jnorm ..).trans (ha x hx))
    (fun x hx => (fderiv_le_jnorm le_rfl).trans (ha x hx))

lemma jets [CubeLike F] [CompleteSpace F] [EffMetric F]
    (ho : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty) (he : Eff fun y => y ∈ s)
    {w : ℝ → ℝ} (hm : Monotone w) (hw : Eff w) (hw' : Continuous w) (hp : ∀ t, 0 < w t)
    (hz : Eff (0 : F)) (ha : Eff ((· + ·) : F → F → F)) (hneg : Eff ((- ·) : F → F))
    (hs : Eff ((· • ·) : ℝ → F → F)) : Nonempty (JetBox F k s w) := by
  let v := fun y : s => w ‖y.val‖
  have cv : Continuous v := hw'.comp continuous_subtype_val.norm
  have ov : Overt s := Overt.subtype he
  have sep := effSeparable_open ho hne he
  have box : KC {f : s → F // FieldBox v f} :=
    kc_fieldBox (by unfold v; effective) cv fun _ => hp _
  have book : KC (Notebook F k s v) := kc
  let X := {b : Notebook F k s v // JetTest k s b.f}
  have kcX : KC X := KC.subtype (negative_test hc hz ha hneg hs)

  have cont (x : X) (l) (hl : List.length l ≤ k) : ContinuousOn (x.val.f l) s :=
    continuousOn_iff_continuous_domRestrict.mpr ((x.val.bounds l hl).continuous cv)
  refine ⟨{
    X := X
    rep := inferInstance
    kc := kcX
    f := fun x => x.val.f []
    reg := fun x => x.2.contDiff ho hc (cont x)
    hit := ?_
    eff := ?_ }⟩
  · intro g hr hb
    exact ⟨⟨⟨fun l => pds l g, notebook_bounds hm ho hc g hr hb⟩,
      jetTest_pds ho hc (hr.of_le (by simp))⟩, rfl⟩
  · change Eff fun (x : X) (l : Words n k) (y : s) => pds l.1 (x.val.f []) y
    have h : Eff fun (x : X) (l : Words n k) (y : s) => x.val.f l.1 y := by
      effective
      · exact fun z => z.1.2.2
      · exact fun z => z.2.2
    exact h.congr fun x => funext fun l => funext fun y =>
      (x.2.pds ho hc (cont x) l.val l.2 y.2).symm

end JConstruction

end
end

/-! ## Effective compactness of candidates

Start with a jet box, frames, lifetime and a record (`Logbook`) of
the trajectory and Jacobi fields up to our error/growth bounds. We
then impose the Weak conditions. Impose first the ray staying in
bounds and the metric slice test (environments for the remaining
closed conditions: queries are in the domain, inverses well-defined).

We use a retraction onto the nonnegative clock half-line, in
particular for a small trick: by effectivity of the RHS in those
environments and nameability from `KC`, we get continuity for
free for the RHS as a function of the clock. Thus the mean value
test can be used directly for the ODE.
-/

local notation "Time" => Ici (0 : ℝ)

def clock (q : ℝ) : Time := ⟨max q 0, le_max_right q 0⟩

set_option backward.isDefEq.respectTransparency.types false in
@[local effective] lemma eff_clock : Eff clock := by unfold clock; effective

lemma clock_surj : Function.Surjective clock :=
  fun q => ⟨q, Subtype.ext (max_eq_left q.2)⟩

local instance : Overt Time := Overt.surj clock eff_clock clock_surj

local instance : EffSeparable Time :=
  EffSeparable.image eff_clock
    ((continuous_id.max continuous_const).subtype_mk _) clock_surj.denseRange

@[local effective] lemma eff_expo : Eff expo := by unfold expo; effective

@[local effective] lemma eff_rem : Eff rem := by unfold rem; effective

def cost (C t : ℝ) := Real.exp (Real.exp (C * (1 + t)))

structure Logbook (C : ℝ) where
  u : ℝ → State
  box : FieldBox (fun q : Time => cost C ‖q.1‖) (fun q => u q.1)

namespace Logbook

variable {C : ℝ}

def pages (b : Logbook C) :=
  (⟨_, b.box⟩ : {f : Time → State // FieldBox (fun q => cost C ‖q.1‖) f})

instance : Rep (Logbook C) := Rep.via pages

lemma kc (he : Eff C) : KC (Logbook C) := by
  have h : KC {f : Time → State // FieldBox (fun q => cost C ‖q.1‖) f} :=
    kc_fieldBox (by unfold cost; effective) (by unfold cost; fun_prop) (fun _ => exp_pos _)
  refine KC.via pages fun f => ?_
  let g (q : ℝ) := f.val (clock q)
  have e : (fun q : Time => g q) = f.val :=
    funext fun q => congrArg _ (Subtype.ext (max_eq_left q.2) : clock q = q)
  exact ⟨⟨g, e.symm ▸ f.2⟩, Subtype.ext e⟩

lemma eff_pages : Eff (pages (C := C)) := Eff.via pages

lemma hit {d : Data} {δ j : ℝ} {c : Cand} (hc : Strong d δ j C c) (hp : 0 ≤ C) :
    ∃ b : Logbook C, b.u = c.u := by
  refine ⟨⟨c.u, JConstruction.box_of_deriv (convex_Ici _) ?_ (fun q hq => hc.ode q hq) hc.state ?_⟩,
    rfl⟩
  · intro t u h
    unfold cost
    gcongr
  · intro q hq
    simpa [cost, expo] using hc.deriv q hq

end Logbook

/-! ### Effective supremum for the transfer norm -/

lemma ball_spaces : KC ball ∧ Overt ball := by
  let mass (a : Bool → V 2) := ∑ b, a b ⬝ᵥ a b
  have small (a : Bool → V 2) (ha : a ∈ ball) : ‖a‖ ≤ 1 := by
    have nonneg (b : Bool) : 0 ≤ a b ⬝ᵥ a b :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine (pi_norm_le_iff_of_nonempty _).mpr fun b =>
      (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
    have h : a b i * a b i ≤ 1 := calc
      _ ≤ a b ⬝ᵥ a b := Finset.single_le_sum
        (f := fun i => a b i * a b i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      _ ≤ mass a := Finset.single_le_sum (fun b _ => nonneg b) (Finset.mem_univ b)
      _ ≤ 1 := ha
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [h]
  let w a := max 1 (mass a)
  have hp a : 0 < w a := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have proj a : (w a)⁻¹ • a ∈ ball := by
    have hi : (w a)⁻¹ * mass a ≤ 1 :=
      (inv_mul_le_iff₀ (hp a)).mpr (by simp [w])
    change (∑ b, ((w a)⁻¹ • a b) ⬝ᵥ ((w a)⁻¹ • a b)) ≤ 1
    simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]
    exact (inv_mul_le_iff₀ (hp a)).mpr (hi.trans (by simp [w]))
  let f a : ball := ⟨_, proj a⟩
  have he : Eff f := by
    unfold f w mass
    effective
    exact fun a => (hp a).ne'
  have h (a : ball) : f a.1 = a := by
    have : w a.1 = 1 := max_eq_left a.2
    exact Subtype.ext (by simp [f, this])
  have k : KC {a : Bool → V 2 // ‖a‖ ≤ 1} := CubeLike.ball (by effective) zero_lt_one
  exact ⟨KC.surj (fun a : {a // ‖a‖ ≤ 1} => f a.1) (by effective)
    (fun a => ⟨⟨_, small _ a.2⟩, h a⟩),
    Overt.surj f he fun a => ⟨_, h a⟩⟩

@[local effective] lemma eff_tableNorm : Eff tableNorm := by
  have eq (g) (s) (w) : tableNorm g s w =
      iSup fun a : ball => columnSize g s (applyTable w a) := by
    unfold tableNorm iSup
    rw [← range_domRestrict]
    rfl
  obtain ⟨_, _⟩ := ball_spaces
  rw [show tableNorm = _ from funext fun g => funext fun s => funext (eq g s)]
  unfold columnSize applyTable
  effective

variable {Z : Type} [Rep Z]

@[local effective] lemma negative_sliceTest {m : Z → Mat 4 4} {b : Z → ℝ}
    (hm : Eff m) (hb : Eff b) (hp : ∀ z, 0 < b z) :
    Eff fun z => ¬ SliceTest (m z) (b z) := by
  have iff (m : Mat 4 4) (b : ℝ) : SliceTest m b ↔ b ≤ |m.det| ∧
      (b ≤ -(m⁻¹ 0 0) ∧ m.IsSymm ∧ ∀ v, 0 ≤ bil m (tx 0 v) (tx 0 v)) :=
    ⟨fun ⟨a, b, c, d⟩ => ⟨b, c, a, d⟩, fun ⟨b, c, a, d⟩ => ⟨a, b, c, d⟩⟩
  simp_rw [iff, Matrix.IsSymm]
  effective_guard
  exact fun z => abs_pos.mp ((hp z.val).trans_le z.2)

@[local effective] lemma eff_start : Eff start := by
  apply Eff.of_pointwise
  rintro (_|_)
  · change Eff fun (E : Fin 2 → V 4) i => (E i, (0 : V 4))
    effective
  · change Eff fun (E : Fin 2 → V 4) i => ((0 : V 4), E i)
    effective

/-! ### Conditions on the compact product

Codes → Room (impose admissibility) → SearchSpace (impose Valid).
We use the latter space for `CandBox`. The `eff_` lemmas provide
ingredients for semideciding violations and reading out results. -/

structure Task where
  d : Data
  δ : ℝ
  j : ℝ
  C : ℝ
  ed : Eff d
  eδ : Eff δ
  ej : Eff j
  eC : Eff C
  hδ : 0 < δ
  hp : 0 < C
  b : JetBox (Mat 4 4) 40 (cyl δ) (fun _ => C)

namespace Task

attribute [local effective] ed eδ ej eC Logbook.eff_pages

variable (p : Task)

abbrev Codes := p.b.X × Icc p.C⁻¹ p.C × {E : Fin 2 → V 4 // ‖E‖ ≤ p.C} × Logbook p.C

lemma kc_codes : KC p.Codes := by
  have h₁ : KC (Icc p.C⁻¹ p.C) :=
    KC.Icc (by effective; exact fun _ => p.hp.ne') p.eC
  have h₂ : KC {E : Fin 2 → V 4 // ‖E‖ ≤ p.C} := CubeLike.ball p.eC p.hp
  have h₃ := Logbook.kc p.eC
  unfold Codes
  infer_instance

def c (x : p.Codes) : Cand := ⟨p.b.f x.1, x.2.1, x.2.2.1, x.2.2.2.u⟩

def admiss (x : p.Codes) :=
  (∀ y : cyl p.δ, SliceTest ((p.c x).g y) ((expo p.C (y.val 0))⁻¹)) ∧
  ∀ q : Time, 0 ≤ (p.c x).p q 0 ∧ rad (sp ((p.c x).p q)) ≤ 0.125

section

variable {x : Z → p.Codes} (hx : Eff x)
include hx

lemma eff_L : Eff fun z => (p.c (x z)).L := by
  change Eff fun z => (x z).2.1.val
  effective

lemma eff_E : Eff fun z => (p.c (x z)).E := by
  change Eff fun z => (x z).2.2.1.val
  effective

set_option backward.isDefEq.respectTransparency.types false in
lemma eff_u {t : Z → ℝ} (ht : Eff t) (ht' : ∀ z, 0 ≤ t z) :
    Eff fun z => (p.c (x z)).u (t z) := by
  change Eff fun z => (Logbook.pages (x z).2.2.2).val ⟨_, ht' z⟩
  effective

variable {y : Z → V 4} (hy : Eff y) (hm : ∀ z, y z ∈ cyl p.δ)
include hy hm

lemma jet : EffJet 40 y (fun z => (p.c (x z)).g) :=
  p.b.effJet (isOpen_cyl _) (u := fun z => (x z).1) (by effective) hy hm

lemma eff_g : Eff fun z => (p.c (x z)).g (y z) :=
  (p.jet hx hy hm).value

end

attribute [local effective] eff_L eff_E eff_u eff_g

lemma overt : Overt (cyl p.δ) :=
  Overt.subtype (by
    change Eff fun y : V 4 => -p.δ < y 0 ∧ rad (sp y) < 0.126
    effective)

abbrev Room := {x // p.admiss x}

lemma kc_room : KC p.Room := by
  have := p.kc_codes
  have := p.overt
  apply KC.subtype
  unfold admiss Cand.p
  effective
  · exact fun z => z.2.2
  · exact fun _ => (expo_pos ..).ne'
  · exact fun _ => inv_pos.mpr (expo_pos ..)
  · exact fun z => z.2.2

lemma sliced (x : p.Room) {y : V 4} (hy : y ∈ cyl p.δ) :
    Sliced ((p.c x.1).g y) :=
  (x.2.1 ⟨_, hy⟩).sliced (inv_pos.mpr (expo_pos ..))

lemma stays (x : p.Room) {q : ℝ} (hq : 0 ≤ q) : (p.c x.1).p q ∈ cyl p.δ := by
  have h := x.2.2 ⟨q, hq⟩
  exact ⟨(neg_neg_of_pos p.hδ).trans_le h.1, h.2.trans_lt (by norm_num)⟩

section

variable {x : Z → p.Room} (hx : Eff x) {y : Z → V 4}
  (hy : Eff y) (hm : ∀ z, y z ∈ cyl p.δ)
include hx hy hm

lemma jet2 : EffJet 2 y (fun z => (p.c (x z).1).g) :=
  (p.jet (Eff.subtype_val.comp hx) hy hm).mono (by decide)

lemma eff_ricci : Eff fun z => Coord.ricci (p.c (x z).1).g (y z) :=
  (p.jet2 hx hy hm).eff_ricci fun z => (p.sliced _ (hm z)).det_ne

lemma eff_riemann : Eff fun z => Coord.riemannOp (p.c (x z).1).g (y z) :=
  (p.jet2 hx hy hm).eff_riemannOp fun z => (p.sliced _ (hm z)).det_ne

lemma eff_christ : Eff fun z => Coord.christApply (p.c (x z).1).g (y z) :=
  (p.jet2 hx hy hm).eff_christApply fun z => (p.sliced _ (hm z)).det_ne

omit hy hm in
lemma eff_data {u : Z → V 3} (hu : Eff u) (hr : ∀ z, rad (u z) < 0.126) :
    Eff fun z => Coord.sliceData (p.c (x z).1).g 0 (u z) := by
  have h z := tx_mem (neg_neg_of_pos p.hδ) (hr z)
  exact (p.jet2 hx (by effective) h).eff_sliceData fun z => p.sliced _ (h z)

end

attribute [local effective] eff_ricci eff_christ eff_riemann eff_data

section

variable {x : Z → p.Room} (hx : Eff x)
include hx

lemma eff_dir : Eff fun z => (p.c (x z).1).dir := by
  unfold Cand.dir Cand.p Cand.v
  effective
  · exact fun _ => le_rfl
  · exact fun _ => p.stays _ le_rfl
  · exact fun _ => p.sliced _ (p.stays _ le_rfl)

variable {q : Z → ℝ} (hq : Eff q) (hp : ∀ z, 0 ≤ q z)
include hq hp

lemma eff_value : Eff fun z => (p.c (x z).1).value (q z) := by
  unfold Cand.value Cand.p
  effective
  · exact hp
  · exact fun z => p.stays _ (hp z)

lemma eff_du : Eff fun z => (p.c (x z).1).du (q z) := by
  unfold Cand.du rhs columnResult
  effective
  · exact hp
  · exact fun z => p.stays _ (hp z)
  · exact fun _ => hp _
  · exact fun z => p.stays _ (hp z.1.1)

end

attribute [local effective] eff_dir eff_value eff_du

lemma continuousOn_du (x : p.Room) : ContinuousOn (p.c x.1).du (Ici 0) := by
  have := p.kc_room
  have he : Eff fun (x : p.Room) q => (p.c x.1).du (max q 0) := by
    effective
    exact fun _ => le_max_right ..
  exact (he.named.app (KC.named x)).continuous_real.continuousOn.congr fun q hq =>
    congrArg _ (max_eq_left (show 0 ≤ q from hq)).symm

abbrev Slice := {y : V 3 // rad y < 0.126}

-- On Room the remaining conditions can be written as these three tests.

def spacetime (x : p.Room) :=
  let c := p.c x.1
  (∀ y : cyl p.δ, 0 < y.val 0 → 0.125 < rad (sp y.val) →
    ∀ v, bil (c.g y) v v < 0 → 0 < v 0 →
      v 0 ≤ 1000000 * (sp y.val ⬝ᵥ sp v)) ∧
  (∀ y : cyl p.δ, Coord.ricci c.g y = 0) ∧
  (∀ y : Slice, Coord.sliceData c.g 0 y = p.d y)

def launch (x : p.Room) :=
  let c := p.c x.1
  let m := c.g (c.p 0)
  let v := c.v 0
  c.p 0 0 = 0 ∧ bil m v v = 0 ∧
  v = sliceNormal m + tx 0 c.dir ∧
  (∀ i, bil m v (c.E i) = 0) ∧
  (∀ i j, bil m (c.E i) (c.E j) = if i = j then 1 else 0) ∧
  (c.u 0).2 = start c.E

def motion (x : p.Room) :=
  let c := p.c x.1
  Test (Ici 0) c.u (fun q v => v • c.du q) ∧
  (∀ q : Ioi p.C, c.value q ≤ Real.exp (p.j * Real.log (rem c.L q)))

lemma negative_spacetime : Eff fun x => ¬ p.spacetime x := by
  have : Overt Slice := Overt.subtype (by effective)
  have := p.overt
  unfold spacetime
  effective
  · exact fun z => z.1.2.2
  · exact fun z => z.2.2
  · exact fun z => z.2.2

lemma negative_launch : Eff fun x => ¬ p.launch x := by
  unfold launch Cand.p Cand.v
  effective
  all_goals
    intro z
    first
    | exact le_rfl
    | exact p.stays _ le_rfl
    | exact p.sliced _ (p.stays _ le_rfl)

lemma negative_motion : Eff fun x => ¬ p.motion x := by
  have : Overt (Ioi p.C) := Overt.subtype (by change Eff fun q => p.C < q; effective)
  have hline : Eff fun x y t : ℝ => AffineMap.lineMap x y t := by
    simp_rw [AffineMap.lineMap_apply_module']
    effective
  unfold motion Test
  effective
  · exact fun z => (convex_Ici (0 : ℝ)).mapsTo_lineMap z.1.1.2.2 z.1.2.2 z.2.2
  · exact fun z => z.1.1.2.2
  · exact fun z => z.1.2.2
  · intro z
    exact (mul_pos ((inv_pos.mpr p.hp).trans_le z.1.val.2.1.2.1) (exp_pos _)).ne'
  · exact fun z => (p.hp.trans z.2.2).le

def Valid (x : p.Codes) : Prop := Weak p.d p.δ p.j p.C (p.c x)

lemma valid_iff (x : p.Room) :
    p.Valid x.1 ↔ p.spacetime x ∧ p.launch x ∧ p.motion x := by
  have e := test_iff_deriv (convex_Ici (0 : ℝ))
    (f := (p.c x.1).u) (p.continuousOn_du x)
  constructor
  · exact fun h => ⟨
      ⟨fun y => h.out y y.2, fun y => h.vac y y.2, fun y => h.data y y.2⟩,
      ⟨h.seam, h.null, h.launch, h.orth, h.ortho, h.init⟩,
      e.mpr h.ode, fun q => h.decay q q.2⟩
  · rintro ⟨⟨out, vac, data⟩, ⟨seam, null, launch, orth, ortho, init⟩, test, decay⟩
    exact {
      reg y hy := (p.b.reg _).contDiffAt ((isOpen_cyl _).mem_nhds hy)
      test y hy := x.2.1 ⟨y, hy⟩
      out y hy := out ⟨y, hy⟩
      vac y hy := vac ⟨y, hy⟩
      data y hy := data ⟨y, hy⟩
      Lb := x.val.2.1.2.1
      seam := seam
      clock q h := (x.2.2 ⟨q, h⟩).1
      stays q h := (x.2.2 ⟨q, h⟩).2
      null := null
      launch := launch
      orth := orth
      ortho := ortho
      init := init
      ode := e.mp test
      decay q h := decay ⟨q, h⟩ }

abbrev SearchSpace := {x : p.Room // p.Valid x.1}

lemma kc : KC p.SearchSpace := by
  have := p.kc_room
  have := p.negative_spacetime
  have := p.negative_launch
  have := p.negative_motion
  apply KC.subtype
  simp_rw [p.valid_iff]
  effective

lemma hit (c : Cand) (h : Strong p.d p.δ p.j p.C c) :
    ∃ x : p.SearchSpace, p.c x.1.1 = c := by
  obtain ⟨g, hg⟩ := p.b.hit c.g (fun x hx => (h.smooth x hx).contDiffWithinAt) h.bound
  obtain ⟨r, hr⟩ := Logbook.hit h p.hp.le
  let x : p.Codes := (g, ⟨c.L, h.Lb, h.Lt⟩, ⟨c.E, h.frame⟩, r)
  have e : p.c x = c := by
    change Cand.mk (p.b.f g) c.L c.E r.u = c
    rw [hg, hr]
  have hw : p.Valid x := by unfold Valid; rw [e]; exact h.toWeak
  have ha : p.admiss x :=
    ⟨fun y => hw.test y y.2, fun q => ⟨hw.clock q q.2, hw.stays q q.2⟩⟩
  exact ⟨⟨⟨x, ha⟩, hw⟩, e⟩

lemma box : Nonempty (CandBox p.d p.δ p.j p.C) := by
  refine ⟨{
    X := p.SearchSpace
    rep := inferInstance
    kc := p.kc
    c := fun x => p.c x.1.1
    weak := fun x => x.2
    hit := p.hit
    eff_g_jet := ?_
    eff_Γ := ?_
    eff_u := ?_
    eff_E := p.eff_E (by effective)
    eff_L := p.eff_L (by effective)
    eff_dir := p.eff_dir (by effective)
    eff_value := ?_ }⟩
  · exact without_expected_type p.b.eff.comp
      (show Eff fun x : p.SearchSpace => x.1.1.1 by effective)
  all_goals
    effective
    exact fun z => z.2.2

end Task

/-! ## Provider -/

public theorem makeEncodeTheory : EncodeTheory where
  cand {d δ j C} hd hδ hj hC hδp hCl := by
    have hp := zero_lt_one.trans hCl
    have hne : (cyl δ).Nonempty :=
      ⟨tx 0 0, tx_mem (neg_neg_of_pos hδp) (by norm_num)⟩
    have he : Eff fun x => x ∈ cyl δ := by
      change Eff fun x : V 4 => -δ < x 0 ∧ rad (sp x) < 0.126
      effective
    have hb : Nonempty (JetBox (Mat 4 4) 40 (cyl δ) (fun _ => C)) := by
      refine JConstruction.jets (isOpen_cyl _) (convex_cyl _) hne he
        monotone_const hC.const continuous_const (fun _ => hp) ?_ ?_ ?_ ?_ <;> effective
    obtain ⟨b⟩ := hb
    exact Task.box ⟨d, δ, j, C, hd, hδ, hj, hC, hδp, hp, b⟩
  jets k _ ho hc hne he B := by
    refine JConstruction.jets ho hc hne he ?_ ?_ (by fun_prop) (fun _ => exp_pos _) ?_ ?_ ?_ ?_
    · intro t u h
      dsimp
      gcongr
    all_goals effective
  pull a _ _ _ _ b ho k hk hm _ _ _ _ hu hv _ hs hmem :=
    eff_pull a b ho k hk hm hu hv hs hmem

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.Search.makeEncodeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search
