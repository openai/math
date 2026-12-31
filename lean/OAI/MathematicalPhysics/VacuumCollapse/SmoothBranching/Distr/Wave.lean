module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Microlocal analysis of waves

* `lapp`: apply the linear code `l`, with sign as in `LC.resid`.
* `ladj`: transposed coefficients; IBP for distributions.
* `Propagation`: interface for ellipticity and propagation of `PClean` for a
  hyper-distribution `u`, relative to the same criterion on `lapp l u`.

This suffices for cleanliness propagation on the smooth portions in Hi and Hj;
see e.g. V.I2 and V.J3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open WJ Ultra Stab.Port
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

local notation "X" => V 4
local notation "Y" => (I → ℝ)
local notation "LCs" => X → LC I ℝ

def lapp (l : LCs) (u : X → Y) (x : X) : Y :=
  (l x).resid (j2 u x)

open Classical in
/-- Formal transpose (on smooth coefficients). -/
def ladj (l : LCs) (x : X) : LC I ℝ :=
  let a := fun i j y => (l y).a i j
  let b := fun i y => ((l y).b i)ᵀ
  ((l x).a,
    fun i => (∑ j, (pd j (a i j) x + pd j (a j i) x)) • (1 : Matrix I I ℝ) - b i x,
    (∑ i, ∑ j, pd i (pd j (a i j)) x) • (1 : Matrix I I ℝ) -
      (∑ i, pd i (b i) x) + (l x).cᵀ)

variable {l : X → LC I ℝ} {x : X}

theorem ladj_a : (ladj l x).a = (l x).a := rfl

/-! ### Some elementary algebra -/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {z : E}

theorem Sm.diff {f : E → F} (h : Sm f z) : DifferentiableAt ℝ f z :=
  h.cd.differentiableAt (by decide)

theorem Sm.prodMk {f : E → F} {g : E → G} (h : Sm f z) (h' : Sm g z) :
    Sm (fun y => (f y, g y)) z :=
  h.and h' |>.mono fun _ p => p.1.prodMk p.2

theorem Sm.pi {f : E → I → F} (h : ∀ i, Sm (fun y => f y i) z) :
    Sm f z :=
  (eventually_all.mpr h).mono fun _ p => contDiffAt_pi.mpr p

theorem Sm.clm {f : E → F} (h : Sm f z) (L : F →L[ℝ] G) :
    Sm (fun y => L (f y)) z :=
  (Sm.const L).clm_apply h

theorem Sm.smul {a : E → ℝ} {f : E → F} (h : Sm a z) (h' : Sm f z) :
    Sm (fun y => a y • f y) z :=
  h.and h' |>.mono fun _ p => p.1.smul p.2

theorem Sm.sum {ι : Type} {s : Finset ι} {f : ι → E → F} (h : ∀ i ∈ s, Sm (f i) z) :
    Sm (fun y => ∑ i ∈ s, f i y) z :=
  (s.eventually_all.mpr h).mono fun _ p => ContDiffAt.sum p

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  {u u' : Sq (E → F)} {v v' : Sq (E → G)}

theorem Weak.prodMk (h : Weak u z) (h' : Weak v z) :
    Weak (fun y => (u y, v y)) z :=
  ((h.clm (.inl _ _ G)).add (h'.clm (.inr _ F _))).congr
    (.of_forall fun _ _ => by simp)

theorem Same.prodMk (h : u =ᵈ[z] u') (h' : v =ᵈ[z] v') :
    (fun y => (u y, v y)) =ᵈ[z] (fun y => (u' y, v' y)) :=
  ((h.clm (.inl _ _ G)).add (h'.clm (.inr _ F _))).congr_sub
    (.of_forall fun _ _ => by simp)

theorem Weak.pi {u : Sq (E → I → F)} (h : ∀ i, Weak (fun y => u y i) z) :
    Weak u z := by
  classical
  have g : Weak (fun y => ∑ i, Pi.single i (u y i)) z :=
    Weak.sum fun i _ => (h i).clm (.single _ (fun _ => F) i)
  exact g.congr (.of_forall fun _ _ => (Finset.univ_sum_single _).symm)

theorem Same.pi {u v : Sq (E → I → F)}
    (h : ∀ i, (fun y => u y i) =ᵈ[z] (fun y => v y i)) : u =ᵈ[z] v := by
  classical
  have g : (fun y => ∑ i, Pi.single i (u y i)) =ᵈ[z]
      (fun y => ∑ i, Pi.single i (v y i)) :=
    Same.sum fun i _ => (h i).clm (.single _ (fun _ => F) i)
  exact g.congr_sub (.of_forall fun _ _ => by rw [Finset.univ_sum_single, Finset.univ_sum_single])

end

section
variable [DecidableEq I] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {z : I → ℝ} {f : (I → ℝ) → F} {u v : Sq ((I → ℝ) → F)}

theorem Sm.pd (h : Sm f z) (i : I) : Sm (pd i f) z :=
  h.mono fun _ p => p.pd i (by simp)

theorem Reps.pd (h : Reps u z) (i : I) : Reps (pd i u) z :=
  h.mono fun _ p _ => p.pd i (by simp)

theorem Test.pd {s} (h : Test f s) (i : I) : Test (pd i f) s :=
  h.fderiv.clm (ContinuousLinearMap.apply ℝ F _)

theorem Weak.pd (h : Weak u z) (i : I) : Weak (pd i u) z :=
  h.fderiv_apply _

theorem Same.pd (h : u =ᵈ[z] v) (g : Reps v z) (i : I) :
    pd i u =ᵈ[z] pd i v :=
  h.fderiv_apply g _

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : X → F} {u v : Sq (X → F)}

theorem Sm.j2 (h : Sm f x) : Sm (j2 f) x :=
  (h.prodMk (.pi h.pd)).prodMk (.pi fun i => .pi fun j => (h.pd j).pd i)

theorem Weak.j2 (h : Weak u x) : Weak (j2 u) x :=
  (h.prodMk (.pi h.pd)).prodMk (.pi fun i => .pi fun j => (h.pd j).pd i)

theorem Same.j2 (h : u =ᵈ[x] v) (g : Reps v x) :
    j2 u =ᵈ[x] j2 v :=
  (h.prodMk (.pi (h.pd g))).prodMk (.pi fun i => .pi fun j => (h.pd g j).pd (g.pd j) i)

end

/-! ### Applying wave operators -/

variable {f : X → I → ℝ} {u v : Sq (X → I → ℝ)}

/-- Linear presentation of residual (real domain). -/
def lappL : LC I ℝ →L[ℝ] Jet2 Y →L[ℝ] Y := LC.residL I ℝ

theorem Sm.lapp (hl : Sm l x) (hf : Sm f x) :
    Sm (lapp l f) x :=
  (hl.clm lappL).clm_apply hf.j2

theorem Weak.lapp (h : Weak u x) (hl : Sm l x) :
    Weak (lapp l u) x :=
  h.j2.clm_apply (hl.clm lappL)

theorem Same.lapp (h : u =ᵈ[x] v) (g : Reps v x) (hl : Sm l x) :
    lapp l u =ᵈ[x] lapp l v :=
  (h.j2 g).clm_apply (hl.clm lappL)

theorem lapp_congr {g : X → Y} (h : f =ᶠ[𝓝 x] g) :
    lapp l f x = lapp l g x := by rw [lapp, lapp, j2_congr h]

theorem lapp_zero (l : LCs) : lapp l 0 = 0 := by
  funext x
  have hj : j2 (0 : X → Y) x = 0 := by
    have hp (j) : pd j (0 : X → Y) = 0 := funext fun _ => pd_zero
    refine Prod.ext (Prod.ext rfl (funext fun _ => pd_zero)) (funext fun i => funext fun j => ?_)
    change pd i (pd j _) x = 0
    rw [hp, pd_zero]
  rw [lapp, hj]
  exact (lappL _).map_zero

theorem support_lapp : Function.support (lapp l f) ⊆ tsupport f := by
  intro y hy
  by_contra h
  exact hy ((lapp_congr (notMem_tsupport_iff_eventuallyEq.mp h)).trans
    (congrFun (lapp_zero l) y))

theorem tsupport_lapp : tsupport (lapp l f) ⊆ tsupport f :=
  closure_minimal support_lapp (isClosed_tsupport _)

theorem Test.lapp {s} (h : Test f s) (hl : ∀ y ∈ s, Sm l y) :
    Test (lapp l f) s :=
  (Test.of_compact h.compact (support_lapp (l := l) (f := f)) fun y hy =>
    ((hl y (h.support hy)).lapp h.sm).cd).mono h.support

theorem sm_entry (hl : Sm l x) (i j) :
    Sm (fun y => (l y).a i j) x :=
  hl.mono fun _ p => contDiffAt_matrix.mp p.fst i j

theorem sm_btranspose (hl : Sm l x) (i) :
    Sm (fun y => ((l y).b i)ᵀ) x :=
  hl.mono fun _ p => (contDiffAt_pi.mp p.snd.fst i).matrix_transpose

theorem Sm.ladj (hl : Sm l x) : Sm (ladj l) x := by
  classical
  have ha := sm_entry hl
  have hb := sm_btranspose hl
  refine .prodMk (hl.mono fun _ p => p.fst) (.prodMk (.pi fun i => ?_) ?_)
  · exact (((Sm.sum fun j _ => ((ha i j).pd j).add ((ha j i).pd j)).smul
      (Sm.const _)).sub (hb i))
  · exact (((Sm.sum fun i _ => Sm.sum fun j _ => ((ha i j).pd j).pd i).smul
      (Sm.const _)).sub (Sm.sum fun i _ => (hb i).pd i)).add
      (hl.mono fun _ p => p.snd.snd.matrix_transpose)

theorem pd2_smul {a : X → ℝ} (ha : Sm a x) (hf : Sm f x) (i j) :
    pd i (pd j (fun y => a y • f y)) x =
      pd i (pd j a) x • f x + pd j a x • pd i f x +
        (pd i a x • pd j f x + a x • pd i (pd j f) x) := by
  have h : pd j (fun y => a y • f y) =ᶠ[𝓝 x]
      fun y => pd j a y • f y + a y • pd j f y :=
    (ha.eventually.and hf.eventually).mono fun _ p => pd_fun_smul p.1.diff p.2.diff
  rw [(h.pd i).self_of_nhds,
    pd_fun_add ((ha.pd j).diff.fun_smul hf.diff) (ha.diff.fun_smul (hf.pd j).diff),
    pd_fun_smul (ha.pd j).diff hf.diff,
    pd_fun_smul ha.diff (hf.pd j).diff]

theorem ladj_apply (hl : Sm l x) (hf : Sm f x) :
    lapp (ladj l) f x =
    -((∑ i, ∑ j, pd i (pd j (fun y => (l y).a i j • f y)) x)
      - (∑ i, pd i (fun y => ((l y).b i)ᵀ *ᵥ f y) x)
      + (l x).cᵀ *ᵥ f x) := by
  classical
  have ha := sm_entry hl
  have hb := sm_btranspose hl
  simp only [pd2_smul (ha _ _) hf, pd_matrix_mulVec (hb _).diff hf.diff,
    lapp, LC.resid, LC.lower, ladj, LC.a, LC.b, LC.c, boxJet, j2, j1, grad, hess,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Finset.sum_smul, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  suffices ∀ (h g u v w s t t' : Y), t = t' →
      -(h + (g + t - u + (v - w + s))) = -(v + g + (t' + h) - (w + u) + s) by
    exact this _ _ _ _ _ _ _ _ Finset.sum_comm
  rintro h g u v w s _ t rfl
  abel

/-! ### Integration by parts -/

private structure MatchInt (a b : X → ℝ) : Prop where
  left : Integrable a
  right : Integrable b
  eq : ∫ y, a y = ∫ y, b y

namespace MatchInt

variable {a b c d : X → ℝ}

private theorem congr (h : MatchInt a b) (l : ∀ y, c y = a y) (r : ∀ y, d y = b y) :
    MatchInt c d := by rw [funext l, funext r]; exact h

private theorem trans (h : MatchInt a b) (g : MatchInt b c) : MatchInt a c :=
  ⟨h.left, g.right, h.eq.trans g.eq⟩

private theorem neg (h : MatchInt a b) :
    MatchInt (fun y => -a y) (fun y => -b y) :=
  ⟨h.left.neg, h.right.neg, by rw [integral_neg, integral_neg, h.eq]⟩

private theorem add (h : MatchInt a b) (g : MatchInt c d) :
    MatchInt (fun y => a y + c y) (fun y => b y + d y) :=
  ⟨h.left.add g.left, h.right.add g.right, by
    rw [integral_add h.left g.left, integral_add h.right g.right, h.eq, g.eq]⟩

private theorem sum {a b : I → X → ℝ} (h : ∀ i, MatchInt (a i) (b i)) :
    MatchInt (fun y => ∑ i, a i y) (fun y => ∑ i, b i y) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).left),
    integrable_finsetSum _ (fun i _ => (h i).right), by
      rw [integral_finsetSum _ (fun i _ => (h i).left),
          integral_finsetSum _ (fun i _ => (h i).right)]
      exact Finset.sum_congr rfl fun i _ => (h i).eq⟩

end MatchInt

variable {g : X → I → ℝ} {s : Set X}

private theorem intDot (hf : Test f s) (hg : Test g s) :
    Integrable (fun y => f y ⬝ᵥ g y) :=
  (hf.dual.clm_apply (g := g) fun _ _ => hg.sm).integrable

private theorem move_pd (hf : Test f s) (hg : Test g s) (i) :
    MatchInt (fun y => pd i f y ⬝ᵥ g y) (fun y => -(f y ⬝ᵥ pd i g y)) := by
  have h := intDot (hf.pd i) hg
  have h' := intDot hf (hg.pd i)
  refine ⟨h, h'.neg, ?_⟩
  rw [integral_neg]
  symm
  rw [neg_eq_iff_eq_neg]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (B := dotDual.toContinuousLinearMap) (f := f) (g := g) (v := Pi.single i 1)
    h h' (intDot hf hg) (fun _ _ => hf.sm.diff) (fun _ _ => hg.sm.diff)

private theorem move_pd2 (hf : Test f s) (hg : Test g s) (i j) :
    MatchInt (fun y => pd i (pd j f) y ⬝ᵥ g y) (fun y => f y ⬝ᵥ pd i (pd j g) y) := by
  refine ((move_pd (hf.pd j) hg i).trans (move_pd hf (hg.pd i) j).neg).congr (fun _ => rfl)
    (fun y => ?_)
  rw [neg_neg, pd_comm (hg.sm.cd.of_le (by decide))]

private theorem t_mulVec {M : X → Matrix I I ℝ}
    (hM : ∀ y ∈ s, Sm M y) (hg : Test g s) :
    Test (fun y => M y *ᵥ g y) s :=
  hg.of_map (fun _ h => by rw [h, Matrix.mulVec_zero])
    fun y hy => (hM y hy).cd.matrix_mulVec hg.sm.cd

private theorem swapM (M : Matrix I I ℝ) (a b : Y) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem move_lapp_test (hl : ∀ y ∈ s, Sm l y) (hf : Test f s) (hg : Test g s) :
    MatchInt (fun y => lapp l f y ⬝ᵥ g y) (fun y => f y ⬝ᵥ lapp (ladj l) g y) := by
  have hA (i j) := hg.smul_left fun y hy => sm_entry (hl y hy) i j
  have hB (i) := t_mulVec (fun y hy => sm_btranspose (hl y hy) i) hg
  have hC : Test (fun y => (l y).cᵀ *ᵥ g y) s :=
    t_mulVec (fun y hy => (hl y hy).mono fun _ h => h.snd.snd.matrix_transpose) hg
  have ma := MatchInt.sum fun i => MatchInt.sum fun j => move_pd2 hf (hA i j) i j
  have mb := MatchInt.sum fun i => move_pd hf (hB i) i
  have hc := intDot hf hC
  have mc : MatchInt (fun y => f y ⬝ᵥ ((l y).cᵀ *ᵥ g y)) _ := ⟨hc, hc, rfl⟩
  refine (ma.add (mb.add mc)).neg.congr (fun y => ?_) (fun y => ?_)
  · simp only [lapp, LC.resid, LC.lower, boxJet, j2, j1, grad, hess, neg_dotProduct,
      add_dotProduct, sum_dotProduct, smul_dotProduct, dotProduct_smul, swapM]
  · simp only [Finset.sum_neg_distrib, ← dotProduct_sum, ← dotProduct_neg,
      ← dotProduct_add]
    by_cases hy : y ∈ s
    · rw [ladj_apply (hl y hy) hg.sm, sub_eq_add_neg, add_assoc]
    · have hf0 : f y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hy (hf.support h)
      rw [hf0, zero_dotProduct, zero_dotProduct]

private theorem test_patch
    (hl : ∀ y ∈ s, Sm l y) (hf : Test f s) (hg : ∀ y ∈ s, Sm g y) :
    ∃ t g', (∀ y ∈ t, Sm l y) ∧ Test f t ∧ Test g' t ∧
      (∀ y ∈ tsupport f, g =ᶠ[𝓝 y] g') := by
  let t := {y | Sm l y ∧ Sm g y}
  have ht (y) (hy : y ∈ tsupport f) : t ∈ 𝓝 y :=
    (hl y (hf.support hy)).eventually.and (hg y (hf.support hy)).eventually
  obtain ⟨χ, h, e⟩ := exists_cutoff hf.compact ht
  refine ⟨t, _, fun _ hy => hy.1, hf.tsupp.mono (fun y hy => mem_of_mem_nhds (ht y hy)),
    h.smul_right (a := g) (fun _ hy => hy.2), ?_⟩
  intro y hy
  filter_upwards [e y hy] with z hz using by rw [hz]; exact (one_smul ℝ _).symm

private theorem eq_dots {g' : X → I → ℝ}
    (L : LCs) (e : ∀ y ∈ tsupport f, g =ᶠ[𝓝 y] g') (y : X) :
    lapp L f y ⬝ᵥ g y = lapp L f y ⬝ᵥ g' y ∧
    f y ⬝ᵥ lapp L g y = f y ⬝ᵥ lapp L g' y := by
  by_cases hy : y ∈ tsupport f
  · rw [(e y hy).self_of_nhds, lapp_congr (e y hy)]
    exact ⟨rfl, rfl⟩
  · have h : lapp L f y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_lapp h)
    simp only [image_eq_zero_of_notMem_tsupport hy, h, zero_dotProduct, and_self]

theorem integral_ladj (hl : ∀ y ∈ s, Sm l y) (hf : Test f s) (hg : ∀ y ∈ s, Sm g y) :
    ∫ y, f y ⬝ᵥ lapp (ladj l) g y = ∫ y, lapp l f y ⬝ᵥ g y := by
  obtain ⟨t, g', h₁, h₂, h₃, e⟩ := test_patch hl hf hg
  exact ((move_lapp_test h₁ h₂ h₃).congr
    (fun y => (eq_dots l e y).1) (fun y => (eq_dots (ladj l) e y).2)).eq.symm

theorem integral_lapp (hl : ∀ y ∈ s, Sm l y) (hf : Test f s) (hg : ∀ y ∈ s, Sm g y) :
    ∫ y, f y ⬝ᵥ lapp l g y = ∫ y, lapp (ladj l) f y ⬝ᵥ g y := by
  obtain ⟨t, g', h₁, h₂, h₃, e⟩ := test_patch hl hf hg
  exact ((move_lapp_test h₁ h₃ h₂).congr
    (fun y => (eq_dots l e y).2.trans (dotProduct_comm _ _))
    (fun y => (eq_dots (ladj l) e y).1.trans (dotProduct_comm _ _))).eq

theorem dotPair_ladj (hl : ∀ y ∈ s, Sm l y) (h : ∀ y ∈ s, Reps u y) (hf : Test f s) :
    dotPair (lapp (ladj l) u) f = dotPair u (lapp l f) :=
  congrArg (@sqlim ℝ _ _) (funext fun _ => integral_ladj hl hf (fun y hy => (h y hy).sm))

theorem dotPair_lapp (hl : ∀ y ∈ s, Sm l y) (h : ∀ y ∈ s, Reps u y) (hf : Test f s) :
    dotPair (lapp l u) f = dotPair u (lapp (ladj l) f) :=
  congrArg (@sqlim ℝ _ _) (funext fun _ => integral_lapp hl hf (fun y hy => (h y hy).sm))

/-! ### Propagation -/

/-- Clean forcing at the given covector; also gathers regularity hypotheses.
`A` is the limiting principal coefficient. For application to a transposed
equation take `ladj l` as coefficients; principal matrix definitionally unchanged. -/
structure WaveAt (A : HJ.Principal) (l : Hy (X → LC I ℝ)) (u : Hy (Sq (X → Y)))
    (x p : X) : Prop where
  cb : CB .base l x 1
  matches_a : HJ.Matches (fun y => (l y).a) A x
  db : DB .base u x 1
  source : PClean (lapp l u) x (dotDual p)

class Propagation : Prop where
  /-- Ellipticity. -/
  elliptic {J : Type} [Fintype J] {A : HJ.Principal} {l : Hy (X → LC J ℝ)}
      {u : Hy (Sq (X → J → ℝ))} {x p : X} :
    WaveAt A l u x p → p ⬝ᵥ (A x *ᵥ p) ≠ 0 → PClean u x (dotDual p)
  /-- Smooth propagation of the point criterion. -/
  propagate {J : Type} [Fintype J] {A : HJ.Principal} {l : Hy (X → LC J ℝ)}
      {u : Hy (Sq (X → J → ℝ))} {x p : ℝ → X} {s : Set ℝ} {σ t t' : ℝ}
      (h : PClean u (x t) (dotDual (p t))) (hs : IsPreconnected s)
      (ht : t ∈ s) (ht' : t' ∈ s) (hσ : σ = 1 ∨ σ = -1)
      (htraj : HJ.Trajectory A σ x p s)
      (hw : ∀ r ∈ s, WaveAt A l u (x r) (p r)) :
    PClean u (x t') (dotDual (p t'))

namespace WaveAt
export Propagation (elliptic)
end WaveAt

namespace PClean
export Propagation (propagate)
end PClean

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
