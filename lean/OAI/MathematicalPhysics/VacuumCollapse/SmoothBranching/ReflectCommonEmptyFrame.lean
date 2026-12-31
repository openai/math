module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Moving frame calculus

`IsDFrame M fr co`: a (possibly redundant) analytic frame on the
analytic manifold `M`. `fr x` maps coefficient vectors to tangent
vectors, `co x` splits the surjection. We use the columns as vector
fields for differentiating Banach-valued functions (`frD`, `frDs`).
Here we develop

* algebra/idempotence, chain rule, iteration;
* smoothness, change of frame (including manifold maps);
* bracket calculation from test functions;
* construction from an embedding and ambient formulas.

Applications include the right-invariant S³ frame, S² rotation fields and canonical frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

open SmoothBranching.Extensions

variable {m n p q : ℕ} {M : Mfd m} {N : Mfd n}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f f' : M → E} {g : M → F} {h : N → E}
  {x : M} {s : Set M} {k r : ℕ∞ω}
/-! ### Matrix-valued fields -/

section Matrix
variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
  {A : M → Matrix ι κ ℝ} {B : M → Matrix κ σ ℝ} {v : M → κ → ℝ}

lemma cmWithinAt_matrix :
    CmWithinAt M k A s x ↔ ∀ i j, CmWithinAt M k (fun y => A y i j) s x :=
  (cmWithinAt_pi (p := fun y i j => A y i j)).trans (forall_congr' fun _ => cmWithinAt_pi)

lemma cmAt_matrix :
    CmAt M k A x ↔ ∀ i j, CmAt M k (fun y => A y i j) x :=
  cmWithinAt_matrix

lemma cmOn_matrix :
    CmOn M k A s ↔ ∀ i j, CmOn M k (fun y => A y i j) s :=
  (cmOn_pi (p := fun y i j => A y i j)).trans (forall_congr' fun _ => cmOn_pi)

lemma cm_matrix :
    Cm M k A ↔ ∀ i j, Cm M k (fun y => A y i j) :=
  (cm_pi (p := fun y i j => A y i j)).trans (forall_congr' fun _ => cm_pi)

lemma CmWithinAt.matrix_elem (hA : CmWithinAt M k A s x) (i : ι) (j : κ) :
    CmWithinAt M k (fun y => A y i j) s x :=
  cmWithinAt_matrix.mp hA i j

lemma CmAt.matrix_elem (hA : CmAt M k A x) (i : ι) (j : κ) :
    CmAt M k (fun y => A y i j) x :=
  CmWithinAt.matrix_elem hA i j

lemma CmOn.matrix_elem (hA : CmOn M k A s) (i : ι) (j : κ) :
    CmOn M k (fun y => A y i j) s :=
  fun x hx => CmWithinAt.matrix_elem (hA x hx) i j

lemma Cm.matrix_elem (hA : Cm M k A) (i : ι) (j : κ) :
    Cm M k (fun y => A y i j) :=
  fun x => CmWithinAt.matrix_elem (hA x) i j

lemma CmWithinAt.matrix_col (hA : CmWithinAt M k A s x) (j : κ) :
    CmWithinAt M k (fun y => (A y).col j) s x :=
  cmWithinAt_pi.mpr (fun i => hA.matrix_elem i j)

lemma CmAt.matrix_col (hA : CmAt M k A x) (j : κ) :
    CmAt M k (fun y => (A y).col j) x :=
  CmWithinAt.matrix_col hA j

lemma CmOn.matrix_col (hA : CmOn M k A s) (j : κ) :
    CmOn M k (fun y => (A y).col j) s :=
  fun x hx => CmWithinAt.matrix_col (hA x hx) j

lemma Cm.matrix_col (hA : Cm M k A) (j : κ) :
    Cm M k (fun y => (A y).col j) :=
  fun x => CmWithinAt.matrix_col (hA x) j

lemma CmWithinAt.matrix_transpose (hA : CmWithinAt M k A s x) :
    CmWithinAt M k (fun y => (A y)ᵀ) s x :=
  ⟨fun _ h => (hA.chart h).matrix_transpose⟩

lemma CmAt.matrix_transpose (hA : CmAt M k A x) :
    CmAt M k (fun y => (A y)ᵀ) x :=
  CmWithinAt.matrix_transpose hA

lemma CmOn.matrix_transpose (hA : CmOn M k A s) :
    CmOn M k (fun y => (A y)ᵀ) s :=
  fun x hx => CmWithinAt.matrix_transpose (hA x hx)

lemma Cm.matrix_transpose (hA : Cm M k A) :
    Cm M k (fun y => (A y)ᵀ) :=
  fun x => CmWithinAt.matrix_transpose (hA x)

lemma CmWithinAt.matrix_mul (hA : CmWithinAt M k A s x) (hB : CmWithinAt M k B s x) :
    CmWithinAt M k (fun y => A y * B y) s x :=
  ⟨fun _ h => (hA.chart h).matrix_mul (hB.chart h)⟩

lemma CmAt.matrix_mul (hA : CmAt M k A x) (hB : CmAt M k B x) :
    CmAt M k (fun y => A y * B y) x :=
  CmWithinAt.matrix_mul hA hB

lemma CmOn.matrix_mul (hA : CmOn M k A s) (hB : CmOn M k B s) :
    CmOn M k (fun y => A y * B y) s :=
  fun x hx => CmWithinAt.matrix_mul (hA x hx) (hB x hx)

lemma Cm.matrix_mul (hA : Cm M k A) (hB : Cm M k B) :
    Cm M k (fun y => A y * B y) :=
  fun x => CmWithinAt.matrix_mul (hA x) (hB x)

lemma CmWithinAt.matrix_mulVec (hA : CmWithinAt M k A s x) (hv : CmWithinAt M k v s x) :
    CmWithinAt M k (fun y => A y *ᵥ v y) s x :=
  ⟨fun _ h => (hA.chart h).matrix_mulVec (hv.chart h)⟩

lemma CmAt.matrix_mulVec (hA : CmAt M k A x) (hv : CmAt M k v x) :
    CmAt M k (fun y => A y *ᵥ v y) x :=
  CmWithinAt.matrix_mulVec hA hv

lemma CmOn.matrix_mulVec (hA : CmOn M k A s) (hv : CmOn M k v s) :
    CmOn M k (fun y => A y *ᵥ v y) s :=
  fun x hx => CmWithinAt.matrix_mulVec (hA x hx) (hv x hx)

lemma Cm.matrix_mulVec (hA : Cm M k A) (hv : Cm M k v) :
    Cm M k (fun y => A y *ᵥ v y) :=
  fun x => CmWithinAt.matrix_mulVec (hA x) (hv x)

end Matrix

namespace ADS

lemma mulVec_col (A : Mat m n) (B : Mat n p) (i : Fin p) :
    A *ᵥ B.col i = (A * B).col i := rfl

lemma mulVec_sum (A : Mat m n) (v : V n) :
    A *ᵥ v = ∑ i, v i • A.col i := by
  ext j
  simp [mulVec, dotProduct, col, mul_comm]

/-- A (possibly redundant) analytic frame. In preferred coordinates,
`fr` gives the generators (columns), `co` the decomposition. -/
structure IsDFrame (M : Mfd m) (fr : M → Mat m p) (co : M → Mat p m) : Prop where
  regular : Reg M ω
  fr_co (x : M) : fr x * co x = 1
  chart_fr (x : M) : let e := M.chart x
    CmAt M ω (fun y => jac M (flat m) e y * fr y) x
  chart_co (x : M) : let e := M.chart x
    CmAt M ω (fun y => co y * jac (flat m) M e.symm (e y)) x

variable {fr : M → Mat m p} {co : M → Mat p m}
  {fr' : N → Mat n q} {co' : N → Mat q n}
  {e : OpenPartialHomeomorph M (V m)} {P : M → N}

/-- Differential in frames. -/
def frJac (M : Mfd m) (N : Mfd n) (fr : M → Mat m p) (co' : N → Mat q n)
    (P : M → N) (x : M) : Mat q p :=
  co' (P x) * jac M N P x * fr x

/-! ### First derivatives -/

section
variable (fr)

lemma frD_congr (i : Fin p) (he : f =ᶠ[𝓝 x] f') :
    frD M fr i f x = frD M fr i f' x := by
  rw [frD, frD, mderiv_congr he]

lemma Extensions.Filter.EventuallyEq.frD (he : f =ᶠ[𝓝 x] f') (i : Fin p) :
    frD M fr i f =ᶠ[𝓝 x] frD M fr i f' :=
  he.eventuallyEq_nhds.mono (fun _ hy => frD_congr fr i hy)

lemma frD_comp_mderiv (hh : CmAt N 1 h (P x)) (hP : CdAt M N 1 P x) (i : Fin p) :
    frD M fr i (fun x => h (P x)) x =
    mderiv N h (P x) (jac M N P x *ᵥ (fr x).col i) :=
  mderiv_comp x hh hP _

lemma frD_postcomp {g : E → F} (hf : CmAt M 1 f x)
    (hg : DifferentiableAt ℝ g (f x)) (i : Fin p) :
    frD M fr i (fun x => g (f x)) x = fderiv ℝ g (f x) (frD M fr i f x) :=
  mderiv_postcomp hf hg _

lemma frD_chart (hf : CmAt M 1 f x) (he : IsChart M 1 e) (hx : x ∈ e.source) (i : Fin p) :
    frD M fr i f x = fderiv ℝ (f ∘ e.symm) (e x) ((jac M (flat m) e x * fr x).col i) :=
  hf.mderiv_eq he hx _

lemma frD_const (i : Fin p) (c : E) (x : M) :
    frD M fr i (fun _ => c) x = 0 := by
  rw [frD, mderiv_const]; rfl

lemma frD_zero (i : Fin p) :
    frD M fr i (0 : M → E) = 0 :=
  funext (frD_const _ _ _)

lemma frD_add (hf : CmAt M 1 f x) (hf' : CmAt M 1 f' x) (i : Fin p) :
    frD M fr i (fun x => f x + f' x) x =
    frD M fr i f x + frD M fr i f' x :=
  mderiv_add hf hf' _

lemma frD_sub (hf : CmAt M 1 f x) (hf' : CmAt M 1 f' x) (i : Fin p) :
    frD M fr i (fun x => f x - f' x) x =
    frD M fr i f x - frD M fr i f' x :=
  mderiv_sub hf hf' _

lemma frD_neg (hf : CmAt M 1 f x) (i : Fin p) :
    frD M fr i (fun x => -f x) x =
    -frD M fr i f x :=
  mderiv_neg hf _

lemma frD_prodMk (hf : CmAt M 1 f x) (hg : CmAt M 1 g x) (i : Fin p) :
    frD M fr i (fun x => (f x, g x)) x =
    (frD M fr i f x, frD M fr i g x) :=
  mderiv_prodMk hf hg _

lemma frD_clm (hf : CmAt M 1 f x) (A : E →L[ℝ] F) (i : Fin p) :
    frD M fr i (fun x => A (f x)) x =
    A (frD M fr i f x) :=
  mderiv_clm hf A _

variable {l : M → E →L[ℝ] F}

lemma frD_clm_apply (hl : CmAt M 1 l x) (hf : CmAt M 1 f x) (i : Fin p) :
    frD M fr i (fun x => l x (f x)) x =
    frD M fr i l x (f x) + l x (frD M fr i f x) :=
  mderiv_clm_apply hl hf _

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : M → R}

lemma frD_mul (ha : CmAt M 1 a x) (hb : CmAt M 1 b x) (i : Fin p) :
    frD M fr i (fun x => a x * b x) x =
    frD M fr i a x * b x + a x * frD M fr i b x :=
  mderiv_mul ha hb _

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

lemma frD_smul (ha : CmAt M 1 a x) (hf : CmAt M 1 f x) (i : Fin p) :
    frD M fr i (fun x => a x • f x) x =
    frD M fr i a x • f x + a x • frD M fr i f x :=
  mderiv_smul ha hf _

lemma frD_const_smul (hf : CmAt M 1 f x) (c : R) (i : Fin p) :
    frD M fr i (fun x => c • f x) x = c • frD M fr i f x := by
  rw [frD_smul _ cmAt_const hf, frD_const, zero_smul, zero_add]

end

variable {ι : Type*}

lemma frD_sum {F : ι → M → E} {I : Finset ι} (hf : ∀ j ∈ I, CmAt M 1 (F j) x) (i : Fin p) :
    frD M fr i (fun x => ∑ j ∈ I, F j x) x = ∑ j ∈ I, frD M fr i (F j) x :=
  mderiv_sum hf _

lemma frD_apply [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] {f : M → ∀ i, G i} (hf : CmAt M 1 f x) (j : ι) (i : Fin p) :
    frD M fr i (fun x => f x j) x = frD M fr i f x j :=
  mderiv_apply hf j _

lemma frD_matrix_elem {σ : Type*} [Fintype ι] [Fintype σ]
    {A : M → Matrix ι σ ℝ} (hA : CmAt M 1 A x) (j : ι) (l : σ) (i : Fin p) :
    frD M fr i (fun x => A x j l) x = frD M fr i A x j l :=
  frD_clm fr hA (entryL j l) i

lemma mderiv_mulVec_fr (v : V p) :
    mderiv M f x (fr x *ᵥ v) = ∑ i, v i • frD M fr i f x := by
  simp only [mulVec_sum, map_sum, map_smul, frD]

end

lemma frD_comp_of_mulVec (hh : CmAt N 1 h (P x)) (hP : CdAt M N 1 P x)
    {i : Fin p} {v : V q} (hv : jac M N P x *ᵥ (fr x).col i = fr' (P x) *ᵥ v) :
    frD M fr i (fun x => h (P x)) x = ∑ j, v j • frD N fr' j h (P x) := by
  rw [frD_comp_mderiv _ hh hP, hv, mderiv_mulVec_fr]

lemma frD_comp_of_col (hh : CmAt N 1 h (P x)) (hP : CdAt M N 1 P x)
    {i : Fin p} {j : Fin q} (hv : jac M N P x *ᵥ (fr x).col i = (fr' (P x)).col j) :
    frD M fr i (fun x => h (P x)) x = frD N fr' j h (P x) := by
  rw [frD_comp_mderiv _ hh hP, hv, frD]

namespace IsDFrame

lemma reg (H : IsDFrame M fr co) : Reg M k :=
  H.regular.of_le le_top

lemma fr_co_mulVec (H : IsDFrame M fr co) (x : M) (v : V m) :
    fr x *ᵥ (co x *ᵥ v) = v := by
  rw [mulVec_mulVec, H.fr_co, one_mulVec]

lemma expand (H : IsDFrame M fr co) (v : V m) :
    mderiv M f x v = ∑ i, (co x *ᵥ v) i • frD M fr i f x := by
  rw [← mderiv_mulVec_fr, H.fr_co_mulVec]

lemma frJ (H : IsDFrame N fr' co') :
    fr' (P x) * frJac M N fr co' P x = jac M N P x * fr x := by
  rw [frJac, ← Matrix.mul_assoc, ← Matrix.mul_assoc, H.fr_co, Matrix.one_mul]

lemma frD_comp (H : IsDFrame N fr' co') (hh : CmAt N 1 h (P x))
    (hP : CdAt M N 1 P x) (i : Fin p) :
    frD M fr i (fun x => h (P x)) x =
    ∑ j, frJac M N fr co' P x j i • frD N fr' j h (P x) :=
  frD_comp_of_mulVec (v := (frJac M N fr co' P x).col i) hh hP (by
    rw [mulVec_col, mulVec_col, H.frJ])

lemma frJac_comp {l w : ℕ} {O : Mfd l} (co'' : O → Mat w l) {Q : N → O}
    (H : IsDFrame N fr' co') (hQ : CdAt N O 1 Q (P x)) (hP : CdAt M N 1 P x) :
    frJac M O fr co'' (Q ∘ P) x =
    frJac N O fr' co'' Q (P x) * frJac M N fr co' P x := by
  rw [frJac, frJac, jac_comp x hQ hP, Matrix.mul_assoc _ (fr' _), H.frJ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rfl

lemma co_fr {fr co : M → Mat m m} (H : IsDFrame M fr co) (x : M) :
    co x * fr x = 1 :=
  mul_eq_one_comm.mp (H.fr_co x)

lemma co_fr_mulVec {fr co : M → Mat m m} (H : IsDFrame M fr co) (x : M) (v : V m) :
    co x *ᵥ (fr x *ᵥ v) = v := by
  rw [mulVec_mulVec, H.co_fr, one_mulVec]

end IsDFrame

/-! ### Smoothness -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.one (hf : CmAt M ∞ f x) : CmAt M 1 f x := hf.of_le (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.one (hf : Cm M ∞ f) : Cm M 1 f := hf.of_le (by simp)

/-- A frame derivative costs one degree of smoothness. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.frD (hf : CmAt M k f x) (H : IsDFrame M fr co)
    (i : Fin p) (hr : r + 1 ≤ k) : CmAt M r (frD M fr i f) x := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  have he : IsChart M 1 e := H.reg.isChart x
  have ha := (hf.chart_at hx).fderiv_right hr
  have hb := ((H.chart_fr x).matrix_col i).of_le (show r ≤ _ from le_top)
  have hc := ((H.reg.isChart x).cdAt hx).cmAt.postcomp ha
  apply (hc.clm_apply hb).congr_of_eventuallyEq
  have hf1 := hf.of_le ((self_le_add_left ..).trans hr)
  filter_upwards [e.open_source.mem_nhds hx, hf1.eventually H.reg (by simp)]
    with y hy hd
  exact frD_chart fr hd he hy i

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.frD (hf : Cm M k f) (H : IsDFrame M fr co)
    (i : Fin p) (hr : r + 1 ≤ k) : Cm M r (frD M fr i f) :=
  fun x => (hf x).frD H i hr

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CdAt.fr_mat {P' : M → V n} (hP : CdAt M (flat n) k P' x)
    (H : IsDFrame M fr co) (hr : r + 1 ≤ k) :
    CmAt M r (fun y => jac M (flat n) P' y * fr y) x := by
  apply cmAt_matrix.mpr
  intro i j
  apply ((hP.cmAt.frD H j hr).apply i).congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  exact congrFun (jac_mulVec_flat ((fr y).col j)) i

/-- Smoothness of frame transition for a map of manifolds. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CdAt.frJac (hP : CdAt M N k P x) (H : IsDFrame M fr co)
    (H' : IsDFrame N fr' co') (hr : r + 1 ≤ k) :
    CmAt M r (frJac M N fr co' P) x := by
  let d := N.chart (P x)
  have hx : P x ∈ d.source := N.mem _
  have hd : IsChart N 1 d := H'.reg.isChart _
  have hP1 := hP.of_le ((self_le_add_left ..).trans hr)
  have hPr := hP.of_le ((self_le_add_right ..).trans hr)
  have ha := ((H'.chart_co (P x)).of_le le_top).comp x hPr
  have hb := (((H'.reg.isChart _).cdAt hx).comp x hP).fr_mat H hr
  apply (ha.matrix_mul hb).congr_of_eventuallyEq
  filter_upwards [hP.continuousAt (d.open_source.mem_nhds hx),
    hP1.eventually H.reg H'.reg (by simp)] with y hy hyp

  change co' (P y) * _ * _ =
    (co' (P y) * jac (flat n) N d.symm (d (P y))) *
    (jac M (flat n) (d ∘ P) y * _)
  rw [jac_comp y (hd.cdAt hy) hyp, Matrix.mul_assoc (co' _) (jac (flat n) N d.symm _),
    ← Matrix.mul_assoc (jac (flat n) N d.symm _), ← Matrix.mul_assoc (jac (flat n) N d.symm _),
    hd.jac_left_inv hy, Matrix.one_mul, Matrix.mul_assoc]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cd.frJac (hP : Cd M N k P) (H : IsDFrame M fr co)
    (H' : IsDFrame N fr' co') (hr : r + 1 ≤ k) :
    Cm M r (frJac M N fr co' P) :=
  fun x => (hP x).frJac H H' hr

lemma isDFrame_flat (m : ℕ) : IsDFrame (flat m) (fun _ => (1 : Mat m m)) (fun _ => 1) where
  regular := reg_flat
  fr_co _ := one_mul _
  chart_fr x := by
    change CmAt (flat m) ω (fun y => jac (flat m) (flat m) id y * 1) x
    refine (cmAt_const (y := (1 : Mat m m))).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact (Matrix.mul_one _).trans jac_id
  chart_co x := by
    change CmAt (flat m) ω (fun y => 1 * jac (flat m) (flat m) id y) x
    refine (cmAt_const (y := (1 : Mat m m))).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact (Matrix.one_mul _).trans jac_id

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CdAt.co_mat {P : V m → N} {x : V m}
    (hP : CdAt (flat m) N k P x) (H : IsDFrame N fr' co') (hr : r + 1 ≤ k) :
    CmAt (flat m) r (fun y => co' (P y) * jac (flat m) N P y) x :=
  (hP.frJac (isDFrame_flat _) H hr).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (Matrix.mul_one _).symm)

namespace IsDFrame

lemma cmAt_fr (H : IsDFrame M fr co) (he : IsChart M k e)
    (hx : x ∈ e.source) (hr : r + 1 ≤ k) :
    CmAt M r (fun y => jac M (flat m) e y * fr y) x :=
  (he.cdAt hx).fr_mat H hr

lemma cmAt_co (H : IsDFrame M fr co) (he : IsChart M k e)
    (hx : x ∈ e.source) (hr : r + 1 ≤ k) :
    CmAt M r (fun y => co y * jac (flat m) M e.symm (e y)) x := by
  have ha := (he.symm_cdAt (e.map_source hx)).co_mat H hr
  apply (ha.comp x ((he.cdAt hx).of_le
    ((self_le_add_right ..).trans hr))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

end IsDFrame

/-! ### Commutator / bracket -/

/-- Bracket of two columns, in preferred coordinates. -/
def frBracket (M : Mfd m) (fr : M → Mat m p) (i j : Fin p) (x : M) : V m :=
  frD M fr i (frD M fr j (M.chart x)) x - frD M fr j (frD M fr i (M.chart x)) x

open ADS.Extensions

namespace IsDFrame

lemma frD2_postcomp {g : E → F} (H : IsDFrame M fr co) (hf : CmAt M 2 f x)
    (hg : ContDiffAt ℝ 2 g (f x)) (i j : Fin p) :
    frD M fr i (frD M fr j (fun y => g (f y))) x =
    fderiv ℝ (fderiv ℝ g) (f x) (frD M fr i f x) (frD M fr j f x) +
    fderiv ℝ g (f x) (frD M fr i (frD M fr j f) x) := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hf1 := hf.of_le h12
  have hg' : ContDiffAt ℝ 1 (fderiv ℝ g) (f x) := hg.fderiv_right le_rfl
  have he : frD M fr j (fun y => g (f y)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g (f y) (frD M fr j f y) := by
    filter_upwards [hf1.eventually H.reg (by simp),
      hf.continuousAt.eventually ((hg.of_le h12).eventually (by simp))]
      with y hy hy'
    exact frD_postcomp _ hy (hy'.differentiableAt (by simp)) j
  rw [frD_congr fr i he]
  have ha : CmAt M 1 (fun y => fderiv ℝ g (f y)) x := hf1.postcomp hg'
  rw [frD_clm_apply fr ha (hf.frD H _ le_rfl),
    frD_postcomp _ hf1 (hg'.differentiableAt (by simp))]

lemma commutator_postcomp {g : E → F} (H : IsDFrame M fr co) (hf : CmAt M 2 f x)
    (hg : ContDiffAt ℝ 2 g (f x)) (i j : Fin p) :
    frD M fr i (frD M fr j (fun y => g (f y))) x -
      frD M fr j (frD M fr i (fun y => g (f y))) x =
    fderiv ℝ g (f x) (frD M fr i (frD M fr j f) x - frD M fr j (frD M fr i f) x) := by
  rw [H.frD2_postcomp hf hg, H.frD2_postcomp hf hg,
    (hg.isSymmSndFDerivAt (by simp)).eq, add_sub_add_left_eq_sub, map_sub]

lemma commutator (H : IsDFrame M fr co) (hf : CmAt M 2 f x) (i j : Fin p) :
    frD M fr i (frD M fr j f) x - frD M fr j (frD M fr i f) x =
    mderiv M f x (frBracket M fr i j x) := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  have he : CmAt M 2 e x := ((H.reg.isChart x).cdAt hx).cmAt
  have heq : f =ᶠ[𝓝 x] fun y => (f ∘ e.symm) (e y) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact congrArg f (e.left_inv hy).symm
  rw [frD_congr fr i (heq.frD fr j), frD_congr fr j (heq.frD fr i),
    H.commutator_postcomp he (hf.chart_at hx), mderiv]
  rfl

lemma commutator_of_bracket (H : IsDFrame M fr co) (hf : CmAt M 2 f x)
    {i j : Fin p} {b : V p} (hb : frBracket M fr i j x = fr x *ᵥ b) :
    frD M fr i (frD M fr j f) x - frD M fr j (frD M fr i f) x =
    ∑ l, b l • frD M fr l f x := by
  rw [H.commutator hf, hb, mderiv_mulVec_fr]

lemma bracket_test (H : IsDFrame M fr co) (hf : CmAt M 2 f x)
    (hi : Function.Injective (mderiv M f x)) {i j : Fin p} {b : V p}
    (hb : frD M fr i (frD M fr j f) x - frD M fr j (frD M fr i f) x =
      ∑ l, b l • frD M fr l f x) :
    frBracket M fr i j x = fr x *ᵥ b := by
  apply hi
  rw [← H.commutator hf, hb, mderiv_mulVec_fr]

end IsDFrame

/-! ### Construction -/

namespace IsDFrame

lemma modify (H : IsDFrame M fr co) {A : M → Mat p q} {B : M → Mat q p}
    (hA : Cm M ω A) (hB : Cm M ω B)
    (hi : ∀ x, (fr x * A x) * (B x * co x) = 1) :
    IsDFrame M (fun x => fr x * A x) (fun x => B x * co x) where
  regular := H.regular
  fr_co := hi
  chart_fr x := ((H.chart_fr x).matrix_mul (hA x)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (Matrix.mul_assoc ..).symm)
  chart_co x := ((hB x).matrix_mul (H.chart_co x)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => Matrix.mul_assoc ..)

/-- An embedding and retraction give a frame, using the ambient
tangent space to generate the tangent space. -/
lemma retract {P : M → V n} {r : V n → M} (hM : Reg M ω)
    (hP : Cd M (flat n) ω P) (hr : ∀ x, CdAt (flat n) M ω r (P x))
    (hi : Function.LeftInverse r P) :
    IsDFrame M (fun x => jac (flat n) M r (P x)) (jac M (flat n) P) where
  regular := hM
  fr_co x := jac_left_inv ((hP x).of_le le_top) ((hr x).of_le le_top) (Eventually.of_forall hi)
  chart_fr x := by
    let e := M.chart x
    have he : IsChart M ω e := hM.isChart _
    have hx : x ∈ e.source := M.mem _
    have hd := ((he.cdAt (show r (P x) ∈ _ by rwa [hi x])).comp _ (hr x)).fr_mat
      (isDFrame_flat _) (show ω + 1 ≤ ω from le_top)
    apply (hd.comp x (hP x)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    have hy' : r (P y) ∈ e.source := by rwa [hi y]
    simp only [Function.comp_apply, Matrix.mul_one]
    rw [jac_comp _ ((he.cdAt hy').of_le le_top) ((hr y).of_le le_top), hi y]
  chart_co x := by
    let e := M.chart x
    have he : IsChart M ω e := hM.isChart _
    have hx : x ∈ e.source := M.mem _
    have hd := ((hP _).comp _ (he.symm_cdAt (e.map_source hx))).fr_mat
      (isDFrame_flat _) (show ω + 1 ≤ ω from le_top)
    apply (hd.comp _ (he.cdAt hx)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, Matrix.mul_one]
    rw [jac_comp _ ((hP _).of_le le_top) ((he.symm_cdAt (e.map_source hy)).of_le le_top),
      e.left_inv hy]

/-- In the nonredundant case it suffices to check smoothness of
the frame on chart coordinate functions. -/
lemma of_square {fr co : M → Mat m m} (hM : Reg M ω)
    (hi : ∀ x, fr x * co x = 1)
    (hs : ∀ x i, CmAt M ω (frD M fr i (M.chart x)) x) :
    IsDFrame M fr co := by
  have hf (x : M) : CmAt M ω (fun y => jac M (flat m) (M.chart x) y * fr y) x := by
    apply cmAt_matrix.mpr
    intro i j
    apply ((hs x j).apply i).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => congrFun (jac_mulVec_flat ((fr y).col j)) i
  refine ⟨hM, hi, hf, fun x => ?_⟩
  let e := M.chart x
  have hx : x ∈ e.source := M.mem _
  have he : IsChart M 1 e := (hM.isChart x).of_le le_top
  let A := fun y => jac M (flat m) e y * fr y
  let B := fun y => co y * jac (flat m) M e.symm (e y)
  have heq {y} (hy : y ∈ e.source) : B y * A y = 1 := by
    unfold A B
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jac (flat m) M e.symm _),
      he.jac_left_inv hy, Matrix.one_mul]
    exact mul_eq_one_comm.mp (hi y)
  have hd : ContDiffAt ℝ ω (fun a => a⁻¹) (A x) :=
    contDiffAt_id.matrix_inv (det_ne_zero_of_left_inverse (heq hx))
  apply ((hf x).postcomp hd).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact (inv_eq_left_inv (heq hy)).symm

end IsDFrame

lemma isDFrame_sph (n : ℕ) : IsDFrame (sph n) sph.coframe sph.frame :=
  IsDFrame.retract (sph.reg n ω) (sph.cd_incl ω)
    (fun x => sph.cdAt_toSph (sph.incl_ne_zero x)) sph.toSph_incl

/-! ### Iteration -/

section
variable (fr)

lemma frDs_nil (f : M → E) : frDs M fr [] f = f := rfl
lemma frDs_cons (i : Fin p) (is : List (Fin p)) (f : M → E) :
    frDs M fr (i :: is) f = frD M fr i (frDs M fr is f) := rfl
lemma frDs_singleton (i : Fin p) (f : M → E) :
    frDs M fr [i] f = frD M fr i f := rfl
lemma frDs_append (is js : List (Fin p)) (f : M → E) :
    frDs M fr (is ++ js) f = frDs M fr is (frDs M fr js f) :=
  List.foldr_append
lemma frDs_snoc (is : List (Fin p)) (i : Fin p) (f : M → E) :
    frDs M fr (is ++ [i]) f = frDs M fr is (frD M fr i f) :=
  frDs_append ..

lemma Extensions.Filter.EventuallyEq.frDs (he : f =ᶠ[𝓝 x] f') (is : List (Fin p)) :
    frDs M fr is f =ᶠ[𝓝 x] frDs M fr is f' := by
  induction is with
  | nil => exact he
  | cons i _ ih => exact ih.frD fr i

lemma frDs_congr (is : List (Fin p)) (he : f =ᶠ[𝓝 x] f') :
    frDs M fr is f x = frDs M fr is f' x :=
  (he.frDs fr is).eq_of_nhds

lemma frDs_zero (is : List (Fin p)) : frDs M fr is (0 : M → E) = 0 := by
  induction is with
  | nil => rfl
  | cons _ _ ih => rw [frDs_cons, ih, frD_zero]

lemma frDs_const {is : List (Fin p)} (hne : is ≠ []) (c : E) :
    frDs M fr is (fun _ => c) = 0 := by
  induction is using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton _ i =>
    have he : frD M fr i (fun _ => c) = 0 := funext (frD_const _ _ _)
    rw [frDs_snoc, he, frDs_zero]

end

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.frDs (hf : CmAt M k f x) (H : IsDFrame M fr co)
    (is : List (Fin p)) (hr : r + is.length ≤ k) :
    CmAt M r (frDs M fr is f) x := by
  induction is generalizing r with
  | nil => exact hf.of_le (by simpa using hr)
  | cons i is ih =>
    have hs : r + 1 + is.length ≤ k := by
      rwa [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc] at hr
    exact (ih hs).frD H i le_rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.frDs (hf : Cm M k f) (H : IsDFrame M fr co)
    (is : List (Fin p)) (hr : r + is.length ≤ k) :
    Cm M r (frDs M fr is f) :=
  fun x => (hf x).frDs H is hr

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.frDs_infty (hf : CmAt M ∞ f x) (H : IsDFrame M fr co)
    (is : List (Fin p)) : CmAt M ∞ (frDs M fr is f) x :=
  hf.frDs H is (by rw [← WithTop.coe_natCast, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.frDs_infty (hf : Cm M ∞ f) (H : IsDFrame M fr co)
    (is : List (Fin p)) : Cm M ∞ (frDs M fr is f) :=
  fun x => (hf x).frDs_infty H is

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.order (hf : CmAt M ∞ f x) (n : ℕ) : CmAt M n f x :=
  cmAt_infty.mp hf n
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.order (hf : Cm M ∞ f) (n : ℕ) : Cm M n f :=
  cm_infty.mp hf n

namespace IsDFrame
variable (H : IsDFrame M fr co)
include H

private lemma frDsl_aux (is : List (Fin p)) (i : Fin p)
    (hf : CmAt M (is ++ [i]).length f x) :
    CmAt M is.length (frD M fr i f) x ∧ ∀ᶠ y in 𝓝 x, CmAt M 1 f y := by
  have hr : (is.length : ℕ∞ω) + 1 ≤ (is ++ [i]).length := by simp
  exact ⟨hf.frD H i hr, (hf.of_le ((self_le_add_left ..).trans hr)).eventually H.reg (by simp)⟩

lemma frDs_clm (is : List (Fin p)) (hf : CmAt M is.length f x) (L : E →L[ℝ] F) :
    frDs M fr is (fun x => L (f x)) x = L (frDs M fr is f x) := by
  induction is using List.reverseRecOn generalizing f with
  | nil => rfl
  | append_singleton is i ih =>
    obtain ⟨hf', he⟩ := H.frDsl_aux is i hf
    rw [frDs_snoc, frDs_snoc, ← ih hf']
    exact frDs_congr _ _ (he.mono (fun _ hy => frD_clm fr hy L i))

lemma frDs_prodMk (is : List (Fin p)) (hf : CmAt M is.length f x)
    (hg : CmAt M is.length g x) :
    frDs M fr is (fun x => (f x, g x)) x = (frDs M fr is f x, frDs M fr is g x) := by
  have hfg := hf.prodMk hg
  exact Prod.ext
    (H.frDs_clm is hfg (ContinuousLinearMap.fst ..)).symm
    (H.frDs_clm is hfg (ContinuousLinearMap.snd ..)).symm

lemma frDs_neg (is : List (Fin p)) (hf : CmAt M is.length f x) :
    frDs M fr is (fun x => -f x) x = -frDs M fr is f x :=
  H.frDs_clm is hf (-ContinuousLinearMap.id ℝ E)

lemma frDs_add (is : List (Fin p)) (hf : CmAt M is.length f x)
    (hf' : CmAt M is.length f' x) :
    frDs M fr is (fun x => f x + f' x) x = frDs M fr is f x + frDs M fr is f' x := by
  have ha := H.frDs_clm is (hf.prodMk hf')
    (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
  rw [H.frDs_prodMk is hf hf'] at ha
  exact ha

lemma frDs_sub (is : List (Fin p)) (hf : CmAt M is.length f x)
    (hf' : CmAt M is.length f' x) :
    frDs M fr is (fun x => f x - f' x) x = frDs M fr is f x - frDs M fr is f' x := by
  simp only [sub_eq_add_neg, H.frDs_add is hf hf'.neg, H.frDs_neg is hf']

lemma frDs_const_smul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E] (is : List (Fin p))
    (hf : CmAt M is.length f x) (c : R) :
    frDs M fr is (fun x => c • f x) x = c • frDs M fr is f x :=
  H.frDs_clm is hf (ContinuousLinearMap.lsmul ℝ R c)

variable {ι : Type*}

lemma frDs_sum {F : ι → M → E} {I : Finset ι} (is : List (Fin p))
    (hf : ∀ j ∈ I, CmAt M is.length (F j) x) :
    frDs M fr is (fun x => ∑ j ∈ I, F j x) x = ∑ j ∈ I, frDs M fr is (F j) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (frDs_zero ..) x
  | @insert j I hj ih =>
    have hj' := hf j (Finset.mem_insert_self ..)
    have hf' : ∀ a ∈ I, CmAt M is.length (F a) x :=
      fun _ ha => hf _ (Finset.mem_insert_of_mem ha)
    simp only [Finset.sum_insert hj]
    rw [H.frDs_add is hj' (CmAt.sum hf'), ih hf']

lemma frDs_apply [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] {f : M → ∀ i, G i} (is : List (Fin p))
    (hf : CmAt M is.length f x) (j : ι) :
    frDs M fr is (fun x => f x j) x = frDs M fr is f x j :=
  H.frDs_clm is hf (ContinuousLinearMap.proj j)

end IsDFrame

/-! ### Leibniz formula -/

section Split
variable {ι : Type*}

/-- All partitions of a word into two subwords, with multiplicities. -/
def frSplits (is : List ι) : List (List ι × List ι) :=
  is.foldl (fun l i =>
    l.map (fun s => (s.1 ++ [i], s.2)) ++ l.map (fun s => (s.1, s.2 ++ [i])))
    [([], [])]

lemma frSplits_nil : frSplits ([] : List ι) = [([], [])] := rfl

lemma frSplits_snoc (is : List ι) (i : ι) :
    frSplits (is ++ [i]) =
      (frSplits is).map (fun s => (s.1 ++ [i], s.2)) ++
      (frSplits is).map (fun s => (s.1, s.2 ++ [i])) := by
  rw [frSplits, List.foldl_append]
  rfl

lemma length_frSplits (is : List ι) : (frSplits is).length = 2 ^ is.length := by
  induction is using List.reverseRecOn with
  | nil => rfl
  | append_singleton _ _ ih => simp [frSplits_snoc, ih, pow_succ, mul_two]

lemma frSplits_spec {is : List ι} {s : List ι × List ι} (hs : s ∈ frSplits is) :
    s.1.Sublist is ∧ s.2.Sublist is ∧ s.1.length + s.2.length = is.length := by
  induction is using List.reverseRecOn generalizing s with
  | nil =>
    simp only [frSplits_nil, List.mem_singleton] at hs
    subst s; simp
  | append_singleton is i ih =>
    rw [frSplits_snoc, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨s, hm, rfl⟩ := List.mem_map.mp hs
      obtain ⟨h, h', he⟩ := ih hm
      refine ⟨h.append_right _, h'.trans (List.sublist_append_left ..), ?_⟩
      simp only [List.length_append]
      omega
    · obtain ⟨s, hm, rfl⟩ := List.mem_map.mp hs
      obtain ⟨h, h', he⟩ := ih hm
      refine ⟨h.trans (List.sublist_append_left ..), h'.append_right _, ?_⟩
      simp only [List.length_append]
      omega

/-- Index of a split of the word into two subwords. -/
abbrev FrSplit (is : List ι) := Fin (frSplits is).length

namespace FrSplit
variable {is : List ι}

def left (s : FrSplit is) := ((frSplits is).get s).1
def right (s : FrSplit is) := ((frSplits is).get s).2

lemma card (is : List ι) : Fintype.card (FrSplit is) = 2 ^ is.length :=
  Fintype.card_fin _ |>.trans (length_frSplits is)

lemma left_sub (s : FrSplit is) : s.left.Sublist is :=
  (frSplits_spec ((frSplits is).get_mem s)).1

lemma right_sub (s : FrSplit is) : s.right.Sublist is :=
  (frSplits_spec ((frSplits is).get_mem s)).2.1

lemma length_add (s : FrSplit is) : s.left.length + s.right.length = is.length :=
  (frSplits_spec ((frSplits is).get_mem s)).2.2

variable {G : Type*} [AddCommMonoid G]

lemma sum_eq (is : List ι) (P : List ι → List ι → G) :
    ∑ s : FrSplit is, P s.left s.right =
    ((frSplits is).map (fun s => P s.1 s.2)).sum := by
  conv_rhs => rw [← List.ofFn_get (frSplits is), List.map_ofFn, List.sum_ofFn]
  rfl

lemma sum_nil (P : List ι → List ι → G) :
    ∑ s : FrSplit ([] : List ι), P s.left s.right = P [] [] := by
  rw [sum_eq, frSplits_nil]
  simp

lemma sum_snoc (is : List ι) (i : ι) (P : List ι → List ι → G) :
    ∑ s : FrSplit (is ++ [i]), P s.left s.right =
      ∑ s : FrSplit is, P (s.left ++ [i]) s.right +
      ∑ s : FrSplit is, P s.left (s.right ++ [i]) := by
  rw [sum_eq, frSplits_snoc, List.map_append, List.map_map, List.map_map, List.sum_append,
    sum_eq is (fun l r => P (l ++ [i]) r), sum_eq is (fun l r => P l (r ++ [i]))]
  rfl

/-- Sum over the splits except all-right. -/
lemma sum_peel_right (is : List ι) (P : List ι → List ι → G) :
    ∑ s : FrSplit is, P s.left s.right =
      P [] is + ∑ s : FrSplit is, if s.left.isEmpty then 0 else P s.left s.right := by
  induction is using List.reverseRecOn generalizing P with
  | nil =>
    rw [sum_nil P, sum_nil (fun l r => if l.isEmpty then 0 else P l r)]
    simp
  | append_singleton is i ih =>
    rw [sum_snoc is i P, sum_snoc is i (fun l r => if l.isEmpty then 0 else P l r),
      ih (fun l r => P l (r ++ [i]))]
    have h (l : List ι) : (l ++ [i]).isEmpty = false := by cases l <;> rfl
    simp only [h, Bool.false_eq_true,
      ↓reduceIte]
    exact add_left_comm ..

lemma sum_peel_left (is : List ι) (P : List ι → List ι → G) :
    ∑ s : FrSplit is, P s.left s.right =
      P is [] + ∑ s : FrSplit is, if s.right.isEmpty then 0 else P s.left s.right := by
  induction is using List.reverseRecOn generalizing P with
  | nil =>
    rw [sum_nil P, sum_nil (fun l r => if r.isEmpty then 0 else P l r)]
    simp
  | append_singleton is i ih =>
    rw [sum_snoc is i P, sum_snoc is i (fun l r => if r.isEmpty then 0 else P l r),
      ih (fun l r => P (l ++ [i]) r)]
    have h (l : List ι) : (l ++ [i]).isEmpty = false := by cases l <;> rfl
    simp only [h, Bool.false_eq_true,
      ↓reduceIte]
    exact add_assoc ..

end FrSplit
end Split

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.bilin (hf : CmAt M k f x) (hg : CmAt M k g x)
    (B : E →L[ℝ] F →L[ℝ] G) :
    CmAt M k (fun x => B (f x) (g x)) x :=
  (hf.postcomp B.contDiff.contDiffAt).clm_apply hg

lemma frD_bilin (hf : CmAt M 1 f x) (hg : CmAt M 1 g x)
    (B : E →L[ℝ] F →L[ℝ] G) (i : Fin p) :
    frD M fr i (fun x => B (f x) (g x)) x =
      B (frD M fr i f x) (g x) + B (f x) (frD M fr i g x) := by
  have ha : CmAt M 1 (fun x => B (f x)) x := hf.postcomp B.contDiff.contDiffAt
  rw [frD_clm_apply _ ha hg, frD_clm _ hf]

namespace IsDFrame
variable (H : IsDFrame M fr co)
include H

lemma frDs_bilin (is : List (Fin p)) (hf : CmAt M is.length f x)
    (hg : CmAt M is.length g x) (B : E →L[ℝ] F →L[ℝ] G) :
    frDs M fr is (fun x => B (f x) (g x)) x =
    ∑ s : FrSplit is, B (frDs M fr s.left f x) (frDs M fr s.right g x) := by
  induction is using List.reverseRecOn generalizing f g with
  | nil =>
    exact (FrSplit.sum_nil (fun l r => B (frDs M fr l f x) (frDs M fr r g x))).symm
  | append_singleton is i ih =>
    obtain ⟨hf', he⟩ := H.frDsl_aux is i hf
    obtain ⟨hg', he'⟩ := H.frDsl_aux is i hg
    have h : (is.length : ℕ∞ω) ≤ (is ++ [i]).length := by
      simp only [List.length_append, Nat.cast_add]
      exact self_le_add_right ..
    have hf₀ := hf.of_le h
    have hg₀ := hg.of_le h
    rw [FrSplit.sum_snoc is i (fun l r => B (frDs M fr l f x) (frDs M fr r g x))]
    simp only [frDs_snoc]
    rw [← ih hf' hg₀, ← ih hf₀ hg', ← H.frDs_add is (hf'.bilin hg₀ B) (hf₀.bilin hg' B)]
    apply frDs_congr
    filter_upwards [he, he'] with y hy hy'
    exact frD_bilin hy hy' B i

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : M → R}

lemma frDs_mul (is : List (Fin p)) (ha : CmAt M is.length a x)
    (hb : CmAt M is.length b x) :
    frDs M fr is (fun x => a x * b x) x =
    ∑ s : FrSplit is, frDs M fr s.left a x * frDs M fr s.right b x :=
  H.frDs_bilin is ha hb (ContinuousLinearMap.mul ℝ R)

lemma frDs_smul [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    (is : List (Fin p)) (ha : CmAt M is.length a x) (hf : CmAt M is.length f x) :
    frDs M fr is (fun x => a x • f x) x =
    ∑ s : FrSplit is, frDs M fr s.left a x • frDs M fr s.right f x :=
  H.frDs_bilin is ha hf (ContinuousLinearMap.lsmul ℝ R)

end IsDFrame

/-! ### Smoothness criterion -/

/-- Assemble directional values into a linear map. -/
def frAssemble (A : Mat p m) (w : Fin p → E) : V m →L[ℝ] E :=
  (∑ i, (ContinuousLinearMap.proj i : V p →L[ℝ] ℝ).smulRight (w i)).comp (matCL p m A)

lemma frAssemble_apply (A : Mat p m) (w : Fin p → E) (v : V m) :
    frAssemble A w v = ∑ i, (A *ᵥ v) i • w i := by
  rw [frAssemble, ContinuousLinearMap.comp_apply, _root_.sum_apply]
  rfl

lemma frAssemble_comp (A : Mat p m) (w : Fin p → E) (B : Mat m n) :
    (frAssemble A w).comp (matCL m n B) = frAssemble (A * B) w := by
  rw [frAssemble, frAssemble, matCL_mul]
  rfl

lemma contDiff_frAssemble :
    ContDiff ℝ k (fun x : Mat p m × (Fin p → E) => frAssemble x.1 x.2) := by
  unfold frAssemble
  apply ContDiff.clm_comp _ ((matCL p m).contDiff.comp contDiff_fst)
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smulRight ((contDiff_apply ℝ _ i).comp contDiff_snd)

lemma IsDFrame.assemble (H : IsDFrame M fr co) :
    frAssemble (co x) (fun i => frD M fr i f x) = mderiv M f x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [frAssemble_apply]
  exact (H.expand v).symm

lemma hasMDerivWithinAt_assemble_chart {A : Mat p m} {w : Fin p → E}
    (he : IsChart M 1 e) {z : V m} (hz : z ∈ e.target) :
    HasMDerivWithinAt M f (frAssemble A w) s (e.symm z) ↔
      HasFDerivWithinAt (f ∘ e.symm)
        (frAssemble (A * jac (flat m) M e.symm z) w)
        (e.symm ⁻¹' s) z := by
  rw [hasMDerivWithinAt_iff he (e.map_target hz), frAssemble_comp, e.right_inv hz]

lemma hasMDerivAt_assemble_chart {A : Mat p m} {w : Fin p → E}
    (he : IsChart M 1 e) {z : V m} (hz : z ∈ e.target) :
    HasMDerivAt M f (frAssemble A w) (e.symm z) ↔
      HasFDerivAt (f ∘ e.symm) (frAssemble (A * jac (flat m) M e.symm z) w) z :=
  (hasMDerivWithinAt_assemble_chart he hz).trans hasFDerivWithinAt_univ

namespace IsDFrame
variable {l : ℕ} {W : Fin p → M → E}

lemma cmWithinAt_succ (H : IsDFrame M fr co) (hx : x ∈ s)
    (hf : ∀ᶠ y in 𝓝[s] x,
      HasMDerivWithinAt M f (frAssemble (co y) (fun i => W i y)) s y)
    (hW : ∀ i, CmWithinAt M l (W i) s x) :
    CmWithinAt M (l+1) f s x := by
  let e := M.chart x
  have hx' : x ∈ e.source := M.mem _
  have he : IsChart M 1 e := H.reg.isChart x
  let z := e x
  have hz : z ∈ e.target := e.map_source hx'
  let S := e.symm ⁻¹' s
  have hz' : z ∈ S := show e.symm (e x) ∈ s by rwa [e.left_inv hx']
  let A := fun y => co (e.symm y) * jac (flat m) M e.symm y
  let D := fun y => frAssemble (A y) (fun i => W i (e.symm y))
  have hd : ∀ᶠ y in 𝓝[S] z, HasFDerivWithinAt (f ∘ e.symm) (D y) S y := by
    filter_upwards [(e.tendsto_symm_nhdsWithin s hx').eventually hf,
      mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hz)] with y hy hy'
    exact (hasMDerivWithinAt_assemble_chart he hy').mp hy
  have hA : ContDiffAt ℝ l A z :=
    cmAt_flat_iff.mp <| ((H.regular.isChart x).symm_cdAt hz).co_mat H le_top
  have hD : ContDiffWithinAt ℝ l D S z := by
    refine contDiff_frAssemble.contDiffAt.comp_contDiffWithinAt _
      (hA.contDiffWithinAt.prodMk ?_)
    exact contDiffWithinAt_pi.mpr (fun i => (hW i).chart hx')
  apply (cmWithinAt_iff (H.reg.isChart x) hx').mpr
  change ContDiffWithinAt ℝ (l+1) (f ∘ e.symm) S z
  rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp), insert_eq_of_mem hz']
  exact ⟨_, inter_mem self_mem_nhdsWithin hd, by simp, D,
    fun _ hy => hy.2.mono inter_subset_left, hD.mono inter_subset_left⟩

lemma cmAt_succ_of_assemble (H : IsDFrame M fr co)
    (hf : ∀ᶠ y in 𝓝 x, HasMDerivAt M f (frAssemble (co y) (fun i => W i y)) y)
    (hW : ∀ i, CmAt M l (W i) x) :
    CmAt M (l+1) f x :=
  H.cmWithinAt_succ (mem_univ _) (by rw [nhdsWithin_univ]; exact hf) hW

lemma cmAt_succ_iff (H : IsDFrame M fr co) :
    CmAt M (l+1) f x ↔
      (∀ᶠ y in 𝓝 x, HasMDerivAt M f (mderiv M f y) y) ∧
      ∀ i, CmAt M l (frD M fr i f) x := by
  refine ⟨fun hf => ⟨?_, fun i => hf.frD H i le_rfl⟩, fun ⟨hf, hd⟩ => ?_⟩
  · exact ((hf.of_le (self_le_add_left ..)).eventually H.reg (by simp)).mono
      (fun _ hy => hy.hasMDerivAt le_rfl)
  · refine H.cmAt_succ_of_assemble ?_ hd
    filter_upwards [hf] with y hy
    rwa [H.assemble]

lemma cmAt_succ (H : IsDFrame M fr co) (hf : CmAt M 1 f x)
    (hd : ∀ i, CmAt M l (frD M fr i f) x) :
    CmAt M (l+1) f x :=
  H.cmAt_succ_iff.mpr ⟨(hf.eventually H.reg (by simp)).mono
    (fun _ hy => hy.hasMDerivAt le_rfl), hd⟩

lemma cmAt_infty_iff (H : IsDFrame M fr co) :
    CmAt M ∞ f x ↔ ∀ is, CmAt M 1 (frDs M fr is f) x := by
  refine ⟨fun hf is => (hf.frDs_infty H is).one, fun hf => cmAt_infty.mpr ?_⟩
  intro l
  induction l generalizing f with
  | zero => exact (hf []).of_le (by simp)
  | succ l ih =>
    rw [Nat.cast_succ]
    apply H.cmAt_succ (hf [])
    intro i
    apply ih
    intro is
    rw [← frDs_snoc]
    exact hf _

lemma cmOn_succ_of_assemble (H : IsDFrame M fr co)
    (hf : ∀ x ∈ s, HasMDerivWithinAt M f (frAssemble (co x) (fun i => W i x)) s x)
    (hW : ∀ i, CmOn M l (W i) s) :
    CmOn M (l+1) f s :=
  fun _ hx => H.cmWithinAt_succ hx (mem_of_superset self_mem_nhdsWithin hf)
    (fun i => hW i _ hx)

/-- A formal tower of continuous derivative extensions suffices. -/
lemma cmOn_of_tower (H : IsDFrame M fr co) {g : List (Fin p) → M → E}
    (hd : ∀ is x, x ∈ s → HasMDerivWithinAt M (g is)
      (frAssemble (co x) (fun i => g (i :: is) x)) s x) :
    CmOn M ∞ (g []) s := by
  suffices ∀ l : ℕ, ∀ is, CmOn M l (g is) s from cmOn_infty.mpr (fun l => this l _)
  intro l
  induction l with
  | zero =>
    intro is
    rw [Nat.cast_zero, cmOn_zero]
    exact fun _ hx => (hd is _ hx).continuousWithinAt
  | succ l ih =>
    intro is
    rw [Nat.cast_succ]
    exact H.cmOn_succ_of_assemble (W := fun i => g (i :: is)) (hd is) (fun _ => ih _)

end IsDFrame

/-! ### Covariance -/

lemma frD_comp_of_mat (hh : CmAt N 1 h (P x)) (hP : CdAt M N 1 P x)
    {A : Mat q p} (hA : jac M N P x * fr x = fr' (P x) * A) (i : Fin p) :
    frD M fr i (fun x => h (P x)) x =
    ∑ j, A j i • frD N fr' j h (P x) :=
  frD_comp_of_mulVec (v := A.col i) hh hP (by rw [mulVec_col, hA, mulVec_col])

lemma frD_comp_of_exact {fr' : N → Mat n p} (hh : CmAt N 1 h (P x))
    (hP : CdAt M N 1 P x) (he : jac M N P x * fr x = fr' (P x)) (i : Fin p) :
    frD M fr i (fun x => h (P x)) x = frD N fr' i h (P x) :=
  frD_comp_of_col hh hP (by rw [mulVec_col, he])

lemma IsDFrame.frDs_comp_of_cols (H : IsDFrame N fr' co') (σ : Fin p → Fin q)
    (hP : Cd M N 1 P)
    (he : ∀ y i, jac M N P y *ᵥ (fr y).col i = (fr' (P y)).col (σ i))
    (is : List (Fin p)) (hh : CmAt N is.length h (P x)) :
    frDs M fr is (fun x => h (P x)) x = frDs N fr' (is.map σ) h (P x) := by
  induction is using List.reverseRecOn generalizing h with
  | nil => rfl
  | append_singleton is i ih =>
    have hr : (is.length : ℕ∞ω) + 1 ≤ (is ++ [i]).length := by simp
    have hw := (hh.of_le ((self_le_add_left ..).trans hr)).eventually H.reg (by simp)
    rw [List.map_append, List.map_singleton, frDs_snoc, frDs_snoc,
      ← ih (hh.frD H (σ i) hr)]
    apply frDs_congr
    filter_upwards [(hP x).continuousAt.eventually hw] with y hy
    exact frD_comp_of_col hy (hP y) (he y i)

lemma IsDFrame.frDs_comp_of_exact {fr' : N → Mat n p} {co' : N → Mat p n}
    (H : IsDFrame N fr' co') (hP : Cd M N 1 P)
    (he : ∀ y, jac M N P y * fr y = fr' (P y))
    (is : List (Fin p)) (hh : CmAt N is.length h (P x)) :
    frDs M fr is (fun x => h (P x)) x = frDs N fr' is h (P x) := by
  rw [H.frDs_comp_of_cols id hP (fun _ _ => by rw [mulVec_col, he]; rfl) is hh, List.map_id]

end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
