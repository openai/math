module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Jet.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Realizing jets

`HasJet n f x J` states that `f` is `C^n` at `x` and the symbolic jet `J` records
its partial derivatives through order `n`. The analogous predicates for vectors
and matrices are componentwise. We have calculation rules for building such
representations. This lets symbolic properties transfer to the actual functions.

In particular we have canonical choices like `jetAt f x`; the fact that they do
satisfy `HasJet` (given `C^n`) is a separate step, relying on symmetry of iterated
partials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Jet

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter
open scoped Topology Matrix Ring _root_.ContDiff

variable {ι κ r s t : Type*}
variable [Fintype ι] [DecidableEq ι]

/-- A canonical jet choice (meaningful up to available regularity). -/
def jetAt (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : Jet ι :=
  ⟨fun m => pds m.toList f x⟩

/-- Vector of jets. -/
def jetsAt (v : (ι → ℝ) → r → ℝ) (x : ι → ℝ) : r → Jet ι :=
  fun a => jetAt (fun y => v y a) x

/-- Matrix of jets. -/
def jetMatrixAt (A : (ι → ℝ) → Matrix r s ℝ) (x : ι → ℝ) : Matrix r s (Jet ι) :=
  Matrix.of fun a b => jetAt (fun y => A y a b) x

/-- `f` is `C^n` at `x` with specified derivatives through order `n`. -/
structure HasJet (n : ℕ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (F : Jet ι) : Prop where
  contDiffAt : ContDiffAt ℝ n f x
  pds_eq (l : List ι) (hl : l.length ≤ n) : pds l f x = F.coeff l

/-- Componentwise `HasJet`. -/
def HasJets (n : ℕ) (v : (ι → ℝ) → r → ℝ) (x : ι → ℝ) (V : r → Jet ι) : Prop :=
  ∀ a, HasJet n (fun y => v y a) x (V a)

/-- Componentwise `HasJet`. -/
def HasJetMatrix (n : ℕ) (a : (ι → ℝ) → Matrix r s ℝ) (x : ι → ℝ)
    (A : Matrix r s (Jet ι)) : Prop :=
  ∀ i j, HasJet n (fun y => a y i j) x (A i j)

variable {m n : ℕ} {x : ι → ℝ} {f g : (ι → ℝ) → ℝ} {F G : Jet ι}

/-! ## Basic properties -/

omit [Fintype ι] in
@[simp] theorem value_jetAt : value (jetAt f x) = f x := by
  rw [← coeff_empty]
  simp [jetAt]

omit [Fintype ι] in
theorem jetAt_congr (h : f =ᶠ[𝓝 x] g) : jetAt f x = jetAt g x :=
  ext fun _ => h.pds_eq

theorem HasJet.congr (hf : HasJet n f x F) (h : g =ᶠ[𝓝 x] f) : HasJet n g x F :=
  ⟨hf.contDiffAt.congr_of_eventuallyEq h,
   fun l hl => h.pds_eq.trans (hf.pds_eq l hl)⟩

theorem HasJet.value (hf : HasJet n f x F) : f x = Jet.value F :=
  hf.pds_eq [] (Nat.zero_le n)

theorem HasJet.mono (hf : HasJet n f x F) (hm : m ≤ n) : HasJet m f x F :=
  ⟨hf.contDiffAt.of_le (by exact_mod_cast hm), fun l hl => hf.pds_eq l (hl.trans hm)⟩

theorem HasJet.lower (hf : HasJet (n + 1) f x F) : HasJet n f x F :=
  hf.mono (Nat.le_succ n)

theorem HasJet.eqThrough (hf : HasJet n f x F) : EqThrough n (jetAt f x) F :=
  fun m hm => (hf.pds_eq _ (by simpa using hm)).trans (by rw [Multiset.coe_toList])

theorem HasJet.unique (hf : HasJet n f x F) (hg : HasJet n f x G) : EqThrough n F G :=
  hf.eqThrough.symm.trans hg.eqThrough

theorem HasJet.of_eqThrough (hf : HasJet n f x F) (h : EqThrough n F G) : HasJet n f x G :=
  ⟨hf.contDiffAt, fun l hl => (hf.pds_eq l hl).trans (h l hl)⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_concat (l : List ι) (i : ι) :
    F.coeff (l ++ [i]) = (D i F).coeff l := by
  rw [← coeff_cons, ← Multiset.coe_add, add_comm]
  simp

theorem HasJet.pd (hf : HasJet (n + 1) f x F) (i : ι) : HasJet n (pd i f) x (D i F) := by
  refine ⟨hf.contDiffAt.pd i (by simp), fun l hl => ?_⟩
  rw [← coeff_concat, ← hf.pds_eq _ (by simpa using hl), pds_append]
  rfl

theorem HasJet.of_zero (hc : ContDiffAt ℝ (0 : ℕ) f x) (hv : f x = Jet.value F) :
    HasJet 0 f x F := by
  refine ⟨hc, fun l hl => ?_⟩
  have : l = [] := by simpa using hl
  subst l
  exact hv

theorem HasJet.of_succ (hc : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f x) (hv : f x = Jet.value F)
    (hd : ∀ i, HasJet n (SmoothBranching.pd i f) x (D i F)) : HasJet (n + 1) f x F := by
  refine ⟨hc, fun l hl => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact hv
  | append_singleton l i _ =>
    rw [coeff_concat, pds_append]
    exact (hd i).pds_eq _ (by simpa using hl)

omit [DecidableEq ι] in
private theorem evdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℝ) → E} (h : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

/-! ## Rules -/

theorem HasJet.const (c : ℝ) :
    HasJet n (fun _ => c) x (algebraMap ℝ _ c) := by
  induction n generalizing c with
  | zero => exact .of_zero contDiffAt_const (by simp)
  | succ n ih =>
    refine .of_succ contDiffAt_const (by simp) (fun i => ?_)
    rw [D_algebraMap, ← map_zero (algebraMap ℝ (Jet ι))]
    exact (ih 0).congr (Eventually.of_forall fun _ => pd_const c)

theorem HasJet.zero : HasJet n (fun _ => 0) x 0 := by simpa using HasJet.const 0
theorem HasJet.one : HasJet n (fun _ => 1) x 1 := by simpa using HasJet.const 1

theorem HasJet.proj (i : ι) : HasJet n (fun y => y i) x (coord x i) := by
  have hc : ContDiffAt ℝ n (fun y => y i) x := (contDiff_apply ℝ ℝ i).contDiffAt
  cases n with
  | zero => exact .of_zero hc (by simp)
  | succ n =>
    refine .of_succ hc (by simp) (fun j => ?_)
    rw [D_coord]
    split
    · subst j
      exact .congr .one (Eventually.of_forall fun y => by simp [pd_proj])
    · rename_i h
      exact .congr .zero (Eventually.of_forall fun y => by simp [pd_proj, Ne.symm h])

theorem HasJet.add (hf : HasJet n f x F) (hg : HasJet n g x G) :
    HasJet n (fun y => f y + g y) x (F + G) := by
  induction n generalizing f g F G with
  | zero => exact .of_zero (hf.contDiffAt.add hg.contDiffAt) (by rw [map_add, hf.value, hg.value])
  | succ n ih =>
    refine .of_succ (hf.contDiffAt.add hg.contDiffAt)
      (by rw [map_add, hf.value, hg.value]) (fun i => ?_)
    rw [map_add]
    apply (ih (hf.pd i) (hg.pd i)).congr
    filter_upwards [evdiff hf.contDiffAt, evdiff hg.contDiffAt] with _ hf hg
    exact pd_add hf hg

theorem HasJet.mul (hf : HasJet n f x F) (hg : HasJet n g x G) :
    HasJet n (fun y => f y * g y) x (F * G) := by
  induction n generalizing f g F G with
  | zero => exact .of_zero (hf.contDiffAt.mul hg.contDiffAt) (by rw [map_mul, hf.value, hg.value])
  | succ n ih =>
    refine .of_succ (hf.contDiffAt.mul hg.contDiffAt)
      (by rw [map_mul, hf.value, hg.value]) (fun i => ?_)
    rw [D_mul]
    apply ((ih (hf.pd i) hg.lower).add (ih hf.lower (hg.pd i))).congr
    filter_upwards [evdiff hf.contDiffAt, evdiff hg.contDiffAt] with _ hf hg
    exact pd_mul hf hg

theorem HasJet.smul (hf : HasJet n f x F) (c : ℝ) :
    HasJet n (fun y => c * f y) x (c • F) := by
  rw [Algebra.smul_def]
  exact .mul (.const c) hf

theorem HasJet.neg (hf : HasJet n f x F) : HasJet n (fun y => -f y) x (-F) := by
  simpa using hf.smul (-1)

theorem HasJet.sub (hf : HasJet n f x F) (hg : HasJet n g x G) :
    HasJet n (fun y => f y - g y) x (F - G) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HasJet.pow (hf : HasJet n f x F) (k : ℕ) :
    HasJet n (fun y => f y ^ k) x (F ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact .one
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem HasJet.sum {s : Finset r} {f : r → (ι → ℝ) → ℝ} {F : r → Jet ι}
    (h : ∀ i ∈ s, HasJet n (f i) x (F i)) :
    HasJet n (fun y => ∑ i ∈ s, f i y) x (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem HasJet.prod {s : Finset r} {f : r → (ι → ℝ) → ℝ} {F : r → Jet ι}
    (h : ∀ i ∈ s, HasJet n (f i) x (F i)) :
    HasJet n (fun y => ∏ i ∈ s, f i y) x (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact .mul (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem HasJet.inv (hf : HasJet n f x F) (h : f x ≠ 0) :
    HasJet n (fun y => (f y)⁻¹) x (F⁻¹ʳ) := by
  induction n with
  | zero => exact .of_zero (hf.contDiffAt.inv h) (by rw [value_inverse, hf.value])
  | succ n ih =>
    refine .of_succ (hf.contDiffAt.inv h) (by rw [value_inverse, hf.value]) (fun i => ?_)
    rw [D_inverse]
    have hl := ih hf.lower
    apply (hl.mul ((hf.pd i).mul hl)).neg.congr
    filter_upwards [evdiff hf.contDiffAt, hf.contDiffAt.continuousAt.eventually_ne h]
      with y hfy hy
    rw [pd_fun_comp (g := fun a : ℝ => a⁻¹) (hasDerivAt_inv hy).differentiableAt hfy,
      (hasDerivAt_inv hy).hasFDerivAt.fderiv]
    simp [pow_two, mul_left_comm]

theorem HasJet.intCast (k : ℤ) : HasJet n (fun _ => k) x k := by
  simpa only [map_intCast] using HasJet.const (n := n) (x := x) k

/-! ## Vectors -/

variable {v w : (ι → ℝ) → r → ℝ} {V W : r → Jet ι}

theorem HasJets.value (hv : HasJets n v x V) : v x = fun a => value (V a) :=
  funext fun a => (hv a).value

theorem HasJets.contDiffAt [Fintype r] (hv : HasJets n v x V) :
    ContDiffAt ℝ n v x :=
  contDiffAt_pi.mpr fun a => (hv a).contDiffAt

theorem HasJets.congr (hv : HasJets n v x V) (h : w =ᶠ[𝓝 x] v) : HasJets n w x V :=
  fun a => (hv a).congr (h.mono fun _ hy => congrFun hy a)

theorem HasJets.mono (hv : HasJets n v x V) (hm : m ≤ n) : HasJets m v x V :=
  fun a => (hv a).mono hm

theorem HasJets.lower (hv : HasJets (n + 1) v x V) : HasJets n v x V :=
  hv.mono (Nat.le_succ n)

theorem HasJets.pd [Fintype r] (hv : HasJets (n + 1) v x V) (i : ι) :
    HasJets n (pd i v) x (fun a => D i (V a)) :=
  fun a => ((hv a).pd i).congr ((evdiff hv.contDiffAt).mono fun _ hy => (pd_apply hy a).symm)

theorem HasJets.add (hv : HasJets n v x V) (hw : HasJets n w x W) :
    HasJets n (fun y => v y + w y) x (V + W) :=
  fun a => (hv a).add (hw a)

theorem HasJets.neg (hv : HasJets n v x V) :
    HasJets n (fun y => -v y) x (-V) :=
  fun a => (hv a).neg

theorem HasJets.sub (hv : HasJets n v x V) (hw : HasJets n w x W) :
    HasJets n (fun y => v y - w y) x (V - W) :=
  fun a => (hv a).sub (hw a)

theorem HasJets.smul (hf : HasJet n f x F) (hv : HasJets n v x V) :
    HasJets n (fun y => f y • v y) x (F • V) :=
  fun a => hf.mul (hv a)

theorem HasJets.id : HasJets n (fun y => y) x (coord x) :=
  fun i => .proj i

theorem HasJets.const (v : r → ℝ) :
    HasJets n (fun _ => v) x (fun a => algebraMap ℝ _ (v a)) :=
  fun _ => .const _

theorem HasJets.zero : HasJets n (fun _ => 0) x (0 : r → Jet ι) :=
  fun _ => .zero

theorem HasJets.dotProduct [Fintype r] (hv : HasJets n v x V) (hw : HasJets n w x W) :
    HasJet n (fun y => v y ⬝ᵥ w y) x (V ⬝ᵥ W) :=
  .sum fun _ _ => (hv _).mul (hw _)

omit [Fintype ι] in
theorem jetsAt_congr (h : v =ᶠ[𝓝 x] w) : jetsAt v x = jetsAt w x :=
  funext fun a => jetAt_congr (h.mono fun _ hy => congrFun hy a)

/-! ## Composition -/

variable [Fintype κ] [DecidableEq κ]
variable {u : (ι → ℝ) → κ → ℝ} {U : κ → Jet ι}

theorem HasJet.comp {g : (κ → ℝ) → ℝ} {G : Jet κ}
    (hg : HasJet n g (u x) G) (hu : HasJets n u x U) :
    HasJet n (fun y => g (u y)) x (substJet U G) := by
  induction n generalizing g G with
  | zero => exact .of_zero (hg.contDiffAt.comp x hu.contDiffAt) (by simp [hg.value])
  | succ n ih =>
    refine .of_succ (hg.contDiffAt.comp x hu.contDiffAt) (by simp [hg.value]) (fun i => ?_)
    rw [D_substJet]
    apply (HasJet.sum fun j _ => (ih (hg.pd j) hu.lower).mul (hu.pd i j)).congr
    filter_upwards [hu.contDiffAt.continuousAt.eventually (evdiff hg.contDiffAt),
      evdiff hu.contDiffAt] with y hg hu
    rw [pd_fun_comp hg hu, fderiv_apply_eq_sum_pd]
    simp only [smul_eq_mul, mul_comm]

theorem HasJets.comp {v : (κ → ℝ) → r → ℝ} {V : r → Jet κ}
    (hv : HasJets n v (u x) V) (hu : HasJets n u x U) :
    HasJets n (fun y => v (u y)) x (fun a => substJet U (V a)) :=
  fun a => (hv a).comp hu

/-! ## Matrices -/

variable {a b : (ι → ℝ) → Matrix r s ℝ} {A B : Matrix r s (Jet ι)}

omit [Fintype ι] in
theorem jetMatrixAt_congr (h : a =ᶠ[𝓝 x] b) : jetMatrixAt a x = jetMatrixAt b x :=
  Matrix.ext fun i j => jetAt_congr (h.mono fun _ hy => congr($(hy) i j))

omit [Fintype ι] in
@[simp] theorem map_value_jetMatrixAt :
    (jetMatrixAt a x).map value = a x :=
  Matrix.ext fun _ _ => value_jetAt

omit [Fintype ι] in
theorem isSymm_jetMatrixAt {a : (ι → ℝ) → Matrix r r ℝ}
    (h : ∀ᶠ y in 𝓝 x, (a y).IsSymm) : (jetMatrixAt a x).IsSymm :=
  Matrix.ext fun i j => jetAt_congr (h.mono fun _ hy => hy.apply i j)

theorem HasJetMatrix.value (ha : HasJetMatrix n a x A) :
    a x = A.map value :=
  Matrix.ext fun i j => (ha i j).value

theorem HasJetMatrix.congr (ha : HasJetMatrix n a x A) (h : b =ᶠ[𝓝 x] a) :
    HasJetMatrix n b x A :=
  fun i j => (ha i j).congr (h.mono fun _ hy => congr($(hy) i j))

theorem HasJetMatrix.mono (ha : HasJetMatrix n a x A) (hm : m ≤ n) :
    HasJetMatrix m a x A :=
  fun i j => (ha i j).mono hm

theorem HasJetMatrix.lower (ha : HasJetMatrix (n + 1) a x A) :
    HasJetMatrix n a x A :=
  ha.mono (Nat.le_succ n)

theorem HasJets.jacmat [Fintype r] (hv : HasJets (n + 1) v x V) :
    HasJetMatrix n (jacmat v) x (jacobian V) :=
  fun i j => hv.pd j i

theorem HasJetMatrix.const (C : Matrix r s ℝ) :
    HasJetMatrix n (fun _ => C) x (C.map (algebraMap ℝ _)) :=
  fun _ _ => .const _

theorem HasJetMatrix.zero : HasJetMatrix n (fun _ => 0) x (0 : Matrix r s (Jet ι)) :=
  fun _ _ => .zero

theorem HasJetMatrix.one [DecidableEq r] :
    HasJetMatrix n (fun _ => 1) x (1 : Matrix r r (Jet ι)) := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact .one
  · exact .zero

theorem HasJetMatrix.add (ha : HasJetMatrix n a x A) (hb : HasJetMatrix n b x B) :
    HasJetMatrix n (fun y => a y + b y) x (A + B) :=
  fun i j => (ha i j).add (hb i j)

theorem HasJetMatrix.neg (ha : HasJetMatrix n a x A) :
    HasJetMatrix n (fun y => -a y) x (-A) :=
  fun i j => (ha i j).neg

theorem HasJetMatrix.sub (ha : HasJetMatrix n a x A) (hb : HasJetMatrix n b x B) :
    HasJetMatrix n (fun y => a y - b y) x (A - B) :=
  fun i j => (ha i j).sub (hb i j)

theorem HasJetMatrix.smul (hf : HasJet n f x F) (ha : HasJetMatrix n a x A) :
    HasJetMatrix n (fun y => f y • a y) x (F • A) :=
  fun i j => hf.mul (ha i j)

theorem HasJetMatrix.transpose (ha : HasJetMatrix n a x A) :
    HasJetMatrix n (fun y => (a y)ᵀ) x Aᵀ :=
  fun i j => ha j i

theorem HasJetMatrix.mul [Fintype s] {b : (ι → ℝ) → Matrix s t ℝ} {B : Matrix s t (Jet ι)}
    (ha : HasJetMatrix n a x A) (hb : HasJetMatrix n b x B) :
    HasJetMatrix n (fun y => a y * b y) x (A * B) :=
  fun i j => .sum fun k _ => (ha i k).mul (hb k j)

theorem HasJetMatrix.mulVec [Fintype s] {v : (ι → ℝ) → s → ℝ} {V : s → Jet ι}
    (ha : HasJetMatrix n a x A) (hv : HasJets n v x V) :
    HasJets n (fun y => a y *ᵥ v y) x (A *ᵥ V) :=
  fun i => .sum fun k _ => (ha i k).mul (hv k)

theorem HasJetMatrix.comp {a : (κ → ℝ) → Matrix r s ℝ} {A : Matrix r s (Jet κ)}
    (ha : HasJetMatrix n a (u x) A) (hu : HasJets n u x U) :
    HasJetMatrix n (fun y => a (u y)) x (A.map (substJet U)) :=
  fun i j => (ha i j).comp hu

section

variable [Fintype r] {c : (ι → ℝ) → Matrix r r ℝ} {C : Matrix r r (Jet ι)}

theorem HasJetMatrix.trace (hc : HasJetMatrix n c x C) :
    HasJet n (fun y => (c y).trace) x C.trace :=
  .sum fun i _ => hc i i

variable [DecidableEq r]

theorem HasJetMatrix.det (hc : HasJetMatrix n c x C) :
    HasJet n (fun y => (c y).det) x C.det := by
  simp only [Matrix.det_apply']
  exact .sum fun _ _ => .mul (.intCast _) (.prod fun _ _ => hc _ _)

theorem HasJetMatrix.adjugate (hc : HasJetMatrix n c x C) :
    HasJetMatrix n (fun y => (c y).adjugate) x C.adjugate := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply HasJetMatrix.det
  intro k l
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split
  · split
    · exact .one
    · exact .zero
  · exact hc k l

theorem HasJetMatrix.inv (hc : HasJetMatrix n c x C) (h : (c x).det ≠ 0) :
    HasJetMatrix n (fun y => (c y)⁻¹) x C⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact .smul (hc.det.inv h) hc.adjugate

end

open scoped Matrix.Norms.Elementwise

/-! ## Existence -/

theorem Extensions.ContDiffAt.hasJet (hf : ContDiffAt ℝ n f x) :
    HasJet n f x (jetAt f x) := by
  refine ⟨hf, fun l hl => ?_⟩
  have hp : l.Perm (l : Multiset ι).toList :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _).symm
  exact pds_perm hp (hf.of_le (by exact_mod_cast hl))

open Jet.Extensions

theorem Extensions.ContDiffAt.hasJets [Fintype r] (hv : ContDiffAt ℝ n v x) :
    HasJets n v x (jetsAt v x) :=
  fun a => (contDiffAt_pi.mp hv a).hasJet

variable [Fintype r] [Fintype s]

theorem HasJetMatrix.contDiffAt (ha : HasJetMatrix n a x A) :
    ContDiffAt ℝ n a x :=
  contDiffAt_matrix.mpr fun i j => (ha i j).contDiffAt

theorem HasJetMatrix.pd (ha : HasJetMatrix (n + 1) a x A) (i : ι) :
    HasJetMatrix n (pd i a) x (A.map (D i)) :=
  fun j k => ((ha j k).pd i).congr ((evdiff ha.contDiffAt).mono fun _ hy =>
    (pd_matrix_elem hy j k).symm)

theorem Extensions.ContDiffAt.hasJetMatrix (ha : ContDiffAt ℝ n a x) :
    HasJetMatrix n a x (jetMatrixAt a x) :=
  fun i j => (ha.matrix_elem i j).hasJet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Jet
