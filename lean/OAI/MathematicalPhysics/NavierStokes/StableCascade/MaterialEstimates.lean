module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff

namespace StableCascade.Chamber.Material

open scoped FastNormed FastVector

local notation "Field" => ℝ → R3 → R3

@[expose] public section

/-! ## Classical fields, memory operator -/

/-- Jointly smooth at each point, periodic in space. -/
structure SmoothPer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (I : Set ℝ) (f : ℝ → R3 → E) : Prop where
  smooth : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry f) (t, x)
  per : ∀ t ∈ I, IsPer L (f t)

/-- Self-induced velocity. -/
def selfVel (L : ℝ) (w : Field) : Field := fun t => biotSavart L (w t)

/-- Classical chamber on an open interval. Only H is required smooth jointly. -/
structure Solution (L ν : ℝ) (I : Set ℝ) (H v w : Field) : Prop where
  pos : 0 < L
  open_ : IsOpen I
  interval : I.OrdConnected
  ambient : SmoothPer L I H
  cx : CxPer ∞ L w I
  velocity : ∀ t ∈ I, v t = H t + selfVel L w t
  div_ambient : ∀ t ∈ I, coordDivergence (H t) = 0
  div_w : ∀ t ∈ I, coordDivergence (w t) = 0
  eqn : VorticityEquation (fun _ => ν) v 0 w I

/-- Linearization operator on impulses, modulo gradients. -/
def D (L ν : ℝ) (v w f : Field) : Field := fun t x =>
  deriv (fun r => f r x) t + lieOne (v t) (f t) x - ν • coordLaplacian (f t) x -
    cross (biotSavart L (curl (f t)) x) (w t x)

/-- Memory hierarchy: start with a field against vorticity,
then iterate the linearization. -/
def memory (L ν : ℝ) (v w F : Field) : ℕ → (Field)
  | 0 => fun t x => cross (F t x) (w t x)
  | j+1 => D L ν v w (memory L ν v w F j)

/-! ## Material -/

/-- Anisotropic pointwise jet hypothesis at time s; time radius 8a,
space radius 1/B. -/
def Ambient (K : ℕ) (B s a : ℝ) (F : Field) (M : ℝ) : Prop :=
  ∀ x, JetBoundAt K 2 1 (fun p : ℝ × R3 => F (s + 8*a*p.1) (x + B⁻¹ • p.2)) 0 M

/-- Solution with material budgets at a time s. -/
structure Setup (K : ℕ) (B L ν T s a : ℝ) (I : Set ℝ) (H v w : Field) : Prop
    extends Solution L ν I H v w where
  order : 2 ≤ K
  order_le : (K : ℝ) ≤ B
  period : 1 ≤ L
  visc : 0 < ν
  past : 0 < T
  past_le : T ≤ 1
  visc_le : ν*T ≤ 1
  log : Real.log (L / (ν*T)) ≤ B
  radius : 0 < a
  radius_le : a ≤ T/B^512
  sub : Icc (s-T) s ⊆ I
  vort : ∀ t ∈ Icc (s-T) s, ∀ x, ‖w t x‖ ≤ B
  vel : ∀ x, ‖v s x‖ ≤ B
  grad : ∀ t ∈ Icc (s-T) s, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ B
  space : ∀ t ∈ Icc (s-T) s, JetBoundOn K 2 B⁻¹ (H t) univ B
  joint : Ambient K B s a H B

/-- Absolute cost depending only on order. -/
def readPrice : ℕ → ℝ
  | 0 => 1
  | m+1 => 1 + readPrice m * (2*m+4 : ℝ)^8

/-- Spatial jet radius. -/
def rx (B ν τ : ℝ) : ℝ := √(ν*τ)/B^128

/-- Spatial jet bound and moment reading. Test G uses scaled time,
parameter space P. The choice of 4 here is inessential. -/
structure Reads (k : ℕ) (B L ν T s a : ℝ) (f : Field) (M : ℝ) : Prop where
  spatial : JetBoundOn k 2 (rx B ν T) (f s) univ M
  moment {m : ℕ} (hm : 2*m ≤ k) {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {G : ℝ × P → R3 → R3 →L[ℝ] E} {C : ℝ}
      (per : ∀ᶠ p in 𝓝 0, IsPer L (G p))
      (test : ∀ x, JetBoundAt (2*m) 2 4
        (fun z : (ℝ × P) × R3 => G z.1 (x + B⁻¹ • z.2)) 0 C) :
    JetBoundAt m 2 1 (fun p => ∫ x in perBox L, G p x (f (s+a*p.1) x))
      0 (readPrice m * C * M * L^3)

/-- With past margin, the vorticity and the memory hierarchy have good
readings. Each iteration costs two jet orders. -/
def MaterialBounds (B : ℝ) : Prop :=
  ∀ {K : ℕ} {L ν T s a : ℝ} {I : Set ℝ} {H v w : Field},
    Setup K B L ν T s a I H v w →
    Reads K B L ν T s a w (B^2) ∧
    JetBoundOn K 2 (rx B ν T) (v s) univ (B^2) ∧
      ∀ {F : Field} {M : ℝ},
        SmoothPer L I F → Ambient K B s a F M →
        ∀ j, 2*j ≤ K →
          Reads (K-2*j) B L ν T s a (memory L ν v w F j)
            (B^8 * (B^128/a)^j * M)

/-- Restrict scaled joint jets to space. -/
lemma spatial_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {σ r A : ℝ} (hr : 0 < r) (f : ℝ → R3 → E)
    (h : ∀ x, JetBoundAt k σ 1 (fun p : ℝ × R3 => f p.1 (x + r • p.2)) 0 A) :
    JetBoundOn k σ r (f 0) univ A := by
  intro x _
  let L := r⁻¹ • ContinuousLinearMap.inr ℝ ℝ R3
  have hp := h x
  rw [← neg_add_cancel (L x)] at hp
  simpa [L, smul_add, smul_smul, hr.ne'] using hp.pull L (r := r) (by
    simp [L, norm_smul, ContinuousLinearMap.norm_inr, abs_of_pos hr, hr.ne'])

/-- Material derivative along v. -/
def md (v f : Field) : Field := fun t x =>
  deriv (fun r => f r x) t + fderiv ℝ (f t) x (v t x)

/-- Spatial flux as in RHS.flux. -/
def flux (ν : ℝ) (v w : Field) : Field :=
  fun t x => cross (v t x) (w t x) - ν • curl (w t) x

end

/-! ## Qualitative smoothness

Work on compact subintervals: we recognize joint smoothness by
an all-orders criterion whose finite orders (`Grade`) already have the
closure we want under spatial BUC operations.
-/

open scoped FastVorticity

section
variable {d : ℕ} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Mixed regularity, time through n, space through ∞. -/
def Grade (L : ℝ) (I : Set ℝ) : ℕ → (ℝ → V d → E) → Prop
  | 0, f => CxPer ∞ L f I
  | n+1, f => CxPer ∞ L f I ∧ ∃ f', HasDtR f f' I ∧ Grade L I n f'

namespace Grade

variable {L a b : ℝ} {I : Set ℝ} {f : ℝ → V d → E} {n : ℕ}

lemma cx (h : Grade L I n f) : CxPer ∞ L f I := by
  cases n
  · exact h
  · exact h.1

lemma pred (h : Grade L I (n+1) f) : Grade L I n f := by
  induction n generalizing f with
  | zero => exact h.cx
  | succ n ih =>
    obtain ⟨hc, f', hd, h'⟩ := h
    exact ⟨hc, f', hd, ih h'⟩

lemma congr (h : Grade L I n f) {g} (he : EqOn g f I) : Grade L I n g := by
  cases n
  · exact h.cx.congr he
  · obtain ⟨hc, f', hd, h'⟩ := h
    exact ⟨hc.congr he, f', hd.congr he (fun _ _ => rfl), h'⟩

lemma add (h : Grade L I n f) {g} (hg : Grade L I n g) :
    Grade L I n (fun t x => f t x + g t x) := by
  induction n generalizing f g with
  | zero => exact h.cx.add hg.cx
  | succ n ih =>
    obtain ⟨hc, f', hd, h'⟩ := h
    obtain ⟨gc, g', hgd, hg'⟩ := hg
    exact ⟨hc.add gc, _, hd.add hgd, ih h' hg'⟩

variable [CompleteSpace E] {k l : ℕ}

lemma lin (h : Grade L (Icc a b) n f) (hL : 0 < L)
    {A : (V d → E) → V d → F} (hA : BUCLin ℝ k A) :
    Grade L (Icc a b) n (fun t => A (f t)) := by
  induction n generalizing f with
  | zero => exact h.cx.lin hL hA (by per_order)
  | succ _ ih =>
    obtain ⟨hc, f', hd, h'⟩ := h
    exact ⟨hc.lin hL hA (by per_order), _, HasDtR.lin hd hL hA (hc.of_le (by per_order))
      ((h'.cx.of_le (by per_order)).cxRPer hL isCompact_Icc), ih h'⟩

variable [CompleteSpace F]

/-- Product rule for BUC bilinear operations on periodic fields. -/
public lemma _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.HasDtR.bil
    {g g' : ℝ → V d → F} {f'}
    (df : HasDtR f f' (Icc a b)) (dg : HasDtR g g' (Icc a b)) (hL : 0 < L)
    {B : (V d → E) → (V d → F) → V d → G} (hB : BUCBil ℝ k l B)
    (hf : CxPer k L f (Icc a b)) (hg : CxPer l L g (Icc a b))
    (hf' : CxRPer k L f' (Icc a b)) (hg' : CxRPer l L g' (Icc a b)) :
    HasDtR (fun t => B (f t) (g t))
      (fun t => B (f' t) (g t) + B (f t) (g' t)) (Icc a b) := by
  rw [← zero_add k] at hf hf'
  rw [← zero_add l] at hg hg'
  refine (HasDerivR.hasDtR (HasDerivR.bilin (HasDtR.hasDerivR_toBUC df hf hf' hL)
    (HasDtR.hasDerivR_toBUC dg hg hg' hL) (hB.lift 0))).congr ?_ ?_
  · intro t ht
    change _ = B (toBUC _ _) (toBUC _ _)
    rw [hf.coe_toBUC hL t ht, hg.coe_toBUC hL t ht]
  · intro t ht
    funext x
    simp only [Pi.add_apply, BUC.add_apply, BUCBil.coe_lift, hf.coe_toBUC hL t ht,
      hf'.coe_toBUC hL t ht, hg.coe_toBUC hL t ht, hg'.coe_toBUC hL t ht]

lemma bil (hf : Grade L (Icc a b) n f) {g : ℝ → V d → F}
    (hg : Grade L (Icc a b) n g) (hL : 0 < L)
    {B : (V d → E) → (V d → F) → V d → G} (hB : BUCBil ℝ k l B) :
    Grade L (Icc a b) n (fun t => B (f t) (g t)) := by
  induction n generalizing f g with
  | zero => exact hf.cx.bil hg.cx hL hB (by per_order) (by per_order)
  | succ n ih =>
    obtain ⟨f', df, hf'⟩ := hf.2
    obtain ⟨g', dg, hg'⟩ := hg.2
    refine ⟨hf.cx.bil hg.cx hL hB (by per_order) (by per_order), _, ?_,
      (ih hf' hg.pred).add (ih hf.pred hg')⟩
    exact HasDtR.bil df dg hL hB (hf.cx.of_le (by per_order)) (hg.cx.of_le (by per_order))
      ((hf'.cx.of_le (by per_order)).cxRPer hL isCompact_Icc)
      ((hg'.cx.of_le (by per_order)).cxRPer hL isCompact_Icc)

lemma smul (h : Grade L (Icc a b) n f) (hL : 0 < L) (s : ℝ) :
    Grade L (Icc a b) n (fun t x => s • f t x) :=
  h.lin hL (.map (s • ContinuousLinearMap.id ℝ E))

lemma sub (h : Grade L (Icc a b) n f) {g} (hg : Grade L (Icc a b) n g) (hL : 0 < L) :
    Grade L (Icc a b) n (fun t x => f t x - g t x) := by
  simpa [sub_eq_add_neg] using h.add (hg.smul hL (-1))

lemma joint (h : Grade L I n f) (hI : I.OrdConnected) :
    ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ univ) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact h.cx.continuousOn
  | succ n ih =>
    obtain ⟨hc, f', hd, h'⟩ := h
    rw [Nat.cast_succ]
    refine (hc.toSpatialContDiffOn.of_le (by per_order)).joint_succ hI isOpen_univ
      (fun x hx t ht => HasDerivR.deriv_of_continuous (hd x) hI ?_ ht) (ih h')
    exact h'.cx.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, hx⟩)

end Grade
end

variable {L ν : ℝ} {I : Set ℝ}

namespace SmoothPer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → R3 → E}

public lemma cx (h : SmoothPer L I f) : CxPer ∞ L f I :=
  ⟨cxOn_of_contDiffAt (fun _ hp => h.smooth _ hp.1 _), h.per⟩

public lemma diff (h : SmoothPer L I f) {t} (ht : t ∈ I) (x : R3) :
    DifferentiableAt ℝ (f t) x :=
  (h.cx.smooth ⟨ht, trivial⟩).differentiableAt (by simp)

public lemma comp (h : SmoothPer L I f) {t : F → ℝ} {x : F → R3} {p : F} (hp : t p ∈ I)
    (ht : ContDiffAt ℝ ∞ t p) (hx : ContDiffAt ℝ ∞ x p) :
    ContDiffAt ℝ ∞ (fun q => f (t q) (x q)) p :=
  ContDiffAt.comp₂ (g := Function.uncurry f) (h.smooth _ hp _) ht hx

public lemma fderiv (h : SmoothPer L I f) :
    SmoothPer L I (fun t => fderiv ℝ (f t)) where
  smooth t ht x :=
    ContDiffAt.fderiv (f := fun p : ℝ × R3 => f p.1) (m := ∞)
      (h.comp ht contDiffAt_fst.fst contDiffAt_snd)
      contDiffAt_snd (by simp)
  per _ ht := (h.per _ ht).fderiv

public lemma time (h : SmoothPer L I f) (t : ℝ) (ht : t ∈ I) (x : R3) :
    ContDiffAt ℝ ∞ (fun r => f r x) t :=
  h.comp ht contDiffAt_id contDiffAt_const

public lemma dt (h : SmoothPer L I f) (hI : IsOpen I) :
    SmoothPer L I (fun t x => deriv (fun r => f r x) t) where
  smooth t ht x :=
    (ContDiffAt.fderiv (f := fun p : ℝ × R3 => fun r => f r p.2) (m := ∞)
      (h.comp ht contDiffAt_snd contDiffAt_fst.snd)
      contDiffAt_fst (by simp)).clm_apply contDiffAt_const
  per t ht i x := EventuallyEq.deriv_eq <|
    (hI.eventually_mem ht).mono fun r hr => h.per r hr i x

public lemma hasDtR (h : SmoothPer L I f) :
    HasDtR f (fun t x => deriv (fun r => f r x) t) I :=
  fun x => hasDerivR_of_deriv fun t ht =>
    ((h.time t ht x).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt

lemma dt_eq (h : SmoothPer L I f) {g} (hd : HasDtR f g I)
    {t} (hn : I ∈ 𝓝 t) (x : R3) :
    deriv (fun r => f r x) t = g t x := by
  have ht := mem_of_mem_nhds hn
  have h1 := ((h.time t ht x).differentiableAt (by simp)).hasDerivAt
  have h2 := ((hd x).deriv t ht).mono_of_mem_nhdsWithin (inter_mem
    (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin)
  exact (h1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici t))

lemma mono (h : SmoothPer L I f) {J} (hs : J ⊆ I) : SmoothPer L J f :=
  ⟨fun _ ht => h.smooth _ (hs ht), fun _ ht => h.per _ (hs ht)⟩

lemma grade (h : SmoothPer L I f) (hI : IsOpen I) {J : Set ℝ} (hs : J ⊆ I) (n : ℕ) :
    Grade L J n f := by
  induction n generalizing f with
  | zero => exact h.cx.mono hs
  | succ n ih => exact ⟨h.cx.mono hs, _, h.hasDtR.mono hs, ih (h.dt hI)⟩

variable [CompleteSpace E] [CompleteSpace F] {k : ℕ}

lemma of_grade (hI : IsOpen I)
    (h : ∀ (a b : ℝ), Icc a b ⊆ I → ∀ n, Grade L (Icc a b) n f) :
    SmoothPer L I f where
  smooth t ht x := by
    obtain ⟨a, b, -, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds ht)
    exact (contDiffOn_infty.mpr fun n => (h a b hs n).joint ordConnected_Icc).contDiffAt
      (prod_mem_nhds hn univ_mem)
  per t ht := by
    obtain ⟨a, b, hmem, -, hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds ht)
    exact (h a b hs 0).cx.per _ hmem

public lemma lin (h : SmoothPer L I f) (hL : 0 < L) (hI : IsOpen I)
    {A : (R3 → E) → R3 → F} (hA : BUCLin ℝ k A) :
    SmoothPer L I (fun t => A (f t)) :=
  .of_grade hI (fun _ _ hs n => (h.grade hI hs n).lin hL hA)

lemma dt_lin (h : SmoothPer L I f) (hL : 0 < L) (hI : IsOpen I)
    {A : (R3 → E) → R3 → F} (hA : BUCLin ℝ k A)
    {t} (ht : t ∈ I) (x : R3) :
    deriv (fun r => A (f r) x) t = A (fun y => deriv (fun r => f r y) t) x := by
  obtain ⟨a, b, -, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds ht)
  have hd := h.hasDtR.mono hs
  exact ((h.lin hL hI hA).mono hs).dt_eq
    (HasDtR.lin hd hL hA ((h.cx.mono hs).of_le (by per_order))
      ((((h.dt hI).cx.mono hs).of_le (by per_order)).cxRPer hL isCompact_Icc)) hn x

end SmoothPer

variable {H v w f : Field}

namespace Solution

variable [KernelTheory] (h : Solution L ν I H v w)
include h

/-- Bootstrap in Grade. On the right side of the equation we don't lose
grade (spatial derivatives free), so gain one on the left. -/
lemma grade (a b : ℝ) (hs : Icc a b ⊆ I) (n : ℕ) :
    Grade L (Icc a b) n v ∧ Grade L (Icc a b) n w := by
  have aux (n) (hw : Grade L (Icc a b) n w) : Grade L (Icc a b) n v :=
    ((h.ambient.grade h.open_ hs n).add
      (hw.lin h.pos (.biotSavart h.pos))).congr fun t ht => h.velocity t (hs ht)
  suffices hw : Grade L (Icc a b) n w from ⟨aux n hw, hw⟩
  induction n with
  | zero => exact h.cx.mono hs
  | succ n ih =>
    refine ⟨h.cx.mono hs, _, HasDtR.mono h.eqn hs, ?_⟩
    simp only [Pi.zero_apply, add_zero]
    exact ((ih.lin h.pos (.coordLaplacian ℝ)).smul h.pos ν).sub
      ((aux n ih).bil ih h.pos .lieTwo) h.pos

public section

lemma smooth : SmoothPer L I v ∧ SmoothPer L I w :=
  ⟨.of_grade h.open_ (fun a b hs n => (h.grade a b hs n).1),
    .of_grade h.open_ (fun a b hs n => (h.grade a b hs n).2)⟩

lemma smooth_D (hf : SmoothPer L I f) :
    SmoothPer L I (D L ν v w f) := by
  apply SmoothPer.of_grade h.open_
  intro a b hs n
  obtain ⟨hv, hw⟩ := h.grade a b hs n
  have hfg := hf.grade h.open_ hs n
  have hu := (hfg.lin h.pos .curl).lin h.pos (.biotSavart h.pos)
  exact ((((hf.dt h.open_).grade h.open_ hs n).add (hv.bil hfg h.pos .lieOne)).sub
    ((hfg.lin h.pos (.coordLaplacian ℝ)).smul h.pos ν) h.pos).sub (hu.bil hw h.pos .cross) h.pos

lemma smooth_memory (hf : SmoothPer L I f) (j : ℕ) :
    SmoothPer L I (memory L ν v w f j) := by
  induction j with
  | zero =>
    exact .of_grade h.open_ fun a b hs n =>
      (hf.grade h.open_ hs n).bil (h.grade a b hs n).2 h.pos .cross
  | succ _ ih => exact h.smooth_D ih

lemma smooth_self : SmoothPer L I (selfVel L w) :=
  h.smooth.2.lin h.pos h.open_ (.biotSavart h.pos)

lemma div_v (t : ℝ) (ht : t ∈ I) : coordDivergence (v t) = 0 := by
  rw [h.velocity t ht]
  funext x
  rw [coordDivergence_op.add_pi (h.ambient.diff ht x) (h.smooth_self.diff ht x),
    h.div_ambient t ht, selfVel,
    coordDivergence_biotSavart ((h.cx.slice t ht).smooth.of_le (by per_order)) (.inl h.pos)]
  exact zero_add _

lemma smooth_flux : SmoothPer L I (flux ν v w) :=
  .of_grade h.open_ fun a b hs n => by
    obtain ⟨hv, hw⟩ := h.grade a b hs n
    exact (hv.bil hw h.pos .cross).sub ((hw.lin h.pos .curl).smul h.pos ν) h.pos

/-! ## Material dynamics -/

variable {t : ℝ}

lemma md_w (ht : t ∈ I) (x : R3) :
    md v w t x = ν • coordLaplacian (w t) x + fderiv ℝ (v t) x (w t x) := by
  rw [md, h.smooth.2.dt_eq h.eqn (h.open_.mem_nhds ht)]
  rw [lieTwo_of_coordDivergence_zero (congrFun (h.div_v t ht) x), lieBracket,
    advect_eq_fderiv, advect_eq_fderiv]
  simp
  abel

/-- The ordinary time derivative of w is a curl. -/
lemma dt_flux (ht : t ∈ I) (x : R3) :
    deriv (fun r => w r x) t = curl (flux ν v w t) x := by
  obtain ⟨hv, hw⟩ := h.smooth
  change _ = curl (Chamber.RHS.flux ν (v t) (w t)) x
  rw [hw.dt_eq h.eqn (h.open_.mem_nhds ht),
    Chamber.RHS.curl_flux (hv.diff ht) ((hw.cx.slice _ ht).smooth.of_le (by per_order))
      (h.div_w t ht)]
  exact add_zero _

/-- Important that this expression involves BS applied to a curl. -/
lemma md_self (ht : t ∈ I) (x : R3) :
    md v (selfVel L w) t x =
      biotSavart L (curl (flux ν v w t)) x + fderiv ℝ (selfVel L w t) x (v t x) := by
  unfold md
  rw [← funext (h.dt_flux ht)]
  exact congrArg (· + _) (h.smooth.2.dt_lin h.pos h.open_ (.biotSavart h.pos) ht x)

end
end Solution

end StableCascade.Chamber.Material

end

end OAI.MathematicalPhysics.NavierStokes
