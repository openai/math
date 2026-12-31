module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# The linearized Hamilton equations give second-order phases

Take a complex Lagrangian graph and transport it by the differentiated
ray flow. Suppose throughout it is a graph and that the spatial Hessian
of a complex phase agrees there. We show that the eikonal error vanishes
to order three. Also Jacobi fields give moving coordinates. This is the
qualitative local calculation for starting Gaussian beam transport
(Mb).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Jacobi
open SmoothBranching.Extensions

abbrev Label := ℝ × Phase
abbrev Seed := Phase × Phase

def changeD (s : Seed) (f : Label → ℂ) (a : Label) :=
   fderiv ℝ f a (0, s.1) + Complex.I * fderiv ℝ f a (0, s.2)

def slide (f : Label → ℂ) (a : Label) := fderiv ℝ f a (1, 0)

structure Matches (s : Seed) (a : Label) (f g : Label → ℂ) : Prop where
  left : DifferentiableAt ℝ f a
  right : DifferentiableAt ℝ g a
  value : f a = g a
  deriv : changeD s f a = changeD s g a

namespace Matches

variable {s : Seed} {a : Label} {f g h k : Label → ℂ}

lemma refl (hf : DifferentiableAt ℝ f a) : Matches s a f f := ⟨hf, hf, rfl, rfl⟩

lemma trans (p : Matches s a f g) (q : Matches s a g h) : Matches s a f h :=
  ⟨p.left, q.right, p.value.trans q.value, p.deriv.trans q.deriv⟩

lemma congr (p : Matches s a f g) (hf : h =ᶠ[𝓝 a] f) (hg : k =ᶠ[𝓝 a] g) :
       Matches s a h k :=
  ⟨p.left.congr_of_eventuallyEq hf, p.right.congr_of_eventuallyEq hg,
   hf.eq_of_nhds.trans (p.value.trans hg.eq_of_nhds.symm),
   by rw [changeD, changeD, hf.fderiv_eq, hg.fderiv_eq]; exact p.deriv⟩

lemma const (z : ℂ) : Matches s a (fun _ => z) (fun _ => z) := .refl (differentiableAt_const _)

lemma change_mul (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
       changeD s (fun y => f y * g y) a = changeD s f a * g a + f a * changeD s g a := by
  simp [changeD, fderiv_fun_mul hf hg]; ring

lemma mul (p : Matches s a f g) (q : Matches s a h k) :
    Matches s a (fun y => f y * h y) (fun y => g y * k y) :=
  ⟨p.left.mul q.left, p.right.mul q.right, by rw [p.value, q.value],
   by rw [change_mul p.left q.left, change_mul p.right q.right, p.value, q.value, p.deriv, q.deriv]⟩

lemma change_add (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    changeD s (fun y => f y + g y) a = changeD s f a + changeD s g a := by
  unfold changeD
  rw [fderiv_fun_add hf hg]
  simp only [_root_.add_apply, mul_add]
  exact add_add_add_comm ..

lemma add (p : Matches s a f g) (q : Matches s a h k) :
    Matches s a (fun y => f y + h y) (fun y => g y + k y) := by
  refine ⟨p.left.add q.left, p.right.add q.right, by rw [p.value, q.value], ?_⟩
  rw [change_add p.left q.left, change_add p.right q.right, p.deriv, q.deriv]

lemma sum {ι : Type} [Fintype ι] {u v : Label → ι → ℂ}
    (p : ∀ i, Matches s a (fun y => u y i) (fun y => v y i)) :
    Matches s a (fun y => ∑ i, u y i) (fun y => ∑ i, v y i) := by
  classical
  induction (Finset.univ (α := ι)) using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i S ne ih => simp only [Finset.sum_insert ne]; exact (p i).add ih

lemma partial_time (hf : DifferentiableAt ℝ f a) :
    HasDerivAt (fun t => f (t, a.2)) (slide f a) a.1 :=
  hf.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

lemma slide_eq (hf : DifferentiableAt ℝ f a) (c : ℂ)
    (h : ∀ᶠ t in 𝓝 a.1, f (t, a.2) = c) : slide f a = 0 :=
  (partial_time hf).unique ((hasDerivAt_const _ c).congr_of_eventuallyEq h)

lemma fd (hf : ContDiffAt ℝ 2 f a) :
    DifferentiableAt ℝ (fderiv ℝ f) a :=
  (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)

lemma ds (hf : ContDiffAt ℝ 2 f a) : DifferentiableAt ℝ (slide f) a :=
  (fd hf).clm_apply (differentiableAt_const _)

lemma commute (hf : ContDiffAt ℝ 2 f a) :
    HasDerivAt (fun t => changeD s f (t, a.2)) (changeD s (slide f) a) a.1 := by
  have h (v : Label) : HasDerivAt (fun t => fderiv ℝ f (t, a.2) v)
      (fderiv ℝ (slide f) a v) a.1 := by
    have e : fderiv ℝ (slide f) a v = slide (fun y => fderiv ℝ f y v) a := by
      unfold slide
      simp [ fderiv_clm_apply (fd hf) (differentiableAt_const _)]
      exact hf.isSymmSndFDerivAt (by simp) _ _
    rw [e]
    exact partial_time ((fd hf).clm_apply (differentiableAt_const _))
  exact (h _).add ((h _).const_mul _)

lemma time (hf : ContDiffAt ℝ 2 f a) (hg : ContDiffAt ℝ 2 g a)
    (h : ∀ᶠ t in 𝓝 a.1, Matches s (t, a.2) f g) :
    Matches s a (slide f) (slide g) := by
  have e : Matches s a f g := h.self_of_nhds
  exact ⟨ds hf, ds hg, (partial_time e.left).unique ((partial_time e.right).congr_of_eventuallyEq
      (h.mono fun _ p => p.value)),
    (commute hf).unique ((commute hg).congr_of_eventuallyEq (h.mono fun _ p => p.deriv))⟩

@[simp] lemma cd_const (c : ℂ) : changeD s (fun _ => c) a = 0 := by simp [changeD]

lemma drift (hf : ContDiffAt ℝ 2 f a) (c d : ℂ)
    (h : ∀ᶠ t in 𝓝 a.1, f (t, a.2) = c ∧ changeD s f (t, a.2) = d) :
    Matches s a (slide f) (fun _ => 0) :=
  ⟨ds hf, differentiableAt_const _,
    slide_eq (hf.differentiableAt (by decide)) c (h.mono fun _ => And.left),
   by rw [cd_const]; exact (commute hf).unique ((hasDerivAt_const _ d).congr_of_eventuallyEq
     (h.mono fun _ => And.right))⟩

end Matches

/-! ## Unscaled eikonal -/

variable {d : BeamPath} {φ : PhaseField} {q : ℝ}

def dual (d : BeamPath) (y : V 4) := cx (met d.g y)⁻¹

def df (φ : PhaseField) (y : V 4) : Vec := fun i => pd i φ y

def sharp (d : BeamPath) (φ : PhaseField) (y : V 4) := dual d y *ᵥ df φ y

def energy (d : BeamPath) (φ : PhaseField) (y : V 4) := df φ y ⬝ᵥ sharp d φ y

def drift (d : BeamPath) (φ f : PhaseField) (y : V 4) := (2 : ℂ) * (sharp d φ y ⬝ᵥ df f y)

def slope (d : BeamPath) (y : V 4) (i : Ix) (z : Vec) := z ⬝ᵥ (pd i (dual d) y *ᵥ z)

section
variable {y : V 4} (g : Regular (met d.g) y) (p : ContDiffAt ℝ 3 φ y)

include p in
lemma cd_df : ContDiffAt ℝ 2 (df φ) y :=
  contDiffAt_pi.mpr fun i => p.pd i le_rfl

def mv {m n : Type} [Fintype m] [Fintype n] :
    Matrix m n ℂ →L[ℝ] (n → ℂ) →L[ℝ] m → ℂ :=
  (isBoundedBilinearMap_of_linear (Matrix.mulVecBilin (A := ℂ) ℝ ℝ)).toContinuousLinearMap

def dot {n : Type} [Fintype n] : (n → ℂ) →L[ℝ] (n → ℂ) →L[ℝ] ℂ :=
  (isBoundedBilinearMap_of_linear (dotProductBilin (A := ℂ) ℝ ℝ)).toContinuousLinearMap

include g

lemma cd_inv : ContDiffAt ℝ 2 (fun x => (met d.g x)⁻¹) y :=
  (contDiffAt_matrix_inv g.sliced.det_ne).comp _ g.cd

lemma cd_dual : ContDiffAt ℝ 2 (dual d) y :=
  (cxL (m := Ix) (n := Ix)).contDiff.contDiffAt.comp _ (cd_inv g)

lemma swap (u v : Vec) :
    u ⬝ᵥ (dual d y *ᵥ v) = (dual d y *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dual, ← cx_transpose, g.sliced.isSymm.inv.eq]

include p

lemma cd_sharp : ContDiffAt ℝ 2 (sharp d φ) y :=
  ((mv (m := Ix) (n := Ix)).contDiff.contDiffAt.comp _ (cd_dual g)).clm_apply (cd_df p)

lemma cd_energy : ContDiffAt ℝ 2 (energy d φ) y :=
  ((dot (n := Ix)).contDiff.contDiffAt.comp _ (cd_df p)).clm_apply (cd_sharp g p)

lemma pd_energy (i : Ix) : pd i (energy d φ) y =
    slope d y i (df φ y) + drift d φ (pd i φ) y := by
  have a := (cd_df p).differentiableAt (by decide)
  have b := (cd_dual g).differentiableAt (by decide)
  have p2 := p.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have e : pd i (df φ) y = df (pd i φ) y :=
    (pd_pi fun j => (p2.pd (m := 1) j le_rfl).differentiableAt (by decide)).trans
      (funext (pd_comm p2 i))
  have h : pd i (sharp d φ) y = pd i (dual d) y *ᵥ df φ y + dual d y *ᵥ pd i (df φ) y :=
    pd_bilinear mv b a
  calc
   _ = pd i (df φ) y ⬝ᵥ sharp d φ y + df φ y ⬝ᵥ pd i (sharp d φ) y :=
     pd_bilinear dot a ((cd_sharp g p).differentiableAt (by decide))
   _ = _ := by rw [h, e, dotProduct_add, swap g, dotProduct_comm, drift, slope, sharp]; ring
end

/-! ## Plots of neighboring rays. -/

section
variable (d : BeamPath)
def base (q : ℝ) : Label := (q, sp d.x, d.p)
def run (a : Label) := ray (met d.g) (d.x 0) a.2 a.1
def pos (a : Label) := tx a.1 (run d a).1
def k (a : Label) := d.freq • cov (met d.g) a.1 (run d a)
def factor (a : Label) := d.freq * aff (met d.g (pos d a)) (run d a).2
def T (a : Label) := tang (met d.g (pos d a)) (run d a).2
def forceVec (a : Label) := d.freq • pushCov (met d.g) (pos d a) (run d a).2
def jac (a : Label) := phaseD (ray (met d.g)) (d.x 0) a.2 a.1

structure Plot (a : Label) : Prop where
  lives : Lives (met d.g) (d.x 0) a.2 a.1
  cd_run : ContDiffAt ℝ 2 (run d) a

lemma sp_k (a : Label) : sp (k d a) = d.freq • (run d a).2 := by
  rw [k, cov, sp_smul, sp_wav]

lemma plot {q} (h : Through (met d.g) X (d.x 0) (sp d.x, d.p) q)
    (g : ∀ x ∈ X, ContDiffAt ℝ 3 (met d.g) x) : Plot d (base d q) :=
  ⟨h.lives, (h.lives.cd (k := 2) (by decide) (by decide) (fun _ h' => g _ (h.mem _ h'))).comp
    (base d q) (f := fun y => (d.x 0, y.2, y.1))
    (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))⟩

end

section
variable {a : Label}

lemma cv_dot {ι : Type} [Fintype ι] (u v : ι → ℝ) : cv u ⬝ᵥ cv v = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [cv, dotProduct]

lemma ks (d : BeamPath) (a : Label) :
    k d a = d.freq • wav (met d.g (pos d a)) (run d a).2 := rfl

namespace Plot

variable (h : Plot d a)
include h

lemma near : ∀ᶠ z in 𝓝 a, Plot d z := by
  have e : ContinuousAt (fun y : Label => (d.x 0, y.2, y.1)) a :=
    continuousAt_const.prodMk (continuousAt_snd.prodMk continuousAt_fst)
  filter_upwards [e.eventually h.lives.eventually, h.cd_run.eventually (by decide)] with _ b c
  exact ⟨b, c⟩

lemma reg : Regular (met d.g) (pos d a) := h.lives.finish.1
lemma nz : (run d a).2 ≠ 0 := h.lives.finish.2

lemma dz : HasDerivAt (fun t => pos d (t, a.2)) (T d a) a.1 := h.lives.base_deriv
lemma dk : HasDerivAt (fun t => k d (t, a.2))
    (forceVec d a) a.1 := h.lives.deriv_cov.const_smul d.freq

lemma cd : ContDiffAt ℝ 2 (pos d) a := contDiffAt_fst.tx h.cd_run.fst

lemma diff : DifferentiableAt ℝ (pos d) a := h.cd.differentiableAt (by decide)

lemma data : ContDiffAt ℝ 2 (fun z => (met d.g (pos d z), (run d z).2)) a :=
  (h.reg.cd.comp _ h.cd).prodMk h.cd_run.snd

lemma cd_k : ContDiffAt ℝ 2 (k d) a :=
  (contDiffAt_const (c := d.freq)).smul ((cd_wav h.reg.sliced h.nz).comp a
    (f := fun z => (met d.g (pos d z), (run d z).2)) h.data)

lemma cd_factor : ContDiffAt ℝ 2 (factor d) a :=
  contDiffAt_const.mul ((cd_aff h.reg.sliced h.nz).comp a
    (f := fun z => (met d.g (pos d z), (run d z).2)) h.data)

lemma cd_T : ContDiffAt ℝ 2 (T d) a :=
  (cd_tang h.reg.sliced h.nz).comp a (f := fun z => (met d.g (pos d z), (run d z).2)) h.data

lemma cd_ki (i) : ContDiffAt ℝ 2 (fun z => (k d z i : ℂ)) a :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp h.cd_k i)

lemma slide_k (i) : slide (fun z => (k d z i : ℂ)) a = forceVec d a i :=
  (Matches.partial_time ((h.cd_ki i).differentiableAt (by decide))).unique
    ((Complex.ofRealCLM.comp (.proj i : V 4 →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt _ h.dk)

lemma slide_pos (p : DifferentiableAt ℝ φ (pos d a)) :
    slide (fun z => φ (pos d z)) a = cv (T d a) ⬝ᵥ df φ (pos d a) := by
  have e := (Matches.partial_time (p.comp _ h.diff)).unique (p.hasFDerivAt.comp_hasDerivAt _ h.dz)
  simp only [Function.comp_def, fderiv_apply_eq_sum_pd, Complex.real_smul] at e
  exact e

lemma tangent : T d a ⬝ᵥ k d a = 0 := by
  rw [ks]
  rw [T, dotProduct_smul, dotProduct_comm, wav_tang h.reg.sliced h.nz, smul_zero]

lemma raise :
    (met d.g (pos d a))⁻¹ *ᵥ k d a = factor d a • T d a := by
  rw [ks]
  rw [mulVec_smul, raise_wav h.reg.sliced h.nz, smul_smul]; rfl

lemma slope_eq (i) : slope d (pos d a) i (cv (k d a)) +
     2 * (factor d a : ℂ) * slide (fun z => (k d z i : ℂ)) a = 0 := by
  rw [h.slide_k, slope]
  have e : pd i (dual d) (pos d a) = cx (pd i (fun y => (met d.g y)⁻¹) (pos d a)) :=
    pd_clm_comp cxL ((cd_inv h.reg).differentiableAt (by decide))
  rw [e, ← cv_mulVec, cv_dot]
  norm_cast
  change bil _ _ _ + _ = 0
  rw [ks, bil_smul_smul, forceVec, Pi.smul_apply, smul_eq_mul, factor, pushCov_apply h.reg h.nz]
  field_simp [(aff_neg h.reg.sliced h.nz).ne]
  ring

lemma initial (p : DifferentiableAt ℝ φ (pos d a)) (v : Phase) :
    fderiv ℝ (fun z => φ (pos d z)) a (0, v) =
    cv (jac d a v).1 ⬝ᵥ fun i : Space => pd i.succ φ (pos d a) := by
  obtain ⟨q, l⟩ := a
  obtain ⟨c, rfl, e⟩ := exists_curve l v
  have hd := (phaseD_deriv h.lives.cd1).comp_hasDerivAt 0 e
  have e₁ := (p.comp _ h.diff).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ q).prodMk e)
  have e₂ := p.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ q).tx hd.fst)
  change fderiv ℝ (φ ∘ pos d) _ _ = _
  rw [e₁.unique e₂, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ, zero_smul, zero_add, Complex.real_smul]
  rfl

lemma contact (p : DifferentiableAt ℝ φ (pos d a))
    (hs : ∀ i : Space, pd i.succ φ (pos d a) = k d a i.succ) (v : Phase) :
    fderiv ℝ (fun z => φ (pos d z)) a (0, v) = ((d.freq * taut a.2 v : ℝ) : ℂ) := by
  rw [h.initial p]; simp only [hs]
  change cv _ ⬝ᵥ cv (sp (k d a)) = _
  rw [cv_dot, dotProduct_comm, sp_k, smul_dotProduct, ← h.lives.taut_ray]; rfl

lemma initial_k (i : Space) (v : Phase) :
    fderiv ℝ (fun z => (k d z i.succ : ℂ)) a (0, v) = d.freq * ((jac d a v).2 i : ℂ) := by
  obtain ⟨q, l⟩ := a
  obtain ⟨c, rfl, e⟩ := exists_curve l v
  have hd := (phaseD_deriv h.lives.cd1).comp_hasDerivAt 0 e
  have e₁ := ((h.cd_ki i.succ).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ q).prodMk e)
  have e₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_pi.mp hd.snd i).const_mul d.freq)
  rw [← Complex.ofReal_mul]
  exact e₁.unique e₂
end Plot
end

/-! ## Jacobi columns -/

abbrev Mat := Matrix Space Space ℂ
abbrev Seeds := Space → Seed

section
variable (d : BeamPath) (s : Seeds) (q : ℝ)

def U : Mat := of fun i j =>
  (jac d (base d q) (s j).1).1 i + Complex.I * ((jac d (base d q) (s j).2).1 i : ℂ)

def P : Mat := of fun i j =>
  d.freq * ((jac d (base d q) (s j).1).2 i + Complex.I * ((jac d (base d q) (s j).2).2 i : ℂ))

end
variable {s : Seeds}

lemma Plot.variation (h : Plot d (base d q)) (s : Seeds) (j)
    (p : DifferentiableAt ℝ φ (d.center q)) :
    changeD (s j) (fun z => φ (pos d z)) (base d q) =
    ∑ i : Space, pd i.succ φ (d.center q) * U d s q i j := by
  rw [changeD, h.initial p, h.initial p]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [cv, U, of_apply]
  rw [show pos d (base d q) = d.center q from rfl]
  ring

lemma Plot.vertical (h : Plot d (base d q)) (s : Seeds) (i j : Space) :
    changeD (s j) (fun z => (k d z i.succ : ℂ)) (base d q) = P d s q i j := by
  rw [changeD, h.initial_k, h.initial_k, P, of_apply]; ring

structure Sheet (d : BeamPath) (s : Seeds) (φ : PhaseField) : Prop where
  plot {q : ℝ} : q ∈ d.interval → Plot d (base d q)
  unit {q : ℝ} : q ∈ d.interval → (U d s q).det ≠ 0
  cd {q : ℝ} : q ∈ d.interval → ContDiffAt ℝ 3 φ (pos d (base d q))
  zero {q : ℝ} : q ∈ d.interval → φ (d.center q) = 0
  space {q : ℝ} : q ∈ d.interval → ∀ i : Space, pd i.succ φ (d.center q) = d.covector q i.succ
  matrix {q : ℝ} : q ∈ d.interval → (of fun i j : Space => pd j.succ (pd i.succ φ) (d.center q))
     * U d s q = P d s q

namespace Sheet

variable (a : Sheet d s φ) (t : q ∈ d.interval) (j : Space)
include a t

lemma sp_match (i : Space) :
    Matches (s j) (base d q) (fun z => pd i.succ φ (pos d z)) (fun z => (k d z i.succ : ℂ)) := by
  have h := a.plot t
  have p := ((a.cd t).pd (m := 2) i.succ le_rfl).differentiableAt (by decide)
  refine ⟨p.comp _ h.diff, (h.cd_ki _).differentiableAt (by decide), a.space t i, ?_⟩
  rw [h.variation s j p, h.vertical, ← a.matrix t]; rfl

lemma slide_match :
    Matches (s j) (base d q) (slide (fun z => φ (pos d z))) (fun _ => 0) := by
  let u := fun v => ((d.freq * taut (base d q).2 v : ℝ) : ℂ)
  apply Matches.drift (((a.cd t).of_le (show (2 : ℕ∞ω) ≤ 3 by decide)).comp _ (a.plot t).cd)
    0 (u (s j).1 + Complex.I * u (s j).2)
  filter_upwards [isOpen_Ioo.mem_nhds t] with x hx
  have e := (a.plot hx).contact ((a.cd hx).differentiableAt (by decide)) (a.space hx)
  exact ⟨a.zero hx, congrArg₂ (· + Complex.I * ·) (e _) (e _)⟩

lemma gradient (i : Ix) :
    Matches (s j) (base d q) (fun z => pd i φ (pos d z)) (fun z => (k d z i : ℂ)) := by
  induction i using Fin.cases with
  | succ i => exact a.sp_match t j i
  | zero =>
    have h := a.plot t
    have b (i) : DifferentiableAt ℝ (fun z => (T d z i : ℂ)) (base d q) :=
      Complex.ofRealCLM.differentiableAt.comp _
        ((contDiffAt_pi.mp h.cd_T i).differentiableAt (by decide))
    refine ((a.slide_match t j).add ((Matches.const (-1)).mul (.sum fun i : Space =>
       (.refl (b i.succ) : Matches _ _ _ _).mul (a.sp_match t j i)))).congr ?_ ?_
    · filter_upwards [h.near,
        h.cd.continuousAt.eventually ((a.cd t).eventually (by decide))] with z u p
      rw [u.slide_pos (p.differentiableAt (by decide)), dotProduct, Fin.sum_univ_succ]
      simp [cv, df, T]
    · filter_upwards [h.near] with z u
      rw [← Complex.ofReal_zero, ← u.tangent, ← cv_dot, dotProduct, Fin.sum_univ_succ]
      simp [cv, T]

lemma ray (i : Ix) : pd i φ (d.center q) = d.covector q i := (a.gradient t 0 i).value

lemma slope_match (i) :
    Matches (s j) (base d q) (fun z => slope d (pos d z) i (df φ (pos d z)))
      (fun z => slope d (pos d z) i (cv (k d z))) := by
  have h := a.plot t
  have p := (((cd_dual h.reg).pd (m := 1) i le_rfl).differentiableAt (by decide)).comp _ h.diff
  unfold slope mulVec dotProduct
  exact .sum fun l => (a.gradient t j l).mul (.sum fun m =>
    (Matches.refl ((entryLinearMap ℝ ℂ l m).toContinuousLinearMap.differentiableAt.comp _ p)).mul
      (a.gradient t j m))

lemma sharp_match (i) :
    Matches (s j) (base d q) (fun z => sharp d φ (pos d z) i)
      (fun z => (dual d (pos d z) *ᵥ cv (k d z)) i) := by
  have h := a.plot t
  have p := ((cd_dual h.reg).differentiableAt (by decide)).comp _ h.diff
  exact .sum fun m => (Matches.refl
     ((entryLinearMap ℝ ℂ i m).toContinuousLinearMap.differentiableAt.comp _ p)).mul
       (a.gradient t j m)

lemma drift_match {f : PhaseField} {v : Label → ℂ}
    (p : ContDiffAt ℝ 2 f (pos d (base d q)))
    (e : Matches (s j) (base d q) (slide (fun z => f (pos d z))) v) :
    Matches (s j) (base d q) (fun z => drift d φ f (pos d z))
      (fun z => 2 * (factor d z : ℂ) * v z) := by
  have h := a.plot t
  have e₂ := ((Matches.const 2).mul (.refl (Complex.ofRealCLM.differentiableAt.comp _
     (h.cd_factor.differentiableAt (by decide))))).mul e
  have e₁ := (Matches.const 2).mul (.sum fun i => (a.sharp_match t j i).mul
    (.refl (((p.pd (m := 1) i le_rfl).differentiableAt (by decide)).comp _ h.diff)))
  refine e₁.trans (e₂.congr ?_ <| .of_forall fun _ => rfl)
  filter_upwards [h.near, h.cd.continuousAt.eventually (p.eventually (by decide))] with z b g
  change 2 * ((dual d _ *ᵥ cv (k d z)) ⬝ᵥ df f (pos d z)) = _
  rw [dual, ← cv_mulVec, b.raise, cv_smul, smul_dotProduct, smul_eq_mul,
    b.slide_pos (g.differentiableAt (by decide)), ← mul_assoc]
  rfl

lemma pd_match (i) : Matches (s j) (base d q)
    (fun z => pd i (energy d φ) (pos d z)) (fun _ => 0) := by
  have h := a.plot t
  have p := (a.cd t).pd (m := 2) i le_rfl
  have e := Matches.time (s := s j) (p.comp _ h.cd) (h.cd_ki i)
    (Eventually.mono (show ∀ᶠ x in 𝓝 q, x ∈ d.interval from isOpen_Ioo.mem_nhds t)
     fun _ hx => a.gradient hx j i)
  refine ((a.slope_match t j i).add (a.drift_match t j p e)).congr ?_
    (h.near.mono fun _ b => (b.slope_eq i).symm)
  filter_upwards [h.near, h.cd.continuousAt.eventually ((a.cd t).eventually (by decide))] with _ b g
  exact pd_energy b.reg g i

lemma vanish {f : PhaseField} (p : DifferentiableAt ℝ f (d.center q))
    (e : ∀ j, Matches (s j) (base d q) (fun z => f (pos d z)) (fun _ => 0)) :
    Van 2 f (d.center q) := by
  let v := fun i : Space => pd i.succ f (d.center q)
  have b : v ᵥ* U d s q = 0 := by
    funext j
    exact ((a.plot t).variation s j p).symm.trans ((e j).deriv.trans (Matches.cd_const _))
  have c : v = 0 := by
    rw [← vecMul_one v, ← mul_nonsing_inv (U d s q) (isUnit_iff_ne_zero.mpr (a.unit t)),
      ← vecMul_vecMul, b, zero_vecMul]
  exact ⟨(e 0).value, fun i => ⟨congrFun c i, fun _ => trivial⟩⟩

lemma null : energy d φ (pos d (base d q)) = 0 := by
  have h := a.plot t
  have e : df φ (pos d (base d q)) = cv (k d (base d q)) :=
    funext fun i => a.ray t i
  rw [energy, sharp, dual, e, ← cv_mulVec, h.raise, cv_dot, dotProduct_smul,
    dotProduct_comm, h.tangent, smul_zero,
     Complex.ofReal_zero]

lemma van_energy : Van 3 (energy d φ) (d.center q) :=
  ⟨a.null t, fun i => a.vanish t
    (((cd_energy (a.plot t).reg (a.cd t)).pd (m := 1) _ le_rfl).differentiableAt (by decide))
    (fun j => a.pd_match t j _)⟩

end Sheet

lemma df_scaled (φ : PhaseField) (y : V 4) :
    Carrier.zeta φ y = (rad y : ℂ) • df φ y := by
  funext i; simp [Carrier.zeta, D, df, Complex.real_smul]

lemma eik_eq (d : BeamPath) (φ : PhaseField) (y : V 4) :
    eik d.g φ y = (rad y : ℂ) ^ 2 * energy d φ y := by
  change Carrier.zeta _ _ ⬝ᵥ (dual d y *ᵥ Carrier.zeta _ _) = _
  rw [df_scaled, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]; rfl

lemma wind_eq (d : BeamPath) (φ : PhaseField) (y : V 4) i :
    wind d φ i y = (2 * rad y : ℂ) * sharp d φ y i := by
  rw [wind, Carrier.vel, df_scaled, mulVec_smul, smul_smul]; rfl

lemma adv_eq (d : BeamPath) (φ f : PhaseField) (y : V 4) :
    adv (wind d φ) f y = (rad y : ℂ) ^ 2 * drift d φ f y := by
  rw [adv, drift, dotProduct, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [wind_eq, smul_eq_mul, D, Complex.real_smul, df]; ring

section
variable {x : V 4} {f g : PhaseField}

lemma scale2 (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : Van 2 g x) : Van 2 (fun y => f y * g y) x :=
  ⟨by simp only [v.1, mul_zero],
    fun i => ⟨by rw [pd_fun_mul hf hg, v.1, (v.2 i).1]; ring, fun _ => trivial⟩⟩

lemma plus2 (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (u : Van 2 f x) (v : Van 2 g x) : Van 2 (fun y => f y + g y) x :=
  ⟨by simp only [v.1, u.1, zero_add],
    fun i => ⟨by rw [pd_fun_add hf hg, (v.2 i).1, (u.2 i).1, zero_add], fun _ => trivial⟩⟩

lemma scale3 (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (v : Van 3 g x) : Van 3 (fun y => f y * g y) x := by
  refine ⟨by simp only [v.1, mul_zero], fun i => ?_⟩
  have a := hf.differentiableAt (by decide)
  have b := hg.differentiableAt (by decide)
  have c := (hf.pd (m := 1) i.succ le_rfl).differentiableAt (by decide)
  have d := (hg.pd (m := 1) i.succ le_rfl).differentiableAt (by decide)
  apply (plus2 (c.mul b) (a.mul d) (scale2 c b v.lower) (scale2 a d (v.2 i))).congr
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with _ u w
  exact pd_fun_mul (u.differentiableAt (by decide)) (w.differentiableAt (by decide))

lemma cd_r2 : ContDiffAt ℝ 2 (fun y => (rad y : ℂ) ^ 2) x := by
  simp only [← Complex.ofReal_pow, rad_sq]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_id.dotProduct contDiffAt_id)

end

lemma Sheet.eik_van (a : Sheet d s φ) (t : q ∈ d.interval) : Van 3 (eik d.g φ) (d.center q) :=
  (scale3 cd_r2 (cd_energy (a.plot t).reg (a.cd t)) (a.van_energy t)).congr
    (.of_forall (eik_eq d φ))

/-- Scalar moving coordinates. -/
structure Screen (d : BeamPath) (s : Seeds) (w : Axis) : Prop where
  cd (i) {q : ℝ} : q ∈ d.interval → ContDiffAt ℝ 2 (w i) (pos d (base d q))
  zero (i) {q : ℝ} : q ∈ d.interval → w i (d.center q) = 0
  pd (i j : Space) {q : ℝ} : q ∈ d.interval → pd j.succ (w i) (d.center q) = (U d s q)⁻¹ i j

lemma Sheet.moving (a : Sheet d s φ) {w : Axis} (b : Screen d s w)
    (t : q ∈ d.interval) (i) :
    Van 2 (adv (wind d φ) (w i)) (d.center q) := by
  have e (j) : Matches (s j) (base d q) (fun z => drift d φ (w i) (pos d z)) (fun _ => 0) := by
    refine (a.drift_match t j (b.cd i t) (Matches.drift ((b.cd i t).comp _ (a.plot t).cd)
      0 ((1 : Mat) i j) ?_)).congr (.of_forall fun _ => rfl) (.of_forall fun _ => (mul_zero _).symm)
    filter_upwards [isOpen_Ioo.mem_nhds t] with u k
    refine ⟨b.zero i k, ?_⟩
    refine ((a.plot k).variation s j ((b.cd i k).differentiableAt (by decide))).trans ?_
    rw [← nonsing_inv_mul (U d s u) (isUnit_iff_ne_zero.mpr (a.unit k)), mul_apply]
    exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (b.pd i l k)
  have c : DifferentiableAt ℝ (drift d φ (w i)) (pos d (base d q)) := by
    have g : DifferentiableAt ℝ (df (w i)) (pos d (base d q)) :=
      differentiableAt_pi.mpr fun l =>
        ((b.cd i t).pd (m := 1) l le_rfl).differentiableAt (by decide)
    exact (differentiableAt_const (2 : ℂ)).mul (((dot (n := Ix)).differentiableAt.comp _
      ((cd_sharp (a.plot t).reg (a.cd t)).differentiableAt (by decide))).clm_apply g)
  exact (scale2 (cd_r2.differentiableAt (by decide)) c (a.vanish t c e)).congr
    (.of_forall (adv_eq d φ _))

/-! ## Normalizing the real part of the covariant Hessian -/
section
open SmoothBranching.Coord

lemma Plot.metric {z} (h : Plot d z) : IsMetricAt 1 (met d.g) (pos d z) :=
  ⟨h.reg.cd.of_le (by decide), h.reg.sliced_near.mono fun _ g => g.isSymm, h.reg.sliced.det_ne⟩

private lemma ext_slice (v : V 4) (e : v 0 = 1) (P : V 4 → Prop)
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ (c : ℝ) x, P x → P (c • x))
    (h : P v) (g : ∀ i : Space, P (Pi.single i.succ 1)) (x : V 4) : P x := by
  let y := x - x 0 • v
  have hy : y 0 = 0 := by simp [y, e]
  have hp : P 0 := by simpa using mul 0 v h
  have r : y = ∑ i, y i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [← show y + x 0 • v = x from sub_add_cancel .., r]
  refine add _ _ (Finset.sum_induction _ _ add hp (fun i _ => ?_)) (mul _ _ h)
  induction i using Fin.cases with
  | zero => rwa [hy, zero_smul]
  | succ i => exact mul _ _ (g i)

variable [CurvatureAPI]

lemma Plot.parallel {z} (h : Plot d z) (v : V 4) :
    forceVec d z ⬝ᵥ v =
    k d z ⬝ᵥ christApply (met d.g) (pos d z) (T d z) v := by
  have e (u : V 4) : k d z ⬝ᵥ u = factor d z * bil (met d.g (pos d z)) u (T d z) := by
    rw [← bil_smul_right, ← h.raise, bil, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.metric.det_ne),
      one_mulVec, dotProduct_comm]
  rw [e, h.metric.christApply_symm, forceVec, smul_dotProduct, pushCov_dot h.reg h.nz,
    hamVar, h.metric.bil_fderiv]
  rw [bil_comm h.metric.isSymm (tang _ _)]
  unfold T factor
  rw [smul_eq_mul]
  ring

namespace Sheet

variable (a : Sheet d s φ) (t : q ∈ d.interval)
include a t

omit [CurvatureAPI] in
lemma fd (v : V 4) : fderiv ℝ φ (d.center q) v = ((d.covector q ⬝ᵥ v : ℝ) : ℂ) := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  simp [a.ray t, Complex.real_smul, dotProduct]

lemma tangent (v : V 4) :
    (fderiv ℝ (fderiv ℝ φ) (d.center q) (T d (base d q)) v).re =
    d.covector q ⬝ᵥ christApply (met d.g) (d.center q) (T d (base d q)) v := by
  have h := a.plot t
  have e := ((((a.cd t).fderiv_right (m := 2) le_rfl).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt _ h.dz).clm_apply
    (hasDerivAt_const _ v)
  have k := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (h.dk.dotProduct (hasDerivAt_const _ v))
  rw [map_zero, add_zero] at e
  rw [dotProduct_zero, add_zero, h.parallel] at k
  exact congrArg Complex.re (e.unique (k.congr_of_eventuallyEq (by
     filter_upwards [isOpen_Ioo.mem_nhds t] with _ b; exact a.fd b v)))

lemma real_hess
    (space : ∀ i j : Space,
      (pd i.succ (pd j.succ φ) (d.center q)).re =
      d.covector q ⬝ᵥ christApply (met d.g) (d.center q) (Pi.single i.succ 1) (Pi.single j.succ 1))
        (v w : V 4) :
    (fderiv ℝ (fderiv ℝ φ) (d.center q) v w).re =
    d.covector q ⬝ᵥ christApply (met d.g) (d.center q) v w := by
  let P := fun v w => (fderiv ℝ (fderiv ℝ φ) (d.center q) v w).re =
                       d.covector q ⬝ᵥ christApply (met d.g) (d.center q) v w
  have p : ContDiffAt ℝ 2 φ (d.center q) := (a.cd t).of_le (by decide)
  have g : IsMetricAt 1 (met d.g) (d.center q) := (a.plot t).metric
  have sym {x y} : P x y → P y x := by
    intro e; unfold P
    rw [p.isSymmSndFDerivAt (by simp) y x, g.christApply_symm]; exact e
  have all (x) (h : ∀ i : Space, P x (Pi.single i.succ 1)) : ∀ y, P x y := by
    refine ext_slice (T d (base d q)) rfl (P x) ?_ ?_ (sym (a.tangent t x)) h <;> unfold P
    · intro u v e f; rw [map_add, Complex.add_re, e, f, christApply_add_right, dotProduct_add]
    · intro c u e; simp [e, christApply_smul_right, dotProduct_smul]
  exact all v (fun i => sym (all _ (fun j => by simpa [pd_pd_eq p] using space i j) v)) w

end Sheet
end

/-! ## The transported density -/

def web (w : Axis) (x : V 4) : Mat := of fun i j => D j.succ (w i) x

def volume (d : BeamPath) (c : Speed) (w : Axis) (q : ℝ) :=
  ‖c 0 (d.center q) / (web w (d.center q)).det‖

section
variable {t : ℝ}

lemma quotient {f g : ℝ → ℂ} {a b : ℂ}
    (hf : Rate t f (f q * a) q) (hg : Rate t g (g q * b) q) (nz : g q ≠ 0) :
    Rate t (fun z => f z / g z) (f q / g q * (a - b)) q := by
  unfold Rate
  convert! HasDerivAt.div hf hg nz using 1
  simp only [Complex.real_smul]
  field_simp

lemma size {f : ℝ → ℂ} {a} (hf : Rate t f (f q * a) q) (nz : f q ≠ 0) :
    Rate t (fun z => ‖f z‖) (‖f q‖ * a.re) q := by
  have x := hf.post Complex.reCLM.hasFDerivAt
  have y := hf.post Complex.imCLM.hasFDerivAt
  have h : Rate t (fun z => Complex.normSq (f z)) (2 * Complex.normSq (f q) * a.re) q := by
    convert! (x.smul x).add (y.smul y) using 1
    simp [Complex.normSq_apply]
    ring
  rw [show (fun z => ‖f z‖) = _ from funext fun z => Complex.norm_def (f z)]
  convert h.sqrt (by simpa using nz) using 1
  rw [← Complex.norm_def, Complex.normSq_eq_norm_sq]
  field_simp [nz]

-- As in Man.CoordsMatrix, here over ℂ.

noncomputable def determinant : ContinuousMultilinearMap ℂ (fun _ : Space => Space → ℂ) ℂ :=
  ⟨detRowAlternating.toMultilinearMap, (continuous_id (X := Mat)).matrix_det⟩

lemma det_rate {A : ℝ → Mat} {F : Mat} (h : Rate t A (A q * F) q) :
    Rate t (fun z => (A z).det) ((A q).det * F.trace) q := by
  change Rate _ (fun z => determinant (fun i => A z i)) _ _
  have b : Rate t (fun z i => A z i) (fun i => (A q * F) i) q := h
  have p := b.post ((determinant.hasFDerivAt _).restrictScalars ℝ)
  have e : ((A q * F) * (A q).adjugate).trace = (A q).det * F.trace := by
    rw [trace_mul_comm, ← mul_assoc, adjugate_mul, Matrix.smul_mul,
      one_mul, trace_smul, smul_eq_mul]
  rw [← e]
  convert p using 1
  change _ = determinant.linearDeriv (fun i => A q i) (fun i => (A q * F) i)
  rw [ ContinuousMultilinearMap.linearDeriv_apply]
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((A q).updateRow i ((A q * F) i)).det = _
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  exact dotProduct_comm _ _

end

section
variable {x : V 4} {c : Speed} {w : Axis} {f : PhaseField}

def radialSpeed (c : Speed) (x : V 4) : ℂ :=
  ∑ i, (dir x i : ℂ) * c i x

def strain (c : Speed) (x : V 4) : Mat :=
  radialSpeed c x • (1 : Mat) -
  of fun i j => D j.succ (c i.succ) x - c i.succ x * (D j.succ (c 0) x / c 0 x)

lemma strain_trace (nz : c 0 x ≠ 0) :
    adv c (c 0) x / c 0 x - (strain c x).trace = expandRate c x := by
  have e : expandRate c x = (∑ i, D i (c i) x) - 3 * radialSpeed c x := by
    simp [expandRate, radialSpeed, Finset.sum_sub_distrib,
      Complex.real_smul, Finset.mul_sum, mul_assoc]
  rw [adv, strain, trace_sub, trace_smul, trace_one, e, Fin.sum_univ_succ,
    Fin.sum_univ_succ (fun i => D i (c i) x),
    add_div, smul_eq_mul, mul_div_cancel_left₀ _ nz, Finset.sum_div]
  simp only [trace, diag_apply, of_apply, smul_eq_mul, Finset.sum_sub_distrib,
    mul_div_assoc, Fintype.card_fin]
  ring

lemma transverse (j : Ix) (nz : c 0 x ≠ 0) (e : adv c f x = 0) :
    ∑ i, D j (c i) x * D i f x =
    ∑ i : Space, D i.succ f x * (D j (c i.succ) x - c i.succ x * (D j (c 0) x / c 0 x)) := by
  let a := D j (c 0) x / c 0 x
  conv_lhs => rw [← sub_zero (∑ i, D j (c i) x * D i f x), ← mul_zero a, ← e, adv,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  dsimp only [a]
  rw [smul_eq_mul, ← mul_assoc (_ / _), div_mul_cancel₀ _ nz, sub_self, zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring

lemma variation (hx : x ∈ X) (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (hf : ContDiffAt ℝ 2 f x) (j : Ix) :
    adv c (D j f) x =
    radialSpeed c x * D j f x - (∑ i, D j (c i) x * D i f x) +
    D j (adv c f) x - dir x j * adv c f x := by
  unfold adv radialSpeed
  rw [D_sum (f := fun i x => c i x • D i f x) (fun i => (hc i).smul (D_diff hx hf)),
    Finset.sum_mul, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_csmul (hc _) (D_diff hx hf), D_D hx hf, D_D hx hf, D2_symm hf]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

lemma strain_web (hx : x ∈ X) (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (nz : c 0 x ≠ 0) (i j : Space)
    (hf : ContDiffAt ℝ 2 (w i) x) (e : Van 2 (adv c (w i)) x) :
    adv c (D j.succ (w i)) x = (web w x * strain c x) i j := by
  have b : D j.succ (adv c (w i)) x = 0 := by rw [D, (e.2 j).1, smul_zero]
  rw [variation hx hc hf, b, e.1, add_zero, mul_zero, sub_zero, transverse _ nz e.1,
      strain, Matrix.mul_sub, Matrix.mul_smul, mul_one]
  rfl

lemma density_volume (hx : d.center q ∈ X) (hc : ∀ i, DifferentiableAt ℝ (c i) (d.center q))
    (t : Tangent d c q) (nz : c 0 (d.center q) ≠ 0)
    (hw : ∀ i, ContDiffAt ℝ 2 (w i) (d.center q))
    (e : ∀ i, Van 2 (adv c (w i)) (d.center q))
    (h : (web w (d.center q)).det ≠ 0) :
    density d c (volume d c w) q := by
  have e₁ : Rate (tick d c q) (fun z => web w (d.center z))
      (web w (d.center q) * strain c (d.center q)) q := by
    let r : ℝ := (tick d c q)⁻¹
    change HasDerivAt (fun z i j => D j.succ (w i) (d.center z))
      (fun i j => r • (web w (d.center q) * strain c (d.center q)) i j) q
    apply hasDerivAt_pi.mpr; intro i
    apply hasDerivAt_pi.mpr; intro j
    rw [← strain_web hx hc nz i j (hw i) (e i)]
    exact t.rate (D_diff hx (hw i))
  unfold density volume
  rw [← strain_trace nz]
  refine size (quotient (a := _ / _) ?_ (det_rate e₁) h) (div_ne_zero nz h)
  rw [mul_div_cancel₀ _ nz]
  exact t.rate (hc 0)

end

/-! ## Symplectic algebra -/

structure Frame (X P : Mat) : Prop where
  lagrangian : Xᵀ * P = Pᵀ * X
  positive : Xᴴ * P - Pᴴ * X = (2 * Complex.I) • (1 : Mat)

abbrev Col := Space → ℂ

namespace Bundle

abbrev Start := Space → Phase

section
variable (d : BeamPath) (a : Start) (q : ℝ)

def colX : Mat := of fun i j => (jac d (base d q) (a j)).1 i
def colP : Mat := of fun i j => d.freq * ((jac d (base d q) (a j)).2 i : ℂ)

lemma star_X : (colX d a q)ᴴ = (colX d a q)ᵀ := by ext; simp [colX]
lemma star_P : (colP d a q)ᴴ = (colP d a q)ᵀ := by ext; simp [colP]
end

def form (x p y q : Mat) := xᵀ * q - pᵀ * y

lemma form_left (x p x' p' y q : Mat) (c : ℂ) :
    form (x + c • x') (p + c • p') y q = form x p y q + c • form x' p' y q := by
  simp only [form, transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul, smul_sub]; abel

lemma form_right (x p y q y' q' : Mat) (c : ℂ) :
    form x p (y + c • y') (q + c • q') = form x p y q + c • form x p y' q' := by
  simp only [form, Matrix.mul_add, Matrix.mul_smul, smul_sub]; abel

lemma real_form (a b : Start) (h : Plot d (base d q)) :
    form (colX d a q) (colP d a q) (colX d b q) (colP d b q) =
    of fun i j => d.freq * (dtaut (b j) (a i) : ℂ) := by
   refine Matrix.ext fun i j => ?_
   have e : dtaut (b j) (a i) = dtaut (jac d (base d q) (b j)) (jac d (base d q) (a i)) :=
     (h.lives.symplectic _ _).symm
   rw [of_apply, e]
   simp only [form, Matrix.sub_apply, mul_apply, transpose_apply,
     colX, colP, of_apply, dtaut, taut, dotProduct]
   push_cast
   simp only [mul_sub, Finset.mul_sum]
   exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ => by ring)
       (Finset.sum_congr rfl fun _ _ => by ring)

section
variable (d : BeamPath) (s : Seeds) (q : ℝ)

lemma U_col : U d s q = colX d (fun i => (s i).1) q + Complex.I • colX d (fun i => (s i).2) q := rfl

lemma P_col : P d s q = colP d (fun i => (s i).1) q + Complex.I • colP d (fun i => (s i).2) q := by
  refine Matrix.ext fun i j => ?_
  simp [P, colP]; ring

end

lemma frame {r} (h : Plot d (base d q)) (g : Plot d (base d r))
    (a : Frame (U d s r) (P d s r)) : Frame (U d s q) (P d s q) where
  lagrangian := by
    apply sub_eq_zero.mp
    rw [← sub_eq_zero.mpr a.lagrangian]
    change form _ _ _ _ = form _ _ _ _
    simp only [U_col, P_col, form_left, form_right, real_form _ _ h, real_form _ _ g]
  positive := by
    rw [← a.positive]
    simp only [U_col, P_col, conjTranspose_add, conjTranspose_smul,
      star_X, star_P, ← transpose_smul, ← transpose_add]
    change form _ _ _ _ = form _ _ _ _
    simp only [form_left, form_right, real_form _ _ h, real_form _ _ g]

end Bundle

def graph (X Y : Mat) := Y * X⁻¹

namespace Frame

variable {X Y : Mat} (h : Frame X Y)
include h

lemma bound (z : Col) : ‖z‖ ^ 2 ≤ (star (X *ᵥ z) ⬝ᵥ (Y *ᵥ z)).im := by
  let u := star (X *ᵥ z) ⬝ᵥ (Y *ᵥ z)
  let s := ∑ i, ‖z i‖ ^ 2
  have e : star z ⬝ᵥ z = (s : ℂ) := by
    simp only [s, dotProduct, ← Complex.normSq_eq_norm_sq,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rfl
  have a : u - star u = (2 * Complex.I) * s := by
    unfold u
    rw [← Matrix.star_dotProduct, star_mulVec, star_mulVec,
      ← dotProduct_mulVec, ← dotProduct_mulVec,
      ← dotProduct_sub, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, h.positive,
      smul_mulVec, one_mulVec, dotProduct_smul, e, smul_eq_mul]
  have b := congrArg Complex.im a
  simp at b
  have c : u.im = s := by linarith only [b]
  change _ ≤ u.im
  rw [c, ← Real.le_sqrt (norm_nonneg _) (by unfold s; positivity)]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma det : X.det ≠ 0 := by
  intro e
  obtain ⟨z, hz, r⟩ := exists_mulVec_eq_zero_iff.mpr e
  have b := h.bound z
  rw [r, star_zero, zero_dotProduct, Complex.zero_im] at b
  exact not_lt_of_ge b (pow_pos (norm_pos_iff.mpr hz) _)

lemma unit : IsUnit X.det := isUnit_iff_ne_zero.mpr h.det

lemma matrix : graph X Y * X = Y := by rw [graph, mul_assoc, nonsing_inv_mul _ h.unit, mul_one]

lemma graph_symm : (graph X Y).IsSymm := by
  have e := congrArg (fun Z => ((X⁻¹)ᵀ * Z) * X⁻¹) h.lagrangian
  rw [← mul_assoc, ← transpose_mul, mul_nonsing_inv _ h.unit, transpose_one, one_mul,
      mul_assoc, mul_assoc, mul_nonsing_inv _ h.unit, mul_one] at e
  unfold Matrix.IsSymm graph; rw [transpose_mul]; exact e.symm

lemma lower (z : Col) :
    ‖X⁻¹ *ᵥ z‖ ^2 ≤ (star z ⬝ᵥ (graph X Y *ᵥ z)).im := by
  have a := h.bound (X⁻¹ *ᵥ z)
  rw [mulVec_mulVec, mul_nonsing_inv X h.unit, one_mulVec, mulVec_mulVec] at a
  exact a

end Frame

lemma frame_eye (A : SmoothBranching.Mat 3 3) (h : A.IsSymm) :
    Frame 1 (cx A + Complex.I • (1 : Mat)) where
  lagrangian := by simp [← cx_transpose, h.eq]
  positive := by
    have e : (cx A)ᴴ = cx A := Matrix.ext fun i j => by
      simpa [cx] using congrArg Complex.ofReal (h.apply i j)
    simp [e, two_mul, add_smul]

/-! ## The initial graph and quadratic phase -/

section
variable (d : BeamPath)

def initial : SmoothBranching.Mat 3 3 :=
  of fun i j => d.covector (d.x 0) ⬝ᵥ
    Coord.christApply (met d.g) d.x (Pi.single i.succ 1) (Pi.single j.succ 1)

def seeds : Seeds := fun i =>
  ((Pi.single i 1, d.freq⁻¹ • (initial d)ᵀ i), (0, d.freq⁻¹ • Pi.single i 1))

def position := U d (seeds d)
def momentum := P d (seeds d)
def curvature (q : ℝ) := graph (position d q) (momentum d q)

lemma position_event : position d (d.x 0) = 1 := by
  ext
  simp [position, U, jac, base, seeds, phaseD_self,
    apply_ite Complex.ofReal, one_apply, Pi.single_apply]

lemma momentum_event (nz : d.freq ≠ 0) :
    momentum d (d.x 0) = cx (initial d) + Complex.I • (1 : Mat) := by
  refine Matrix.ext fun i j => ?_
  by_cases e : i = j <;>
   simp [momentum, P, jac, base, seeds, phaseD_self, cx, one_apply, Pi.single_apply, e] <;>
   field_simp [nz]

lemma curvature_event (nz : d.freq ≠ 0) :
    curvature d (d.x 0) = cx (initial d) + Complex.I • (1 : Mat) := by
  simp [curvature, graph, position_event, momentum_event d nz]

def displacement (y : V 4) : Col := cv (sp (y - d.center (y 0)))

def beam_phase (y : V 4) : ℂ :=
  cv (sp (d.covector (y 0))) ⬝ᵥ displacement d y +
    (displacement d y ⬝ᵥ (curvature d (y 0) *ᵥ displacement d y)) / 2

def axes (i : Space) (y : V 4) := ((position d (y 0))⁻¹ *ᵥ displacement d y) i

lemma disp_center (q) : displacement d (d.center q) = 0 := by
  rw [displacement, show d.center q 0 = q from rfl, sub_self, sp_zero]
  exact funext fun _ => Complex.ofReal_zero

end

section
variable {y : V 4}

def line (y : V 4) (i : Space) (t : ℝ) := y + t • Pi.single i.succ 1

lemma line_zero (y i) : line y i 0 = y := by simp [line]

lemma line_time (y i t) : line y i t 0 = y 0 := by
  simp [line, Ne.symm (Fin.succ_ne_zero _)]

lemma line_rate : ∀ (i : Space), HasDerivAt (line y i) (Pi.single i.succ 1) 0 := by
  intro i
  unfold line
  simpa only [one_smul] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i.succ 1 : V 4)).const_add y)

lemma line_disp (d : BeamPath) (y : V 4) (i t) :
    displacement d (line y i t) = displacement d y + (t : ℂ) • Pi.single i 1 := by
  rw [displacement, displacement, line_time, line, add_sub_right_comm,
    sp_add, sp_smul, cv_add, cv_smul]
  have e : cv (sp (Pi.single i.succ 1)) = Pi.single i 1 := by
    funext j; simp [cv, sp, Pi.single_apply, apply_ite Complex.ofReal]
  rw [e]

lemma line_row (d : BeamPath) (M : Mat) (y : V 4) (i j t) :
    (M *ᵥ displacement d (line y j t)) i = (M *ᵥ displacement d y) i + t * M i j := by
  rw [line_disp, mulVec_add, mulVec_smul]
  simp [mulVec]

lemma line_pd {f : PhaseField} (hf : DifferentiableAt ℝ f y) {i : Space} (a b c : ℂ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), f (line y i t) = a + t * (b + t * c)) :
    pd i.succ f y = b := by
  have p : HasDerivAt (fun t => f (line y i t)) (pd i.succ f y) 0 :=
     (show HasFDerivAt f (fderiv ℝ f y)
       (line y i 0) by rw [line_zero]; exact hf.hasFDerivAt).comp_hasDerivAt _ (line_rate i)
  have u : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    have e := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_id' (0 : ℝ))
    simp at e; exact e
  simpa using p.unique (((u.mul ((u.mul_const c).const_add b)).const_add a).congr_of_eventuallyEq h)

lemma axes_deriv (i j) (p : DifferentiableAt ℝ (axes d i) y) :
    pd j.succ (axes d i) y = (position d (y 0))⁻¹ i j :=
  line_pd p (axes d i y) _ 0
    (.of_forall fun t => by rw [axes, line_time, line_row, mul_zero, add_zero]; rfl)

lemma phase_deriv (p : DifferentiableAt ℝ (beam_phase d) y)
    (h : (curvature d (y 0)).IsSymm) (i : Space) :
    pd i.succ (beam_phase d) y =
    d.covector (y 0) i.succ + (curvature d (y 0) *ᵥ displacement d y) i := by
  refine line_pd p (beam_phase d y) _ (curvature d (y 0) i i / 2) (.of_forall fun t => ?_)
  have e : displacement d y ⬝ᵥ (curvature d (y 0) *ᵥ Pi.single i 1) =
     (curvature d (y 0) *ᵥ displacement d y) i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_single, mul_one]
  have e₂ : (curvature d (y 0) *ᵥ Pi.single i 1) i = curvature d (y 0) i i := by simp [mulVec]
  unfold beam_phase
  simp only [line_disp, line_time, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, single_dotProduct,
      dotProduct_single, e, e₂, smul_eq_mul, cv, sp]
  ring

lemma phase_second (p : ContDiffAt ℝ 3 (beam_phase d) y)
    (h : (curvature d (y 0)).IsSymm) (i j : Space) :
    pd j.succ (pd i.succ (beam_phase d)) y = curvature d (y 0) i j := by
  refine line_pd ((p.pd (m := 2) _ le_rfl).differentiableAt (by decide))
    (pd i.succ (beam_phase d) y) _ 0 ?_
  have a := (line_rate (y := y) j).continuousAt.tendsto
  rw [line_zero] at a
  filter_upwards [a.eventually (p.eventually (by decide))] with t b
  rw [phase_deriv (b.differentiableAt (by decide)) (by rwa [line_time]),
    phase_deriv (p.differentiableAt (by decide)) h, line_time, line_row]
  ring

end

structure Track (d : BeamPath) : Prop where
  event : d.x 0 ∈ d.interval
  freq : d.freq ≠ 0
  plot {q : ℝ} : q ∈ d.interval → Plot d (base d q)
  path {q : ℝ} : q ∈ d.interval → d.center q ∈ X

abbrev flow (d : BeamPath) := wind d (beam_phase d)
abbrev densityFn (d : BeamPath) := volume d (flow d) (axes d)

structure Ready (d : BeamPath) : Prop extends Track d where
  phase {q : ℝ} : q ∈ d.interval → ContDiffAt ℝ 3 (beam_phase d) (d.center q)
  cd_axes (i) {q : ℝ} : q ∈ d.interval → ContDiffAt ℝ 2 (axes d i) (d.center q)
  diff (i) {q : ℝ} : q ∈ d.interval → DifferentiableAt ℝ (flow d i) (d.center q)

variable [CurvatureAPI]

namespace Track

variable (a : Track d)
include a

lemma symm : (initial d).IsSymm := by
  have g := (a.plot a.event).metric
  rw [show pos d (base d (d.x 0)) = _ from d.center_event] at g
  refine Matrix.ext fun i j => ?_
  rw [initial, transpose_apply, of_apply, of_apply, g.christApply_symm]

lemma frame (t : q ∈ d.interval) : Frame (position d q) (momentum d q) := by
  have b : Frame (position d (d.x 0)) (momentum d (d.x 0)) := by
    rw [position_event, momentum_event _ a.freq]; exact frame_eye _ a.symm
  exact Bundle.frame (a.plot t) (a.plot a.event) b

lemma curved (t : q ∈ d.interval) : (curvature d q).IsSymm := (a.frame t).graph_symm

lemma positive {y : V 4} (t : y 0 ∈ d.interval) :
    ‖(position d (y 0))⁻¹ *ᵥ displacement d y‖ ^ 2 ≤ 2 * (beam_phase d y).im := by
  apply ((a.frame t).lower _).trans
  rw [beam_phase, displacement, cv_dot]
  have h (x : V 3) : star (cv x) = cv x := by ext; simp [cv]
  rw [h, curvature, Complex.add_im, Complex.ofReal_im, zero_add]
  simp
  linarith

end Track

namespace Ready

variable (a : Ready d)
include a

lemma pdpd (t : q ∈ d.interval) (i j : Space) :
    pd j.succ (pd i.succ (beam_phase d)) (d.center q) = curvature d q i j :=
  phase_second (a.phase t) (a.toTrack.curved t) i j

lemma sheet : Sheet d (seeds d) (beam_phase d) where
  plot := a.plot
  unit t := (a.toTrack.frame t).det
  cd t := a.phase t
  zero _ := by simp [beam_phase, disp_center]
  space t i := by
    rw [phase_deriv ((a.phase t).differentiableAt (by decide)) (a.toTrack.curved t), disp_center,
      mulVec_zero, Pi.zero_apply, add_zero]; rfl
  matrix {q} t := by
    simp only [a.pdpd t]
    exact (a.toTrack.frame t).matrix

omit [CurvatureAPI] in
lemma screen : Screen d (seeds d) (axes d) where
  cd i {_} t := a.cd_axes i t
  zero i {_} _ := by simp [axes, disp_center]
  pd i j {_} t := axes_deriv _ _ ((a.cd_axes i t).differentiableAt (by decide))

lemma hess : realHess d (beam_phase d) := by
  have e := a.sheet.real_hess a.event (fun i j => by
     rw [a.pdpd a.event, curvature_event _ a.freq, d.center_event]
     simpa [Matrix.one_apply, cx, apply_ite Complex.re, initial] using a.toTrack.symm.apply i j)
  rw [d.center_event] at e
  exact e

variable (t : q ∈ d.interval)
include t

omit [CurvatureAPI] in
lemma raised :
    (met d.g (d.center q))⁻¹ *ᵥ d.covector q = factor d (base d q) • T d (base d q) :=
  (a.plot t).raise

lemma velocity (i) :
    flow d i (d.center q) =
    (((2 * rad (d.center q) * factor d (base d q) * T d (base d q) i) : ℝ) : ℂ) := by
  have e : df (beam_phase d) (d.center q) = cv (d.covector q) := funext (a.sheet.ray t)
  rw [flow, wind_eq, sharp, dual, e, ← cv_mulVec, a.raised t]
  simp [cv, mul_assoc]

lemma tick_eq :
    tick d (flow d) q = rad (d.center q) * (2 * rad (d.center q) * factor d (base d q)) := by
  rw [tick, a.velocity t, T, tang_time, mul_one, Complex.ofReal_re]

omit [CurvatureAPI] in
lemma nonzero : factor d (base d q) ≠ 0 :=
  mul_ne_zero a.freq (aff_neg (a.plot t).reg.sliced (a.plot t).nz).ne

lemma tangent_axis : Tangent d (flow d) q := by
  have nz : rad (d.center q) ≠ 0 := (rad_pos_iff.mpr (a.path t)).ne'
  refine ⟨?_, fun i => by rw [a.velocity t, Complex.ofReal_re], ?_⟩
  · rw [a.tick_eq t]
    exact mul_ne_zero nz (mul_ne_zero (mul_ne_zero (by norm_num) nz) (a.nonzero t))
  rw [Rate, a.tick_eq t]
  suffices (rad (d.center q) * (2 * rad (d.center q) * factor d (base d q)))⁻¹ •
    (rad (d.center q) • fun i => (flow d i (d.center q)).re) = T d (base d q) by
      rw [this]; exact (a.plot t).dz
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, a.velocity t, Complex.ofReal_re]
  field_simp [a.nonzero t]

omit [CurvatureAPI] in
lemma web_eq :
    web (axes d) (d.center q) = (rad (d.center q) : ℂ) • (position d q)⁻¹ := by
  ext
  rw [web, of_apply, D, a.screen.pd _ _ t, Complex.real_smul]
  rfl

lemma web_nonzero : (web (axes d) (d.center q)).det ≠ 0 := by
  rw [a.web_eq t, det_smul, det_nonsing_inv]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (rad_pos_iff.mpr (a.path t)).ne'))
    (by simp [(a.toTrack.frame t).det, Ring.inverse_eq_inv])

lemma density_rate : density d (flow d) (densityFn d) q := by
  have v : flow d 0 (d.center q) ≠ 0 := fun e => (a.tangent_axis t).ne (by rw [tick, e]; simp)
  exact density_volume (a.path t) (fun i => a.diff i t)
    (a.tangent_axis t) v (fun i => a.cd_axes i t)
    (fun i => a.sheet.moving a.screen t i) (a.web_nonzero t)

end Ready

end Jacobi

/-! ## Quantitative estimates and conclusion of the raw Gaussian beam -/

open Branching.Rig.Flight SmoothBranching.Rig.Flight Jacobi

variable [Zoom] [Depth] [Early] {d : Hy BeamPath} {y : Hy (V 4)} {q : Hy ℝ}

lemma Input.track (a : Input d) : Ev (Track d) := by
  have g : Ev (∀ x ∈ X, ContDiffAt ℝ 3 (met d.g) x) := ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    ((a.bg.grade (.one hx)).map mat).cd (.one hx) 3
  have n : Ev (d.freq ≠ 0) := by ugrow [a.freq]
  filter_upwards [a.event, a.through, n, g] with j e t n g
  exact ⟨e.2, n, fun h => plot d (t _ h) g, fun h => (t _ h).mem _ Set.right_mem_uIcc⟩

omit [Depth] in
lemma Background.grade_christ {g : Hy Fabric} (hg : Background g) (u : Scale 1 y) (v w : V 4) :
    Grade 1 (rad y)⁻¹ (fun z => Coord.christApply (met g) z v w) y := by
  have h : Grade 1 1 (met g) y := (hg.grade u).map mat
  apply Grade.pi; intro i
  apply Grade.sum; intro j
  apply Grade.sum; intro k
  have a : Grade 1 (rad y)⁻¹ (fun z => Coord.christ (met g) z i j k) y := by
    simp only [Coord.christ, Finset.mul_sum]
    apply Grade.sum; intro l
    bjet [hg.grade_inv u, h.pd u j, h.pd u k, h.pd u l]
  bjet [a]

lemma Input.seed (a : Input d) (i : Space) : ‖seeds d i‖ ≲[subp] 1 := by
  let u := Scale.one (ev_and.mp a.event).1
  have hv := a.speed (ev_and.mp a.event).2
  simp only [BeamPath.center_event] at hv
  have h : Grade 1 1 (fun z j => d.covector (d.x 0) ⬝ᵥ Coord.christApply (met d.g) z
    (Pi.single (j : Space).succ 1) (Pi.single i.succ 1)) d.x := by
    apply Grade.pi; intro j
    bjet [a.bg.grade_christ u (Pi.single j.succ 1) (Pi.single i.succ 1), hv, a.size]
  have h₀ : ‖(initial d)ᵀ i‖ ≲[subp] 1 := h.val
  unfold seeds
  vgrow [h₀, a.freq]

/-! ### Local estimates for moving the endpoint of a variation -/

omit [Zoom] [Depth] [Early] in
lemma line_extract {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Budget} {A : Hy ℝ}
    {f : Hy (E × ℝ → F)} {g : Hy (E → F)}
    (h : AllJetAt b A f 0)
    (e : Ev (∀ᶠ z in 𝓝 0, HasDerivAt (fun t => f (z, t)) (g z) 0)) :
    AllJetAt b A g 0 := by
  have p : AllJetAt b 1 (fun z : E => (z, (0 : ℝ))) 0 := by bjet []
  apply ((p.comp_left h.fderiv).map (ContinuousLinearMap.apply ℝ F ((0 : E), (1 : ℝ)))).congr
  filter_upwards [e, (h 1).cd] with j e h
  have k : Tendsto (fun z : E => (z, (0 : ℝ))) (𝓝 0)
    (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [e, k.eventually (h.eventually (by simp))] with z e h
  exact e.unique ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)))

def spatial : V 4 →L[ℝ] V 3 := .pi fun i => .proj i.succ

omit [Zoom] [Depth] [Early] in
lemma hop_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : Budget} {g : Hy Met} {q : Hy ℝ} {p v : Hy Phase}
    (h : Hop β g (tx q p.1) p.2 q) (hv : phaseNorm (tx q p.1) v ≲[β] 1)
    {Q : Hy (E → ℝ)} (e : Ev (Q 0 = q)) (j : AllJetAt β (rad (tx q p.1)) Q 0) :
    let f : Hy (E × ℝ → Phase) := fun z => ray g q (p + z.2 • v) (Q z.1)
    AllJetAt β (rad (tx q p.1)) (fun z => (f z).1) 0 ∧
    AllJetAt β (rad (tx q p.1))⁻¹ (fun z => (f z).2) 0 := by
  let x : Hy (V 4) := tx q p.1
  change Hop β g x p.2 (x 0) at h
  let X : Hy (E × ℝ → V 4) := fun z => tx q (p.1 + z.2 • v.1)
  let P : Hy (E × ℝ → V 3) := fun z => p.2 + z.2 • v.2
  change phaseNorm x v ≲[β] 1 at hv
  unfold phaseNorm at hv
  have c := h.plot (X := X) (P := P) (Q := fun z => Q z.1) (z := 0)
    (.of_forall (by simp [X, x])) (.of_forall (by simp [P])) e
  simp only [radius_start] at c
  have r : AllJetAt β (rad x) X 0 := by
    have a : AllJetAt β (rad x) (fun z : E × ℝ => ((0 : ℝ), z.2 • v.1)) 0 := by bjet [hv, h.start_pos]
    refine ((AllJetAt.const h.base_sizes.1).add (a.map (txCLE 3).toContinuousLinearMap)).congr
      (.of_forall (.of_forall fun z => ?_))
    change tx q _ = tx q _ + tx 0 _
    rw [← tx_add, add_zero]
  have a : AllJetAt β 1 (fun z : E × ℝ => z.1) 0 := by bjet []
  obtain ⟨b, k⟩ := c r (by unfold P; bjet [hv, h.start_pos, h.base_sizes.2.1]) (a.comp_left j)
  have g := b.map spatial
  simp only [Flight.pos, Flight.mom, X, P, sp_tx] at k g
  exact ⟨g, k⟩

namespace OnTube

variable [TrailTheory] [Slow] (s : OnTube d y)
include s

omit [Slow] in
lemma band :
    rad (d.center (y 0)) * rad (Flight.mom (met d.g) d.x d.p (y 0)) ≐[subp] 1 := by
  have h : Ev (Reach (met d.g) d.x d.p (y 0)) := (s.time.and s.data.through).mono fun h => h.2 _ h.1
  have w : ‖terminal (met d.g) d.x d.p (y 0)‖ ≐[subp] rad (Flight.mom (met d.g) d.x d.p (y 0)) :=
    (s.data.bg.air.mono mac_subp).wav_norm (h.mono Reach.finish) (h.mono fun h => h.reverse.nonzero)
  have c := s.data.speed s.time
  simp_rw [BeamPath.terminal, norm_smul] at c
  ugrow [c, w, s.data.freq]

lemma jacobi {w : Hy Phase} (hw : ‖w‖ ≲[subp] 1) :
    Grade 1 (rad y) (fun z => (Jacobi.jac d (base d (z 0)) w).1) y ∧
    Grade 1 (rad y)⁻¹ (fun z => (Jacobi.jac d (base d (z 0)) w).2) y := by
  let p : Hy Phase := run d (base d (y 0))
  let v : Hy Phase := Jacobi.jac d (base d (y 0)) w
  have h : Hop subp (met d.g) (tx (y 0) p.1) p.2 (y 0) := (s.data.bg.air.mono mac_subp).atStart s.band
  let Q : Hy (V 4 → ℝ) := fun z => (y + (1 * rad y) • z) 0
  have e : Ev (Q 0 = y 0) := .of_forall (by simp [Q])
  have cmp : rad y ≐[subp] rad (tx (y 0) p.1) := by
    change _ ≐[subp] rad (d.center (y 0)); ugrow [s.near_rad.2]
  obtain ⟨b, k⟩ := hop_line h (v := v)
    ((s.data.flow s.time w).trans hw) e ((s.one.grade_id.apply 0).mono cmp.1)
  have a : Ev (∀ᶠ z in 𝓝 0, HasDerivAt (fun t => ray (met d.g) (y 0) (p + (t : ℝ) • v) (Q z))
    (Jacobi.jac d (base d (Q z)) w) 0) := by
    filter_upwards [s.time, s.data.track, e] with j t a e
    have c : ContinuousAt Q 0 := by unfold Q; fun_prop
    filter_upwards [c.eventually (isOpen_Ioo.mem_nhds (show Q 0 ∈ d.interval by rwa [e]))]
      with z hz
    have g := (a.plot t).lives
    have g' := (a.plot hz).lives
    unfold Jacobi.jac
    simp only [base] at g g' ⊢
    rw [← g.comp_phaseD g', ContinuousLinearMap.comp_apply]
    let l := fun t => p + (t : ℝ) • v
    have e : HasDerivAt l v 0 := by simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)
    have f : HasFDerivAt (fun s => ray (met d.g) (y 0) s (Q z))
      (phaseD (ray (met d.g)) (y 0) p (Q z)) (l 0) := by
      simp only [l, zero_smul, add_zero]; exact phaseD_deriv (g.changeStart g').cd1
    exact f.comp_hasDerivAt _ e
  exact ⟨line_extract (b.mono cmp.2) (a.mono fun h => h.mono fun _ h => h.fst),
    line_extract (k.mono (by ugrow [cmp])) (a.mono fun h => h.mono fun _ h => h.snd)⟩

lemma frame_jets :
    Grade 1 (rad y) (fun z => position d (z 0)) y ∧
    Grade 1 (rad y)⁻¹ (fun z => momentum d (z 0)) y := by
  constructor <;> refine Grade.pi fun i => Grade.pi fun j => ?_
  all_goals
    obtain ⟨u, p⟩ := s.jacobi (w := (seeds d j).1) (by vgrow [s.data.seed j])
    obtain ⟨v, q⟩ := s.jacobi (w := (seeds d j).2) (by vgrow [s.data.seed j])
  · simp only [position, U, of_apply]; bjet [u.apply i, v.apply i]
  · simp only [momentum, P, of_apply]; bjet [p.apply i, q.apply i, s.data.freq]
end OnTube

/-! ### Matrix inversion -/
section
omit [Zoom] [Depth] [Early]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type}[Fintype ι][DecidableEq ι] {p : Hy (E → Matrix ι ι ℂ)}
    {b : Budget} {A : Hy ℝ} {x : Hy E}

/-- Complex version of `Pulse.jet_minv`. -/
lemma jet_minv_norm (hp : AllJetAt b A p x) (hn : Ev ((p x).det ≠ 0))
      (hl : ‖(p x)⁻¹‖ ≲[b] A⁻¹) :
      AllJetAt b (A⁻¹) (fun y => (p y)⁻¹) x := by
  have h : AllJetAt b 1 (fun y => (p x)⁻¹ * p y) x := by bjet [hp, hl]
  have hi : AllJetAt b 1 (fun y => ((p x)⁻¹ * p y)⁻¹) x :=
    jet_minv h (by
      have e : Ev (‖((p x)⁻¹ * p x).det‖ = 1) := hn.mono fun hn => by
        rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), det_one, norm_one]
      ugrow [e])
  have hh : AllJetAt b (A⁻¹) (fun y => ((p x)⁻¹ * p y)⁻¹ * (p x)⁻¹) x := by
    bjet [hi, hl]
  refine hh.congr (hn.mono fun hn => Eventually.of_forall fun y => ?_)
  dsimp only
  have hd := isUnit_iff_ne_zero.mpr hn
  rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hd, mul_assoc, mul_nonsing_inv _ hd,
    mul_one]

lemma Jacobi.Frame.inv_bound {X Y : Jacobi.Mat} (h : Frame X Y) :
    ‖X⁻¹‖ ≤ ‖mv (m := Space) (n := Space)‖ * ‖Y‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  let v : Col := Pi.single j (1 : ℂ)
  let z := X⁻¹ *ᵥ v
  have b := h.bound z
  rw [show X *ᵥ z = v by rw [show z = X⁻¹ *ᵥ v from rfl, mulVec_mulVec, mul_nonsing_inv _ h.unit,
    one_mulVec], show star v = v by simp [v]] at b
  have c : ‖z‖ ^ 2 ≤ ‖mv (m := Space) (n := Space)‖ * ‖Y‖ * ‖z‖ := by
    refine b.trans ?_
    rw [single_dotProduct, one_mul]
    exact (Complex.im_le_norm _).trans
      ((norm_le_pi_norm (Y *ᵥ z) j).trans ((mv (m := Space) (n := Space)).le_opNorm₂ Y z))
  rw [sq] at c
  rw [show X⁻¹ i j = z i by simp [z, v]]
  apply (norm_le_pi_norm z i).trans
  rcases (norm_nonneg z).eq_or_lt with e|e
  · rw [← e]; positivity
  exact le_of_mul_le_mul_right c e

end

variable [TrailTheory] [Slow] [CurvatureAPI]
namespace OnTube

variable (s : OnTube d y)
include s

omit [TrailTheory] [Slow] in
lemma frame : Ev (Frame (position d (y 0)) (momentum d (y 0))) :=
    (s.data.track.and s.time).mono fun h => h.1.frame h.2

lemma inverse_jet : Grade 1 (rad y)⁻¹ (fun z => (position d (z 0))⁻¹) y := by
  refine jet_minv_norm s.frame_jets.1 ?_ ?_
  · simpa using s.frame.mono Frame.det
  simp
  ugrow [s.frame.mono Frame.inv_bound, s.frame_jets.2.val]

omit [CurvatureAPI] in
lemma displacement_jet : Grade 1 (rad y) (displacement d) y := by
  apply Grade.pi; intro i
  exact ((s.one.grade_id.sub s.local_jets.1).apply i.succ).map Complex.ofRealCLM

lemma phase_jet : Grade 1 1 (beam_phase d) y := by
  have r : Grade 1 (rad y)⁻¹ (fun z => cv (sp (d.covector (z 0)))) y :=
    Grade.pi fun i => (s.local_jets.2.apply i.succ).map Complex.ofRealCLM
  unfold beam_phase curvature graph
  simp only [div_eq_mul_inv]
  bjet [r, s.frame_jets.2, s.inverse_jet, s.displacement_jet]

lemma axes_jet (i) : Grade 1 1 (axes d i) y := by
  unfold axes
  bjet [s.inverse_jet, s.displacement_jet]

open Carrier in
lemma flow_jet (i) : Grade 1 1 (Jacobi.flow d i) y :=
  (grade_vel (grade_zeta s.one s.phase_jet) s.one s.data.bg).apply i

end OnTube

lemma Input.ready (a : Input d) : Ev (Ready d) := by
  have b : Ev (∀ q ∈ d.interval, ContDiffAt ℝ 3 (beam_phase d) (d.center q) ∧ (∀ i, ContDiffAt ℝ 2
    (axes d i) (d.center q)) ∧ (∀ i, DifferentiableAt ℝ (Jacobi.flow d i) (d.center q))) := by
    refine ev_forall.mpr fun _ => ev_imp.mpr fun t => ?_
    let s := a.ctr t
    exact ev_and.mpr ⟨s.phase_jet.cd s.one 3,
      ev_and.mpr ⟨eventually_all.mpr fun i => (s.axes_jet i).cd s.one 2,
      eventually_all.mpr fun i => (s.flow_jet i).diff s.one⟩⟩
  filter_upwards [a.track, b] with j a b
  exact ⟨a, fun t => (b _ t).1, fun i {_} t => (b _ t).2.1 i, fun i {_} t => (b _ t).2.2 i⟩

lemma Input.quadratic_phase (a : Input d) : PhaseSpec d (beam_phase d) where
  slow t := OnTube.phase_jet ⟨a, t⟩
  ray := a.ready.mono fun b _ t => ⟨b.sheet.zero t, b.sheet.ray t⟩
  hess := a.ready.mono Ready.hess
  pos := a.track.mono fun b y s => by linarith [le_trans (sq_nonneg _) (b.positive s.1)]
  lower {y} t := by
    have s : OnTube d y := ⟨a, t⟩
    let z : Hy Col := (position d (y 0))⁻¹ *ᵥ displacement d y
    have p : Ev
      (‖z‖ ^ 2 ≤ 2 * (beam_phase d y).im) := (a.track.and s.time).mono fun h => h.1.positive h.2
    have h : Ev (dist y (d.center (y 0)) ≤ ‖mv (m := Space)
      (n := Space)‖ * ‖position d (y 0)‖ * ‖z‖) := by
      filter_upwards [s.frame] with j f
      have e : position d (y 0) *ᵥ z = displacement d y :=
        by unfold z; rw [mulVec_mulVec, mul_nonsing_inv _ f.unit, one_mulVec]
      apply le_trans _ ((mv (m := Space) (n := Space)).le_opNorm₂ (position d (y 0)) z)
      change _ ≤ ‖_ *ᵥ z‖
      rw [e, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (Fin.cases ?_ fun i => ?_)
      · simp
      · simpa [displacement, cv, sp, -Complex.ofReal_sub] using norm_le_pi_norm
          (displacement d y) i
    ugrow [h, p, s.frame_jets.1.val,
      show Ev (0 ≤ dist y (d.center (y 0))) from .of_forall dist_nonneg]

namespace Input

variable (a : Input d) (t : Ev (q ∈ d.interval))
include a t

omit [CurvatureAPI] in
lemma tangent_bound : ‖Jacobi.T d (base d q)‖ ≲[subp] 1 := by
  have s := a.ctr t
  have h : Ev (pd 0 (fun z : V 4 => d.center (z 0)) (d.center q) = Jacobi.T d (base d q)) := by
    filter_upwards [a.track, t] with j b t
    have h : HasDerivAt d.center (Jacobi.T d (base d q)) ((d.center q) 0) := (b.plot t).dz
    let L : V 4→L[ℝ]ℝ := .proj 0
    change pd 0 (d.center ∘ L) _ = _
    change HasDerivAt _ _ (L (d.center q)) at h
    rw [pd, (h.hasFDerivAt.comp _ L.hasFDerivAt).fderiv]
    simp [L]
  vgrow [h, (s.local_jets.1.pd s.one 0).val]

lemma time_velocity : Ev
    (‖Jacobi.flow d 0 (d.center q)‖ = |2 * rad (d.center q) * factor d (base d q)|) := by
    filter_upwards [a.ready, t] with j b t
    rw [b.velocity t, Jacobi.T, tang_time, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma factor_bound :
    rad (d.center q) * factor d (base d q) ≐[subp] 1 := by
  have s := a.ctr t
  have e : Ev
    (d.covector q = met d.g (d.center q) *ᵥ (factor d (base d q) • Jacobi.T d (base d q))) := by
    filter_upwards [a.ready, t] with j b t
    rw [← b.raised t, mulVec_mulVec, mul_nonsing_inv (met d.g (d.center q))
      (isUnit_iff_ne_zero.mpr (b.plot t).reg.sliced.det_ne), one_mulVec]
  have g : Grade 1 1 (met d.g) (d.center q) := (a.bg.grade s.one).map mat
  have k : Grade 1 (factor d (base d q)) (fun z => met d.g z *ᵥ (factor d (base d q) • Jacobi.T d
    (base d q))) (d.center q) := by bjet [g, a.tangent_bound t]
  vgrow [e, k.val, a.speed t, a.time_velocity t, (s.flow_jet 0).val]

lemma web_bound : ‖(web (axes d) (d.center q)).det‖ ≐[subp] 1 := by
  have s := a.ctr t
  let B : Hy Jacobi.Mat := (rad (d.center q) : ℂ)⁻¹ • position d q
  have e := (a.ready.and t).mono fun h => h.1.web_eq h.2
  have k : Ev (‖B.det‖ * ‖(web (axes d) (d.center q)).det‖ = 1) := by
    filter_upwards [e, s.frame, s.pos] with j e f p
    change Frame (position d q) _ at f
    unfold B
    rw [← norm_mul, ← det_mul, e, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr p.ne'), one_smul, mul_nonsing_inv _ f.unit, det_one, norm_one]
  have g : Ev (‖(rad (d.center q) : ℂ)‖ = |rad (d.center q)|) := .of_forall (by simp)
  constructor
  · apply bound_det
    vgrow [e, g, show ‖(position d q)⁻¹‖ ≲[subp] (rad (d.center q))⁻¹ from s.inverse_jet.val]
  have h : ‖B‖ ≲[subp] 1 := by
    simp only [B, norm_smul, norm_inv]
    ugrow [g, show ‖position d q‖ ≲[subp] rad (d.center q) from s.frame_jets.1.val]
  ugrow [bound_det h, k]

lemma bearing : Bearing d (Jacobi.flow d) (densityFn d) q := by
  have b : densityFn d q ≐[subp] 1 := by
    simp only [densityFn, volume, norm_div]
    ugrow [a.time_velocity t, a.factor_bound t, a.web_bound t]
  have h := a.ready.and t
  refine ⟨⟨h.mono (fun h => h.1.tangent_axis h.2), ?_⟩, ?_, b, h.mono fun h => h.1.density_rate h.2⟩
  · ugrow [a.factor_bound t, a.radius t, h.mono (fun h => h.1.tick_eq h.2)]
  ugrow [b, show Ev (0 ≤ densityFn d q) from .of_forall (norm_nonneg _)]
end Input

def axisBasis (d : BeamPath) : BasisField := fun i j y => position d (y 0) i j * ((rad y)⁻¹ : ℝ)

namespace Input

variable (a : Input d)
include a

omit [CurvatureAPI] in
lemma rails : Rails d := ⟨a, fun s => s.local_jets.1⟩

lemma compass : Compass d (axes d) (axisBasis d) where
  coord i := ⟨a.rails, fun _ s => s.axes_jet i,
    fun t => (a.ready.and t).mono fun h => ⟨h.1.screen.zero i h.2, fun _ => trivial⟩⟩
  basis i j := fun _ s => by
    unfold axisBasis
    bjet [s.frame_jets.1, s.one.rad_inv]
  span i {x} s := by
    filter_upwards [s.frame] with j f
    have e : ∑ j, axes d j x * position d (x 0) i j = ((offset d i x) : ℝ) := by
        simp_rw [mul_comm (axes d _ _)]
        change (position d (x 0) *ᵥ ((position d (x 0))⁻¹ *ᵥ displacement d x)) i = _
        rw [mulVec_mulVec, mul_nonsing_inv _ f.unit, one_mulVec]
        rfl
    simp_rw [axisBasis, ← mul_assoc, ← Finset.sum_mul, e, div_eq_mul_inv, Complex.ofReal_mul]

lemma lens : Lens d (beam_phase d) (axes d) (axisBasis d) (densityFn d) where
  phase := a.quadratic_phase
  compass := a.compass
  moving i := ⟨a.rails, fun _ s => (s.axes_jet i).adv s.one s.flow_jet,
    fun t => (a.ready.and t).mono fun h => h.1.sheet.moving h.1.screen h.2 i⟩
  bearing := a.bearing

lemma eik_jet : Flat d 3 (eik d.g (beam_phase d)) where
  path := a.rails
  van t := (a.ready.and t).mono fun h => h.1.sheet.eik_van h.2
  mild := fun _ s => by
    unfold eik; dsimp only
    bjet [s.phase_jet.rj1 s.one, a.bg.grade_inv s.one]

end Input

omit [Zoom] [Depth] [Early] [Slow] in
theorem makeBeamAPI [Gravity.API] : BeamAPI where
  make a := a.lens.beam a.eik_jet

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Probe.Gaussian.makeBeamAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
