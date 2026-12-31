module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Laser linear core: wave calculus, local parametrix criterion,
Radar Morawetz statement, axis concentration hypothesis

## Physical wave calculus

Here `wc` denotes the wave propagation differential operator in the
residual convention of `WaveJet`. All fields are classical, with work
on spatial tori understood via universal cover.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

noncomputable section

@[expose] public section

open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow

open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open _root_.Filter _root_.Set MeasureTheory WJ

sb_fix_matrix

section Jet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V 4 → E} {x : V 4}

theorem j1_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    j1 (f + g) x = j1 f x + j1 g x :=
  Prod.ext rfl (funext fun _ => pd_add hf hg)

theorem j2_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f + g) x = j2 f x + j2 g x :=
  Prod.ext (j1_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)))
    (funext fun i => funext fun j => pds_add (l := [i,j]) hf hg)

theorem j1_zero : j1 (0 : V 4 → E) x = 0 :=
  Prod.ext rfl (funext fun _ => pd_zero)

theorem j2_zero : j2 (0 : V 4 → E) x = 0 :=
  Prod.ext j1_zero (funext fun i => funext fun j => pds_zero (l := [i,j]))

theorem j1_const_smul (r : ℝ) : j1 (r • f) x = r • j1 f x :=
  Prod.ext rfl (funext fun _ => pd_const_smul r)

theorem j2_const_smul (r : ℝ) : j2 (r • f) x = r • j2 f x :=
  Prod.ext (j1_const_smul r)
    (funext fun i => funext fun j => pds_const_smul (l := [i,j]) r)

theorem j1_neg : j1 (-f) x = -j1 f x := by
  rw [← neg_one_smul ℝ f, j1_const_smul, neg_one_smul]

theorem j1_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    j1 (f - g) x = j1 f x - j1 g x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, j1_add hf hg.neg, j1_neg]

theorem j2_neg : j2 (-f) x = -j2 f x := by
  rw [← neg_one_smul ℝ f, j2_const_smul, neg_one_smul]

theorem j2_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f - g) x = j2 f x - j2 g x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, j2_add (g := -g) hf hg.neg, j2_neg]

theorem grad_clm (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f x) :
    grad (L ∘ f) x = fun i => L (grad f x i) :=
  funext fun _ => pd_clm_comp L hf

theorem hess_clm (L : E →L[ℝ] F) (hf : ContDiffAt ℝ 2 f x) :
    hess (L ∘ f) x = fun i j => L (hess f x i j) :=
  funext fun i => funext fun j => pds_clm_comp (l := [i,j]) L hf

theorem pd_j1 (hf : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    pd i (j1 f) x = j1 (pd i f) x := by
  have h := hf.differentiableAt (by decide)
  have h' := (hf.grad (k := 1) le_rfl).differentiableAt (by decide)
  rw [show pd i (j1 f) x = _ from pd_prodMk h h']
  exact Prod.ext rfl (funext fun j => (pd_apply h' j).symm.trans (pd_comm hf i j))

theorem pd_j2 (hf : ContDiffAt ℝ 3 f x) (i : Fin 4) :
    pd i (j2 f) x = j2 (pd i f) x := by
  have h := (j1_cd (m := 2) hf le_rfl).differentiableAt (by decide)
  have h' := (hess_cd (m := 1) hf le_rfl).differentiableAt (by decide)
  rw [show pd i (j2 f) x = _ from pd_prodMk h h', pd_j1 (hf.of_le (by decide))]
  refine Prod.ext rfl (funext fun j => ?_)
  change pd i (hess f) x j = _
  rw [← pd_apply h']
  have hd := differentiableAt_pi.mp h' j
  exact funext fun k => (pd_apply hd k).symm.trans (pds_pd_comm (l := [j,k]) hf i).symm

variable {c : V 4 → ℝ}

theorem hess_smul (hc : ContDiffAt ℝ 2 c x) (hf : ContDiffAt ℝ 2 f x)
    (i j : Fin 4) :
    hess (c • f) x i j =
      hess c x i j • f x + grad c x j • grad f x i +
        (grad c x i • grad f x j + c x • hess f x i j) := by
  have dc := hc.differentiableAt (by decide)
  have df := hf.differentiableAt (by decide)
  have dc' := (hc.pd j (m := 1) le_rfl).differentiableAt (by decide)
  have df' := (hf.pd j (m := 1) le_rfl).differentiableAt (by decide)
  have e : pd j (c • f) =ᶠ[𝓝 x] pd j c • f + c • pd j f := by
    filter_upwards [hc.eventually (by decide), hf.eventually (by decide)] with y hc' hf'
    exact pd_smul (hc'.differentiableAt (by decide)) (hf'.differentiableAt (by decide))
  change pd i (pd j (c • f)) x = _
  rw [e.pd_eq, pd_add (dc'.smul df) (dc.smul df'), pd_smul dc' df, pd_smul dc df']
  rfl

/-- Commutator of jet and multiplication, an operation of order one less. -/
def jcomm (k : Jet2 ℝ) (l : Jet1 E) : Jet2 E :=
  ((0, fun i => k.1.2 i • l.1),
    fun i j => k.2 i j • l.1 + k.1.2 j • l.2 i + k.1.2 i • l.2 j)

theorem j2_smul (hc : ContDiffAt ℝ 2 c x) (hf : ContDiffAt ℝ 2 f x) :
    j2 (c • f) x = jcomm (j2 c x) (j1 f x) + c x • j2 f x := by
  refine Prod.ext (Prod.ext (zero_add _).symm ?_) ?_
  · exact funext fun _ => pd_smul (hc.differentiableAt (by decide))
      (hf.differentiableAt (by decide))
  · exact funext fun i => funext fun j => (hess_smul hc hf i j).trans (add_assoc _ _ _).symm

end Jet

section Wave

variable {I K : Type*} [Fintype I] [NormedRing K] [NormedAlgebra ℝ K]

/-- Physical wave operator. -/
def wc (P : V 4 → LC I K) (u : V 4 → I → K) (x : V 4) : I → K :=
  (P x).resid (j2 u x)

variable (P Q : V 4 → LC I K) {u v : V 4 → I → K} {x : V 4}

theorem add_wc : wc (P + Q) u x = wc P u x + wc Q u x :=
  LC.add_resid _ _ _

theorem sub_wc : wc (P - Q) u x = wc P u x - wc Q u x := by
  rw [eq_sub_iff_add_eq, ← add_wc, sub_add_cancel]

theorem wc_const_smul (r : ℝ) : wc P (r • u) x = r • wc P u x := by
  rw [wc, j2_const_smul, LC.resid_smul]
  rfl

theorem wc_zero : wc P 0 x = 0 := by
  simpa using wc_const_smul (u := 0) (x := x) P 0

theorem wc_neg : wc P (-u) x = -wc P u x := by
  rw [← neg_one_smul ℝ u, wc_const_smul, neg_one_smul]

theorem wc_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    wc P (u + v) x = wc P u x + wc P v x := by
  rw [wc, j2_add hu hv, LC.resid_add]
  rfl

theorem wc_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    wc P (u - v) x = wc P u x - wc P v x := by
  rw [sub_eq_add_neg, wc_add (v := -v) P hu hv.neg, wc_neg, sub_eq_add_neg]

theorem wc_smul {c : V 4 → ℝ} (hc : ContDiffAt ℝ 2 c x) (hu : ContDiffAt ℝ 2 u x) :
    wc P (c • u) x = (P x).resid (jcomm (j2 c x) (j1 u x)) + c x • wc P u x := by
  rw [wc, j2_smul hc hu, LC.resid_add, LC.resid_smul]
  rfl

variable {P Q}

theorem wc_congr (hP : P x = Q x) (h : u =ᶠ[𝓝 x] v) :
    wc P u x = wc Q v x := by
  rw [wc, hP, j2_congr h]
  rfl

variable [FiniteDimensional ℝ K]

theorem wc_cd {m n : ℕ∞ω} (hP : ContDiffAt ℝ m P x) (hu : ContDiffAt ℝ n u x)
    (hm : m + 2 ≤ n) : ContDiffAt ℝ m (wc P u) x := by
  have h := (LC.resid_cd (I := I) (K := K)).contDiffAt.fun_comp x
    (hP.prodMk (j2_cd hu hm))
  exact h

theorem pd_wc (hP : DifferentiableAt ℝ P x) (hu : ContDiffAt ℝ 3 u x) (i : Fin 4) :
    pd i (wc P u) x = wc (pd i P) u x + wc P (pd i u) x := by
  have d := (j2_cd (m := 1) hu le_rfl).differentiableAt (by decide)
  have e := pd_bilinear (i := i) (LC.residL I K) hP d
  rw [pd_j2 hu] at e
  exact e

end Wave

section Scalars

variable {I J R S : Type*} [Fintype I] [Fintype J]
  [NormedRing R] [NormedAlgebra ℝ R] [NormedRing S] [NormedAlgebra ℝ S]

theorem wc_intertwine (P : V 4 → LC I R) (Q : V 4 → LC J S)
    (L : (I → R) →L[ℝ] (J → S))
    {u : V 4 → I → R} {x : V 4} (hu : ContDiffAt ℝ 2 u x)
    (ha : (P x).a = (Q x).a)
    (hb : ∀ i v, L ((P x).b i *ᵥ v) = (Q x).b i *ᵥ L v)
    (hc : ∀ v, L ((P x).c *ᵥ v) = (Q x).c *ᵥ L v) :
    wc Q (L ∘ u) x = L (wc P u x) := by
  unfold wc LC.resid boxJet LC.lower j2 j1
  simp only [ha, hb, hc, map_neg, map_add, map_sum, map_smul,
    hess_clm L hu, grad_clm L (hu.differentiableAt (by decide)), Function.comp_apply]

/-- Taking real/imaginary parts commutes with wave. -/
theorem wc_real (P : V 4 → LC I ℝ) (L : ℂ →L[ℝ] ℝ)
    {u : V 4 → I → ℂ} {x : V 4} (hu : ContDiffAt ℝ 2 u x) :
    wc P (fun y i => L (u y i)) x =
      fun i => L (wc (fun y => (P y).toComplex) u x i) := by
  let M : (I → ℂ) →L[ℝ] (I → ℝ) :=
    .pi fun i => L.comp (.proj i)
  have h (A : Matrix I I ℝ) (v) :
      M (A.map Complex.ofReal *ᵥ v) = A *ᵥ M v := by
    funext i
    change L (∑ j, (A i j : ℂ) * v j) = ∑ j, A i j * L (v j)
    simp only [map_sum, ← Complex.real_smul, map_smul, smul_eq_mul]
  have e := wc_intertwine (fun y => (P y).toComplex) P M hu rfl (fun _ => h _) (h _)
  exact e

theorem wc_cplx (P : V 4 → LC I ℝ) (L : ℝ →L[ℝ] ℂ)
    {u : V 4 → I → ℝ} {x : V 4} (hu : ContDiffAt ℝ 2 u x) :
    wc (fun y => (P y).toComplex) (fun y i => L (u y i)) x =
      fun i => L (wc P u x i) := by
  let M : (I → ℝ) →L[ℝ] (I → ℂ) :=
    .pi fun i => L.comp (.proj i)
  have h (A : Matrix I I ℝ) (v) :
      M (A *ᵥ v) = A.map Complex.ofReal *ᵥ M v := by
    funext i
    change L (∑ j, A i j • v j) = ∑ j, (A i j : ℂ) * L (v j)
    simp only [map_sum, map_smul, Complex.real_smul]
  have e := wc_intertwine P (fun y => (P y).toComplex) M hu rfl (fun _ => h _) (h _)
  exact e

end Scalars

section Region

variable {n : ℕ}

theorem volume_tx_symm (n : ℕ) :
    MeasurePreserving (txCLE n).symm volume volume := by
  have e : ⇑(txCLE n).symm = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext y
    change (y 0, sp y) = (y 0, fun i => y ((0 : Fin (n+1)).succAbove i))
    rw [Fin.succAbove_zero]; rfl
  rw [e]
  exact volume_preserving_piFinSuccAbove _ _

theorem volume_tx (n : ℕ) :
    MeasurePreserving (txCLE n) volume volume :=
  .symm (txCLE n).symm.toHomeomorph.toMeasurableEquiv (volume_tx_symm n)

def txProd (I : Set ℝ) (B : Set (V n)) : Set (V (n+1)) :=
  {x | x 0 ∈ I ∧ sp x ∈ B}

variable {I : Set ℝ} {B : Set (V n)}

@[simp] theorem tx_mem_txProd {t : ℝ} {x : V n} :
    tx t x ∈ txProd I B ↔ t ∈ I ∧ x ∈ B := by simp [txProd]

theorem preimage_txProd :
    txCLE n ⁻¹' txProd I B = I ×ˢ B := by ext; simp [txCLE_apply]

theorem isCompact_txProd (hi : IsCompact I) (hb : IsCompact B) :
    IsCompact (txProd I B) :=
  (txCLE n).symm.toHomeomorph.isCompact_preimage.mpr (hi.prod hb)

theorem isOpen_txProd (hi : IsOpen I) (hb : IsOpen B) :
    IsOpen (txProd I B) :=
  (hi.prod hb).preimage (txCLE n).symm.continuous

theorem measurableSet_txProd (hi : MeasurableSet I) (hb : MeasurableSet B) :
    MeasurableSet (txProd I B) :=
  (hi.prod hb).preimage (txCLE n).symm.continuous.measurable

theorem closure_txProd :
    closure (txProd I B) = txProd (closure I) (closure B) := by
  let e := (txCLE n).symm.toHomeomorph
  change closure (e ⁻¹' (I ×ˢ B)) = e ⁻¹' (closure I ×ˢ closure B)
  rw [← e.preimage_closure, closure_prod_eq]

theorem measure_txProd (I : Set ℝ) (B : Set (V n)) :
    MeasurePreserving (txCLE n)
      ((volume.restrict I).prod (volume.restrict B))
      (volume.restrict (txProd I B)) := by
  rw [Measure.prod_restrict, ← preimage_txProd]
  exact (volume_tx n).restrict_preimage_emb (txCLE n).toHomeomorph.measurableEmbedding _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_txProd {f : V (n+1) → E} (hf : IntegrableOn f (txProd I B)) :
    (∫ x in txProd I B, f x) = ∫ t in I, ∫ y in B, f (tx t y) := by
  have h := measure_txProd I B
  rw [← h.integral_comp (txCLE n).toHomeomorph.measurableEmbedding]
  have hi := h.integrable_comp_of_integrable hf.integrable
  exact integral_prod _ hi

def slab4 (I : Set ℝ) : Set (V 4) := {x | x 0 ∈ I}

theorem slab4_eq : slab4 I = txProd I univ := by
  ext; simp [slab4, txProd]

@[simp] theorem mem_slab4 {x : V 4} : x ∈ slab4 I ↔ x 0 ∈ I := Iff.rfl

theorem measure_slab4 (I : Set ℝ) :
    MeasurePreserving (txCLE 3)
      ((volume.restrict I).prod volume)
      (volume.restrict (slab4 I)) := by
  simpa only [Measure.restrict_univ, slab4_eq] using measure_txProd (n := 3) I univ

theorem integral_slab4 {f : V 4 → E} (hf : IntegrableOn f (slab4 I)) :
    (∫ x in slab4 I, f x) = ∫ t in I, ∫ y, f (tx t y) := by
  rw [slab4_eq] at *
  simp_rw [integral_txProd hf, setIntegral_univ]

end Region

section Integral

variable {n : ℕ} {E : Type*}

theorem compact_tx [Zero E] {f : V (n+1) → E}
    (hf : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun y => f (tx t y)) := by
  have c : Continuous (sp : V (n+1) → V n) := (spCLM n).continuous
  refine HasCompactSupport.of_support_subset_isCompact (hf.image c) ?_
  exact fun _ hy => ⟨_, subset_closure hy, sp_tx _ _⟩

theorem compact_pd [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V n → E}
    (hf : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (pd i f) :=
  hf.fderiv_apply ℝ _

theorem integrable_closed [NormedAddCommGroup E] {f : V n → E} {s : Set (V n)}
    (hf : ContinuousOn f s) (hc : HasCompactSupport f) (hs : IsClosed s) :
    IntegrableOn f s := by
  have h := (hf.mono (inter_subset_left (t := tsupport f))).integrableOn_compact
    (μ := volume) (hc.inter_left hs)
  exact h.of_ae_sdiff_eq_zero hs.measurableSet.nullMeasurableSet
    (.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport fun h => hx.2 ⟨hx.1, h⟩)

theorem integral_pd {f : V n → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin n) : ∫ x, pd i f x = 0 := by
  have d : Continuous (pd i f) := continuous_iff_continuousAt.mpr fun _ =>
    (hf.contDiffAt.pd (m := 0) i (by decide)).continuousAt
  simpa [pd] using
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => 1) (g := f) (v := Pi.single i 1)
      (by simp)
      (by simp only [one_mul]; exact d.integrable_of_hasCompactSupport (compact_pd hc i))
      (by simp only [one_mul]; exact hf.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by decide) x)

def currentDiv (J : Fin n → V n → ℝ) (x : V n) : ℝ :=
  ∑ i, pd i (J i) x

theorem integral_currentDiv {J : Fin n → V n → ℝ} (hd : ∀ i, ContDiff ℝ 1 (J i))
    (hc : ∀ i, HasCompactSupport (J i)) : ∫ x, currentDiv J x = 0 := by
  unfold currentDiv
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_pd (hd i) (hc i) i
  · exact fun i _ => Continuous.integrable_of_hasCompactSupport
      (continuous_iff_continuousAt.mpr fun _ =>
        ((hd i).contDiffAt.pd (m := 0) i (by decide)).continuousAt)
      (compact_pd (hc i) i)

theorem isClosed_slab4 {I : Set ℝ} (h : IsClosed I) : IsClosed (slab4 I) :=
  h.preimage (continuous_apply 0)

variable {a b : ℝ}

theorem integral_slab4_currentDiv (hab : a ≤ b) {J : Fin 4 → V 4 → ℝ}
    (hd : ∀ i, ∀ x ∈ slab4 (Icc a b), ContDiffAt ℝ 1 (J i) x)
    (hc : ∀ i, HasCompactSupport (J i)) :
    (∫ x in slab4 (Icc a b), currentDiv J x) =
      (∫ y, J 0 (tx b y)) - ∫ y, J 0 (tx a y) := by
  have hdp i : ContinuousOn (pd i (J i)) (slab4 (Icc a b)) := fun x hx =>
    ((hd i x hx).pd i (m := 0) (by decide)).continuousAt.continuousWithinAt
  have hi i : IntegrableOn (pd i (J i)) (slab4 (Icc a b)) :=
    integrable_closed (hdp i) (compact_pd (hc i) _) (isClosed_slab4 isClosed_Icc)
  have hdt i t (ht : t ∈ Icc a b) y := hd i (tx t y) (by simpa)
  have diff i t ht y := (hdt i t ht y).differentiableAt (by decide)
  have cds i t (ht : t ∈ Icc a b) : ContDiff ℝ 1 (fun y => J i (tx t y)) :=
    contDiff_iff_contDiffAt.mpr fun y => (hdt i t ht y).comp y
      (contDiff_const.tx contDiff_id).contDiffAt
  have hsp (j : Fin 3) :
      ∫ x in slab4 (Icc a b), pd j.succ (J j.succ) x = 0 := by
    rw [integral_slab4 (hi _)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [← integral_pd (cds j.succ t ht) (compact_tx (hc _) t) j]
    exact integral_congr_ae (.of_forall fun y => (pd_tx_right (diff _ t ht y) j).symm)
  unfold currentDiv
  rw [integral_finsetSum _ (fun i _ => hi i), Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun j _ => hsp j), add_zero]
  have hti t ht : Integrable (fun y => J 0 (tx t y)) :=
    (cds 0 t ht).continuous.integrable_of_hasCompactSupport (compact_tx (hc _) t)
  rw [integral_slab4 (hi _), integral_integral_swap,
    ← integral_sub (hti b ⟨hab, le_rfl⟩) (hti a ⟨le_rfl, hab⟩)]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => J 0 (tx t y))
    · rw [uIcc_of_le hab]
      exact fun t ht => hasDerivAt_tx_left (diff _ t ht y)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact (hdp 0).comp (continuous_id.tx continuous_const).continuousOn
        (fun t ht => by simpa)
  · exact (measure_slab4 _).integrable_comp_of_integrable (hi 0).integrable

end Integral

/-!
## A local parametrix criterion

The weight is allowed any polynomial range on the halo. Compact support
of tests inside the open region suffices. Thus no data or mixed norms
in the criterion.
-/

open Ultra Gauge

namespace ParaTest

def region (p : V 4) (a b r : ℝ) : Set (V 4) :=
  txProd (Ioo a b) (Metric.ball (sp p) r)

structure Small (p : V 4) (a b r : Hy ℝ) : Prop where
  lt : Ev (a < b)
  pos : Ev (0 < r)
  start : Near (𝓝 (p 0)) a
  stop : Near (𝓝 (p 0)) b
  radius : r ≺ 1

variable {I F : Type} [Fintype I]
  [NormedRing F] [NormedAlgebra ℝ F]

structure Test (w : Hy (V 4 → ℝ)) (D : Hy (Set (V 4))) (f : Hy (V 4 → I → F)) :
    Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  compact : Ev (HasCompactSupport f)
  supp : Ev (tsupport f ⊆ D)
  bound : (fun x => w x • f x) ≲g[L2 volume] 1

structure Approx (s : Scale) (P : Hy (V 4 → LC I F)) (w : Hy (V 4 → ℝ))
    (D : Hy (Set (V 4))) (a : Hy ℝ) (f u : Hy (V 4 → I → F)) : Prop where
  cd : Ev (∀ x ∈ closure D, ContDiffAt ℝ 2 u x)
  init : Ev (∀ x ∈ closure D, x 0 = a → j1 u x = 0)
  poly : u ≲g[s.poly, L2 (volume.restrict D)] 1
  err : (fun x => w x • (wc P u x - f x)) ≺₀g[L2 (volume.restrict D)] 1

structure Works (s : Scale) (p : V 4) (P : Hy (V 4 → LC I F))
    (w : Hy (V 4 → ℝ)) : Prop where
  cont : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (ContinuousAt w x)
  poly : ∀ x : Hy (V 4), Near (𝓝 p) x → w x ≐[s.poly] 1
  solve : ∀ (a b r : Hy ℝ), Small p a b r →
    ∀ (f : Hy (V 4 → I → F)), Test w (region p a b r) f →
    ∃ u : Hy (V 4 → I → F), Approx s P w (region p a b r) a f u

end ParaTest

/-- Local criterion at a standard point. -/
def Parametrix {I F : Type} [Fintype I] [NormedRing F] [NormedAlgebra ℝ F]
    (s : Scale) (p : V 4) (P : Hy (V 4 → LC I F)) : Prop :=
  ∃ w : Hy (V 4 → ℝ), ParaTest.Works s p P w

/-!
## Radar Morawetz statement

`d` is the time direction (1 forward, -1 backward). `θ` may be
used to track an initial surface in different coordinates. We require
smoothness on a slightly larger time interval but estimates only
on the interval. All spatial assumptions are only at radii
of order slab length.
-/

namespace Radar

def slab (τ : ℝ) : Set (V 4) := slab4 (Icc (-τ) τ)

def r (K : ℝ) (x : V 4) : ℝ := K⁻¹ + ‖sp x‖

variable {I : Type} [Fintype I]

def D (K : ℝ) (f : V 4 → I → ℝ) (x : V 4) :=
  √(r K x) • f x

def Z (K : ℝ) (u : V 4 → I → ℝ) (x : V 4) :=
  (√(r K x))⁻¹ • (grad u x, (r K x)⁻¹ • u x)

structure Bounds (s : Scale) (δ : Hy ℝ) (Q : Hy (V 4 → LC I ℝ))
    (θ : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop where
  symm : Ev ((Q x).a.IsSymm)
  a : ‖(Q x).a - eta 4‖ ≲ δ + r s.K x
  da : ‖grad (fun y => (Q y).a) x‖ ≲ 1 + δ / r s.K x
  b : ‖(Q x).b‖ ≲ 1 + δ / r s.K x
  c : ‖(Q x).c‖ ≲ (r s.K x)⁻¹
  dθ : Ev (ContDiffAt ℝ 1 θ x)
  grad : ‖grad θ x - Pi.single 0 1‖ ≺ 1

structure Region (s : Scale) (τ : Hy ℝ) (Q : Hy (V 4 → LC I ℝ))
    (θ : Hy (V 4 → ℝ)) : Prop where
  pos : Ev (0 < τ)
  short : τ ≺ 1
  smooth : ∀ x : Hy (V 4), Ev (x ∈ slab (2*τ)) → ‖sp x‖ ≲ τ →
    Ev (ContDiffAt ℝ ∞ Q x)
  bound : ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺[s.sub] 1 ∧
    ∀ x : Hy (V 4), Ev (x ∈ slab τ) → ‖sp x‖ ≲ τ → Bounds s δ Q θ x

structure Source (s : Scale) (d : ℝ) (τ : Hy ℝ)
    (θ : Hy (V 4 → ℝ)) (f : Hy (V 4 → I → ℝ)) (M : Hy ℝ) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  compact : Ev (HasCompactSupport f)
  time : Ev (tsupport f ⊆ slab4 (Ioo (-τ) τ))
  space : ∀ x : Hy (V 4), Ev (f x ≠ 0) → ‖sp x‖ ≲ τ
  causal : Ev (∀ x ∈ slab τ, d * θ x ≤ 0 → f x = 0)
  bound : D s.K f ≲g[L2 (volume.restrict (slab τ))] M

structure Solution (s : Scale) (d : ℝ) (τ : Hy ℝ) (Q : Hy (V 4 → LC I ℝ))
    (θ : Hy (V 4 → ℝ)) (f : Hy (V 4 → I → ℝ)) (M : Hy ℝ)
    (u : Hy (V 4 → I → ℝ)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ u)
  compact : Ev (HasCompactSupport u)
  past : Ev (∀ x : V 4, d * x 0 ≤ -τ → u x = 0)
  space : ∀ x : Hy (V 4), Ev (x ∈ slab τ) → Ev (u x ≠ 0) → ‖sp x‖ ≲ τ
  causal : Ev (∀ x ∈ slab τ, d * θ x ≤ 0 → u x = 0)
  eqn : Ev (∀ x ∈ slab τ, wc Q u x = f x)
  bound : Z s.K u ≲g[L2 (volume.restrict (slab τ))] (Real.log s.K * M)

end Radar

open Radar in
class RadarAPI : Prop where
  solve : ∀ {I : Type} [Fintype I]
    {s : Scale} {d : ℝ} {τ : Hy ℝ}
    {Q : Hy (V 4 → LC I ℝ)} {θ : Hy (V 4 → ℝ)}
    {f : Hy (V 4 → I → ℝ)} {M : Hy ℝ},
    (d = 1 ∨ d = -1) → Region s τ Q θ → Source s d τ θ f M →
    ∃ u : Hy (V 4 → I → ℝ), Solution s d τ Q θ f M u

/-!
## Axis concentrations

`Shock s D a₀ a err`: `a` converges to `a₀` on the domain, with
gradient error and an extra quantity `err` both vanishing except
for possible focusing concentrations along timelike axes. Local in
ordinary spacetime, no coherence across patches required. In uses
`a`, `a₀` are normalized principal symbols; `err` may encode
convergence of some or all lower order coefficients.

On a regular patch require `o(1)`, on an ordinary neighborhood.
On an axial patch require **power** smallness (with inverse-radius
allowance). We can test this just on the halo, since by underspill
it holds with some power on an ordinary neighborhood. The axis is
an ordinary smooth curve moving normally for the limiting metric.
-/

namespace ShockData

structure Normal (a₀ : V 4 → Mat 4 4) (p : V 4) (z : ℝ → V 3) : Prop where
  center : z (p 0) = sp p
  smooth : ContDiffAt ℝ ∞ z (p 0)
  slope : ∀ᶠ t in 𝓝 (p 0),
    HasDerivAt z (fun i => -a₀ (tx t (z t)) 0 i.succ) t

def r (K : ℝ) (z : ℝ → V 3) (x : V 4) : ℝ :=
  K⁻¹ + ‖sp x - z (x 0)‖

variable {E : Type*} [Norm E]
  (s : Scale) (D : Hy (Set (V 4)))
  (a₀ : V 4 → Mat 4 4) (a : Hy (V 4 → Mat 4 4)) (err : Hy (V 4 → E))
  (p : V 4)

def Reg : Prop :=
  ∃ U ∈ 𝓝 p, ∀ x : Hy (V 4), Ev (x ∈ U) → Ev (x ∈ D) →
    ‖a x - a₀ x‖ ≺ 1 ∧ ‖grad a x - grad a₀ x‖ ≺ 1 ∧ ‖err x‖ ≺ 1

def Node (z : ℝ → V 3) : Prop :=
  Normal a₀ p z ∧
  ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) →
    ‖a x - a₀ x‖ ≺[s.sub] 1 ∧
    r s.K z x * ‖grad a x - grad a₀ x‖ ≺[s.sub] 1 ∧
    r s.K z x * ‖err x‖ ≺[s.sub] 1

def At : Prop :=
  Reg D a₀ a err p ∨ ∃ z, Node s D a₀ a err p z

end ShockData

def Shock {E : Type*} [Norm E]
    (s : Scale) (D : Hy (Set (V 4)))
    (a₀ : V 4 → Mat 4 4) (a : Hy (V 4 → Mat 4 4)) (err : Hy (V 4 → E)) : Prop :=
  ∀ p, ShockData.At s D a₀ a err p

theorem Scale.power_near (s : Scale) {X : Type*} [Nonempty X]
    (l : Filter X) [l.IsCountablyGenerated]
    (D : Hy (Set X)) (f : Hy (X → ℝ))
    (h : ∀ x : Hy X, Near l x → Ev (x ∈ D) → f x ≺[s.sub] 1) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺[s.sub] 1 ∧
      ∃ U ∈ l, Ev (∀ x ∈ U, x ∈ D → |f x| ≤ δ) := by
  let b (n : ℕ) : ℝ := 1 / (n + 1)
  let P : Hy (ℕ → X → Prop) :=
    fun n x => x ∈ D → s.K ^ b n * |f x| < 1
  have m : Ev (∀ x, Monotone fun n => P n x) := by
    filter_upwards [s.huge.one_lt] with i hi x n k e h hx
    apply lt_of_le_of_lt _ (h hx)
    unfold b
    gcongr
    exact hi.le
  have e (x : Hy X) (hx : Near l x) : ∃ n : ℕ, Ev (P n x) := by
    by_cases d : Ev (x ∈ D)
    · obtain ⟨r, hr, hp, ht⟩ := s.huge.strict_subpow_iff.mp (h x hx d)
      obtain ⟨a, ha⟩ := std_zero_iff.mp hr
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < a from ev_const.mp
        (filter_all _i => (¡hp).trans_eq ¡ha))
      refine ⟨n, ?_⟩
      filter_upwards [ha, ht, s.huge.one_lt] with i ha ht hi _
      rw [ha, abs_one] at ht
      apply lt_of_le_of_lt _ ht
      gcongr
      exact hi.le
    · exact ⟨0, ev_imp.mpr fun dx => (d dx).elim⟩
  obtain ⟨n, U, hU, he⟩ := uniformize_near P m e
  have hn := s.huge.one_strict_rpow (.const (b n)) (.of_forall (show 0 < b n by unfold b; positivity))
  have hp := s.huge.rpow_pos (b n)
  refine ⟨(s.K ^ b n)⁻¹, hp.mono fun h => inv_pos.mpr h, ?_, U, hU, ?_⟩
  · ugrow [hn]
  · filter_upwards [he, hp] with i hi hp x hx dx
    rw [← one_div, le_div_iff₀' hp]
    exact le_of_lt (hi x hx dx)

namespace ShockData
open Ultra.Extensions

variable {E : Type*} [SeminormedAddCommGroup E]
  {s : Scale} {D : Hy (Set (V 4))}
  {a₀ : V 4 → Mat 4 4} {a : Hy (V 4 → Mat 4 4)} {err : Hy (V 4 → E)}
  {p : V 4}

theorem Node.fixed {z} (h : Node s D a₀ a err p z) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺[s.sub] 1 ∧
      ∃ U ∈ 𝓝 p, Ev (∀ x ∈ U, x ∈ D →
        ‖a x - a₀ x‖ ≤ δ ∧
        r s.K z x * ‖grad a x - grad a₀ x‖ ≤ δ ∧
        r s.K z x * ‖err x‖ ≤ δ) := by
  obtain ⟨δ, d, d', U, hu, e⟩ := s.power_near (𝓝 p) D
    (fun x => ‖a x - a₀ x‖ + r s.K z x * ‖grad a x - grad a₀ x‖ + r s.K z x * ‖err x‖)
    (by
      intro x hx dx
      obtain ⟨h1, h2, h3⟩ := h.2 x hx dx
      ugrow [h1, h2, h3])
  refine ⟨δ, d, d', U, hu, ?_⟩
  filter_upwards [s.K_pos, e] with i hi e x hx dx
  have hr : 0 < r s.K z x := by unfold r; positivity
  exact parts (by positivity) (by positivity) (by positivity) (e x hx dx)
where
  parts {x y z d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : |x+y+z| ≤ d) :
      x ≤ d ∧ y ≤ d ∧ z ≤ d := by
    have := (abs_le.mp h).2
    constructor
    · linarith
    constructor <;> linarith

theorem Reg.of_halos
    (h : ∀ᶠ q in 𝓝 p, ∀ x : Hy (V 4), Near (𝓝 q) x → Ev (x ∈ D) →
      ‖a x - a₀ x‖ ≺ 1 ∧ ‖grad a x - grad a₀ x‖ ≺ 1 ∧ ‖err x‖ ≺ 1) :
    Reg D a₀ a err p := by
  obtain ⟨V, hV, oV, pV⟩ := mem_nhds_iff.mp h
  obtain ⟨U, hu', hu, hs⟩ := exists_compact_subset oV pV
  refine ⟨U, mem_interior_iff_mem_nhds.mp hu, ?_⟩
  intro x hx
  obtain ⟨q, hq, hqx⟩ := hu'.exists_near hx
  exact hV (hs hq) x hqx

theorem Reg.of_missing (h : ∀ x : Hy (V 4), Near (𝓝 p) x → ¬Ev (x ∈ D)) :
    Reg D a₀ a err p := by
  obtain ⟨U, hu, he⟩ := exists_set_of_near (l := 𝓝 p) (fun x => x ∉ D)
    (fun x hx => ev_not.mpr (h x hx))
  refine ⟨U, hu, fun x hx dx => ?_⟩
  exact (ev_not.mp (filter_all _ => (¡he) _ ¡hx) dx).elim

end ShockData

section

variable {I F : Type} [Fintype I] [NormedAddCommGroup F]

/-- Convergence hypothesis omitting potentials. -/
abbrev ShockB (s : Scale) (D : Hy (Set (V 4)))
    (P₀ : V 4 → LC I F) (P : Hy (V 4 → LC I F)) : Prop :=
  Shock s D (fun x => (P₀ x).a) (fun x => (P x).a)
    (fun x => (P x).b - (P₀ x).b)

/-- Convergence including potentials. -/
abbrev ShockBC (s : Scale) (D : Hy (Set (V 4)))
    (P₀ : V 4 → LC I F) (P : Hy (V 4 → LC I F)) : Prop :=
  Shock s D (fun x => (P₀ x).a) (fun x => (P x).a)
    (fun x => (P x).2 - (P₀ x).2)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
