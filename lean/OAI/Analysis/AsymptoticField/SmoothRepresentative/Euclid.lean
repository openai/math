module

public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.VectorCalculus.MatrixIdentities


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace SmoothRepresentative

variable [Scale] {d : ℕ}

/-- Type synonym of `AsymptoticVector d` with representatives in `V d`. -/
def CEu (d : ℕ) := AsymptoticVector d

namespace CEu

instance : NormedAddCommGroup (CEu d) := inferInstanceAs (NormedAddCommGroup (AsymptoticVector d))
instance : NormedSpace 𝓡 (CEu d) := inferInstanceAs (NormedSpace 𝓡 (AsymptoticVector d))
instance : FiniteDimensional 𝓡 (CEu d) :=
  inferInstanceAs (FiniteDimensional 𝓡 (AsymptoticVector d))

def toVc (x : CEu d) : AsymptoticVector d := x
def ofVc (x : AsymptoticVector d) : CEu d := x

instance : Model (CEu d) (fun _ => V d) where
  rel x z := VRep x z.toVc
  sound' h₁ h₂ := h₁.eq h₂
  exists' z := VRep.exists_rep z.toVc

instance : ModelNorm (CEu d) (fun _ => V d) :=
  ⟨AsymptoticField.toVc.symm, fun _ _ => VRep.iff_represents⟩

@[simp] theorem toVc_ofVc (x : AsymptoticVector d) : toVc (ofVc x) = x := rfl
@[simp] theorem ofVc_toVc (x : CEu d) : ofVc (toVc x) = x := rfl

theorem ofVc_smooth : SMRep (fun _ => WithLp.toLp 2) (ofVc (d := d)) where
  repOn _ _ _ hx := hx
  tameOn _ _ _ hx :=
    (TameAt.id hx.poly).map (PolyGrowth.const
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap)

theorem toVc_smooth : SMRep (fun _ => WithLp.ofLp) (toVc (d := d)) where
  repOn _ _ _ hx := hx
  tameOn _ _ _ hx :=
    (TameAt.id hx.poly).map (PolyGrowth.const
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap)

end CEu

theorem Rep.ofEuclid {x : RepresentativeSequence (V d)} {z : CEu d} (hx : Represents x z) :
    Represents (fun i => (x i).ofLp) z.toVc := hx

theorem Rep.toEuclid {x : RepresentativeSequence (Fin d → ℝ)}
    {z : AsymptoticVector d} (hx : Represents x z) :
    Represents (fun i => WithLp.toLp 2 (x i)) (CEu.ofVc z) := hx

namespace CEu
open Filter

theorem cmag_toVc_le (x : CEu d) : cmag x.toVc ≤ cmag x :=
  (Rep.ofEuclid (represents_reprSeq x)).cmag.le (represents_reprSeq x).cmag
    (Eventually.of_forall fun _ =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le _))

theorem sm_sq : SMRep (fun _ x => ‖x‖ ^ 2) (fun x : CEu d => (cmag x) ^ 2) := by
  have h : SMRep (fun _ x => ‖x‖ ^ 2) (fun x : CEu d => ∑ j, x.toVc j ^ 2) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact .sum fun j _ => (toVc_smooth.proj j).pow 2
  exact ⟨h.tameOn, fun _ _ _ hx => hx.cmag.pow 2⟩

end CEu

omit [Scale] in
theorem slice_open {T X : Type} [TopologicalSpace T] [TopologicalSpace X] {S : Set (T × X)}
    (h : IsOpen S) (t) : IsOpen (Prod.mk t ⁻¹' S) :=
  h.preimage (by fun_prop)

/-! ## Partial derivatives on smooth representatives

The rules below apply to families smooth jointly on arbitrary domains;
to take a derivative in the second variable and retain joint smoothness
we need only open slices in that variable.
-/

namespace SMRepOn

open Function Set
variable {T X Y : Type} {A E F : ℕ → Type}
variable [Model T A] [Model X E] [Model Y F]
variable [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelNorm T A]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

section

variable {g : ∀ i, A i → E i → F i} {f : T → X → Y} {S : Set (T × X)}

omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F] in
theorem slice_snd (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    {u : ∀ i, A i} {t : T} (hu : Represents u t) :
    SMRepOn (fun i => g i (u i)) (f t) (Prod.mk t ⁻¹' S) :=
  h.comp ((SMRepOn.const hu).prodMk SMRepOn.id) fun _ hp => hp

/-- Representative of the partial derivative. Even if the parameter lies
on a boundary: applying the partial derivative to a smooth direction
preserves tameness on *any* set. To see it also represents, pass to each
slice and compute the Col derivative just there. For this we assume the
slices are of unique differentiation and the derivative exists (automatic
for open slices). -/
theorem fderiv_snd (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hs : ∀ t, UniqueDiffOn 𝓡 (Prod.mk t ⁻¹' S))
    (hf : ∀ p ∈ S, DifferentiableAt 𝓡 (f p.1) p.2)
    {v : ∀ i, A i × E i → E i} {w : T × X → X} (hv : SMRepOn v w S) :
    SMRepOn (fun i p => fderiv ℝ (g i p.1) p.2 (v i p))
      (fun p => fderiv 𝓡 (f p.1) p.2 (w p)) S where
  tameOn _ _ hz hp := by
    have ht := h.tameOn hz hp
    refine (ht.fderiv.clm_apply ((TameAt.const PolyGrowth.zero).prodMk
      (hv.tameOn hz hp))).congr ?_
    refine (ht.contDiffAt 1).mono fun i H => (H.eventually (by simp)).mono fun p h => ?_
    have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp p.2
      (f := Prod.mk p.1) (hasFDerivAt_prodMk_right _ _)
    exact DFunLike.congr_fun hd.fderiv (v i p)
  repOn _ _ hz hp := by
    dsimp only
    rw [← (hf _ hz).fderivWithin (hs _ _ hz)]
    exact (h.slice_snd hp.fst).fderiv_apply hz hp.snd (hs _ _ hz) (hv.repOn hz hp)

theorem dirDerivWithin_snd_apply (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hs : ∀ t, IsOpen (Prod.mk t ⁻¹' S))
    {v : ∀ i, A i × E i → E i} {w : T × X → X} (hv : SMRepOn v w S) :
    SMRepOn (fun i p => fderiv ℝ (g i p.1) p.2 (v i p))
      (fun p => AsymptoticField.dirDerivWithin univ (w p) (f p.1) p.2) S := by
  simp_rw [AsymptoticField.dirDerivWithin, fderivWithin_univ]
  exact h.fderiv_snd (fun t => (hs t).uniqueDiffOn)
    (fun p hp => (h.slice_snd (represents_reprSeq p.1)).regOn.diff.differentiableAt
      ((hs p.1).mem_nhds hp)) hv

end

theorem deriv_fst {g : ∀ i, ℝ → E i → F i} {f : 𝓡 → X → Y} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S) (hS : IsOpen S) :
    SMRepOn (fun i p => deriv (g i · p.2) p.1)
      (fun p => AsymptoticField.dirDerivWithin univ 1 (f · p.2) p.1) S := by
  have h' : SMRepOn (F := F) (fun i => uncurry (swap (g i))) (uncurry (swap f))
      (Prod.swap ⁻¹' S) :=
    h.comp (SMRepOn.id.snd.prodMk SMRepOn.id.fst) (fun _ hp => hp)
  exact (h'.dirDerivWithin_snd_apply (slice_open (hS.preimage continuous_swap)) .one).comp
    (SMRepOn.id.snd.prodMk SMRepOn.id.fst) (fun _ hp => hp)

theorem represents_unitVec (j : Fin d) :
    Represents (fun _ => unitVec j) (CEu.ofVc (asymptoticUnitVec j)) :=
  vrep_unitVec j

theorem partialDeriv_snd {g : ∀ i, A i → V d → F i} {f : T → CEu d → Y} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hS : ∀ t, IsOpen (Prod.mk t ⁻¹' S)) (j : Fin d) :
    SMRepOn (fun i p => partialDeriv j (g i p.1) p.2)
      (fun p => AsymptoticField.dirDerivWithin univ (CEu.ofVc (asymptoticUnitVec j)) (f p.1) p.2) S :=
  h.dirDerivWithin_snd_apply hS (.const (represents_unitVec j))

theorem iteratedPartialDeriv_snd {g : ∀ i, A i → V d → F i} {f : T → CEu d → Y} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hS : ∀ t, IsOpen (Prod.mk t ⁻¹' S)) (js : List (Fin d)) :
    SMRepOn (fun i p => iteratedPartialDeriv js (g i p.1) p.2)
      (fun p => AsymptoticField.cds univ (js.map (CEu.ofVc ∘ asymptoticUnitVec)) (f p.1) p.2) S := by
  induction js with
  | nil => exact h
  | cons j js ih =>
    exact partialDeriv_snd (g := fun i t => iteratedPartialDeriv js (g i t))
      (f := fun t => AsymptoticField.cds univ (js.map (CEu.ofVc ∘ asymptoticUnitVec)) (f t)) ih hS j

theorem grad_snd {g : ∀ i, A i → V d → ℝ} {f : T → CEu d → 𝓡} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hS : ∀ t, IsOpen (Prod.mk t ⁻¹' S)) :
    SMRepOn (fun i p => grad (g i p.1) p.2)
      (fun p => CEu.ofVc (cgrad univ (f p.1) p.2)) S :=
  CEu.ofVc_smooth.comp_univ (.pi (h.partialDeriv_snd hS))

theorem coordDivergence_snd {g : ∀ i, A i → V d → V d} {f : T → CEu d → CEu d} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hS : ∀ t, IsOpen (Prod.mk t ⁻¹' S)) :
    SMRepOn (fun i p => coordDivergence (g i p.1) p.2)
      (fun p => cdiv univ (f p.1) p.2) S :=
  .sum fun j _ => (CEu.toVc_smooth.comp_univ (h.partialDeriv_snd hS j)).proj j

omit [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelNorm T A] in
theorem triple {g₀ g₁ g₂ : ∀ i, A i → ℝ} {f₀ f₁ f₂ : T → 𝓡} {S}
    (h₀ : SMRepOn g₀ f₀ S) (h₁ : SMRepOn g₁ f₁ S) (h₂ : SMRepOn g₂ f₂ S) :
    SMRepOn (fun i p => !₂[g₀ i p, g₁ i p, g₂ i p])
      (fun p => CEu.ofVc ![f₀ p, f₁ p, f₂ p]) S := by
  have h j : SMRepOn (fun i p => ![g₀ i p, g₁ i p, g₂ i p] j)
      (fun p => ![f₀ p, f₁ p, f₂ p] j) S := by
    fin_cases j
    exact h₀
    exact h₁
    exact h₂
  exact CEu.ofVc_smooth.comp_univ (.pi h)

theorem curl_snd {g : ∀ i, A i → R3 → R3} {f : T → CEu 3 → CEu 3} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hS : ∀ t, IsOpen (Prod.mk t ⁻¹' S)) :
    SMRepOn (fun i p => curl (g i p.1) p.2)
      (fun p => CEu.ofVc (ccurl univ (f p.1) p.2)) S := by
  have hd j k := (CEu.toVc_smooth.comp_univ (h.partialDeriv_snd hS j)).proj k
  have hsub j k := (hd j k).sub (hd k j)
  exact .triple (hsub 1 2) (hsub 2 0) (hsub 0 1)

omit [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelNorm T A] in
theorem cross {g g' : ∀ i, A i → R3} {f f' : T → CEu 3} {S}
    (h : SMRepOn g f S) (h' : SMRepOn g' f' S) :
    SMRepOn (fun i p => VectorCalculus.cross (g i p) (g' i p))
      (fun p => CEu.ofVc (crossProduct (f p).toVc (f' p).toVc)) S := by
  have hm j k := ((CEu.toVc_smooth.comp_univ h).proj j).mul
    ((CEu.toVc_smooth.comp_univ h').proj k)
  have hsub j k := (hm j k).sub (hm k j)
  exact .triple (hsub 1 2) (hsub 2 0) (hsub 0 1)

/-- Convert smooth vector field representatives with Euclidean model
to (or from) the usual representatives. -/
theorem euclidean_joint {g : ∀ i, A i → V d → V d}
    {f : T → CEu d → CEu d} {S : Set (T × CEu d)} :
    SMRepOn (fun i => uncurry (g i)) (uncurry f) S ↔
      SMRepOn (fun i (p : A i × (Fin d → ℝ)) =>
        (g i p.1 (WithLp.toLp 2 p.2)).ofLp)
        (fun p : T × AsymptoticVector d => (f p.1 (CEu.ofVc p.2)).toVc) S := by
  constructor
  · intro h
    exact CEu.toVc_smooth.comp_univ (h.comp (SMRepOn.id.fst.prodMk
      (CEu.ofVc_smooth.comp_univ SMRepOn.id.snd)) (fun _ hp => hp))
  · intro h
    exact CEu.ofVc_smooth.comp_univ (h.comp (SMRepOn.id.fst.prodMk
      (CEu.toVc_smooth.comp_univ SMRepOn.id.snd)) (fun _ hp => hp))

/-! ## Without parameters -/

omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F] in
private theorem dummy {g : ∀ i, E i → F i} {f : X → Y} {S} :
    SMRepOn g f S ↔
      SMRepOn (fun i => uncurry (fun _ : ℝ => g i)) (uncurry (fun _ : 𝓡 => f)) (Prod.snd ⁻¹' S) :=
  ⟨fun h => h.comp SMRepOn.id.snd (fun _ hp => hp),
    fun h => h.slice_snd Represents.zero⟩

theorem partialDeriv {g : ∀ i, V d → F i} {f : CEu d → Y} {S}
    (h : SMRepOn g f S) (hS : IsOpen S) (j : Fin d) :
    SMRepOn (fun i => VectorCalculus.partialDeriv j (g i))
      (AsymptoticField.dirDerivWithin univ (CEu.ofVc (asymptoticUnitVec j)) f) S :=
  dummy.mpr ((dummy.mp h).partialDeriv_snd (fun _ => hS) j)

theorem coordDivergence {g : RepresentativeSequence (V d → V d)} {f : CEu d → CEu d} {S}
    (h : SMRepOn g f S) (hS : IsOpen S) :
    SMRepOn (fun i => VectorCalculus.coordDivergence (g i)) (fun x : CEu d => cdiv univ f x) S :=
  dummy.mpr ((dummy.mp h).coordDivergence_snd (fun _ => hS))

theorem curl {g : RepresentativeSequence (R3 → R3)} {f : CEu 3 → CEu 3} {S}
    (h : SMRepOn g f S) (hS : IsOpen S) :
    SMRepOn (fun i => VectorCalculus.curl (g i)) (fun x : CEu 3 => CEu.ofVc (ccurl univ f x)) S :=
  dummy.mpr ((dummy.mp h).curl_snd (fun _ => hS))

end SMRepOn

/-! ## Matrices and determinants -/

open Function Set
open scoped Matrix.Norms.Elementwise

variable {e : ℕ}

theorem represents_asymptoticUnitVec (k : Fin d) :
    Represents (fun _ => Pi.single k (1 : ℝ)) (asymptoticUnitVec k) :=
  SMRepOn.represents_unitVec k

namespace SMRepOn

variable {E : ℕ → Type} {X : Type} [Model X E]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem product {ι : Type*} [Fintype ι] {f : ι → ∀ i, E i → ℝ} {g : ι → X → 𝓡} {S}
    (h : ∀ j, SMRepOn (f j) (g j) S) :
    SMRepOn (fun i x => ∏ j, f j i x) (fun z => ∏ j, g j z) S := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .one
  | @insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih

theorem matrix_iff {f : ∀ i, E i → Matrix (Fin d) (Fin e) ℝ} {g : X → AsymptoticMatrix d e} {S} :
    SMRepOn f g S ↔
    ∀ j k, SMRepOn (fun i x => f i x j k) (fun z => g z j k) S := by
  change SMRepOn _ (show X → Fin d → Fin e → 𝓡 from g) S ↔ _
  exact ⟨fun h j k => (h.proj j).proj k, fun h => .pi fun j => .pi (h j)⟩

theorem det {f : ∀ i, E i → Matrix (Fin d) (Fin d) ℝ} {g : X → AsymptoticMatrix d d} {S}
    (h : SMRepOn f g S) :
    SMRepOn (fun i x => (f i x).det) (fun z => (g z).det) S := by
  simp_rw [Matrix.det_apply']
  exact sum fun σ _ => (const (Represents.intCast _)).mul (product fun i => matrix_iff.mp h (σ i) i)

theorem jacobian_max {f : ℕ → (Fin d → ℝ) → (Fin e → ℝ)}
    {g : AsymptoticVector d → AsymptoticVector e} {S} (h : SMRepOn f g S) (hs : UniqueDiffOn 𝓡 S) :
    SMRepOn (fun i x => Matrix.of fun j k => fderiv ℝ (f i) x (Pi.single k 1) j)
      (jacobianWithin S g) S :=
  matrix_iff.mpr fun j k => (h.cd hs (represents_asymptoticUnitVec k)).proj j

theorem jacobian {f : ℕ → V d → V e} {g : CEu d → CEu e} {S}
    (h : SMRepOn f g S) (hs : UniqueDiffOn 𝓡 S) :
    SMRepOn (fun i x => matEquiv.symm (fderiv ℝ (f i) x))
      (fun x : CEu d => jacobianWithin S g x) S := by
  refine matrix_iff.mpr fun j k => ?_
  simp_rw [matEquiv_symm_apply]
  exact (CEu.toVc_smooth.comp_univ (h.cd hs (represents_unitVec k))).proj j

/-! ### Partial derivatives on arbitrary parameter sets -/

variable {A : ℕ → Type} {T : Type} [Model T A]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
variable [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelNorm T A]

set_option backward.isDefEq.respectTransparency false in
theorem jacobian_snd {g : ∀ i, A i → V d → V e} {f : T → CEu d → CEu e} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hs : ∀ t, UniqueDiffOn 𝓡 (Prod.mk t ⁻¹' S))
    (hf : ∀ p ∈ S, DifferentiableAt 𝓡 (f p.1) p.2) :
    SMRepOn (fun i p => matEquiv.symm (fderiv ℝ (g i p.1) p.2))
      (fun p : T × CEu d => jacobianWithin univ (f p.1) p.2) S := by
  refine matrix_iff.mpr fun j k => ?_
  simp only [matEquiv_symm_apply, jacobianWithin, Matrix.of_apply,
    AsymptoticField.dirDerivWithin, fderivWithin_univ]
  exact (CEu.toVc_smooth.comp_univ (h.fderiv_snd hs hf (.const (represents_unitVec k)))).proj j

theorem det_snd {g : ∀ i, A i → V d → V d} {f : T → CEu d → CEu d} {S}
    (h : SMRepOn (fun i => uncurry (g i)) (uncurry f) S)
    (hs : ∀ t, UniqueDiffOn 𝓡 (Prod.mk t ⁻¹' S))
    (hf : ∀ p ∈ S, DifferentiableAt 𝓡 (f p.1) p.2) :
    SMRepOn (fun i p => (fderiv ℝ (g i p.1) p.2).det)
      (fun p : T × CEu d => (jacobianWithin univ (f p.1) p.2).det) S := by
  simp_rw [det_eq]
  exact (h.jacobian_snd hs hf).det

end SMRepOn

/-! ## Switching ODEs between models

Only affects nearly-internality. -/

namespace CEu

abbrev field (v : 𝓡 → AsymptoticVector d → AsymptoticVector d) : 𝓡 → CEu d → CEu d := v

variable {v : 𝓡 → AsymptoticVector d → AsymptoticVector d}

theorem adapter (S : Set (𝓡 × CEu d)) :
    RegularOn (fun p => (p.1, CEu.toVc p.2)) S :=
  RegularOn.id.fst.prod (toVc_smooth.regOn.after RegularOn.id.snd)

theorem trajectory {y : 𝓡 → AsymptoticVector d} {I} :
    CTraj (field v) y I ↔ CTraj v y I :=
  ⟨fun h => ⟨toVc_smooth.regOn.ni.after h.ni, h.deriv⟩,
    fun h => ⟨ofVc_smooth.regOn.ni.after h.ni, h.deriv⟩⟩

theorem stability {a b x} (s : StableFlow v a b x) :
    StableFlow (field v) a b x := by
  obtain ⟨y, h, e, m, c⟩ := s
  refine ⟨y, trajectory.mpr h, e, m, c.nonneg, ?_, c.linear,
    fun _ h _ k _ hz => c.bound _ h _ k _ (trajectory.mp hz)⟩
  exact ofVc_smooth.regOn.ni.after (c.ni.comp (adapter _).ni fun _ h => ⟨h.1, trivial⟩)

theorem flows (v : 𝓡 → AsymptoticVector d → AsymptoticVector d) (a b) :
    cflow (field v) a b = cflow v a b := by
  funext x
  unfold cflow
  congr 1
  funext z
  exact propext (exists_congr (fun _ => and_congr trajectory .rfl))

end CEu

end SmoothRepresentative

end

end OAI.Analysis.AsymptoticField
