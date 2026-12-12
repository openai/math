import Mathlib.LinearAlgebra.TensorProduct.Pi
import OAI.RepresentationTheory.Graded.MatrixCoefficients

/-!
An equivariantly split inclusion induces a filtration on the coproduct by the factors already
adjoined.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients.CellExtensions

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Graded

variable {G : Type} [Group G] {O : CoordinateRing G}
variable {I V W : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable (o : RegularGroup O) (X : MatrixModule O) (ρ : RationalRep O V)

/-- Representation on rows of matrices with columns indexed by X. -/
def rows : RationalRep O (X.indices → V) where
  act g := {
    toFun := fun f j => ∑ k, X.m g⁻¹ k j • ρ g (f k)
    map_add' := by intros; ext; simp [smul_add,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.smul_sum,smul_smul,mul_comm]
  }
  one f := by ext; simp [Matrix.one_apply]
  mul g h f := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, X.mul,
      Matrix.mul_apply, Finset.sum_smul, ρ.mul, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  poly f := IsPolynomial.pi fun j => IsPolynomial.sum fun k _ =>
    ((IsPolynomial.scalar.mpr (X.matrixRep.regular k j)).comp o.reg_inv).smul (ρ.poly (f k))

lemma rows_apply (g : G) (f : X.indices → V) (j) :
    rows o X ρ g f j = ∑ k, X.m g⁻¹ k j • ρ g (f k) := rfl

/-- Row representation over the field. -/
abbrev scalarAction := rows o X (RationalRep.trivial O ℂ)

lemma scalarAction_std (g : G) (i j : X.indices) :
    scalarAction o X g (MatrixRep.std i) j = X.m g⁻¹ i j := by
  unfold scalarAction
  simp [rows_apply, RationalRep.trivial]

def EquivariantTuple (f : X.indices → V) : Prop :=
  ∀ g i, ρ g (f i) = ∑ j, X.m g⁻¹ i j • f j

lemma equivariantTuple_of_map {l : (X.indices → ℂ) →ₗ[ℂ] V}
    (h : (scalarAction o X).Intertwines ρ l) :
    EquivariantTuple X ρ (fun i => l (MatrixRep.std i)) := by
  intro g i
  simp_rw [← h g, ← map_smul, ← map_sum, ← scalarAction_std o, MatrixRep.sum_std]

lemma hom_rows (Y : MatrixModule O) (M : X.mats Y V) :
    M ∈ X.hom Y ρ ↔ EquivariantTuple Y (rows o X ρ) M := by
  change (∀ g, Entry.right _ (Entry.left _ (Entry.map (ρ g) M)) = M) ↔ _
  simp_rw [← Entry.left_right]
  let n (g : G) := Entry.right (X.m g⁻¹) (Entry.map (ρ g) M)
  change (∀ g, Entry.left (Y.m g) (n g) = M) ↔ _
  constructor
  · intro h g i
    have e : n g = Entry.left (Y.m g⁻¹) M := by
      conv_rhs => rw [← h g, ← Entry.left_mul, Y.inv_mul, Entry.left_one]
    change n g i = _
    rw [e]
    ext j
    simp [Entry.left_apply]
  · intro h g
    have e : n g = Entry.left (Y.m g⁻¹) M := by
      ext i j
      change rows o X ρ g (M i) j = _
      rw [h]
      simp [Entry.left_apply]
    rw [e, ← Entry.left_mul, Y.mul_inv, Entry.left_one]

variable {X ρ}

lemma EquivariantTuple.post {σ : RationalRep O W} {f : X.indices → V} (h : EquivariantTuple X ρ f)
    {l : V →ₗ[ℂ] W} (m : ρ.Intertwines σ l) :
    EquivariantTuple X σ (fun i => l (f i)) := by
  intro g i
  simp_rw [← m g, h g, map_sum, map_smul]

lemma rows_maps {σ : RationalRep O W} {l : V →ₗ[ℂ] W} (m : ρ.Intertwines σ l)
    (r : (X.indices → V) →ₗ[ℂ] (X.indices → W)) (e : ∀ f i, r f i = l (f i)) :
    (rows o X ρ).Intertwines (rows o X σ) r := by
  intro g f
  ext
  simp [rows_apply, e, m g]

/-- Matrix coefficients span the function algebra on G. -/
def SpansCoefficients (L : I → MatrixModule O) : Prop :=
  O.toSubmodule ≤ Submodule.span ℂ {f | ∃ (i : I) (a b : (L i).indices),
    f = fun g => (L i).m g a b}

variable (R : Reductive O) {L : I → MatrixModule O}

include R in
lemma scalarAction_gen (span : SpansCoefficients L) (ρ : RationalRep O V)
    (T : Submodule ℂ V)
    (h : ∀ i f, (scalarAction R.toRegularGroup (L i)).Intertwines ρ f → ∀ z, f z ∈ T) :
    ∀ v : V, v ∈ T := by
  have aux {φ : G → V} (p : IsPolynomial O φ) :
      integrate R.mean (fun g => ρ g (φ g)) ∈ T := by
    induction p with
    | add _ _ a b =>
      simp only [map_add, map_add_fun]
      exact T.add_mem a b
    | @gen s hs v =>
      have hs' := span (show s ∈ O.toSubmodule from hs)
      clear hs
      induction hs' using Submodule.span_induction with
      | add _ _ _ _ a b =>
        simp only [Pi.add_apply, add_smul, map_add, map_add_fun]
        exact T.add_mem a b
      | smul c _ _ a =>
        simp only [Pi.smul_apply, smul_assoc, map_smul, map_smul_fun] at a ⊢
        exact T.smul_mem c a
      | zero =>
        simp only [Pi.zero_apply, zero_smul, map_zero]
        rw [R.integrate_const]
        exact T.zero_mem
      | mem _ e =>
        obtain ⟨i, a, b, rfl⟩ := e
        let w : ((L i).indices → ℂ) →ₗ[ℂ] V := (LinearMap.proj b).smulRight v
        have e := h i _ (R.maps_average _ ρ w) (MatrixRep.std a)
        simp only [R.average_apply, RationalRep.conj_apply, w,
          LinearMap.smulRight_apply, LinearMap.proj_apply, scalarAction_std, inv_inv] at e
        exact e
  intro v
  have e := aux ((ρ.poly v).comp R.reg_inv)
  simpa only [RationalRep.apply_inv_apply, R.integrate_const] using e

include R in
lemma retracts {σ : RationalRep O W} {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) :
    ∃ r, σ.Intertwines ρ r ∧ ∀ v, l (r (l v)) = l v := by
  let τ := σ.sub l.range h.range
  have m : ρ.Intertwines τ l.rangeRestrict := fun g v => Subtype.ext (h g v)
  obtain ⟨s, hs, e⟩ := R.sectionMap m l.surjective_rangeRestrict
  obtain ⟨t, ht, d⟩ := R.retraction (σ.maps_sub l.range h.range) Subtype.val_injective
  refine ⟨s ∘ₗ t, hs.comp ht, fun v => ?_⟩
  have a : t (l v) = l.rangeRestrict v := LinearMap.congr_fun d (l.rangeRestrict v)
  rw [LinearMap.comp_apply, a]
  exact congrArg Subtype.val (LinearMap.congr_fun e (l.rangeRestrict v))

variable (X ρ)

structure SplitEquivariantMap (T : Submodule ℂ V) where
  inclusion : (X.indices → ℂ) →ₗ[ℂ] V
  projection : V →ₗ[ℂ] (X.indices → ℂ)
  equivariant_inclusion : (scalarAction o X).Intertwines ρ inclusion
  equivariant_projection : ρ.Intertwines (scalarAction o X) projection
  fixes (v) : inclusion (projection (inclusion v)) = inclusion v
  vanishes {y} : y ∈ T → projection y = 0
  image_not_le : ¬ inclusion.range ≤ T

variable {X}

theorem splitEquivariantMap (span : SpansCoefficients L) {T S : Submodule ℂ V}
    (t : ρ.Stable T) (s : ρ.Stable S) (h : ¬ S ≤ T) :
    ∃ i, ∃ b : SplitEquivariantMap R.toRegularGroup (L i) ρ T, b.inclusion.range ≤ S := by
  have h' : ¬ (∀ i f, (scalarAction R.toRegularGroup (L i)).Intertwines (ρ.sub S s) f →
      ∀ z, f z ∈ T.comap S.subtype) := by
    intro hyp
    exact h (fun {y} hy => scalarAction_gen R span _ _ hyp ⟨y, hy⟩)
  push Not at h'
  obtain ⟨i, f, hf, z, hz⟩ := h'
  let l := S.subtype ∘ₗ f
  have hl : (scalarAction R.toRegularGroup (L i)).Intertwines ρ l := (ρ.maps_sub S s).comp hf
  have hm := (ρ.maps_quot T t).comp hl
  obtain ⟨r, hr, d⟩ := retracts R hm
  let g := r ∘ₗ T.mkQ
  have hg : ρ.Intertwines (scalarAction R.toRegularGroup (L i)) g := hr.comp (ρ.maps_quot T t)
  let k := l ∘ₗ g ∘ₗ l
  have q (v) : T.mkQ (k v) = T.mkQ (l v) := d v
  have e (v) : g (k v) = g (l v) := congrArg r (q v)
  refine ⟨i, ⟨k, g, hl.comp (hg.comp hl), hg, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    rw [e]
    exact congrArg l (e v)
  · intro y hy
    have : T.mkQ y = 0 := by simpa
    rw [show g y = r (T.mkQ y) from rfl, this, map_zero]
  · intro hyp
    apply hz
    change l z ∈ T
    have a : k z ∈ T := hyp ⟨_, rfl⟩
    have : T.mkQ (l z) = 0 := by rw [← q]; simpa
    simpa using this
  · rintro _ ⟨v, rfl⟩
    exact (f (g (l v))).property

namespace SplitEquivariantMap

variable {ρ} {o} {T : Submodule ℂ V} (b : SplitEquivariantMap o X ρ T)

def top : Submodule ℂ V := T ⊔ b.inclusion.range

lemma lt : T < b.top :=
  lt_of_le_not_ge le_sup_left fun h => b.image_not_le (le_trans le_sup_right h)

lemma stable (h : ρ.Stable T) : ρ.Stable b.top := by
  intro g y hy
  obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, h g hx, _, b.equivariant_inclusion.range g hu, rfl⟩

lemma remain {y} (hy : y ∈ b.top) : y - b.inclusion (b.projection y) ∈ T := by
  obtain ⟨x, hx, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, b.vanishes hx, zero_add, b.fixes, add_sub_cancel_right]
  exact hx

def post (i : X.indices) := b.inclusion (MatrixRep.std i)

def projectorMatrix : Matrix X.indices X.indices ℂ := Matrix.of fun i => b.projection (b.post i)

lemma equivariantTuple : EquivariantTuple X ρ b.post :=
  equivariantTuple_of_map o X ρ b.equivariant_inclusion

lemma projectorMatrix_scalar : b.projectorMatrix ∈ X.scalar X :=
  (hom_rows o X _ X _).mpr (b.equivariantTuple.post b.equivariant_projection)

lemma sum_eq (v : X.indices → ℂ) :
    ∑ i, v i • b.post i = b.inclusion v := by
  simp_rw [post, ← map_smul, ← map_sum, MatrixRep.sum_std]

lemma sum_projectorMatrix (i : X.indices) :
    ∑ j, b.projectorMatrix i j • b.post j = b.post i :=
  (b.sum_eq (b.projection (b.post i))).trans (b.fixes _)

lemma projectorMatrix_mul : b.projectorMatrix * b.projectorMatrix = b.projectorMatrix := by
  ext i j
  have e := congrArg (fun y => b.projection y j) (b.sum_projectorMatrix i)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  exact e

end SplitEquivariantMap

end

end OAI.CategoryTheory.GroupoidCoefficients.CellExtensions

/-! Base extension on row spaces, and row operations across an extension step. -/

namespace OAI.CategoryTheory.GroupoidCoefficients.CellExtensions

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Graded

variable {G : Type} [Group G] {O : CoordinateRing G}
variable {I V W : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable {K : Type} [AddCommGroup K] [Module ℂ K]

/-- Products of A with new generators K give B freely. -/
structure FreeProductMap (ρ : RationalRep O K) (α : RationalRep O V) (β : RationalRep O W) where
  prod : V →ₗ[ℂ] K →ₗ[ℂ] W
  free : Function.Bijective (TensorProduct.lift prod)
  acts : MatrixModule.EquiPair α ρ β prod

namespace FreeProductMap
variable {ρ : RationalRep O K} {α : RationalRep O V} {β : RationalRep O W}
  (p : FreeProductMap ρ α β)
variable (X : MatrixModule O)

def multiplyTuple : V →ₗ[ℂ] (X.indices → K) →ₗ[ℂ] (X.indices → W) where
  toFun x := LinearMap.pi fun j => p.prod x ∘ₗ LinearMap.proj j
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma multiplyTuple_at (x k j) : p.multiplyTuple X x k j = p.prod x (k j) := rfl

lemma multiplyTuple_rows (o : RegularGroup O) (g : G) (x : V) (k : X.indices → K) :
    rows o X β g (p.multiplyTuple X x k) = p.multiplyTuple X (α g x) (rows o X ρ g k) := by
  ext; simp [rows_apply, multiplyTuple_at, p.acts g]

def tensorEquiv : V ⊗[ℂ] (X.indices → K) ≃ₗ[ℂ] (X.indices → W) :=
  (TensorProduct.piRight ℂ ℂ V (fun _ => K)).trans
    (.piCongrRight fun _ => LinearEquiv.ofBijective _ p.free)

lemma tensorEquiv_tmul (x k) :
    p.tensorEquiv X (x ⊗ₜ k) = p.multiplyTuple X x k := by
  ext; simp [tensorEquiv, multiplyTuple_at]

variable {X}

def coefficientSpan (T : Submodule ℂ (X.indices → K)) : Submodule ℂ (X.indices → W) :=
  Submodule.span ℂ { y | ∃ x, ∃ k ∈ T, y = p.multiplyTuple X x k }

variable {T : Submodule ℂ (X.indices → K)}

lemma coefficientSpan_multiplyTuple (x : V) {k} (hk : k ∈ T) :
    p.multiplyTuple X x k ∈ p.coefficientSpan T :=
  Submodule.subset_span ⟨x, k, hk, rfl⟩

lemma coefficientSpan_mono : Monotone (p.coefficientSpan (X := X)) := by
  intro S T h
  apply Submodule.span_le.mpr
  rintro _ ⟨x, k, hk, rfl⟩
  exact p.coefficientSpan_multiplyTuple x (h hk)

lemma coefficientSpan_bot : p.coefficientSpan (X := X) ⊥ = ⊥ := by
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, k, hk, rfl⟩
  rw [show k = 0 from hk, map_zero]
  rfl

lemma coefficientSpan_top : p.coefficientSpan (X := X) ⊤ = ⊤ := by
  apply top_unique
  intro y hy; clear hy
  obtain ⟨w, rfl⟩ := (p.tensorEquiv X).surjective y
  induction w with
  | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | tmul x k => rw [tensorEquiv_tmul]; exact p.coefficientSpan_multiplyTuple _ trivial

lemma coefficientSpan_lim [Nonempty I] (t : I → Submodule ℂ (X.indices → K))
    (d : Directed (· ≤ ·) t) {y} :
    y ∈ p.coefficientSpan (⨆ i, t i) ↔ ∃ i, y ∈ p.coefficientSpan (t i) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, k, hk, rfl⟩ := h
      obtain ⟨i, e⟩ := (Submodule.mem_iSup_of_directed t d).mp hk
      exact ⟨i, p.coefficientSpan_multiplyTuple x e⟩
    | zero => exact ⟨Classical.ofNonempty,Submodule.zero_mem _⟩
    | add _ _ _ _ h k =>
      obtain ⟨i, h⟩ := h
      obtain ⟨j, k⟩ := k
      obtain ⟨l, a, b⟩ := d i j
      exact ⟨l, Submodule.add_mem _ (p.coefficientSpan_mono a h) (p.coefficientSpan_mono b k)⟩
    | smul c _ _ h =>
      obtain ⟨i, h⟩ := h
      exact ⟨i, Submodule.smul_mem _ _ h⟩
  · rintro ⟨i, h⟩
    exact p.coefficientSpan_mono (le_iSup t i) h

variable {o : RegularGroup O}

lemma coefficientSpan_stable (h : (rows o X ρ).Stable T) :
    (rows o X β).Stable (p.coefficientSpan T) := by
  intro g
  have : p.coefficientSpan T ≤ (p.coefficientSpan T).comap (rows o X β g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, k, hk, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, multiplyTuple_rows]
    exact p.coefficientSpan_multiplyTuple _ (h _ hk)
  exact fun _ hy => this hy

/-! Lifting the row steps along the extension. -/

variable {Z : MatrixModule O} (b : SplitEquivariantMap o Z (rows o X ρ) T)

/-- Representation of the adjoined part, from columns labelled by Z. -/
def sumEvaluation : (Z.indices → V) →ₗ[ℂ] (X.indices → W) :=
  ∑ i, (p.multiplyTuple X).flip (b.post i) ∘ₗ LinearMap.proj i

lemma sumEvaluation_apply (w : Z.indices → V) :
    p.sumEvaluation b w = ∑ i, p.multiplyTuple X (w i) (b.post i) := by
  simp [sumEvaluation, LinearMap.sum_apply]

/-- Extract the new coordinates by projection along b. -/
def intermediateSubspace : (X.indices → W) →ₗ[ℂ] (Z.indices → V) :=
  LinearMap.pi fun i =>
    TensorProduct.lift (LinearMap.smulRightₗ (LinearMap.proj i ∘ₗ b.projection)) ∘ₗ
      (p.tensorEquiv X).symm.toLinearMap

lemma intermediateSubspace_multiplyTuple (x : V) (k : X.indices → K) (i) :
    p.intermediateSubspace b (p.multiplyTuple X x k) i = b.projection k i • x := by
  rw [← tensorEquiv_tmul]
  simp [intermediateSubspace]

lemma intermediateSubspace_maps :
    (rows o X β).Intertwines (rows o Z α) (p.intermediateSubspace b) := by
  intro g y
  obtain ⟨u, rfl⟩ := (p.tensorEquiv X).surjective y
  induction u with
  | add _ _ h k => simp [h,k]
  | tmul x k =>
    ext
    rw [tensorEquiv_tmul, multiplyTuple_rows, intermediateSubspace_multiplyTuple,
        b.equivariant_projection]
    simp [scalarAction, rows_apply, intermediateSubspace_multiplyTuple, RationalRep.trivial,
      Finset.sum_smul, smul_smul]

lemma intermediateSubspace_old {y} (hy : y ∈ p.coefficientSpan T) :
    p.intermediateSubspace b y = 0 := by
  suffices p.coefficientSpan T ≤ LinearMap.ker (p.intermediateSubspace b) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨x, k, hk, rfl⟩
  change p.intermediateSubspace b _ = 0
  ext
  simp [intermediateSubspace_multiplyTuple, b.vanishes hk]

lemma sumEvaluation_mem (w) : p.sumEvaluation b w ∈ p.coefficientSpan b.top := by
  rw [sumEvaluation_apply]
  refine Submodule.sum_mem _ (fun i _ => p.coefficientSpan_multiplyTuple _ ?_)
  exact Submodule.mem_sup_right ⟨_, rfl⟩

lemma sumEvaluation_intermediateSubspace_multiplyTuple (x : V) (k : X.indices → K) :
    p.sumEvaluation b (p.intermediateSubspace b (p.multiplyTuple X x k)) = p.multiplyTuple X x
      (b.inclusion (b.projection k)) := by
  rw [sumEvaluation_apply, ← b.sum_eq]
  simp [intermediateSubspace_multiplyTuple]

lemma sumEvaluation_remain {y} (hy : y ∈ p.coefficientSpan b.top) :
    y - p.sumEvaluation b (p.intermediateSubspace b y) ∈ p.coefficientSpan T := by
  suffices p.coefficientSpan b.top ≤ (p.coefficientSpan T).comap
      (LinearMap.id - p.sumEvaluation b ∘ₗ p.intermediateSubspace b) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨x, k, hk, rfl⟩
  change p.multiplyTuple X x k - p.sumEvaluation b _ ∈ p.coefficientSpan T
  rw [sumEvaluation_intermediateSubspace_multiplyTuple, ← map_sub]
  exact p.coefficientSpan_multiplyTuple _ (b.remain hk)

lemma intermediateSubspace_sumEvaluation (w) (j) :
    p.intermediateSubspace b (p.sumEvaluation b w) j = ∑ i, b.projectorMatrix i j • w i := by
  simp [sumEvaluation_apply, intermediateSubspace_multiplyTuple,
      SplitEquivariantMap.projectorMatrix]

def piece (U : Submodule ℂ K) : Submodule ℂ W :=
  Submodule.span ℂ {y | ∃ x, ∃ k ∈ U, y = p.prod x k}

variable (H : Grading ℂ K)

/-- Triangular generation. -/
def AdmitsCell (bd : K →ₗ[ℂ] W) : Prop :=
  ∀ U : Submodule ℂ K,
    ρ.Stable U → (scale H).Stable U → U ≠ ⊤ →
    ∃ (i : Degree) (k : K), k ∈ H.component i ∧ k ∉ U ∧ bd k ∈ p.piece U

structure Stable (o : RegularGroup O) (ρ : RationalRep O K) (T : Submodule ℂ (X.indices → K)) :
    Prop where
  stable : (rows o X ρ).Stable T
  scale_stable (z : GradingTorus) : ∀ k ∈ T, (fun i => scale H z (k i)) ∈ T

lemma stable_bot : Stable H o ρ (X := X) ⊥ where
  stable := by
    intro g k hk; rw [show k = 0 from hk, map_zero]; rfl
  scale_stable := by
    intro z k hk
    change _ = 0
    rw [show k = 0 from hk]
    ext; simp

lemma stable_lim [Nonempty I] {t : I → Submodule ℂ (X.indices → K)}
    (d : Directed (· ≤ ·) t) (h : ∀ i, Stable H o ρ (t i)) :
    Stable H o ρ (⨆ i, t i) where
  stable := by
    intro g k
    rw [Submodule.mem_iSup_of_directed _ d, Submodule.mem_iSup_of_directed _ d]
    exact fun e => e.imp fun i f => (h i).stable g f
  scale_stable z k := by
    rw [Submodule.mem_iSup_of_directed _ d, Submodule.mem_iSup_of_directed _ d]
    exact fun e => e.imp fun i => (h i).scale_stable z k

def componentSpace (i : Degree) : Submodule ℂ (X.indices → K) :=
  Submodule.pi Set.univ fun _ => H.component i

lemma componentSpace_stable (gρ : ∀ g, OAI.RepresentationTheory.Graded.PreservesDegree H H (ρ g)) (i : Degree) :
    (rows o X ρ).Stable (componentSpace H i) := by
  intro g k hk j _
  rw [rows_apply]
  exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (gρ g (hk l trivial)))

lemma stable_top (h : Stable H o ρ T)
    {i : Degree} (g : b.inclusion.range ≤ componentSpace H i) :
    Stable H o ρ b.top where
  stable := b.stable h.stable
  scale_stable z k hk := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hk
    refine Submodule.mem_sup.mpr ⟨_, h.scale_stable z x hx, _, b.inclusion.range.smul_mem
        (character z i) hy, ?_⟩
    ext j
    simp [scale_on (g hy j trivial)]

def commonSupport (T : Submodule ℂ (X.indices → K)) : Submodule ℂ K :=
  ⨅ i, T.comap (LinearMap.single ℂ (fun _ => K) i)

lemma commonSupport_mem (k : K) : k ∈ commonSupport T ↔ ∀ i, Pi.single i k ∈ T :=
  Submodule.mem_iInf _

lemma commonSupport_row (f : X.indices → K) (h : ∀ i, f i ∈ commonSupport T) : f ∈ T := by
  rw [← Finset.univ_sum_single f]
  exact T.sum_mem fun i _ => (commonSupport_mem _).mp (h i) i

lemma commonSupport_proper (h : T ≠ ⊤) : commonSupport T ≠ ⊤ :=
  fun e => h (top_unique fun f _ => commonSupport_row f (by rw [e]; exact fun _ => trivial))

lemma commonSupport_stable (h : Stable H o ρ T) : ρ.Stable (commonSupport T) := by
  intro g k hk
  refine (commonSupport_mem _).mpr fun i => ?_
  rw [← (rows o X ρ).apply_inv_apply g (Pi.single i _)]
  refine h.stable _ (commonSupport_row _ fun j => ?_)
  simp [rows_apply, Pi.single_apply, apply_ite]
  exact (commonSupport T).smul_mem _ hk

lemma commonSupport_scale (h : Stable H o ρ T) : (scale H).Stable (commonSupport T) := by
  intro z k hk
  refine (commonSupport_mem _).mpr fun i => ?_
  convert h.scale_stable z _ ((commonSupport_mem _).mp hk i) using 1
  ext j; by_cases e : j = i <;> simp [e]

lemma piece_row (i : X.indices) {y} (hy : y ∈ p.piece (commonSupport T)) :
    Pi.single i y ∈ p.coefficientSpan T := by
  suffices p.piece (commonSupport T) ≤
      (p.coefficientSpan T).comap (LinearMap.single ℂ (fun _ => W) i) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨x, k, hk, rfl⟩
  change Pi.single i _ ∈ p.coefficientSpan T
  convert p.coefficientSpan_multiplyTuple x ((commonSupport_mem _).mp hk i) using 1
  ext j; by_cases e : j = i <;> simp [multiplyTuple_at, e]

lemma attachCell {bd : K →ₗ[ℂ] W} (m : ρ.Intertwines β bd)
    (gρ : ∀ g, OAI.RepresentationTheory.Graded.PreservesDegree H H (ρ g)) (h : p.AdmitsCell H bd)
    {L : I → MatrixModule O} (span : SpansCoefficients L)
    (R : Reductive O)
    (ready : Stable H R.toRegularGroup ρ T) (small : T ≠ ⊤) :
    ∃ (z : I) (b : SplitEquivariantMap R.toRegularGroup (L z) (rows R.toRegularGroup X ρ) T)
      (i : Degree),
      b.inclusion.range ≤ componentSpace H i ∧
      ∀ a, (fun j => bd (b.post a j)) ∈ p.coefficientSpan T := by
  obtain ⟨i, k, hk, notk, old⟩ := h (commonSupport T) (commonSupport_stable H ready)
    (commonSupport_scale H ready) (commonSupport_proper small)
  let d : (X.indices → K) →ₗ[ℂ] (X.indices → W) :=
    LinearMap.pi fun j => bd ∘ₗ LinearMap.proj j
  have md := rows_maps R.toRegularGroup (X := X) m d fun _ _ => rfl
  let S := componentSpace H i ⊓ (p.coefficientSpan T).comap d
  have e : ¬ S ≤ T := by
    intro q
    apply notk
    refine (commonSupport_mem _).mpr (fun j => q ⟨?_, ?_⟩)
    · intro l _
      by_cases e : l = j <;> simp [e, hk]
    · change d _ ∈ p.coefficientSpan T
      convert p.piece_row j old using 1
      ext l; by_cases e : l = j <;> simp [d, e]
  have s : (rows R.toRegularGroup X ρ).Stable S := by
    intro g x hx
    refine ⟨componentSpace_stable H gρ i g hx.1, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, md]
    exact p.coefficientSpan_stable ready.stable g hx.2
  obtain ⟨z, b, bS⟩ := splitEquivariantMap _ R span ready.stable s e
  exact ⟨z, b, i, le_trans bS inf_le_left, fun a =>
    (bS (show b.post a ∈ b.inclusion.range from ⟨_, rfl⟩)).2⟩

end FreeProductMap

end

end OAI.CategoryTheory.GroupoidCoefficients.CellExtensions
