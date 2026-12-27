module
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Scalar extension of subspaces

API for `Submodule.baseChange` over fields.
Includes testing membership via contractions against scalar functionals;
compatibility with lattice operations; some utilities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
open Module TensorProduct Function

variable {k : Type*} [Field k]
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W]
variable {K : Type*} [Field K] [Algebra k K]

/-- Take a scalar coefficient from a base-changed vector. -/
def coeff (f : K →ₗ[k] k) : K ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ f.rTensor V

lemma coeff_tmul (f : K →ₗ[k] k) (x : K) (v : V) :
    coeff f (x ⊗ₜ v) = f x • v := rfl

lemma coeff_baseChange (f : K →ₗ[k] k) (g : V →ₗ[k] W) (x : K ⊗[k] V) :
    coeff f (g.baseChange K x) = g (coeff f x) := by
  induction x with
  | tmul => simp [coeff_tmul]
  | add _ _ h h' => simp [h, h']

lemma coeff_mem {P : Submodule k V} {x : K ⊗[k] V}
    (hx : x ∈ P.baseChange K) (f : K →ₗ[k] k) : coeff f x ∈ P := by
  obtain ⟨y,rfl⟩ := hx
  rw [coeff_baseChange]
  exact Subtype.property _

lemma exists_sum_tmul_coeff {ι : Type*} (b : Basis ι k K) (x : K ⊗[k] V) :
    ∃ s : Finset ι, ∀ t ⊇ s, ∑ i ∈ t, b i ⊗ₜ coeff (b.coord i) x = x := by
  classical
  induction x with
  | tmul x y =>
    refine ⟨(b.repr x).support, fun t ht ↦ ?_⟩
    simp only [coeff_tmul, Basis.coord_apply, ← smul_tmul, ← sum_tmul]
    rw [← Finset.sum_subset ht]
    · rw [show ∑ i ∈ _, b.repr x i • b i = x from b.linearCombination_repr x]
    · intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t, fun u hu ↦ ?_⟩
    obtain ⟨hs',ht'⟩ := Finset.union_subset_iff.mp hu
    simp only [map_add, tmul_add, Finset.sum_add_distrib, hs u hs', ht u ht']

lemma mem_iff_basis {P : Submodule k V} {x : K ⊗[k] V} {ι : Type*}
    (b : Basis ι k K) :
    x ∈ P.baseChange K ↔ ∀ i, coeff (b.coord i) x ∈ P := by
  refine ⟨fun h _ ↦ coeff_mem h _, fun h ↦ ?_⟩
  obtain ⟨s,hs⟩ := exists_sum_tmul_coeff b x
  rw [← hs s le_rfl]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (h i)

lemma mem_iff_coeff {P : Submodule k V} {x : K ⊗[k] V} :
    x ∈ P.baseChange K ↔ ∀ f : K →ₗ[k] k, coeff f x ∈ P :=
  ⟨fun h f ↦ coeff_mem h f, fun h ↦ (mem_iff_basis (Free.chooseBasis k K)).2 fun _ ↦ h _⟩

lemma coeff_ext {x y : K ⊗[k] V} (h : ∀ f : K →ₗ[k] k, coeff f x = coeff f y) :
    x = y := by
  rw [← sub_eq_zero, ← Submodule.mem_bot K, ← Submodule.baseChange_bot, mem_iff_coeff]
  intro f
  rw [map_sub, h, sub_self]
  exact Submodule.zero_mem _

lemma tmul_mem {P : Submodule k V} {a : K} (ha : a ≠ 0) {x : V} :
    a ⊗ₜ[k] x ∈ P.baseChange K ↔ x ∈ P := by
  refine ⟨fun h ↦ ?_, Submodule.tmul_mem_baseChange_of_mem _⟩
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one k ha
  simpa only [coeff_tmul, hf, one_smul] using coeff_mem h f

variable (K)

lemma one_tmul_mem {P : Submodule k V} {x : V} :
    (1 : K) ⊗ₜ[k] x ∈ P.baseChange K ↔ x ∈ P := tmul_mem one_ne_zero

variable (k) in
lemma one_tmul_injective :
    Injective (TensorProduct.mk k K V 1) := by
  intro x y h
  rw [← sub_eq_zero, ← Submodule.mem_bot k, ← one_tmul_mem K,
    Submodule.baseChange_bot, Submodule.mem_bot, tmul_sub, sub_eq_zero]
  exact h

lemma bc_le_bc {P Q : Submodule k V} :
    P.baseChange K ≤ Q.baseChange K ↔ P ≤ Q :=
  ⟨fun h _ hx ↦ (one_tmul_mem K).1 (h ((one_tmul_mem K).2 hx)), Submodule.baseChange_mono K⟩

lemma bc_injective : Injective (fun P : Submodule k V ↦ P.baseChange K) :=
  fun _ _ h ↦ le_antisymm ((bc_le_bc K).1 h.le) ((bc_le_bc K).1 h.ge)

lemma bc_comap (P : Submodule k W) (f : V →ₗ[k] W) :
    (P.comap f).baseChange K = (P.baseChange K).comap (f.baseChange K) := by
  ext
  simp only [mem_iff_coeff, Submodule.mem_comap, coeff_baseChange]

lemma bc_ker (f : V →ₗ[k] W) :
    (LinearMap.ker f).baseChange K = LinearMap.ker (f.baseChange K) := by
  simpa only [Submodule.baseChange_bot, LinearMap.ker] using bc_comap K ⊥ f

lemma bc_inf (P Q : Submodule k V) :
    (P ⊓ Q).baseChange K = P.baseChange K ⊓ Q.baseChange K := by
  ext
  simp only [mem_iff_coeff, Submodule.mem_inf, forall_and]

lemma bc_iInf {ι : Sort*} (P : ι → Submodule k V) :
    (⨅ i, P i).baseChange K = ⨅ i, (P i).baseChange K := by
  ext
  rw [mem_iff_coeff]
  simp only [Submodule.mem_iInf, mem_iff_coeff]
  exact forall_comm

variable {K}

lemma bc_le {P : Submodule k V} {Q : Submodule K (K ⊗[k] V)} :
    P.baseChange K ≤ Q ↔ ∀ x ∈ P, (1 : K) ⊗ₜ[k] x ∈ Q := by
  constructor
  · exact fun h x hx ↦ h (Submodule.tmul_mem_baseChange_of_mem _ hx)
  · intro h
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx

/-- Largest rational subspace contained in a given subspace. -/
def rationalCore (Q : Submodule K (K ⊗[k] V)) : Submodule k V :=
  (Q.restrictScalars k).comap (TensorProduct.mk k K V 1)

lemma mem_rationalCore {Q : Submodule K (K ⊗[k] V)} {x : V} :
    x ∈ rationalCore Q ↔ (1 : K) ⊗ₜ[k] x ∈ Q := Iff.rfl

lemma bc_rationalCore_gc : GaloisConnection (fun P : Submodule k V ↦ P.baseChange K) rationalCore :=
  fun _ _ ↦ bc_le.trans ⟨fun h x hx ↦ h x hx, fun h _ hx ↦ h hx⟩

variable (K)

lemma bc_sup (P Q : Submodule k V) :
    (P ⊔ Q).baseChange K = P.baseChange K ⊔ Q.baseChange K := bc_rationalCore_gc.l_sup

lemma bc_iSup {ι : Sort*} (P : ι → Submodule k V) :
    (⨆ i, P i).baseChange K = ⨆ i, (P i).baseChange K := bc_rationalCore_gc.l_iSup

lemma bc_map (P : Submodule k V) (f : V →ₗ[k] W) :
    (P.map f).baseChange K = (P.baseChange K).map (f.baseChange K) := by
  apply le_antisymm
  · apply bc_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, Submodule.tmul_mem_baseChange_of_mem 1 hx, LinearMap.baseChange_tmul ..⟩
  · rw [Submodule.map_le_iff_le_comap, ← bc_comap, bc_le_bc, ← Submodule.map_le_iff_le_comap]

lemma bc_range (f : V →ₗ[k] W) :
    f.range.baseChange K = LinearMap.range (f.baseChange K) := by
  rw [LinearMap.range_eq_map, bc_map, Submodule.baseChange_top, LinearMap.range_eq_map]

lemma injective_bc {f : V →ₗ[k] W} :
    Injective (f.baseChange K) ↔ Injective f := by
  rw [← LinearMap.ker_eq_bot, ← bc_ker, ← Submodule.baseChange_bot,
    (bc_injective K).eq_iff, LinearMap.ker_eq_bot]

lemma surjective_bc {f : V →ₗ[k] W} :
    Surjective (f.baseChange K) ↔ Surjective f := by
  rw [← LinearMap.range_eq_top, ← bc_range, ← Submodule.baseChange_top,
    (bc_injective K).eq_iff, LinearMap.range_eq_top]

lemma bc_mapsTo (f : V →ₗ[k] W) {P : Submodule k V} {Q : Submodule k W}
    (h : ∀ x ∈ P, f x ∈ Q) {x : K ⊗[k] V} (hx : x ∈ P.baseChange K) :
    f.baseChange K x ∈ Q.baseChange K := by
  rw [← Submodule.mem_comap, ← bc_comap]
  exact Submodule.baseChange_mono K (fun y hy ↦ h y hy) hx

lemma bc_eqOn (f g : V →ₗ[k] W) {P : Submodule k V}
    (h : ∀ x ∈ P, f x = g x) {x : K ⊗[k] V} (hx : x ∈ P.baseChange K) :
    f.baseChange K x = g.baseChange K x := by
  apply coeff_ext
  intro r
  rw [coeff_baseChange, coeff_baseChange]
  exact h _ (coeff_mem hx r)

/-- Scalar-extension tensor of the subtype identifies with the extended subspace. -/
def subspace (P : Submodule k V) : (K ⊗[k] P) ≃ₗ[K] (P.baseChange K) :=
  LinearEquiv.ofInjective (P.subtype.baseChange K) ((injective_bc K).2 P.subtype_injective)

lemma subspace_apply (P : Submodule k V) (x : K ⊗[k] P) :
    (subspace K P x : K ⊗[k] V) = P.subtype.baseChange K x := rfl

lemma bc_subtype_injective (P : Submodule k V) : Injective (P.subtype.baseChange K) :=
  (injective_bc K).mpr P.subtype_injective

lemma range_bc_subtype (P : Submodule k V) :
    LinearMap.range (P.subtype.baseChange K) = P.baseChange K := rfl

lemma finrank_bc (P : Submodule k V) :
    finrank K (P.baseChange K) = finrank k P :=
  (subspace K P).symm.finrank_eq.trans finrank_baseChange

lemma bc_mkQ_surjective (P : Submodule k V) : Surjective (P.mkQ.baseChange K) :=
  (surjective_bc K).mpr P.mkQ_surjective

lemma ker_bc_mkQ (P : Submodule k V) :
    LinearMap.ker (P.mkQ.baseChange K) = P.baseChange K := by
  rw [← bc_ker, Submodule.ker_mkQ]

lemma bc_mkQ_eq_zero (P : Submodule k V) (x : K ⊗[k] V) :
    P.mkQ.baseChange K x = 0 ↔ x ∈ P.baseChange K := by
  rw [← LinearMap.mem_ker, ker_bc_mkQ]

variable {K}

/-- Induction in a base-changed subspace. -/
@[elab_as_elim] lemma bc_induction {P : Submodule k V}
    {motive : (x : K ⊗[k] V) → x ∈ P.baseChange K → Prop}
    {x : K ⊗[k] V} (hx : x ∈ P.baseChange K)
    (tmul : ∀ (a : K) (v : V) (hv : v ∈ P),
      motive (a ⊗ₜ v) (Submodule.tmul_mem_baseChange_of_mem _ hv))
    (add : ∀ x y hx hy, motive x hx → motive y hy →
      motive (x+y) (Submodule.add_mem _ hx hy)) : motive x hx := by
  obtain ⟨y,rfl⟩ := hx
  let f := P.subtype.baseChange K
  suffices ∀ hy, motive (f y) hy from this _
  induction y with
  | tmul a v =>
    simp only [f, LinearMap.baseChange_tmul]
    exact fun _ ↦ tmul _ _ v.property
  | add x y hx hy =>
    rw [map_add]
    exact fun _ ↦ add _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ (hx _) (hy _)

variable {T : Type*} [AddCommGroup T] [Module K T]

lemma eqOn_bc (f g : K ⊗[k] V →ₗ[K] T) {P : Submodule k V}
    (h : ∀ v ∈ P, f ((1:K) ⊗ₜ v) = g ((1:K) ⊗ₜ v))
    {x : K ⊗[k] V} (hx : x ∈ P.baseChange K) : f x = g x := by
  induction hx using bc_induction with
  | tmul a v hv =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      map_smul, map_smul, h v hv]
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]

lemma hom_ext {f g : K ⊗[k] V →ₗ[K] T}
    (h : ∀ v, f ((1:K) ⊗ₜ v) = g ((1:K) ⊗ₜ v)) : f = g := by
  apply LinearMap.ext
  intro x
  exact eqOn_bc (P := ⊤) f g (fun v _ ↦ h v) (by simp)

section Prod

lemma fst_prodRight (x : K ⊗[k] (V × W)) :
    (prodRight k K K V W x).fst = (LinearMap.fst k V W).baseChange K x := by
  induction x <;> simp [*]

lemma snd_prodRight (x : K ⊗[k] (V × W)) :
    (prodRight k K K V W x).snd = (LinearMap.snd k V W).baseChange K x := by
  induction x <;> simp [*]

lemma mem_bc_prod {P : Submodule k V} {Q : Submodule k W} {x : K ⊗[k] (V × W)} :
    x ∈ (P.prod Q).baseChange K ↔
      (LinearMap.fst k V W).baseChange K x ∈ P.baseChange K ∧
      (LinearMap.snd k V W).baseChange K x ∈ Q.baseChange K := by
  simp only [mem_iff_coeff, coeff_baseChange, Submodule.mem_prod, forall_and]
  rfl

end Prod

section Pi

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

lemma mem_bc_pi {P : ∀ i, Submodule k (M i)} {s : Set ι} {x : K ⊗[k] (∀ i, M i)} :
    x ∈ (Submodule.pi s P).baseChange K ↔
      ∀ i ∈ s, (LinearMap.proj i).baseChange K x ∈ (P i).baseChange K := by
  simp only [mem_iff_coeff, coeff_baseChange, Submodule.mem_pi]
  exact ⟨fun h i hi f ↦ h f i hi, fun h f i hi ↦ h i hi f⟩

lemma proj_ext {x y : K ⊗[k] (∀ i, M i)}
    (h : ∀ i, (LinearMap.proj i).baseChange K x = (LinearMap.proj i).baseChange K y) :
    x = y := by
  apply coeff_ext; intro f; funext i
  have := congrArg (coeff f) (h i)
  rw [coeff_baseChange, coeff_baseChange] at this
  exact this

variable [Finite ι]

variable (k K M) in
/-- Distribute scalar extension into a finite product.
Like `TensorProduct.piRight`, except requiring just `Finite` and
computing to base change of proj. -/
def pi : (K ⊗[k] (∀ i, M i)) ≃ₗ[K] ∀ i, (K ⊗[k] M i) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i ↦ (LinearMap.proj i).baseChange K) (by
    classical
    let := Fintype.ofFinite ι
    let e := TensorProduct.piRight k K K M
    have : e.toLinearMap = LinearMap.pi fun i ↦ (LinearMap.proj i).baseChange K := by
      apply hom_ext; intro x; funext i
      simp [e]
    rw [← this]
    exact e.bijective)

lemma pi_apply (x : K ⊗[k] (∀ i, M i)) (i : ι) :
    pi k K M x i = (LinearMap.proj i).baseChange K x := rfl

lemma proj_pi_symm (x : ∀ i, K ⊗[k] M i) (i : ι) :
    (LinearMap.proj i).baseChange K ((pi k K M).symm x) = x i :=
  congrFun ((pi k K M).apply_symm_apply x) i

end Pi

variable (k K) in
/-- Scalar line after base change (`AlgebraTensorModule.rid`). -/
def line : K ⊗[k] k ≃ₗ[K] K := AlgebraTensorModule.rid k K K

lemma line_tmul (a : K) (x : k) :
    line k K (a ⊗ₜ x) = a * algebraMap k K x := by
  rw [line, AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

lemma line_symm (a : K) : (line k K).symm a = a ⊗ₜ 1 := by
  apply (line k K).injective
  rw [LinearEquiv.apply_symm_apply, line_tmul, map_one, mul_one]

/-- Evaluate a rational row on a scalar-extended column. -/
def row (f : V →ₗ[k] k) : K ⊗[k] V →ₗ[K] K :=
  (line k K).toLinearMap ∘ₗ f.baseChange K

lemma row_tmul (f : V →ₗ[k] k) (a : K) (x : V) :
    row f (a ⊗ₜ x) = a * algebraMap k K (f x) := by
  simp [row, line_tmul]

lemma row_comp (g : W →ₗ[k] k) (f : V →ₗ[k] W) (x : K ⊗[k] V) :
    row (g ∘ₗ f) x = row g (f.baseChange K x) := by
  simp [row, LinearMap.baseChange_comp]

lemma row_eq_zero (f : V →ₗ[k] k) (x : K ⊗[k] V) :
    row f x = 0 ↔ x ∈ (LinearMap.ker f).baseChange K := by
  rw [bc_ker, LinearMap.mem_ker]
  change line k K _ = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]

variable (k K) in
/-- Base change of finite-size columns. -/
@[no_expose] def col (ι : Type*) [Finite ι] : (K ⊗[k] (ι → k)) ≃ₗ[K] (ι → K) :=
  pi k K _ ≪≫ₗ .piCongrRight fun _ ↦ line k K

lemma col_apply {ι : Type*} [Finite ι] (x : K ⊗[k] (ι → k)) (i : ι) :
    col k K ι x i = row (LinearMap.proj i) x := by rfl

lemma col_tmul {ι : Type*} [Finite ι] (a : K) (x : ι → k) (i : ι) :
    col k K ι (a ⊗ₜ x) i = a * algebraMap k K (x i) := by
  rw [col_apply, row_tmul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
