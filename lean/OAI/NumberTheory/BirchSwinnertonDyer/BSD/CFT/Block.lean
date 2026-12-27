module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-!
# Blocks of places in a relative extension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Module
open scoped TensorProduct
variable {K : Type} [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

variable (L)
abbrev Fiber (v : Place K) := {w : Place L // w.below K = v}
abbrev Block (v : Place K) := ∀ w : Fiber L v, w.1.Completion

variable {L} {v : Place K}
namespace FiberAlg
scoped instance (w : Fiber L v) : NormedAlgebra v.Completion w.1.Completion :=
  w.1.completionAlg w.2
end FiberAlg
open scoped FiberAlg

lemma fiberTower (w : Fiber L v) : v.IsCompletionTower w.1 :=
  w.1.isCompletionTower w.2

namespace FiberAlg
scoped instance (w : Fiber L v) : FiniteDimensional v.Completion w.1.Completion :=
  (fiberTower w).finiteDimensional
end FiberAlg

namespace Block
variable (v)

def d : L →+* Block L v :=
  RingHom.pi fun _ => algebraMap L _

lemma dense : DenseRange (d v (L:=L)) := Place.denseRange_pi _ Subtype.val_injective

lemma d_apply (x : L) (w) : d v x w = algebraMap L _ x := rfl

lemma d_algebraMap (x : K) : d v (algebraMap K L x) =
    algebraMap v.Completion _ (algebraMap K _ x) :=
  funext fun w => ((fiberTower w).comm x).symm

lemma d_smul (x : K) (y : L) : d v (x • y) = algebraMap K v.Completion x • d v y := by
  rw [Algebra.smul_def,map_mul,d_algebraMap,Algebra.smul_def]

variable (L) in
def tensor : v.Completion ⊗[K] L ≃ₐ[v.Completion] Block L v :=
  Place.tensorEquiv Subtype.val fiberTower Subtype.val_injective (fun w h => ⟨⟨w,h⟩,rfl⟩)

lemma tensor_tmul (x : L) : tensor L v (1 ⊗ₜ[K] x) = d v x := by
  funext w
  unfold tensor
  rw [Place.tensorEquiv_tmul,map_one,one_mul,d_apply]

variable {ι : Type}

def basis (b : Basis ι K L) : Basis ι v.Completion (Block L v) :=
  (b.baseChange v.Completion).map (tensor L v).toLinearEquiv

lemma basis_apply (b : Basis ι K L) (i) : basis v b i = d v (b i) := by
  simp [basis,tensor_tmul]

lemma repr_d [Fintype ι] (b : Basis ι K L) (x) (i) :
    (basis v b).repr (d v x) i = algebraMap K _ (b.repr x i) := by
  have e := congrArg (d v) (b.sum_repr x)
  simp only [map_sum,d_smul, ← basis_apply] at e
  rw [← e]
  exact congrFun ((basis v b).repr_sum_self _) i

def normHom : Block L v →* v.Completion where
  toFun x := ∏ w, Algebra.norm v.Completion (x w)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

def trace : Block L v →ₗ[v.Completion] v.Completion where
  toFun x := ∑ w, Algebra.trace v.Completion _ (x w)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

@[to_additive]
private lemma emb_prod {M : Type} [CommMonoid M]
    (x : L) (f : AlgebraicClosure v.Completion → M) :
    (∏ w : Fiber L v, ∏ i : w.1.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion,
      f (i (d v x w))) =
    ∏ i : L →ₐ[K] AlgebraicClosure K, f (v.prolong (i x)) := by
  classical
  let g (i : L →ₐ[K] AlgebraicClosure K) : Fiber L v := ⟨v.over i,v.below_over i⟩
  rw [← Fintype.prod_fiberwise g]
  refine Finset.prod_congr rfl fun w _ => Eq.symm (Fintype.prod_equiv
    ((Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)).trans (fiberTower w).embeddingEquiv)
    _ _ (fun i => ?_))
  rw [Equiv.trans_apply,d_apply,Place.IsCompletionTower.embeddingEquiv_algebraMap]
  rfl

lemma norm_d (x : L) : normHom v (d v x) = algebraMap K _ (Algebra.norm K x) := by
  apply (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
  change algebraMap _ _ (∏ w, Algebra.norm _ (d v x w)) = _
  rw [map_prod, ← IsScalarTower.algebraMap_apply, ← v.prolong.commutes,
    Algebra.norm_eq_prod_embeddings, map_prod]
  simp_rw [Algebra.norm_eq_prod_embeddings]
  exact emb_prod v x id

lemma trace_d (x : L) : trace v (d v x) = algebraMap K _ (Algebra.trace K L x) := by
  apply (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
  change algebraMap _ _ (∑ w, Algebra.trace _ _ (d v x w)) = _
  rw [map_sum, ← IsScalarTower.algebraMap_apply, ← v.prolong.commutes,
    trace_eq_sum_embeddings, map_sum]
  simp_rw [trace_eq_sum_embeddings]
  exact emb_sum v x id

end Block

section tower

variable {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)

open scoped LocalNorm PlaceNorm

include h

lemma tower_norm_cont :
    Continuous (Algebra.norm v.Completion : w.Completion → v.Completion) := by
  have := h.finiteDimensional
  have i : Isometry (algebraMap v.Completion (AlgebraicClosure v.Completion)) :=
    AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' _)
  apply i.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, Algebra.norm_eq_prod_embeddings]
  exact continuous_finsetProd _ fun f _ => (AddMonoidHomClass.isometry_of_norm f
    (norm_algHom f)).continuous

lemma tower_norm_norm (x : w.Completion) :
    ‖Algebra.norm v.Completion x‖ = ‖x‖ ^ w.relDegree K := by
  have := h.finiteDimensional
  rw [← norm_algebraMap' (AlgebraicClosure v.Completion), Algebra.norm_eq_prod_embeddings,
    norm_prod]
  simp only [norm_algHom,Finset.prod_const,Finset.card_univ,AlgHom.card,h.finrank]

lemma tower_mod_norm (x : w.Completion) :
    v.modulus (Algebra.norm v.Completion x) = w.modulus x := by
  rw [Place.modulus, Place.modulus, tower_norm_norm h, ← pow_mul,
    w.localDegree_tower K, h.below, mul_comm]

lemma tower_O_norm {x : w.Completion} (hx : x ∈ O w) :
    Algebra.norm v.Completion x ∈ O v := by
  have p := h.below
  cases w with
  | finite w =>
    rw [Place.below_finite] at p
    subst v
    change ‖_‖ ≤ 1
    rw [tower_norm_norm h]
    exact pow_le_one₀ (norm_nonneg _) hx
  | infinite => subst v; trivial

lemma tower_O_trace {x : w.Completion} (hx : x ∈ O w) :
    Algebra.trace v.Completion _ x ∈ O v := by
  have := h.finiteDimensional
  have p := h.below
  cases v with
  | infinite => trivial
  | finite v =>
    have hx' : ‖x‖ ≤ 1 := by cases w with
      | finite => exact hx
      | infinite => cases p
    change ‖Algebra.trace (Place.finite v).Completion _ x‖ ≤ 1
    rw [← norm_algebraMap' (AlgebraicClosure (Place.finite v).Completion),
      trace_eq_sum_embeddings]
    have : Nonempty (w.Completion →ₐ[(Place.finite v).Completion]
        AlgebraicClosure (Place.finite v).Completion) := ⟨IsAlgClosed.lift⟩
    exact (IsUltrametricDist.isNonarchimedean_norm.apply_sum_le_sup Finset.univ_nonempty).trans
      (Finset.sup'_le _ _ (fun f _ => (norm_algHom f x).trans_le hx'))

lemma tower_O_map (x : v.Completion) :
    algebraMap v.Completion w.Completion x ∈ O w ↔ x ∈ O v := by
  have p := h.below
  cases v <;> cases w
  · rename_i v w _
    change ‖algebraMap _ (Place.finite w).Completion x‖ ≤ 1 ↔ ‖x‖ ≤ 1
    rw [norm_algebraMap']
  · cases p
  · cases p
  · exact Iff.rfl

end tower

lemma fiber_tail {ι κ : Type*} (g : ι → κ) {P : ι → Prop}
    (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ j in cofinite, ∀ i : {i // g i = j}, P i.val := by
  apply (Set.Finite.image g h).subset
  intro j hj
  obtain ⟨i,hi⟩ := not_forall.mp hj
  exact ⟨i,hi,i.2⟩

lemma fiber_finprod {ι κ M : Type*} (g : ι → κ) [∀ j, Fintype {i // g i = j}]
    [CommMonoid M] {f : ι → M} (h : Function.HasFiniteMulSupport f) :
    (∏ᶠ i, f i) = ∏ᶠ j, ∏ i : {i // g i = j}, f i.val := by
  have t : {j | ¬ ∀ i : {i // g i = j}, f i.val = 1}.Finite :=
    fiber_tail g (P:=fun i => f i = 1) h
  rw [← finprod_comp_equiv (Equiv.sigmaFiberEquiv g),
    finprod_eq_prod_of_mulSupport_subset (s:=t.toFinset.sigma fun _ => Finset.univ),
    finprod_eq_prod_of_mulSupport_subset (s:=t.toFinset),
    Finset.prod_sigma]
  · rfl
  · exact fun j hj => t.mem_toFinset.mpr (fun a => hj (Finset.prod_eq_one fun i _ => a i))
  · exact fun p hp => Finset.mem_sigma.mpr
      ⟨t.mem_toFinset.mpr (fun a => hp (a p.2)),Finset.mem_univ _⟩

variable (v)
def block : Ade L →+* Block L v where
  toFun x w := x w.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma block_diag (x : L) : block v (diag L x) = Block.d v x := rfl

variable (K) in
lemma block_ext {x y : Ade L} (h : ∀ v : Place K, block v x = block v y) : x = y :=
  Subtype.ext (funext fun w => congrFun (h (w.below K)) ⟨w,rfl⟩)

variable (K) in
def adeTrace : Ade L →+ Ade K where
  toFun x := ⟨fun v => Block.trace v (block v x), by
    filter_upwards [fiber_tail (Place.below K) x.2] with v hv
    exact (O v).sum_mem (fun w _ => tower_O_trace (fiberTower w) (hv w))⟩
  map_zero' := Subtype.ext (funext fun v => (Block.trace v).map_zero)
  map_add' _ _ := Subtype.ext (funext fun v => (Block.trace v).map_add _ _)

lemma adeTrace_apply (x : Ade L) : adeTrace K x v = Block.trace v (block v x) := rfl

variable (K) in
lemma adeTrace_diag (x : L) :
    adeTrace K (diag L x) = diag K (Algebra.trace K L x) :=
  Subtype.ext (funext fun v => Block.trace_d v x)

lemma completionMap_O {w : Place L} (h : w.below K = v) (x) :
    w.completionMap h x ∈ O w ↔ x ∈ O v :=
  letI := w.completionAlg h
  tower_O_map (w.isCompletionTower h) x

variable (L) in
def adeMap : Ade K →+* Ade L where
  toFun x := ⟨fun w => w.completionMap rfl (x (w.below K)), by
    filter_upwards [(Place.tendsto_below K L).eventually x.2] with w hw
    exact (completionMap_O _ _ _).mpr hw⟩
  map_zero' := Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_zero)
  map_one' := Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_one)
  map_add' _ _ := Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_add _ _)
  map_mul' _ _ := Subtype.ext (funext fun w => (w.completionMap (K:=K) rfl).map_mul _ _)

variable (L) in
lemma adeMap_diag (x : K) :
    adeMap L (diag K x) = diag L (algebraMap K L x) :=
  Subtype.ext (funext fun w => w.completionMap_algebraMap rfl x)

variable (L) in
lemma block_adeMap (x : Ade K) :
    block v (adeMap L x) = algebraMap v.Completion _ (x v) := by
  funext ⟨w,h⟩; subst v; rfl

variable (K L) in
lemma adeMap_cont : Continuous (adeMap L (K:=K)) := by
  apply continuous_of_continuousAt_zero
  refine RP.tendsto O_open (fun w => ((w.isometry_completionMap rfl).continuous.comp
    (continuous_eval _)).continuousAt) (Eventually.of_forall fun _ => trivial) ?_
  have : {x : Ade K | ∀ v, x v ∈ O v} ∈ 𝓝 0 :=
    RP.box_nhds O_open (fun v => (O_open v).mem_nhds ((O v).zero_mem))
      (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [this] with x hx w _
  exact (completionMap_O _ _ _).mpr (hx _)

variable (K) in
lemma adeTrace_mul (z : Ade K) (x : Ade L) :
    adeTrace K (adeMap L z * x) = z * adeTrace K x := by
  refine Subtype.ext (funext fun v => ?_)
  change Block.trace v (block v (adeMap L z * x)) = z v * Block.trace v (block v x)
  rw [map_mul,
    block_adeMap, ← Algebra.smul_def,map_smul,smul_eq_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Block

lemma recon (b : Basis ι K L) (x : Block L v) :
    ∑ i, trace v (x * d v (b i)) • d v (b.traceDual i) = x := by
  refine (dense v).induction_on x (isClosed_eq ?_ continuous_id') ?_
  · exact continuous_finsetSum _ fun _ _ =>
      Continuous.smul ((trace v (L:=L)).continuous_of_finiteDimensional.comp
        (continuous_id'.mul continuous_const)) continuous_const
  · intro y
    simp only [← map_mul, trace_d, ← d_smul, ← map_sum, ← Algebra.traceForm_apply,
      ← Basis.traceDual_repr_apply, Basis.sum_repr]

end Block

lemma ade_recon (b : Basis ι K L) (x : Ade L) :
    ∑ i, adeMap L (adeTrace K (x * diag L (b i))) * diag L (b.traceDual i) = x := by
  apply block_ext K; intro v
  simp only [map_sum,map_mul,block_adeMap,adeTrace_apply,block_diag,
    ← Algebra.smul_def,Block.recon]

variable (K)
lemma transfer (c : L) :
    ∃ f : AQ K →+ AQ L, Continuous f ∧ ∀ x, f (qa x) = qa (adeMap L x * diag L c) := by
  let g : Ade K →+ AQ L := {
    toFun x := qa (adeMap L x * diag L c)
    map_zero' := by rw [map_zero,zero_mul,map_zero]
    map_add' _ _ := by rw [map_add,add_mul,map_add]
  }
  have h : (diag K).toAddMonoidHom.range ≤ g.ker := by
    rintro _ ⟨x,rfl⟩
    change qa (adeMap L (diag K x) * diag L c) = 0
    rw [adeMap_diag, ← map_mul,qa_zero]
  refine ⟨QuotientAddGroup.lift _ g h, open_qa.isQuotientMap.continuous_iff.mpr ?_, fun _ => rfl⟩
  exact open_qa.continuous.comp ((adeMap_cont K L).mul continuous_const)

variable {K}
lemma aq_recon (b : Basis ι K L) :
    ∃ f : (ι → AQ K) →+ AQ L, Continuous f ∧
      ∀ x, f (fun i => qa (adeTrace K (x * diag L (b i)))) = qa x := by
  choose g gc h using fun i => transfer K (b.traceDual i)
  let f : (ι → AQ K) →+ AQ L := {
    toFun y := ∑ i, g i (y i)
    map_zero' := by simp
    map_add' _ _ := by simp [Finset.sum_add_distrib]
  }
  refine ⟨f, continuous_finsetSum _ (fun i _ => (gc i).comp (continuous_apply i)), fun x => ?_⟩
  change ∑ i, g i (qa _) = qa x
  simp only [h, ← map_sum, ade_recon]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
