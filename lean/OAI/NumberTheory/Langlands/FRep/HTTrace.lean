module

public import OAI.NumberTheory.Langlands.HTFrame.Transport
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.CyclicTrace
public import OAI.NumberTheory.Langlands.RingFacts
import OAI.NumberTheory.Langlands.PeriodFinite
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding

/-!
# Trace version of label multiplicities

Traces on filtered fibers of de Rham periods.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

section
variable {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E] (X : FRep E G)
  (i : G →* Gp p) (τ : fixedBase i →ₐ[ℚ_[p]] E) (n : ℤ)

abbrev filteredFiber := X.DdRFiber i τ ⊓ X.DdRFil i n

variable {X} {Y Z : FRep E G}

def filteredFiberMap (f : X.Hom Y) :
    X.filteredFiber i τ n →ₗ[E] Y.filteredFiber i τ n :=
  (PT.map f.toLinearMap LinearMap.id).restrict (fun _ => HTFrame.preserves i τ n f _)

def filteredTrace (X : FRep E G) (f : X.Hom X) : E :=
  LinearMap.trace _ _ (filteredFiberMap i τ n f)

/-- Trace at label `j`: trace at filtration degree `-j` minus trace at the next step. -/
def labelTrace (X : FRep E G) (f : X.Hom X) (j : ℤ) : E :=
  filteredTrace i τ (-j) X f - filteredTrace i τ (-j + 1) X f

theorem filteredFiberMap_id (X : FRep E G) :
    filteredFiberMap i τ n (.id X.ρ) = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (by
    change PT.map LinearMap.id LinearMap.id x.1 = _
    simp)

theorem filteredFiberMap_comp (f : X.Hom Y) (g : Y.Hom Z) :
    filteredFiberMap i τ n (g.comp f) =
    filteredFiberMap i τ n g ∘ₗ filteredFiberMap i τ n f :=
  LinearMap.ext fun x => Subtype.ext
    (PT.map_map g.toLinearMap LinearMap.id f.toLinearMap LinearMap.id x.1).symm

variable [PeriodRingFacts] (hi : IsOpen (Set.range i))
include hi

theorem finite_filteredFiber (X : FRep E G) :
    Module.Finite E (X.filteredFiber i τ n) := by
  have := X.finiteDdR hi
  exact .of_injective (Submodule.inclusion (show X.filteredFiber i τ n ≤ X.DdR i from
    fun _ h => h.2.1)) (Submodule.inclusion_injective _)

theorem cyclicTrace_filtered : CyclicTrace (filteredTrace i τ n) where
  add X f g := by
    unfold filteredTrace
    rw [← map_add]
    exact congrArg _ (LinearMap.ext fun x => Subtype.ext
      (DFunLike.congr_fun (PT.map_add_left f.toLinearMap g.toLinearMap LinearMap.id) x.1))
  smul X c f := by
    unfold filteredTrace
    rw [← smul_eq_mul, ← map_smul]
    exact congrArg _ (LinearMap.ext fun x => Subtype.ext
      (DFunLike.congr_fun (PT.map_smul_left c f.toLinearMap LinearMap.id) x.1))
  comp {X Y} f g := by
    have := finite_filteredFiber i τ n hi X
    have := finite_filteredFiber i τ n hi Y
    unfold filteredTrace
    rw [filteredFiberMap_comp, filteredFiberMap_comp, LinearMap.trace_comp_comm']

theorem cyclicTrace_label (j : ℤ) :
    CyclicTrace (fun X f => labelTrace i τ X f j) where
  add X f g := by
    unfold labelTrace
    rw [(cyclicTrace_filtered i τ _ hi).add, (cyclicTrace_filtered i τ _ hi).add]
    abel
  smul X c f := by
    unfold labelTrace
    rw [(cyclicTrace_filtered i τ _ hi).smul, (cyclicTrace_filtered i τ _ hi).smul, mul_sub]
  comp f g := by
    unfold labelTrace
    rw [(cyclicTrace_filtered i τ (-j) hi).comp, (cyclicTrace_filtered i τ (-j + 1) hi).comp]

omit hi [PeriodRingFacts] [PeriodRings] in
private theorem count_steps (d : ℤ → ℕ) (hd : Antitone d) (b : ℕ) (hb : ∀ i, d i ≤ b) (j : ℤ) :
    (∑ᶠ n : ℤ, Multiset.replicate (d (-n) - d (-n + 1)) n).count j =
      d (-j) - d (-j + 1) := by
  let s := {n | d (-n + 1) < d (-n)}
  have hs : s.Finite := by
    have hmono : StrictMonoOn (fun n => d (-n)) s := fun m _ n hn h =>
      lt_of_le_of_lt (hd (show -n + 1 ≤ -m by omega)) hn
    exact (Set.finite_Iic b).of_injOn (f := fun n => d (-n)) (fun n _ => hb (-n)) hmono.injOn
  let c : Multiset ℤ →+ ℕ := ⟨⟨Multiset.count j, by simp⟩, by simp⟩
  rw [finsum_eq_sum_of_support_subset _ (s := insert j hs.toFinset)]
  · change c (∑ _ ∈ _, _) = _
    rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_insert_self ..)]
    · simp [c]
    · intro n _ hn
      simp [c, Multiset.count_replicate, hn]
  · intro n hn
    apply Finset.mem_insert_of_mem
    apply hs.mem_toFinset.mpr
    change d (-n + 1) < d (-n)
    apply lt_of_not_ge
    intro e
    exact hn (by simp only [Nat.sub_eq_zero_of_le e, Multiset.replicate_zero])

theorem labelTrace_id (X : FRep E G) (j : ℤ) :
    labelTrace i τ X (.id _) j = ↑((X.htLabels i τ).count j) := by
  have hfin (m) := finite_filteredFiber i τ m hi X
  have := X.finiteDdR hi
  have hd : Antitone (X.dimDdRFil i τ) := fun a b h =>
    Submodule.finrank_mono (show X.filteredFiber i τ b ≤ X.filteredFiber i τ a from
      fun _ hx => ⟨hx.1, hx.2.1, PT.fil_anti h hx.2.2⟩)
  have hb (m) : X.dimDdRFil i τ m ≤ Module.finrank E (X.DdR i) :=
    Submodule.finrank_mono (fun _ hx => hx.2.1)
  unfold labelTrace filteredTrace htLabels
  rw [filteredFiberMap_id, filteredFiberMap_id, LinearMap.trace_id, LinearMap.trace_id,
    count_steps _ hd _ hb, Nat.cast_sub (hd (by omega : -j ≤ -j + 1))]
  rfl
end

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F) (τ : PEmbedding p v.Comp)

omit [PeriodRings] in
private theorem open_range : IsOpen (Set.range (pGal v.Comp p τ.resChar_eq)) :=
  let c := pClosure v.Comp p τ.resChar_eq
  (c.isOpenEmbedding_galMap (c.finite_of_padic (isometry_pClosure _ _ _))).isOpen_range


variable (X : FRep (QpBar p) (AbsGal F))

abbrev placeLabel : fixedBase (pGal v.Comp p τ.resChar_eq) →ₐ[ℚ_[p]] QpBar p :=
  (pClosure v.Comp p τ.resChar_eq).labelEquiv (isometry_pClosure _ _ _) τ

def Hom.restrictLoc {X Y : FRep (QpBar p) (AbsGal F)} (f : X.Hom Y) :
    (X.loc v).Hom (Y.loc v) :=
  f.restrict v.loc.galMap.toMonoidHom

def htTrace (σ : F →+* QpBar p) (f : X.Hom X) (j : ℤ) : QpBar p :=
  Function.extend pEmbeddingRes (fun s =>
    labelTrace _ (placeLabel s.1 s.2) (X.loc s.1) (f.restrictLoc s.1) j) 0 σ

theorem htTrace_local (f : X.Hom X) (j : ℤ) :
    X.htTrace (τ.1.comp (algebraMap _ _)) f j =
    labelTrace _ (placeLabel v τ) (X.loc v) (f.restrictLoc v) j :=
  pEmbeddingRes_injective.extend_apply (fun s =>
    labelTrace _ (placeLabel s.1 s.2) (X.loc s.1) (f.restrictLoc s.1) j) 0 ⟨v, τ⟩

variable [PeriodRingFacts] (σ : F →+* QpBar p) (j : ℤ)

theorem htTrace_id : X.htTrace σ (.id _) j = ↑((X.ht σ).count j) := by
  obtain ⟨⟨w, u⟩, rfl⟩ := pEmbeddingRes_surjective σ
  rw [pEmbeddingRes, htTrace_local, ht_local]
  exact labelTrace_id _ (placeLabel w u) (open_range w u) (X.loc w) j

theorem cyclicTrace_ht :
    CyclicTrace (fun X f => (X : FRep (QpBar p) (AbsGal F)).htTrace σ f j) := by
  obtain ⟨⟨w, u⟩, rfl⟩ := pEmbeddingRes_surjective σ
  simp_rw [pEmbeddingRes, htTrace_local]
  have h := cyclicTrace_label _ (placeLabel w u) (open_range w u) j
  exact {
    add _ f g := h.add _ (f.restrictLoc w) (g.restrictLoc w)
    smul _ c f := h.smul _ c (f.restrictLoc w)
    comp f g := h.comp (f.restrictLoc w) (g.restrictLoc w) }

end OAI.NumberTheory.Langlands.FRep
