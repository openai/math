module

public import OAI.NumberTheory.Langlands.FRep.Models
public import OAI.NumberTheory.Langlands.Operations
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.ScalarSimple

/-!
# Promoting local models to compatible models

Use Chebotarev to recognize models also when changing the embedding
of the local coefficient field.
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.NumberField _root_.Filter GaloisReciprocity

variable [PeriodRings] {F : Type} [Field F] [NumberField F]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {k : AlgClosure ℚ →+* QpBar q}
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {K : Type} [NormedField K] [CompleteSpace K]
  {σ : E →+* K} {τ : K →+* QpBar q}

variable (X j E) in
@[expose] def WeakTraces : Prop :=
  ∀ᶠ v : FinPlace F in cofinite, ∃ x : E, X.char v.aFrob = j x

variable (σ τ k) in
/-- An embedding of the coefficient field at k landing in a complete local field. -/
structure AtEmbedding : Prop where
  isometry : Isometry τ
  extends_coeff (x : E) : τ (σ x) = k x

theorem Companions.aFrob_char (c : X.Companions j Y k) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ x, X.char v.aFrob = j x → Y.char v.aFrob = k x := by
  filter_upwards [c.roots] with v hv
  obtain ⟨u,a,b⟩ := hv
  intro x hx
  have h : u.sum = x := j.injective (by rw [map_multiset_sum, a, aFrobRoots, sum_roots, hx])
  rw [← h, map_multiset_sum, b, aFrobRoots, sum_roots]

theorem WeakTraces.transfer (h : X.WeakTraces j E) (c : X.Companions j Y k) :
    Y.WeakTraces k E := by
  filter_upwards [h,c.aFrob_char] with _ hx hy
  obtain ⟨x,hx⟩ := hx
  exact ⟨x,hy _ hx⟩

variable [PNT.FrobeniusDensity]

theorem WeakTraces.char_range (h : X.WeakTraces j E) (c : X.Companions j Y k)
    (l : AtEmbedding k σ τ) (g) : Y.char g ∈ Set.range τ := by
  have hc := l.isometry.isClosedEmbedding.isClosed_range.preimage
    c.right.isContinuous.continuous_char
  have hd := PNT.FrobeniusDensity.dense_arithmetic
    (degreeOne_le_cofinite (h.transfer c))
  refine hc.closure_subset (closure_mono ?_ (hd g))
  rintro _ ⟨v,hv,g,rfl⟩
  change Y.char (g * v.aFrob * g⁻¹) ∈ Set.range τ
  obtain ⟨x,hx⟩ := hv
  exact ⟨σ x,by rw [char_conj, hx, l.extends_coeff]⟩

omit [CompleteSpace K] in
theorem WeakTraces.companions [CompanionsTheorem] [CompanionsOperations] [CharZero K]
    (h : X.WeakTraces j E)
    {V : FRep K (AbsGal F)} (hv : V.IsContinuous)
    (c : X.Companions j (V.map τ) k) (e : ∀ x : E, τ (σ x) = k x)
    {r : ℕ} [Fact r.Prime] (τ' : K →+* QpBar r) (hτ' : Continuous τ')
    (k' : AlgClosure ℚ →+* QpBar r) (e' : ∀ x : E, τ' (σ x) = k' x) :
    X.Companions j (V.map τ') k' := by
  obtain ⟨Y,d⟩ := CompanionsTheorem.exists_right c.left c.ss j k'
  have s : (V.map τ').Semisimple := ((V.semisimple_map_iff τ').trans
    (V.semisimple_map_iff τ).symm).mpr c.ss'
  refine d.operations.iso (.refl _) ((d.ss'.iso_iff_char_eq s).mpr ?_)
  have t : ∀ᶠ v : FinPlace F in cofinite, Y.char v.aFrob = (V.map τ').char v.aFrob := by
    filter_upwards [h,c.aFrob_char,d.aFrob_char] with v hx hc hd
    obtain ⟨x,hx⟩ := hx
    have hh : V.char v.aFrob = σ x := τ.injective (by rw [← char_map, e]; exact hc _ hx)
    rw [char_map, hh, e']
    exact hd _ hx
  have hc := isClosed_eq d.right.isContinuous.continuous_char (hv.map τ' hτ').continuous_char
  funext g
  refine hc.closure_subset (closure_mono ?_
    (PNT.FrobeniusDensity.dense_arithmetic (degreeOne_le_cofinite t) g))
  rintro _ ⟨v,hv,g,rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [char_conj,char_conj]
  exact hv

variable [CompanionsTheorem] [CompanionsOperations] [CharZero K]

omit [CompleteSpace K] in
theorem WeakTraces.model
    (stable : ∀ V : FRep K (AbsGal F), V.IsContinuous → ∀ n, V.dim = n →
      ∃ b : Module.Basis (Fin n) K V, ∀ g i k, ‖V.toMatrix b g i k‖ ≤ 1)
    (h : X.WeakTraces j E)
    (c : X.Companions j Y k) (l : AtEmbedding k σ τ)
    (d : ∃ V : FRep K (AbsGal F), (V.map τ).Iso Y) :
    Nonempty (X.MatrixModel j E σ) := by
  obtain ⟨V,e⟩ := d
  have cv := c.operations.iso (.refl _) e.symm
  have hv := (isContinuous_map_iff l.isometry.isEmbedding.isInducing).mp
    cv.right.isContinuous
  have hd : V.dim = X.dim := by simpa using cv.dim.symm
  obtain ⟨b,hb⟩ := stable V hv _ hd
  exact ⟨{
    matrices := V.toMatrix b
    integral := hb
    continuous := hv.matrix b
    compatible τ' hτ' k' e' := (h.companions hv cv l.extends_coeff τ' hτ' k' e').operations.iso
      (.refl _) (((V.iso_ofMatrix b).map τ').trans (map_ofMatrix_iso ..))
  }⟩

end OAI.NumberTheory.Langlands.FRep
