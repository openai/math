module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.Blocks.ParInd
import OAI.NumberTheory.Langlands.Blocks.Refine
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.TensorRep

/-!
# Relabeling ordered partitions
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
  (s : Blocks n ι) (e : κ ≃o ι)

public abbrev relabel : Blocks n κ where
  size j := s.size (e j)
  total := (e.toEquiv.sum_comp s.size).trans s.total

lemma offset_relabel (j : κ) :
    (s.relabel e).offset j = s.offset (e j) := by
  conv_rhs => unfold offset; rw [← e.toEquiv.sum_comp]
  simp [offset]

lemma coord_relabel (j : κ) (x : Fin (s.size (e j))) :
    (s.relabel e).coord j x = s.coord (e j) x := by
  apply Fin.ext; rw [val_coord, val_coord, offset_relabel]

lemma idx_relabel (a : Fin n) :
    e ((s.relabel e).idx a) = s.idx a := by
  obtain ⟨j,x,rfl⟩ := (s.relabel e).exists_coord a
  rw [idx_coord, coord_relabel, idx_coord]

variable {K : Type} [NontriviallyNormedField K]

lemma lower_relabel (g : MGL n K) :
    g ∈ (s.relabel e).lower K ↔ g ∈ s.lower K := by
  simp_rw [mem_lower_iff_contragredient, mem_parabolic, ← idx_relabel s e, e.lt_iff_lt]

lemma proj_relabel (g : MGL n K) (h : g ∈ s.lower K)
    (h' : g ∈ (s.relabel e).lower K) :
    (s.relabel e).lowerProj ⟨g,h'⟩ = fun j => s.lowerProj ⟨g,h⟩ (e j) := by
  ext j x y
  simp only [lowerProj_apply, coord_relabel]

variable [LocalFld K]

lemma half_relabel (g : MGL n K) (h : g ∈ s.lower K)
    (h' : g ∈ (s.relabel e).lower K) :
    ((s.relabel e).lowerSpec K).half ⟨g,h'⟩ = (s.lowerSpec K).half ⟨g,h⟩ := by
  rw [lowerSpec_half, lowerSpec_half, delta_exponents, delta_exponents, proj_relabel _ _ _ h]
  conv_rhs => rw [← e.toEquiv.prod_comp]
  simp only [deltaExponent, offset_relabel]
  rfl

variable {τ : HilbRep (∀ i, MGL (s.size i) K)}
  {σ : HilbRep (∀ j, MGL (s.size (e j)) K)}
  (L : τ ≃ₗᵢ[ℂ] σ)
  (hL : ∀ m v, L (τ.ρ m v) = σ.ρ (fun j => m (e j)) (L v))

section

include hL

/-- Transfer the transformation law to the relabeled partition. -/
public lemma transforms_relabel (f : MGL n K → τ) :
    (s.lowerSpec K).Transforms τ f ↔
      ((s.relabel e).lowerSpec K).Transforms σ (fun g => L (f g)) := by
  simp only [IndSpec.Transforms, Subtype.forall, lowerSpec_proj, lowerSpec_emb,
    Subgroup.coe_subtype]
  constructor
  · intro hf p hp g
    have h := (lower_relabel s e p).mp hp
    rw [proj_relabel _ _ _ h, half_relabel _ _ _ h, hf _ h, map_smul, hL]
  · intro hf p hp g
    have h := (lower_relabel s e p).mpr hp
    apply L.injective
    rw [hf _ h, proj_relabel _ _ _ hp, half_relabel _ _ _ hp, map_smul, hL]

lemma iso_relabel [IsArch K] [HasArchInd] :
    (s.lowerInd τ).IsIso ((s.relabel e).lowerInd σ) := by
  let S := s.lowerSpec K
  let T := (s.relabel e).lowerSpec K
  let F (f : S.sections τ) : T.sections σ :=
    ⟨_, L.continuous.comp f.property.1, (transforms_relabel s e L hL _).mp f.property.2⟩
  have hs : Function.Surjective F := by
    intro g
    refine ⟨⟨_, L.symm.continuous.comp g.property.1,
        (transforms_relabel s e L hL _).mpr ?_⟩, Subtype.ext (funext fun x =>
          L.apply_symm_apply _)⟩
    simpa using g.property.2
  refine HilbRep.isIso_of_gram (S.encode τ) (T.encode σ ∘ F)
    ((S.compactModel _).dense.mono Submodule.subset_span)
    (by rw [hs.range_comp]; exact (T.compactModel _).dense.mono Submodule.subset_span)
    (fun f g => ?_) (fun x f => ⟨S.shift _ x f, S.encode_shift .., T.encode_shift σ x (F f)⟩)
  dsimp only [Function.comp_apply]
  rw [(S.compactModel _).inner_eq, (T.compactModel _).inner_eq]
  exact congrArg S.kMean (funext fun _ => (L.inner_map_map ..).symm)

end

public theorem parInd_iso_reindex [IsArch K] [HasArchInd]
    (s' : Blocks n κ)
    (π : ∀ j, HilbRep (MGL (s'.size j) K))
    (τ : ∀ i, HilbRep (MGL (s.size i) K))
    (h : ∀ j, (⟨_, π j⟩ : Σ k, HilbRep (MGL k K)) = ⟨_, τ (e j)⟩) :
    (s'.parInd π).IsIso (s.parInd τ) := by
  have hs : s' = s.relabel e := Blocks.ext (funext fun j => congrArg Sigma.fst (h j))
  subst s'
  have hπ : π = fun j => τ (e j) :=
    funext fun j => eq_of_heq (Sigma.mk.inj (h j)).2
  subst π
  let φ := MonoidHom.pi (fun j =>
    Pi.evalMonoidHom (fun i => MGL (s.size i) K) (e j))
  obtain ⟨L, hL⟩ := HilbRep.isIso_tensor_reindex τ e.toEquiv φ
    (continuous_pi fun j => continuous_apply (e j)) (fun _ _ => rfl)
  apply HilbRep.IsIso.symm
  exact iso_relabel s e (τ := HilbRep.tensor τ) (σ := HilbRep.tensor (fun j => τ (e j))) L hL

end OAI.NumberTheory.Langlands.Blocks
