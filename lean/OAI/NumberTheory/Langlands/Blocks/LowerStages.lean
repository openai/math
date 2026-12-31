module

public import OAI.NumberTheory.Langlands.IndSpec.Stages
public import OAI.NumberTheory.Langlands.IndSpec.Pi
public import OAI.NumberTheory.Langlands.Blocks.ParInd
public import OAI.NumberTheory.Langlands.Blocks.MatrixGroupLower
import OAI.NumberTheory.Langlands.IndSpec.PiTensor
import OAI.NumberTheory.Langlands.Blocks.Refine
import OAI.NumberTheory.Langlands.MaxKBlocks
import OAI.NumberTheory.Langlands.TensorRep

/-!
# Induction in stages for refined block partitions
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

open IndSpec

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
  (t : ∀ i, Blocks (s.size i) (κ i))
  (K : Type) [NontriviallyNormedField K]

/-- Inner induction on block Levi. -/
public abbrev innerSpec [LocalFld K] :=
  IndSpec.pi (fun i => (t i).lowerSpec K)

/-- Currying from the refined block Levi. -/
@[expose] public def refineCurry :
    (∀ x, MGL ((s.refine t).size x) K) →ₜ* ∀ i j, MGL ((t i).size j) K where
  toFun m i j := m ⟨i,j⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

variable {K}

lemma lower_refine_le : (s.refine t).lower K ≤ s.lower K :=
  fun _ h => s.parabolic_refine_le t h

lemma mem_lower_refine (p : s.lower K) :
    p.val ∈ (s.refine t).lower K ↔ ∀ i, s.lowerProj p i ∈ (t i).lower K := by
  have h := s.mem_parabolic_refine_iff_proj t (s.lowerEquiv p)
  simpa [mem_lower_iff_contragredient, lowerProj_def] using h

variable [LocalFld K]

local notation "S" => lowerSpec s K
local notation "T" => innerSpec s t K
local notation "U" => lowerSpec (Blocks.refine s t) K

lemma refine_data (p : s.lower K) (q : ∀ i, (t i).lower K)
    (h : s.lowerProj p = (T).emb q) :
    ∃ hp : p.val ∈ (s.refine t).lower K,
      s.refineCurry t K ((U).proj ⟨p.val,hp⟩) = (T).proj q ∧
      (U).half ⟨p.val,hp⟩ = (S).half p * (T).half q := by
  have hp : p.val ∈ (s.refine t).lower K :=
    (s.mem_lower_refine t p).mpr (fun i => by rw [h]; exact (q i).property)
  let d := (s.refine t).lowerProj ⟨p.val,hp⟩
  have hq i : (q i).val = s.lowerProj p i := (congrFun h i).symm
  have hd i j : d ⟨i,j⟩ = (t i).lowerProj (q i) j := by
    apply Units.ext
    rw [val_lowerProj, val_lowerProj, hq, val_lowerProj]
    exact s.slice_refine t _ i j j
  refine ⟨hp, funext (fun i => funext (hd i)), ?_⟩
  have hdet i : MGL.det (s.lowerProj p i) = ∏ j, MGL.det (d ⟨i,j⟩) := by
    simp_rw [← hq, hd]; exact (t i).det_lower _
  rw [lowerSpec_half, lowerSpec_half, pi_half, s.delta_refine_of_det t d _ hdet,
    Real.sqrt_mul (s.delta_pos _).le, Real.sqrt_prod _ (fun i _ => ((t i).delta_pos _).le),
    mul_inv, ← Finset.prod_inv_distrib]
  simp_rw [hd, lowerSpec_half]

/-- Pullback of inner inducing datum. -/
public abbrev refineRep (τ : HilbRep (∀ i j, MGL ((t i).size j) K)) :=
  τ.comp (s.refineCurry t K).toMonoidHom (s.refineCurry t K).continuous

variable {τ : HilbRep (∀ i j, MGL ((t i).size j) K)}

lemma transforms_refine (f : MGL n K → τ) :
    (U).Transforms (s.refineRep t τ) f ↔
      ∀ p q, (S).proj p = (T).emb q → ∀ g,
        f ((S).emb p * g) =
          ((S).half p : ℂ) • ((T).half q : ℂ) • τ.ρ ((T).proj q) (f g) := by
  have aux (p : s.lower K) q (h : s.lowerProj p = (T).emb q) g :
      ∃ hp, ((U).half ⟨p.val,hp⟩ : ℂ) •
          (s.refineRep t τ).ρ ((U).proj ⟨p.val,hp⟩) (f g) =
        ((S).half p : ℂ) • ((T).half q : ℂ) • τ.ρ ((T).proj q) (f g) := by
    obtain ⟨hp,hc,hh⟩ := s.refine_data t p q h
    exact ⟨hp, by rw [hh, ← hc, Complex.ofReal_mul, mul_smul]; rfl⟩
  constructor
  · intro hf p q h g
    obtain ⟨hp,he⟩ := aux p q h g
    exact (hf ⟨p.val,hp⟩ g).trans he
  · intro hf r g
    let p : s.lower K := ⟨r.val, s.lower_refine_le t r.property⟩
    let q i : (t i).lower K := ⟨_, (s.mem_lower_refine t p).mp r.property i⟩
    exact (hf p q rfl g).trans (aux p q rfl g).choose_spec.symm

variable [IsArch K] [HasLowerRegular]

/-- Stages compatibility. The flattened input can also use
a relabeling of the refined partition. -/
public lemma stages_lower {ι' : Type} [Fintype ι'] [LinearOrder ι']
    (u : Blocks n ι') {τ' : HilbRep (∀ i, MGL (u.size i) K)}
    (e : τ' ≃ₗᵢ[ℂ] τ)
    (h : ∀ f, (u.lowerSpec K).Transforms τ' f ↔
      (U).Transforms (s.refineRep t τ) (fun g => e (f g))) :
    Stages (S) (T) (u.lowerSpec K) e s.lowerBlock where
  compact := rfl
  split := s.lowerProj_lowerBlock
  kj k := by
    have hk : (S).emb (s.lowerBlock k) ∈ (S).K := by
      rw [lowerSpec_K, lowerSpec_emb, Subgroup.coe_subtype, coe_lowerBlock, block_mem_maxK]
      exact k.property
    exact ⟨hk, (s.lower_regular K).half_H ⟨_,hk⟩⟩
  continuous_emb := s.continuous_block
  continuous_half := (s.lower_regular K).half.comp s.continuous_lowerBlock
  transforms f := (h f).trans (s.transforms_refine t _)

/-- Soundness on the block Levi. -/
public lemma sound_inner [CanInduct] : (T).Sound :=
  (regular_pi (fun i => (t i).lower_regular K)).sound

open HilbRep

variable (π : ∀ i j, HilbRep (MGL ((t i).size j) K))

omit [IsArch K] [HasLowerRegular] in
lemma tensor_refine : (tensor (fun x : RefIdx κ => π x.1 x.2)).IsIso
    (s.refineRep t (tensor (fun i => tensor (π i)))) := by
  let G i j := MGL ((t i).size j) K
  let G₁ (x : RefIdx κ) := G x.1 x.2
  let G₂ (x : Sigma κ) := G x.1 x.2
  let e : Sigma κ ≃ RefIdx κ := RefIdx.equiv.symm
  let f := MonoidHom.pi (fun x => Pi.evalMonoidHom G₁ (e x))
  let g := MonoidHom.pi (fun i => MonoidHom.pi (fun j => Pi.evalMonoidHom G₂ ⟨i,j⟩))
  have cf : Continuous f := continuous_pi fun x => continuous_apply (e x)
  have cg : Continuous g := continuous_pi fun i => continuous_pi fun j =>
    continuous_apply (⟨i,j⟩ : Sigma κ)
  exact (isIso_tensor_reindex (fun x : RefIdx κ => π x.1 x.2) e f cf (fun _ _ => rfl)).trans
    ((isIso_tensor_curry π g cg (fun _ _ _ => rfl)).comp f cf)

/-- Parabolic induction in stages. -/
public theorem parInd_stages_iso [CanInduct] :
    (s.parInd (fun i => (t i).parInd (π i))).IsIso
      ((s.refine t).parInd (fun x => π x.1 x.2)) := by
  have := HasArchInd.of_regular
  have : (T).Sound := s.sound_inner t
  let τ₀ i := tensor (π i)
  let τ := tensor τ₀
  apply IsIso.symm
  refine ((U).ind_isIso (s.tensor_refine t π)).trans ?_
  let e : s.refineRep t τ ≃ₗᵢ[ℂ] τ := .refl ℂ τ
  have d := s.stages_lower t (s.refine t) (τ := τ) (τ' := s.refineRep t τ) e
    (fun _ => Iff.rfl)
  obtain ⟨L, hL⟩ : ((T).ind τ).IsIso (tensor (fun i => (t i).parInd (π i))) :=
    isIso_pi_ind τ₀ (fun i => ((t i).lower_regular K).toGeometry)
  obtain ⟨_, he, -⟩ := d.exists_iso L hL
  exact ⟨_, he⟩

end OAI.NumberTheory.Langlands.Blocks
