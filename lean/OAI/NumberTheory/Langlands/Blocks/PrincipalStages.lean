module

public import OAI.NumberTheory.Langlands.Blocks.LowerStages
public import OAI.NumberTheory.Langlands.ArchIndTower
import OAI.NumberTheory.Langlands.Blocks.Reindex
import OAI.NumberTheory.Langlands.IndSpec.PiTensor
import OAI.NumberTheory.Langlands.TensorRep

/-!
# Induction in stages for principal series
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

open Arch IndSpec HilbRep

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {K : Type} [NontriviallyNormedField K] (χ : Fin n → LocalChar K)

public abbrev innerOnes (i : ι) := ones (s.size i)

variable (K)

public abbrev innerOnesSpec [LocalFld K] := s.innerSpec s.innerOnes K

variable {K}

@[expose] public def innerChar : (∀ i, Fin (s.size i) → MGL 1 K) →ₜ* ℂˣ where
  toFun m := ∏ i, (s.innerOnes i).leviChar (χ ∘ s.coord i) (m i)
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun i _ =>
    ((s.innerOnes i).leviChar (χ ∘ s.coord i)).continuous.comp (continuous_apply i)

/-- Product inducing character in the second stage of principal series. -/
public abbrev innerLine :=
  (HilbRep.trivial _).twist (s.innerChar χ)

lemma val_prod {ι : Type} [Fintype ι] (f : ι → ℂˣ) :
    ((∏ i, f i : ℂˣ) : ℂ) = ∏ i, (f i : ℂ) := map_prod (Units.coeHom _) ..

public lemma innerLine_ρ (m) (z : ℂ) :
    (s.innerLine χ).ρ m z =
      (∏ i, ((s.innerOnes i).leviChar (χ ∘ s.coord i) (m i) : ℂ)) * z := by
  rw [← val_prod]; rfl

/-- Relabel the refined composition of ones. -/
def rel : RefIdx (fun i => Fin (s.size i)) ≃o Fin n where
  toEquiv := RefIdx.equiv.trans s.equiv
  map_rel_iff' := by
    suffices h : StrictMono (fun x : RefIdx (fun i => Fin (s.size i)) => s.coord x.1 x.2) from
      (fun {_ _} => h.le_iff_le)
    rintro ⟨i,j⟩ ⟨i',j'⟩ hl
    rcases (show i ≤ i' from RefIdx.monotone_fst hl.le).lt_or_eq with lt|rfl
    · exact s.coord_lt_coord_of_lt lt j j'
    · rw [RefIdx.mk_lt_mk] at hl; exact s.strictMono_coord i hl

variable [LocalFld K]

local notation "S" => lowerSpec s K
local notation "T" => innerOnesSpec s K
local notation "U" => lowerSpec (ones n) K
local notation "A" => leviLine (ones n) χ
local notation "B" => innerLine s χ

omit [LocalFld K] in
lemma rel_act (m) (v : ℂ) :
    (A).ρ m v =
      (s.refineRep s.innerOnes B).ρ (fun j => m (s.rel j)) v := by
  change _ = (B).ρ (fun i j => m (s.coord i j)) v
  rw [leviLine_ρ, innerLine_ρ]
  simp only [leviChar_apply, val_prod, Function.comp_apply]
  rw [s.prod_coord]

variable [IsArch K]

/-- Compatibility of the two inducing laws for principal series. -/
public lemma stages_principal [HasLowerRegular] :
    Stages S T U (τ' := A) (τ := B) (.refl ℂ ℂ) s.lowerBlock :=
  s.stages_lower s.innerOnes (ones n) (τ' := A) (τ := B) (.refl ℂ ℂ) (fun f =>
    transforms_relabel (ones n) s.rel (τ := A) (σ := s.refineRep s.innerOnes B)
      (.refl ℂ ℂ) (s.rel_act χ) f)

local notation "F" => (fun i => leviLine (innerOnes s i) (χ ∘ coord s i))

omit [IsArch K] in
lemma tensor_iso_line : (tensor F).IsIso B := by
  refine isIso_tensor_of_gram F B (fun x : ι → ℂ => ∏ i, x i) ?_ ?_ ?_
  · intro (x : ι → ℂ) (y : ι → ℂ)
    change inner ℂ (∏ i, x i) (∏ i, y i) = ∏ i, inner ℂ (x i) (y i)
    simp [Finset.prod_mul_distrib]
  · change Dense (Submodule.span ℂ (Set.range (fun x : ι → ℂ => ∏ i, x i)) : Set ℂ)
    intro z
    apply subset_closure
    rw [← mul_one z]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨1, by simp⟩)
  · intro g (x : ι → ℂ)
    rw [innerLine_ρ, ← Finset.prod_mul_distrib]
    rfl

variable [HasLowerRegular] [CanInduct]

public lemma sound_innerOnes : (T).Sound := s.sound_inner _

lemma inner_ind_iso : ((T).ind B).IsIso (s.leviPrincipal χ) := by
  have := HasArchInd.of_regular
  have : (T).Sound := s.sound_innerOnes
  exact ((T).ind_isIso (s.tensor_iso_line χ).symm).trans
    (isIso_pi_ind F (fun i => ((s.innerOnes i).lower_regular K).toGeometry))

public theorem principal_stages : s.PrincipalStages χ := by
  have := HasArchInd.of_regular
  have : (T).Sound := s.sound_innerOnes
  obtain ⟨L, hL⟩ := s.inner_ind_iso χ
  obtain ⟨E, he, h⟩ := (s.stages_principal χ).exists_iso L hL
  refine ⟨E, he, fun v w hw g => ?_⟩
  obtain ⟨f, hf, he⟩ := h v w hw g
  rw [← hf, map_eq_zero_iff _ L.injective,
    map_eq_zero_iff _ ((T).encode_injective B)]
  have z (m) : principalSect χ v (s.block m * g) = 0 ↔ f.val m = 0 := by
    have eqn := he (s.lowerBlock m)
    rw [lowerSpec_emb, Subgroup.coe_subtype, coe_lowerBlock,
      lowerSpec_proj, lowerProj_lowerBlock] at eqn
    change principalSect χ v (s.block m * g) = _ at eqn
    rw [eqn]
    exact smul_eq_zero_iff_right
      (Complex.ofReal_ne_zero.mpr ((S).half_pos (s.lowerBlock m)).ne')
  simp_rw [z]
  exact ⟨fun h _ => by rw [h]; rfl, fun h => Subtype.ext (funext h)⟩

end OAI.NumberTheory.Langlands.Blocks
