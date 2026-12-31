module

public import OAI.NumberTheory.Langlands.ArtinAPI
public import OAI.NumberTheory.Langlands.Ram.Lower
public import OAI.NumberTheory.Langlands.AbsGal.ResAlg
import OAI.NumberTheory.Langlands.Ram.Projection
import OAI.NumberTheory.Langlands.Ram.Discrete
import OAI.NumberTheory.Langlands.Ram.InertiaCard
import OAI.NumberTheory.Langlands.ParamRestriction

/-!
# Artin conductor via lower groups

Bridge for P1 `uni:conductor`: at any finite level matching on inertia.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open LocalWeil WeilDegree UpperRam

namespace LowerArtin

open Langlands

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L] [IsGalois K L]

def Tracks (j : L →ₐ[K] AlgClosure K) (P : Param (LocalWeil K))
    (Q : Param Gal(L/K)) : Prop :=
  ∀ w ∈ inertia (LocalWeil K), P.char w = Q.char (AbsGal.res j (toGalois K w))

def lowerSum (Q : Param Gal(L/K)) : ℝ :=
  ∑' i : ℕ, (Nat.card (Ram.lower K L i) / (Nat.card (Ram.lower K L 0) : ℝ)) *
    (Q.dim - (Q.fixedDim (Ram.lower K L i) : ℝ))

variable {j : L →ₐ[K] AlgClosure K} {P : Param (LocalWeil K)}
  {Q : Param Gal(L/K)}

lemma Tracks.codim (h : Tracks j P Q) (r : ℝ) :
    P.rep.ramCodim r = Q.dim - (Q.fixedDim (Ram.upper K L r) : ℝ) := by
  have := LocalFld.finiteDimensional K L
  let q := (AbsGal.res j).comp (toGalois K)
  have hi : (ram r).map q.toMonoidHom = Ram.upper K L r := by
    change (ram r).map ((AbsGal.res j).toMonoidHom.comp _) = _
    rw [← Subgroup.map_map, map_ram]
    exact Ram.map_upper_of_emb j _ (AbsGal.map_res j) r
  have hd : P.dim = Q.dim := by
    have := h 1 (Subgroup.one_mem _)
    simpa using this
  let S : Subgroup (LocalWeil K) := ram r
  have e : P.comp S.subtypeₜ = (Q.comp q).comp S.subtypeₜ := by
    ext w
    exact h w (ram_le _ _ w.property)
  rw [FRep.ramCodim, Param.dim_rep, hd, Param.fixedDim_rep,
    ← Param.fixedDim_comp Q q _ _ hi, Param.fixedDim_eq_homDim,
    Param.fixedDim_eq_homDim,e]

omit [LocalFld K] [IsUltrametricDist K] [LocalFld L] [IsUltrametricDist L]
  [NormSMulClass K L] [IsGalois K L] in
lemma codim_bot (Q : Param Gal(L/K)) : Q.dim - (Q.fixedDim ⊥ : ℝ) = 0 := by
  rw [← Param.dim_rep, ← Param.fixedDim_rep, FRep.fixedDim_bot, sub_self]

lemma integral_codim (Q : Param Gal(L/K)) :
    (∫ r in Ioi (-1), Q.dim - (Q.fixedDim (Ram.upper K L r) : ℝ)) = lowerSum Q := by
  rw [Ram.integral_upper_discrete K L (fun S ↦ Q.dim - (Q.fixedDim S : ℝ)) (codim_bot Q)]
  simp [lowerSum,Ram.lower_zero,Ram.card_inertia]

lemma Tracks.lower (h : Tracks j P Q) :
    P.dim - (P.fixedDim (inertia _) : ℝ) + P.swan = lowerSum Q := by
  have hint : IntegrableOn P.rep.ramCodim (Ioi (-1)) := by
    rw [funext h.codim]
    exact Ram.integrableOn_upper K L (fun S ↦ Q.dim - (Q.fixedDim S : ℝ)) (codim_bot Q)
  have hn : (-1:ℝ) ≤ 0 := by norm_num
  have e : EqOn P.rep.ramCodim (fun _ ↦ P.dim - (P.fixedDim (inertia _) : ℝ)) (Ioc (-1) 0) :=
    fun r hr ↦ by rw [FRep.ramCodim, ram_of_nonpos _ hr.2, Param.dim_rep, Param.fixedDim_rep]
  rw [← integral_codim, ← funext h.codim, ← Ioc_union_Ioi_eq_Ioi hn, setIntegral_union
    Ioc_disjoint_Ioi_same measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi hn)), setIntegral_congr_fun measurableSet_Ioc e,
    setIntegral_const, Real.volume_real_Ioc]
  norm_num
  rfl

end LowerArtin

open LowerArtin

lemma artinExponent_lower {F : Type} [Field F] [NumberField F] (P : Param (AbsGal F))
    (χ : HeckeChar F) (v : FinPlace F)
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra v.Comp L] [NormSMulClass v.Comp L] [IsGalois v.Comp L]
    {j : L →ₐ[v.Comp] AlgClosure v.Comp} {Q : Param Gal(L/v.Comp)}
    (h : Tracks j (artinLocal P χ v.toPlace) Q) :
    artinExponent P χ v = lowerSum Q := by
  rw [← h.lower, dim_artinLocal, artinExponent, artinInv, Param.dim_fixed]

end OAI.NumberTheory.Langlands
