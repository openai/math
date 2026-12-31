module

public import OAI.NumberTheory.Langlands.GField.Restrict
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! Absolute Galois as a limit: obtaining a surjective projection onto
it from compatible surjections out of a compact group. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Function Topology

private theorem separates {x y : AbsGal ℚ} (h : ∀ F : GField, F.proj x = F.proj y) :
    x = y := by
  rw [← div_eq_one]
  by_contra he
  have hu : (1 : AbsGal ℚ) ∈ ({x / y} : Set (AbsGal ℚ))ᶜ := Ne.symm he
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isClosed_singleton.isOpen_compl hu
  let F := GField.fixed N.toOpenSubgroup inferInstance
  have hF : x / y ∈ F.U := by
    rw [← F.proj_eq_one, map_div, h F, div_self']
  unfold F at hF
  rw [GField.U_fixed] at hF
  exact hN hF rfl

private theorem embed :
    IsEmbedding (fun x : AbsGal ℚ => fun F : GField => F.proj x) :=
  ((continuous_pi fun F => F.continuous_proj).isClosedEmbedding
    (fun _ _ h => separates (congrFun h))).isEmbedding

private theorem realize {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : ∀ F : GField, K → F.G) (hc : ∀ F, Continuous (f F)) (hs : ∀ F, Surjective (f F))
    (hf : ∀ {F E} (h : F ≤ E) x, GField.res h (f E x) = f F x)
    (g : ∀ F : GField, F.G) (hg : ∀ {F E} (h : F ≤ E), GField.res h (g E) = g F) :
    ∃ x, ∀ F, f F x = g F := by
  let s := fun F => { x | f F x = g F }
  have hm : Antitone s := by
    intro F E h x (he : f E x = g E)
    show f F x = g F
    rw [← hf h, he, hg h]
  have hcl (F) : IsClosed (s F) := isClosed_eq (hc F) continuous_const
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
    hm.directed_ge (fun F => hs F _) (fun F => (hcl F).isCompact) hcl
  exact ⟨x, Set.mem_iInter.mp hx⟩

public theorem exists_galois_projection {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] (f : ∀ F : GField, K →ₜ* F.G) (hs : ∀ F, Surjective (f F))
    (hf : ∀ {F E} (h : F ≤ E) x, GField.res h (f E x) = f F x) :
    ∃ p : K →ₜ* AbsGal ℚ, Surjective p ∧ ∀ x (F : GField), F.proj (p x) = f F x := by
  choose p hp using fun x => realize (fun F => F.proj)
    GField.continuous_proj GField.surjective_proj GField.res_proj (fun F => f F x) (fun h => hf h x)
  let pr : K →ₜ* AbsGal ℚ := {
    toFun := p
    map_one' := separates fun F => by rw [hp, map_one, map_one]
    map_mul' x y := separates fun F => by rw [hp, map_mul, map_mul, hp, hp]
    continuous_toFun := by
      apply embed.continuous_iff.mpr
      apply continuous_pi
      intro F
      simp only [Function.comp_apply, hp]
      exact map_continuous _
  }
  refine ⟨pr, ?_, hp⟩
  intro z
  obtain ⟨x,hx⟩ := realize (fun F => f F) (fun _ => map_continuous _) hs hf
    (fun F => F.proj z) (fun h => GField.res_proj h z)
  exact ⟨x, separates fun F => (hp x F).trans (hx F)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
