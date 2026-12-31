module

public import OAI.NumberTheory.Langlands.GField.Restrict
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Finite-field determination of locally constant colors

An elementary compactness argument: the kernel of a locally constant
map contains the intersection of a directed family of projection kernels
only if it contains an entire member.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function Filter

variable {X Y : Type*}

theorem eventually_factors [TopologicalSpace X] [CompactSpace X] {f : X → Y}
    (hf : IsLocallyConstant f)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
    {g : ∀ i, X → Z i} (hg : ∀ i, Continuous (g i))
    (proj : ∀ ⦃i j⦄, i ≤ j → FactorsThrough (g i) (g j))
    (sep : ∀ x y, (∀ i, g i x = g i y) → f x = f y) :
    ∀ᶠ i in atTop, FactorsThrough f (g i) := by
  suffices ∃ i, FactorsThrough f (g i) by
    obtain ⟨i,h⟩ := this
    exact (eventually_ge_atTop i).mono fun _ le _ _ e ↦ h (proj le e)
  by_contra! h
  let s i := {z : X × X | g i z.1 = g i z.2} ∩ {z | f z.1 ≠ f z.2}
  have ne (i) : (s i).Nonempty := by
    by_contra hem
    exact h i fun {x y} e ↦ not_ne_iff.mp fun hne ↦ hem ⟨(x,y),e,hne⟩
  have cl (i) : IsClosed (s i) := by
    apply (isClosed_eq ((hg i).comp continuous_fst) ((hg i).comp continuous_snd)).inter
    suffices IsOpen {z : X × X | f z.1 = f z.2} from this.isClosed_compl
    refine isOpen_iff_mem_nhds.mpr fun z (hz : f z.1 = f z.2) ↦ ?_
    filter_upwards [(hf.comp_continuous continuous_fst).eventually_eq z,
      (hf.comp_continuous continuous_snd).eventually_eq z] with _ a b
    exact a.trans (hz.trans b.symm)
  have anti : Antitone s := fun _ _ le _ ⟨e,n⟩ ↦ ⟨proj le e,n⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    s anti.directed_ge ne (fun i ↦ (cl i).isCompact) cl
  rw [Set.mem_iInter] at hz
  exact (hz (Classical.arbitrary _)).2 (sep _ _ fun i ↦ (hz i).1)

theorem eq_of_proj_eq {x y : AbsGal ℚ} (h : ∀ L : GField, L.proj x = L.proj y) : x = y := by
  ext z
  obtain ⟨L,w,rfl⟩ := GField.exists_emb z
  rw [← L.emb_proj, ← L.emb_proj, h L]

theorem factors_proj_proj {L M : GField} (le : L ≤ M) :
    FactorsThrough L.proj M.proj :=
  fun {x y} e ↦ by rw [← GField.res_proj le x, ← GField.res_proj le y, e]

theorem eventually_factors_proj {f : AbsGal ℚ → X} (hf : IsLocallyConstant f) :
    ∀ᶠ L : GField in atTop, FactorsThrough f L.proj :=
  eventually_factors hf GField.continuous_proj (fun _ _ ↦ factors_proj_proj)
    (fun _ _ h ↦ congrArg f (eq_of_proj_eq h))

theorem eventually_factors_proj_prod {f : AbsGal ℚ × AbsGal ℚ → X}
    (hf : IsLocallyConstant f) :
    ∀ᶠ L : GField in atTop, FactorsThrough f (Prod.map L.proj L.proj) :=
  eventually_factors hf (fun L ↦ L.continuous_proj.prodMap L.continuous_proj)
    (fun _ _ le _ _ e ↦ Prod.ext (factors_proj_proj le (congrArg Prod.fst e))
      (factors_proj_proj le (congrArg Prod.snd e)))
    (fun _ _ h ↦ congrArg f <| Prod.ext
      (eq_of_proj_eq fun L ↦ congrArg Prod.fst (h L))
      (eq_of_proj_eq fun L ↦ congrArg Prod.snd (h L)))

theorem eventually_factors_proj_pi {f : (X → AbsGal ℚ) → Y} (hf : IsLocallyConstant f) :
    ∀ᶠ L : GField in atTop, FactorsThrough f (fun z i ↦ L.proj (z i)) :=
  eventually_factors hf
    (fun L ↦ continuous_pi fun i ↦ L.continuous_proj.comp (continuous_apply i))
    (fun _ _ le _ _ e ↦ funext fun i ↦ factors_proj_proj le (congrFun e i))
    (fun _ _ h ↦ congrArg f <| funext fun i ↦ eq_of_proj_eq fun L ↦ congrFun (h L) i)

end OAI.NumberTheory.Langlands.BlochKato.TP
