module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict

/-!
# Exactness of continuous coinduction along open embeddings
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory Topology Function

variable {R H G : Type} [CommRing R] [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ)
    {X Y Z : CRep R H} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem coind_injective (hf : Injective f) : Injective (f.coind φ hφ) := by
  intro x y e
  ext t
  exact hf (congrArg (·.1 t) e)

theorem coind_surjective (hf : Surjective f) : Surjective (f.coind φ hφ) := by
  let e (W : CRep R H) := W.coindHomeo φ hφ (.standard _)
  intro y
  choose x hx using fun i => hf (e Y y i)
  refine ⟨(e X).symm x, (e Y).injective (funext fun i => ?_)⟩
  change f (e X ((e X).symm x) i) = _
  rw [(e X).apply_symm_apply, hx]

theorem coind_exact (h : Function.Exact f g) :
    Function.Exact (f.coind φ hφ) (g.coind φ hφ) := by
  let e (W : CRep R H) := W.coindHomeo φ hφ (.standard _)
  intro y
  constructor
  · intro hy
    have key (i) : g (e Y y i) = 0 := congrArg (fun z => e Z z i) hy
    choose x hx using fun i => (h _).mp (key i)
    refine ⟨(e X).symm x, (e Y).injective (funext fun i => ?_)⟩
    change f (e X ((e X).symm x) i) = _
    rw [(e X).apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    ext t
    exact (h (f (x.1 t))).mpr ⟨_, rfl⟩

theorem coind_inducing (hf : IsInducing f) : IsInducing (f.coind φ hφ) := by
  let e (W : CRep R H) := W.coindHomeo φ hφ (.standard _)
  exact (e Y).isInducing.of_comp_iff.mp
    ((IsInducing.piMap fun _ => hf).comp (e X).isInducing)

theorem StrictSES.coind (h : StrictSES f g) :
    StrictSES (f.coind φ hφ) (g.coind φ hφ) where
  injective := coind_injective φ hφ h.injective
  exact := coind_exact φ hφ h.exact
  inducing := coind_inducing φ hφ h.inducing
  split := by
    obtain ⟨s, hs⟩ := h.split
    let e (W : CRep R H) := W.coindHomeo φ hφ (.standard _)
    refine ⟨⟨fun z => (e Y).symm (s ∘ e Z z), (e Y).symm.continuous.comp
      (continuous_pi fun i => s.continuous.comp ((continuous_apply i).comp
        (e Z).continuous))⟩, fun z => (e Z).injective (funext fun i => ?_)⟩
    change g (e Y ((e Y).symm (s ∘ e Z z)) i) = _
    rw [(e Y).apply_symm_apply, Function.comp_apply, hs]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
