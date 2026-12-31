module

public import OAI.NumberTheory.Langlands.DG.DGShrink
public import OAI.NumberTheory.Langlands.DG.Fibration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Morita equivalences of shapes and size-independent testing.
-/

open CategoryTheory

namespace Chain

variable {A B C : Ch} (g : Chain B C) (f : Chain A B)

theorem comp_homology (n : ℤ) :
    (g.comp f).homology n = (g.homology n).comp (f.homology n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

variable {g f}

theorem QuasiIso.comp (hg : g.QuasiIso) (hf : f.QuasiIso) :
    (g.comp f).QuasiIso := by
  intro n
  rw [comp_homology]
  exact (hg n).comp (hf n)

theorem QuasiIso.of_comp (h : (g.comp f).QuasiIso) (hf : f.QuasiIso) :
    g.QuasiIso := by
  intro n
  have hh := h n
  rw [comp_homology] at hh
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := (hf n).surjective x
    obtain ⟨y,rfl⟩ := (hf n).surjective y
    rw [hh.injective e]
  · intro x
    obtain ⟨y,e⟩ := hh.surjective x
    exact ⟨_,e⟩

end Chain

theorem Strict.QFF.comp {C : DGCat} {D : DGCat} {E : DGCat} {G : Strict D E} {F : Strict C D}
    (hg : G.QFF) (hf : F.QFF) : (G.comp F).QFF :=
  fun x y => (hg _ _).comp (hf x y)

namespace Shape.Hom

variable {K L : Shape}

/-- Morita equivalence for stable targets (without idempotent completion). -/
def Morita (r : K.Hom L) : Prop :=
  ∀ (D : DGCat.{0}) [Stable D], (r.pull D).QEquiv

/-- Morita suffices for large stable targets too. -/
theorem Morita.pull {r : K.Hom L} (h : r.Morita)
    (D : DGCat) [Stable D] : (r.pull D).QEquiv := by
  constructor
  · intro f g
    obtain ⟨C,ι,f',g',s,hι,rfl,rfl⟩ := Diag.factor_small_two f g
    have t := (hι.post K).comp (h C).1
    rw [ι.post_pull] at t
    exact Chain.QuasiIso.of_comp (t f' g') (hι.post L _ _)
  · constructor
    intro f
    obtain ⟨C,ι,f',s,hι,rfl⟩ := Diag.factor_small f
    have := (h C).2
    obtain ⟨g,⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (r.pull C).h) f'
    refine ⟨(ι.post L).obj g, ⟨?_⟩⟩
    change ((r.pull D).comp (ι.post L)).obj g ≅ _
    rw [← ι.post_pull]
    exact (ι.post K).h.mapIso e

end Shape.Hom
end OAI.NumberTheory.Langlands.DG
