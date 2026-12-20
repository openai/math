module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Arrow
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Pulling

/-!
# Morphisms and arrows out of pulling pockets

Morphisms of coefficients where the source uses actual pulled-back
coefficients on the boundary are determined entirely by their
component on the global site.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket.Pulling

variable {S S' : Site} {T T' : Bool → Site}
  {r : ∀ v, Geom (T v) S} {F : Pocket S T}

theorem injective_U (h : F.Pulling r) (M : Pocket S T) :
    Injective (fun f : F.Hom M => f.U) := by
  intro f g e
  change f.U = g.U at e
  have e' : f.L = g.L := funext fun v =>
    (F.res v).ext_over_hom (fun x => (h.bijective v x).2) (by rw [← f.res, ← g.res, e])
  cases f; cases g; cases e; cases e'; rfl

lemma surjective_U (h : F.Pulling r) {M : Pocket S T}
    (base : ∀ v, (M.res v).base = r v) :
    Surjective (fun f : F.Hom M => f.U) := by
  intro g
  choose f hf using fun v => (F.res v).exists_over_hom (h.bijective v)
    ((M.res v).comp g.arrow)
    (by rw [AbSh.Arrow.comp_base, base, h.base]; exact Geom.id_comp _)
  exact ⟨⟨g,f,fun v => (hf v).symm⟩,rfl⟩

lemma bijective_U (h : F.Pulling r) {M : Pocket S T} (h' : M.Pulling r) :
    Bijective (fun f : F.Hom M => f.U) :=
  ⟨h.injective_U _, h.surjective_U h'.base⟩


lemma arrow_ext (h : F.Pulling r) {M : Pocket S' T'} {f g : F.Arrow M}
    (e : f.U = g.U) (base : ∀ v, (f.L v).base = (g.L v).base) :
    f = g := by
  have e' : f.L = g.L := funext fun v =>
    (F.res v).ext_over (fun x => (h.bijective v x).2)
      (base v) (by rw [← f.res, ← g.res, e])
  cases f; cases g; cases e; cases e'; rfl

lemma arrow_exists (h : F.Pulling r) {M : Pocket S' T'}
    (u : F.U.Arrow M.U) (g : ∀ v, Geom (T' v) (T v))
    (base : ∀ v, u.base.comp (M.res v).base = (r v).comp (g v)) :
    ∃ f : F.Arrow M, f.U = u ∧ ∀ v, (f.L v).base = g v := by
  choose f hf e using fun v => (F.res v).exists_over (h.bijective v)
    (g v) ((M.res v).comp u) (by rw [AbSh.Arrow.comp_base, h.base, base])
  exact ⟨⟨u,f,fun v => (e v).symm⟩,rfl,hf⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket.Pulling
