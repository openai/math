module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.GD.FF
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.EQC.Atlas
import OAI.NumberTheory.Langlands.AG.EQC.Tensor
import OAI.NumberTheory.Langlands.AG.GD.Composition
import OAI.NumberTheory.Langlands.AG.Cocycle

/-!
# Descent of equivariant modules along fpqc equivalences

A fully faithful map of groupoids, locally surjective on objects for the
fpqc topology, induces an equivalence of categories on equivariant QC
modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
variable {f : X ⟶ Y} {F : GD.Map G H f}

lemma FpqcSurj.eqc_faithful (hf : FpqcSurj f) (F : GD.Map G H f) :
    (EQC.pull F).Faithful where
  map_injective e := EQC.hom_ext (by
    have := hf.pull_faithful
    exact (QC.pull f).map_injective (congrArg EQC.Hom.hom e))

namespace GD.Map.FF

variable {A B : CommAlgCat.{0} k} {x y z : X A} {a b c : H.arr A}

private def act (hF : F.FF) (M : EQC G) (h : H.Edge a (f.app x) (f.app y)) :
    M.val.obj x →ₗ[A] M.val.obj y :=
  M.act (hF.surj h).choose_spec.1

private lemma act_eq (hF : F.FF) (M : EQC G) (h : H.Edge a (f.app x) (f.app y))
    {g} (hg : G.Edge g x y) (e : F.arr.app g = a) :
    hF.act M h = M.act hg := by
  obtain rfl : g = (hF.surj h).choose := (hF h).unique ⟨hg,e⟩ (hF.surj h).choose_spec
  rfl

private def atlas (hF : F.FF) (M : EQC G) : EQC.Atlas H f M.val where
  act := hF.act M
  id x _ := by rw [act_eq _ _ _ (G.edge_id x) (F.map_id _), M.act_id]
  trans h i j e v := by
    obtain ⟨a,ha,rfl⟩ := hF.surj h
    obtain ⟨b,hb,rfl⟩ := hF.surj i
    rw [act_eq _ _ h ha rfl, act_eq _ _ i hb rfl,
      act_eq _ _ j (ha.comp hb) (by rw [F.comp,e])]
    exact M.act_act ha hb _ rfl v
  map φ h i hx hy e v := by
    obtain ⟨a,ha,rfl⟩ := hF.surj h
    subst_vars
    rw [act_eq _ _ h ha rfl, act_eq _ _ i (ha.map φ) (F.arr.naturality _ _)]
    exact M.map_act φ ha (ha.map φ) rfl rfl rfl v

/-- Descent along equivalence. -/
lemma pull_isEquivalence (hF : F.FF) (hf : FpqcSurj f) :
    (EQC.pull F).IsEquivalence where
  faithful := hf.eqc_faithful F
  full := by
    constructor
    intro T R u
    obtain ⟨g,e⟩ := EQC.exists_hom (T := T) (R := R) hf u.hom (by
      intro A x y a h v
      obtain ⟨b,hb,rfl⟩ := hF.surj h
      exact u.app_act hb v)
    exact ⟨g,EQC.hom_ext e⟩
  essSurj := by
    constructor
    intro M
    obtain ⟨T,e,he⟩ := (hF.atlas M).exists_desc hf
    refine ⟨T,⟨EQC.mkIso e (fun h v => ?_)⟩⟩
    rw [← act_eq hF M (h.push F) h rfl]
    exact he (h.push F) v

end GD.Map.FF
end OAI.NumberTheory.Langlands.AG
