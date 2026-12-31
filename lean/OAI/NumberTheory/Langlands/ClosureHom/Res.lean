module

public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict

/-!
# Restriction to finite Galois extensions

A finite Galois `ClosureHom` specifies restriction of absolute Galois elements to
automorphisms of the extension. The `ClosureHom` compatibility of a square ensures
that the explicit map between relative Galois groups commutes with restriction.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

open Langlands

variable {K L : Type} [Field K] [Field L] (f : ClosureHom K L)
  (hf : f.base.Finite) (hg : f.base.IsGalois)

/-- Restriction to a finite Galois extension. -/
def res (hf : f.base.Finite) (hg : f.base.IsGalois) : AbsGal K →* f.base.Gal :=
  (hg.restrict (algebraMap K (AlgClosure K)) (RingHom.id _) (f.emb hf)
    (RingHom.ext (f.emb_base hf))).comp (RingHom.galEquiv K _).symm.toMonoidHom

lemma emb_res (σ : AbsGal K) (x) :
    f.emb hf (f.res hf hg σ x) = σ (f.emb hf x) :=
  hg.map_restrict _ _ _ _ _ _

lemma surjective_res [PerfectField K] : Function.Surjective (f.res hf hg) :=
  (hg.restrict_surjective _ _ _ _
    ((RingHom.isGalois_algebraMap _ _).mpr inferInstance) (fun x => ⟨x, rfl⟩)).comp
    (RingHom.galEquiv K _).symm.surjective

lemma ker_res : (f.res hf hg).ker = f.range := by
  apply Subgroup.ext
  intro σ
  rw [MonoidHom.mem_ker, f.mem_range_iff hf]
  constructor
  · intro h x
    rw [← f.emb_res hf hg, h]
    rfl
  · intro h
    ext x
    exact (f.emb hf).injective <| by rw [f.emb_res, h]; rfl

variable {K' L' : Type} [Field K'] [Field L'] (f' : ClosureHom K' L')
  (hf' : f'.base.Finite) (hg' : f'.base.IsGalois)
  (i : ClosureHom K K') (j : ClosureHom L L')
  (sq : j.comp f = f'.comp i)

include sq in
lemma bar_emb_square (x) : i.bar (f.emb hf x) = f'.emb hf' (j.base x) := by
  apply f'.bar.injective
  rw [f'.bar_emb]
  change (f'.comp i).bar _ = _
  rw [← sq, comp_bar, RingHom.comp_apply, f.bar_emb, j.commutes]

lemma res_galMap (σ : AbsGal K') :
    f.res hf hg (i.galMap σ) =
    hg.restrict f'.base i.base j.base (congrArg base sq) (f'.res hf' hg' σ) := by
  ext x
  apply (f.emb hf).injective
  apply i.bar.injective
  erw [f.emb_res, i.bar_galMap, f.bar_emb_square hf f' hf' i j sq,
    f.bar_emb_square hf f' hf' i j sq, hg.map_restrict, f'.emb_res]

end OAI.NumberTheory.Langlands.ClosureHom
