module

public import OAI.NumberTheory.Langlands.CFT.World.System
public import OAI.NumberTheory.Langlands.CFT.Range

/-! Inflation in a tower of the coefficient system. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.World

open Function

variable {W : World} {K L M : W.Obj}

namespace System

variable (A : System W) (f : Emb K L) (u : Emb K M) (j : Emb L M)
  (e : j.comp f = u)

/-- Inclusion on Galois groups. -/
abbrev inc : j.Gal →* u.Gal :=
  RingHom.galIncl _ _ (congrArg Emb.hom e)

theorem bound_inc (h : BoundedH (A.act j)) :
    BoundedH ((A.act u).comp (inc f u j e).range.subtype) :=
  bounded_range (A.act u) (RingHom.galIncl_injective _ _ (congrArg Emb.hom e)) h

variable {f u} (hf : f.IsGalois) (hu : u.IsGalois)

theorem ker_eq :
    (rGal hf u (.id _) j e).ker = (inc f u j e).range :=
  RingHom.ker_restrict_eq ..

include hu in
theorem inflation :
    IsInflation (A.act f) (A.act u) (rGal hf u (.id _) j e) (A.map j) where
  equivariant := A.equivariant hf _ _ _ _
  surjective := hf.restrict_surjective _ _ _ _ hu (fun x => ⟨x,rfl⟩)
  injective := A.injective _
  invariants a ha := by
    refine A.descent j (Emb.tower hu f j e) _ (fun g => ?_)
    exact ha (inc f u j e g) (by rw [ker_eq]; exact ⟨g,rfl⟩)

theorem bound_ker (h : BoundedH (A.act j)) :
    BoundedH ((A.act u).comp (rGal hf u (.id _) j e).ker.subtype) := by
  rw [ker_eq]
  exact A.bound_inc f u j e h

include hu in
theorem infl_injective (h : BoundedH (A.act j)) :
    Injective (A.infl hf u j e) :=
  (A.inflation j e hf hu).h2_injective (A.bound_ker j e hf h).vanH1

theorem mem_infl (h : BoundedH (A.act j)) (x : A.H u)
    (hx : A.res hu j f (.id _) e.symm x = 1) :
    x ∈ (A.infl hf u j e).range := by
  apply (A.inflation j e hf hu).mem_range (A.bound_ker j e hf h).vanH1
  rw [ker_eq]
  apply pull_range_eq_one _ (RingHom.galIncl_injective ..)
  exact Eq.trans (DFunLike.congr_fun (H2.map_congr (A.act u) (A.act j)
    (fun g => RingHom.Gal.ext (fun y =>
      (hu.map_restrict j.hom f.hom (.id _) (congrArg Emb.hom e.symm) g y).symm))
    (fun a => (A.map_id a).symm) _ _) x) hx

end System

end OAI.NumberTheory.Langlands.CFT.World
