module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Sub
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Hom

/-!
# Exactness API for subquotient diagrams
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Rep
open ShaFiniteness Stage

variable {Q : Shape} {C : Stage} {D E : Rep Q C}

namespace Cut

def inclusion (U V : D.Cut) (h : U ≤ V) : U.sub ⟶ᵣ V.sub :=
  D.id.subMap U V (by rwa [Hom.id_map])

lemma incl_inclusion {U V : D.Cut} (h : U ≤ V) :
    V.incl.comp (U.inclusion V h) = U.incl :=
  rfl

lemma inclusion_injective {U V : D.Cut} (h : U ≤ V) :
    (U.inclusion V h).Injective :=
  Hom.Injective.of_comp (ψ := V.incl) U.incl_injective

end Cut

namespace Hom

variable {φ : D ⟶ᵣ E}

lemma Injective.comap_map (h : φ.Injective) (U : D.Cut) :
    φ.comap (φ.map U) = U := by
  rw [φ.comap_map, ker_eq_bot.mpr h, bot_sup_eq]

lemma Surjective.map_comap (h : φ.Surjective) (V : E.Cut) :
    φ.map (φ.comap V) = V := by
  rw [φ.map_comap, range_eq_top.mpr h, top_inf_eq]

lemma Injective.map_injective (h : φ.Injective) :
    Function.Injective φ.map :=
  Function.LeftInverse.injective h.comap_map

lemma Surjective.comap_injective (h : φ.Surjective) :
    Function.Injective φ.comap :=
  Function.LeftInverse.injective h.map_comap

variable (φ)

lemma incl_range_subMap {V : D.Cut} {W : E.Cut} (h : φ.map V ≤ W) :
    W.incl.map (φ.subMap V W h).range = φ.map V := by
  rw [← map_top, ← comp_map, incl_subMap, comp_map, map_top, Cut.range_incl]

lemma incl_ker_subMap {V : D.Cut} {W : E.Cut} (h : φ.map V ≤ W) :
    V.incl.map (φ.subMap V W h).ker = V ⊓ φ.ker := by
  calc
    _ = V.incl.map ((φ.subMap V W h).comap W.incl.ker) := by
        rw [W.ker_incl, comap_bot]
    _ = V ⊓ φ.ker := by
        rw [← comap_bot, ← comp_comap, incl_subMap, comp_comap,
          comap_bot, map_comap, Cut.range_incl]

lemma subMap_surjective {V : D.Cut} {W : E.Cut} (h : φ.map V = W) :
    (φ.subMap V W h.le).Surjective := by
  apply range_eq_top.mp
  apply W.incl_injective.map_injective
  rw [incl_range_subMap, map_top, Cut.range_incl, h]

lemma subMap_exact {U V : D.Cut} {W : E.Cut}
    (hUV : U ≤ V) (hmap : φ.map V ≤ W) (hker : U = V ⊓ φ.ker) :
    (U.inclusion V hUV).Exact (φ.subMap V W hmap) := by
  apply exact_iff.mpr
  apply V.incl_injective.map_injective
  rw [incl_ker_subMap, ← map_top, ← comp_map, Cut.incl_inclusion, map_top,
    Cut.range_incl, hker]

lemma subMap_short {U V : D.Cut} {W : E.Cut}
    (hUV : U ≤ V) (hmap : φ.map V = W) (hker : U = V ⊓ φ.ker) :
    (U.inclusion V hUV).Short (φ.subMap V W hmap.le) :=
  fun i => ⟨Cut.inclusion_injective hUV i, φ.subMap_exact hUV hmap.le hker i,
    φ.subMap_surjective hmap i⟩

end Hom

namespace Cut

lemma short_cls {U V : D.Cut} (h : U ≤ V) :
    (U.inclusion V h).Short (U.cls V) :=
  U.proj.subMap_short h rfl (by rw [ker_proj, inf_eq_right.mpr h])

end Cut

end OAI.NumberTheory.BSD.C05.Rep
