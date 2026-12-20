module

public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C14.DCut
import OAI.NumberTheory.BSD.C07.Horiz.WallAPI

/-!
# Pencil diagram chases

Small tools for the shortening arguments. We write `dker` when
using kernels (packets) in the dual orientation.
-/

public section

open Function OrderDual OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Horiz

variable {C : Stage} {X Y Z X' Y' Z' : C.Obj}

section

variable {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
variable {a b : X ⟶ₒ Y} {a' b' : X' ⟶ₒ Y'}

/-- Transport injectivity back along a monic column. -/
theorem injective_col (ha : a' ∘ₒ f = g ∘ₒ a) (hb : b' ∘ₒ f = g ∘ₒ b)
    (hj : Injective (a.prod b)) (hg : Injective g) :
    Injective f := by
  intro x y e
  apply hj
  refine Prod.ext (hg ?_) (hg ?_)
  · change (g ∘ₒ a) x = (g ∘ₒ a) y
    rw [← ha]; exact congrArg a' e
  · change (g ∘ₒ b) x = (g ∘ₒ b) y
    rw [← hb]; exact congrArg b' e

variable {h : Z ⟶ₒ Z'} {c d : Y ⟶ₒ Z} {c' d' : Y' ⟶ₒ Z'}

/-- Column preimage law for the dker packet. -/
theorem dker_col
    (he : (a.prod b).LExact ((-d).desc c))
    (he' : (a'.prod b').LExact ((-d').desc c'))
    (ha : a' ∘ₒ f = g ∘ₒ a) (hb : b' ∘ₒ f = g ∘ₒ b)
    (hc : c' ∘ₒ g = h ∘ₒ c) (hd : d' ∘ₒ g = h ∘ₒ d)
    (hi : Injective h) :
    a'.dmap g.dker ⊔ b'.dmap g.dker = f.dker := by
  apply le_antisymm (sup_le (dmap_dker_le ha) (dmap_dker_le hb))
  change a'.comap g.range ⊓ b'.comap g.range ≤ f.range
  intro x hx
  obtain ⟨y, hy⟩ := Hom.mem_range.mp (Hom.mem_comap.mp hx.1)
  obtain ⟨z, hz⟩ := Hom.mem_range.mp (Hom.mem_comap.mp hx.2)
  have hz' : (y,z) ∈ (a.prod b).range := by
    rw [he.exact, Hom.mem_ker]
    apply hi
    rw [Hom.desc_apply]
    change h (-d y + c z) = h 0
    rw [map_add, map_neg, map_zero]
    change -(h ∘ₒ d) y + (h ∘ₒ c) z = 0
    rw [← hc, ← hd]
    change -d' (g y) + c' (g z) = 0
    rw [hy, hz]
    change ((-d').desc c') (a'.prod b' x) = 0
    rw [← Hom.mem_ker, ← he'.exact]
    exact Hom.mem_range.mpr ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := Hom.mem_range.mp hz'
  refine Hom.mem_range.mpr ⟨w, he'.injective (Prod.ext ?_ ?_)⟩
  · change (a' ∘ₒ f) w = a' x
    rw [ha]
    exact (congrArg g (congrArg Prod.fst hw)).trans hy
  · change (b' ∘ₒ f) w = b' x
    rw [hb]
    exact (congrArg g (congrArg Prod.snd hw)).trans hz

/-- Descend a packet image equality through column preimage laws. -/
theorem dmap_descend (ha : a' ∘ₒ f = g ∘ₒ a) (hb : b' ∘ₒ f = g ∘ₒ b)
    {u : X.DCut} {v : Y.DCut} {u' : X'.DCut} {v' : Y'.DCut}
    (hu : a.dmap v ⊔ b.dmap v = u) (hu' : a'.dmap v' ⊔ b'.dmap v' = u')
    (hv : g.dmap v' = v) :
    f.dmap u' = u := by
  rw [← hu', ← hu, Hom.dmap_sup, ← Hom.comp_dmap, ← Hom.comp_dmap, ha, hb,
    Hom.comp_dmap, Hom.comp_dmap, hv]

end

end OAI.NumberTheory.BSD.Horiz
