module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bed
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Comparing lattice steps with a common quotient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open SharedCat

variable {C : Type*} [Category* C] [Abelian C]
  {X Y X' Y' Z : C}

structure Stair (i : X ⟶ Y) (d : Y ⟶ Z)
    (L : Subobject X) (M : Subobject Y) (N : Subobject Z) : Prop where
  ker : kernelSubobject d = imageSubobject i
  pull : M.pull i = L
  push : M.push d = N

lemma Stair.bin (s : BinSum X Z) (L : Subobject X) (N : Subobject Z) :
    Stair s.inl s.snd L (s.subobj L N) N where
  ker := by
    have := (s.subobj_eq_pull ⊤ ⊥).symm
    rwa [pull_top, top_inf_eq, pull_bot, BinSum.subobj, push_top, push_bot, sup_bot_eq] at this
  pull := s.pull_inl ..
  push := s.push_snd ..

variable {i : X ⟶ Y} {d : Y ⟶ Z}
  {L : Subobject X} {M : Subobject Y} {N : Subobject Z}

lemma Stair.iso (h : Stair i d L M N) (f : X ≅ X') (g : Y ≅ Y')
    {i' : X' ⟶ Y'} (e : f.hom ≫ i' = i ≫ g.hom) :
    Stair i' (g.inv ≫ d) (L.push f.hom) (M.push g.hom) N where
  ker := by
    rw [kernel_comp, h.ker, ← push_iso g, ← image_comp, ← e,
      image_comp, image_eq_top_iff.mpr inferInstance, push_top]
  pull := by
    apply pull_injective f.hom
    rw [← pull_comp, e, pull_comp, pull_push_of_mono, pull_push_of_mono, h.pull]
  push := by rw [← push_comp, g.hom_inv_id_assoc, h.push]

/-- The same quotient on actual integral models. -/
lemma Stair.real_step (h : Stair i d L M N) {a : X' ⟶ X} {b : Y' ⟶ Y} [Mono b]
    (l : imageSubobject a = L) (m : imageSubobject b = M)
    {j : X' ⟶ Y'} (e : j ≫ b = a ≫ i) :
    Stair j (b ≫ d) ⊤ ⊤ N where
  ker := by
    apply push_injective b
    rw [kernel_comp, h.ker, push_pull, m, ← image_comp, e, image_comp, l, ← h.pull,
      push_pull, inf_comm]
  pull := pull_top _
  push := by rw [push_top, image_comp, m, h.push]

/-- Descends to local sections spanned *modulo the lower stage*. -/
lemma Stair.dense (h : Stair i d ⊤ ⊤ N) {a : X ⟶ X'} {b : Y ⟶ Y'}
    {j : X' ⟶ Y'} {cut : Y' ⟶ Z} (e : i ≫ b = a ≫ j)
    (dens : imageSubobject b ⊔ imageSubobject j = ⊤)
    (top : b ≫ cut = d) (low : j ≫ cut = 0) :
    Stair j cut ⊤ ⊤ N where
  ker := by
    have l := image_le_kernel_iff.mpr low
    have s : kernelSubobject cut ⊓ imageSubobject b ≤ imageSubobject j := by
      rw [inf_comm, ← push_pull, ← kernel_comp, top, h.ker, ← image_comp, e, image_comp]
      exact push_le_image ..
    calc
      _ = kernelSubobject cut ⊓ imageSubobject b ⊔ imageSubobject j := by
        rw [inf_sup_assoc_of_le _ l, dens, inf_top_eq]
      _ = _ := sup_eq_right.mpr s
  pull := pull_top _
  push := by
    rw [← dens, push_sup, ← image_comp, top, ← image_comp, low, image_eq_bot_iff.mpr rfl,
      sup_bot_eq, ← push_top, h.push]

lemma Stair.spill (h : Stair i d L M N) {j : X' ⟶ Y'} {b : Y' ⟶ Y}
    (k : Stair j (b ≫ d) ⊤ ⊤ N) :
    imageSubobject i ⊔ M = imageSubobject i ⊔ imageSubobject b := by
  rw [← h.ker, ← pull_push, h.push, ← pull_push, ← push_top, ← push_comp, k.push]

lemma Stair.detect (h : Stair i d L M N) {j : X' ⟶ Y'} {b : Y' ⟶ Y}
    (k : Stair j (b ≫ d) ⊤ ⊤ N) :
    (imageSubobject i).pull b = imageSubobject j := by
  rw [← h.ker, ← kernel_comp, k.ker]

variable [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]
  {D : Type*} [Category* D] [Preadditive D] {p : ℕ}
  {K : Keel C D p} {A B E : D}

lemma Stair.sober {s : SumFrame A E B} (h : K.Sober s) :
    Stair (K.rev.map s.inl) (K.rev.map s.snd) (K.wt A) (K.wt B) (K.wt E) := by
  rw [h.wt_eq]
  exact Stair.bin (s.image K.rev).bin ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth
