module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Droplet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Wake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.OpticAccessor

/-!
# Wipe: cutoff-zero readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)


lemma wipe (n) (I : Slab) (h : p.cfg.floor ≤ I.lo) :
    B.rimι J y (B.cape n) 0 Support.zero ≫ (B.ghost J y).see (B.cape n) I = 0 := by
  have h0 : 0 ≤ I.lo := le_trans (mul_nonneg (by norm_num) p.cfg.T_pos.le) h
  rw [ghost_see]
  apply (B.back.ι_wave _ _ Y (B.rim_here (B.cape n)) I 0 Support.zero).trans
  rw [Backdrop.listen_low _ _ _ h0, Functor.map_zero]

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
