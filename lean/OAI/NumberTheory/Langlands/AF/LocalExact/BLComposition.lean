module

public import OAI.NumberTheory.Langlands.LocalExactBL

/-! # Composition of passages on bounded lattices -/

public section
namespace OAI.NumberTheory.Langlands.AF.LocalExact

open scoped Ac
open BF

variable {C D E : Ac} [Abel C] [Tau C] [Abel D] [Tau D] [Abel E] [Tau E]
  {F : AF C D} {G : AF D E} (h : F.LocalExact) (k : G.LocalExact)

private theorem seq_bmap {A B : FB C} (g : Mor (bd C A) (bd C B)) :
    (h.seq k).bmap g = k.bmap (h.bmap g) := by
  have eq {X Y : FB C} (a : Mor X Y) :
      (h.seq k).bmap ((bd C).map a) = k.bmap (h.bmap ((bd C).map a)) := by
    rw [bmap_bd, h.bmap_bd, k.bmap_bd]
    rfl
  obtain ⟨_,s,f,w,r⟩ := (loc C).roof g
  have t : ((h.seq k).bmap ((bd C).map s)).IsIso :=
    (h.seq k).bf.map_isIso ((loc C).inverts w)
  change (bd C).map s ≫ₐ g = (bd C).map f at r
  apply t.cancel_left.mp
  rw [← bmap_seq, eq s, ← k.bmap_seq, ← h.bmap_seq, r]
  exact eq f

theorem bl_composition {A : FB C} (L : BL A) :
    (h.seq k).bl L = k.bl (h.bl L) := by
  obtain ⟨_,e,rfl⟩ := L.exists_chart
  have eq : (h.seq k).biso e = k.biso (h.biso e) := IsoA.ext (seq_bmap h k _)
  rw [bl_act, bl_base, h.bl_act, h.bl_base, k.bl_act, k.bl_base, eq]
  rfl

end OAI.NumberTheory.Langlands.AF.LocalExact
