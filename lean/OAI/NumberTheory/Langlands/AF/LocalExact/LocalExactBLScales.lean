module

public import OAI.NumberTheory.Langlands.LocalExactBL
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Length preserving local passage reflects bounds -/

public section

namespace OAI.NumberTheory.Langlands.AF.LocalExact
open scoped Ac
open BF BL

variable {C D : Ac} [Abel C] [Tau C] [Abel D] [Tau D] {F : AF C D}
variable (h : F.LocalExact) {A B : FB C}

theorem fb_faithful (k : F.Faithful) : h.fb.Faithful :=
  fun _ _ _ _ e ↦ FB.ext fun d ↦ k (congrArg (win d).map e)

theorem bf_faithful (k : F.Faithful) : h.bf.Faithful := by
  intro X Y f g e
  obtain ⟨t,u,r⟩ := BF.exists_bound (A := rep X) (B := rep Y) (f-g)
  have hz : u = 0 := by
    apply h.fb_faithful k
    apply bd_faithful
    rw [map_zero,map_zero, ← bmap_bd,r]
    change h.bf.map _ = _
    erw [map_seq,map_sub,e,sub_self,Mor.zero_seq]
  apply (tauIso t Y).hom_isIso.cancel_right.mp
  rw [← sub_eq_zero, ← Mor.sub_seq]
  rw [hz,map_zero] at r
  exact r.symm

variable [Measured C] [Measured D] (k : F.Scales 1)
include k

theorem bl_len_gap (L M : BL A) :
    (len D).bGap (h.bl L) (h.bl M) = (len C).bGap L M := by
  have e : (len D).precomp h.exact = len C := by
    ext X
    exact k.len_eq X
  rw [bGap_bl,e]

theorem bl_le (L M : BL A) : h.bl L ≤ h.bl M ↔ L ≤ M := by
  rw [← (len D).bGap_eq_zero (len_faithful D),h.bl_len_gap k,
    (len C).bGap_eq_zero (len_faithful C)]

theorem bmap_sends (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    Sends (h.bmap f) (h.bl L) (h.bl M) ↔ Sends f L M := by
  simpa only [bl_push,push_le,le_refl,and_true] using h.bl_le k (push f L M) M

theorem bmap_bound (f : Mor (bd C A) (bd C B)) (t : ℝ) :
    Bound (h.bmap f) t ↔ Bound f t := by
  simpa only [bl_move,bl_base,bound_iff] using h.bmap_sends k f (base _) ((base _).move t)

end OAI.NumberTheory.Langlands.AF.LocalExact
