module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Adjust

/-!
# Alignment under link operations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}

variable {f : W.C.Arr}

/-- Recover the alignment equation on a link, after postcomposition
by an arrow to an aligned link. -/
theorem align_post (h : P.Aligned m) (hf : f :ₒ l.src ⟶ m.src)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.g.arr (W.η.arr f) ⊚ V.η.arr l.iso =
      P.g.arr (W.η.arr f) ⊚ P.i l.src := by
  calc
    _ = V.η.arr m.iso ⊚ V.η.arr (P.c.arr f) := by
      rwₒ [← e, ← Map.arr_comp, Map.Link.arr_iso, Map.arr_comp]
    _ = _ := by rw [h.eqn, ← hf.tgt, ← hf.src, P.can.natural]

theorem aligned_of_mono (h : P.Aligned m) (hf : f :ₒ l.src ⟶ m.src)
    (mono : f.Mono)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned l := by
  have k := congrArg Arr.src e
  rw [Map.src_arr,Map.Link.src_arr] at k
  exact Mono.cancel (by wt) (by wt) (by wt) (align_post h hf e)


theorem aligned_of_epi (h : P.Aligned l) (hf : f :ₒ l.src ⟶ m.src)
    (epi : f.Epi)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned m := by
  have u : (V.η.arr (P.c.arr f)).Epi := by wt
  apply u.cancel (by wt) (by wt)
  rwₒ [← Map.arr_comp, ← Map.Link.arr_iso, Map.arr_comp, e, h.eqn,
    ← hf.src, ← hf.tgt, P.can.natural]

theorem Aligned.tag (h : P.Aligned l) (r : ℝ) : P.Aligned (l.tag r) := by
  apply aligned_of_epi h (by wt) (epi_enter l.src r)
  rwₒ [Map.Link.arr_enter,Map.arr_enter,h.tgt,Map.arr_enter,Map.arr_enter]

theorem Aligned.sub (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.sub U) := by
  apply aligned_of_mono h (by wt) (mono_incl l.src U)
  rwₒ [Map.Link.arr_incl,Map.arr_incl,h.tgt,h.cut u,Map.arr_incl,Map.arr_incl]

theorem Aligned.quot (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.quot U) := by
  apply aligned_of_epi h (by wt) (epi_proj l.src U)
  rwₒ [Map.Link.arr_proj,Map.arr_proj,h.tgt,h.cut u,Map.arr_proj,Map.arr_proj]


theorem Aligned.plus (h : P.Aligned l) (k : P.Aligned m) : P.Aligned (l ⊞ m) := by
  have u := h.tgt
  have v := k.tgt
  have a := align_post h (l := l ⊞ m) (f := l.src.fst m.src) (by wt) (by
    rwₒ [Map.Link.arr_fst, Map.arr_fst,u,v,Map.arr_fst,Map.arr_fst])
  have b := align_post k (l := l ⊞ m) (f := l.src.snd m.src) (by wt) (by
    rwₒ [Map.Link.arr_snd, Map.arr_snd,u,v,Map.arr_snd,Map.arr_snd])
  rwₒ [Map.arr_fst,Map.arr_fst] at a
  rwₒ [Map.arr_snd,Map.arr_snd] at b
  exact tgt_plus_ext (by wt) (by wt) a b

theorem Aligned.mul (h : P.Aligned l) (k : P.Aligned m) : P.Aligned (l * m) := by
  rwₒ [Aligned,Map.Link.iso_mul,Map.arr_comp,Map.arr_mul,h.eqn,k.eqn,
    Map.Link.src_mul,P.can.split]

theorem aligned_one (P : Adjustment W V) : P.Aligned 1 := by
  rw [Aligned,Map.Link.iso_one,Map.Link.src_one,P.can.unit]


theorem aligned_zero (P : Adjustment W V) : P.Aligned 0 := by
  have z {a : V.G.Arr} (t : a.tgt = 0) (x : V.G.El) : a x = 0 := by
    have h : a x ∈ (0 : V.G.Ob).full := by wt
    simpa using h
  refine Arr.ext (by wt) (by wt) (fun x => ?_)
  exact (z (by wt) x).trans (z (by wt) x).symm

end Adjustment
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
