module

public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-! # Pencil exactness at the limit -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Coh Ultra Filter

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
  [Small.{1} ι] [UPTheory] {T : Tower} [T.BasicLaws]
  {L : Ultra U W V} {F : ∀ i, Pen T (W i).C} {G : Pen T V.C}
  {b : HMat ℕ → L.BLink} {S : Finset ℕ} {D : Set (HMat ℕ)}

theorem BPass.act (p : BPass L F G G.dom b) (w : Widths G.supp G.dom)
    (h : EvAct U F G.dom) : G.Act where
  toWidths := w
  map_one hu := by
    rw [p.tgt hu]
    apply (p.arr hu hu (by rw [sub_self]; exact T.one_mem)).eq_of (.id _)
    filter_upwards [h.map_one hu, p.src hu] with i hi e
    rw [hi, e]
  map_add hu hv hs ht :=
    (p.arr hu hv (add_mem hs ht)).eq_of
      ((p.arr hu hv hs).add (p.arr hu hv ht)) (h.map_add hu hv hs ht)
  map_comp hu hv hw hs ht := by
    have hts := T.mul_mem ht hs
    rw [sub_add_sub_cancel] at hts
    exact ((p.arr hv hw ht).comp (p.arr hu hv hs)).eq_of
      (p.arr hu hw hts) (h.map_comp hu hv hw hs ht)

variable [L.BundleLaws] [∀ i, (W i).Strict] [V.Strict]

theorem BPass.ex (p : BPass L F G G.dom b)
    (h : EvEx U F G.supp G.dom) : G.Ex := by
  have ex {u d : HMat ℕ} {s t} (hu : u ∈ G.dom) (hd : d.On G.supp) (st : d.Step)
      (pen : T.Pencil d s t) : G.ExAt u d s t := by
    have hv := h.domain.add_step hu hd st
    have hw := h.domain.add_step hv hd st
    have hs (w : HMat ℕ) : s ∈ T.H (w + d - w) := by simpa using pen.left
    have ht (w : HMat ℕ) : t ∈ T.H (w + d - w) := by simpa using pen.right
    exact ((p.arr hu hv (hs _)).pair (p.arr hu hv (ht _))).short
      ((p.arr hv hw (ht _)).neg.copair (p.arr hv hw (hs _)))
      (h.exAt hu hd st pen)
  exact { h.domain, p.act h.domain.toWidths h.toEvAct with
    lexAt hu hd st pen := ⟨(ex hu hd st pen).mono,(ex hu hd st pen).toExact⟩
    epi hu hd st pen := (ex hu hd st pen).epi }

theorem BSource.ex (p : BSource L F D b)
    (h : EvEx U F S D) : (blim L F S D b).Ex :=
  BPass.ex (p.bPass S) h

end OAI.NumberTheory.BSD.RADCOM.Pen
