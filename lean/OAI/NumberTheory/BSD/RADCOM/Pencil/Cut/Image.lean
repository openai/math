module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Presenting a quotient on a pencil grid

If a quotient by a stable cut is realized by an epi, the cut is flat
iff the target is raw-exact (source raw-exact, same grid).

Also here: comap of a flat cut along an idempotent preserving it.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

set_option maxHeartbeats 60000

variable {T : Tower} {C : Sheet} {F G H : Pen T C}
variable {X Y : HMat ℕ → C.Cut} {a b : HMat ℕ → C.Arr}

/-- The arrow family a on F.dom presents G as the quotient of F by X.
Typically applied with F.dom ⊆ G.dom. -/
structure Presents (F : Pen T C) (X : HMat ℕ → C.Cut) (G : Pen T C)
    (a : HMat ℕ → C.Arr) : Prop extends F.HomOn G a F.dom where
  epi {u} : u ∈ F.dom → (a u).Epi
  ker {u} : u ∈ F.dom → (a u).ker = X u

lemma Stable.presents [C.Coker] (h : F.Stable X) :
    F.Presents X (F.quot X) (F.proj X) where
  toHomOn := h.proj
  epi _ := epi_proj ..
  ker := fun hu => h.ker_proj hu

namespace Presents

lemma stable (h : F.Presents X G a) : F.Stable X :=
  h.toHomOn.stable_ker.congr fun _ hu => h.ker hu

lemma compare (ha : F.Presents X G a) (hb : F.Presents X H b) :
    ∃ f, G.IsoOn H f F.dom ∧ ∀ u ∈ F.dom, f u ⊚ a u = b u := by
  have hp {u} (hu : u ∈ F.dom) : (b u).outOf (a u) ⊚ a u = b u :=
    Arr.outOf_comp (ha.epi hu) ((hb.on hu).src.trans (ha.on hu).src.symm)
      (by rw [ha.ker hu, hb.ker hu])
  refine ⟨fun u => (b u).outOf (a u), ⟨⟨?_, ?_⟩, ?_⟩, fun _ hu => hp hu⟩
  · intro u hu
    have := ha.on hu
    have := hb.on hu
    wt
  · intro u v s hu hv hs
    have := ha.on hu
    apply (ha.epi hu).cancel (by wt) (by wt)
    rw [Arr.comp_assoc, Arr.comp_assoc, hp hu, ha.natural hu hv hs, ← Arr.comp_assoc,
      hp hv, hb.natural hu hv hs]
  · intro u hu
    exact Arr.iso_outOf (hb.epi hu) (ha.epi hu) ((hb.on hu).src.trans (ha.on hu).src.symm)
      ((hb.ker hu).trans (ha.ker hu).symm)

lemma iso_quot [C.Coker] (ha : F.Presents X G a) :
    ∃ f, (F.quot X).IsoOn G f F.dom :=
  (ha.stable.presents.compare ha).imp fun _ => And.left

lemma congr_cut (h : F.Presents X G a) (he : F.dom.EqOn X Y) : F.Presents Y G a :=
  ⟨h.toHomOn, fun hu => h.epi hu, fun hu => (h.ker hu).trans (he hu)⟩

lemma pushT {D : Sheet} (L : C.Map D) [L.Total] [L.PP] (h : F.Presents X G a) :
    (F.push L).Presents (fun u => L.cut (X u)) (G.push L) (fun u => L.arr (a u)) where
  toHomOn := h.toHomOn.pushT L
  epi hu := L.epi_arr (h.epi hu) (by wt) (by wt)
  ker hu := by rwₒ [← L.cut_ker, h.ker hu]

end Presents

section
variable [T.Laws] [Laws] [C.Reg]

lemma RawLex.mono_col {u d : HMat ℕ} {s t : T.A} (hf : F.RawLex)
    (hu : u ∈ F.dom) (hv : u+d ∈ F.dom) (hd : d.Step) (hp : T.Pencil d s t) :
    (F.col u d s t).Mono := by
  rw [← hf.fills.toEqOn.col hu hv hp]
  exact (hf.fills.toLex.lexAt (hf.width hu) (hf.on_step hu hv) hd hp).mono

lemma Presents.flatCut (ha : F.Presents X G a) (hf : F.RawEx) (hg : G.RawLex)
    (hs : F.dom ⊆ G.dom) : F.FlatCut X :=
  FlatCut.congr {
    toStable := ha.toHomOn.stable_ker
    detect hu hv hd hp := ha.toHomOn.detect_ker hu hv hp (hg.mono_col (hs hu) (hs hv) hd hp)
    generate hu hv hw hd hp := ha.toHomOn.generate_ker_of_lexAt hu hv hw hp
      (hf.exAt hu hv hw (hf.on_step hu hv) hd hp) (ha.epi hu) (ha.epi hv)
      (hg.lexAt (hs hu) (hs hv) (hs hw) (hg.on_step (hs hu) (hs hv)) hd hp)
  } (fun _ hu => ha.ker hu)
end

lemma Presents.rawEx [T.BasicLaws] (ha : F.Presents X G a) (hf : F.RawEx) (hx : F.FlatCut X)
    (hs : F.supp = G.supp) (hd : F.dom = G.dom) : G.RawEx := by
  have hg : Grid G.supp G.dom := by rw [← hs, ← hd]; exact hf.toGrid
  have act := (ha.toHomOn.mono hd.ge).act_of_epi (fun _ hu => ha.epi (hd.ge hu))
    hg.toWidths hd.ge hf.toAct
  refine { hg, act with exists_ex := ?_ }
  intro i hi
  rw [← hs] at hi
  obtain ⟨q, s, t, hq, hp, he⟩ := hf.exists_ex hi
  refine ⟨q, s, t, hq, hp, fun u hu' => ?_⟩
  have hu := hd.ge hu'
  have hv := hf.step hu hi hq.le
  have hw := hf.step hv hi hq.le
  have hk : F.FlatCut (fun v => (a v).ker) := hx.congr fun _ hv => (ha.ker hv).symm
  have step := (HMat.Step.axis i).rat_smul hq.le
  have hl := ha.toHomOn.lexAt_of_ker hu hv hw hp (he u hu).lexAt (ha.epi hu) (ha.epi hv)
    (hk.detect hu hv step hp) (hk.generate hu hv hw step hp)
  exact { hl.exact with mono := hl.mono, epi := ha.toHomOn.epi_row hv hw hp (ha.epi hw) (he u hu).epi }

lemma RawEx.quot [C.Coker] [T.BasicLaws] (h : F.RawEx) (hx : F.FlatCut X) :
    (F.quot X).RawEx :=
  hx.toStable.presents.rawEx h hx rfl rfl

/-- In a raw-exact module, a flat cut preserved by an idempotent has flat
preimage under that idempotent. -/
lemma FlatCut.comap_idem [T.Laws] [Laws] [C.Reg] (hx : F.FlatCut X) (hf : F.RawEx)
    (ha : F.HomOn F a F.dom)
    (hi : ∀ u ∈ F.dom, a u ⊚ a u = a u)
    (hs : ∀ u ∈ F.dom, (a u).map (X u) ≤ X u) :
    F.FlatCut (fun u => (a u).comap (X u)) := by
  refine ⟨hx.toLexCut.comap subset_rfl ha, ?_⟩
  have hr : F.HomOn F (fun u => (a u).rest) F.dom := by
    refine ⟨fun hu => (ha.on hu).rest, ?_⟩
    intro u v s hu hv hm
    have := ha.on hu
    have := ha.on hv
    have r (b : C.Arr) : b.rest = b.src.id + -b := rfl
    rwₒ [r, r, Arr.comp_add, Arr.add_comp, Arr.comp_neg, Arr.neg_comp,
      Arr.comp_id, Arr.id_comp, ha.natural hu hv hm]
  let Y := (fun u => (a u).rest.map (F.full u)) ⊔ X
  have he {u} (hu : u ∈ F.dom) : Y u = (a u).comap (X u) := by
    have hp : (a u).Proj (F.obj u) := ⟨ha.on hu, hi u hu⟩
    have h := (a u).comap_map (X u)
    rw [hp.map_eq_inf (hs u hu), Arr.comap_inf, Arr.comap_im,
      inf_eq_left.mpr (Arr.comap_le_full ..), hp.src, inf_eq_left.mpr (hx.le hu)] at h
    unfold Y full
    rwₒ [Pi.sup_apply, Arr.map_full, hp.im_rest, h]
  intro u d s t hu hv hw hd hp
  have hg := generate_full_iff.mpr (hf.exAt hu hv hw (hf.on_step hu hv) hd hp).epi
  have hg' : F.Generate Y (u+d) (u+d+d) s t :=
    (hg.map hr hv hw (by simpa using hp.left) (by simpa using hp.right)).sup
      (hx.generate hu hv hw hd hp)
  simp only [Generate]
  rwa [← he hv, ← he hw]

end OAI.NumberTheory.BSD.RADCOM.Pen
