module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Local
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Selector.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Perfect tuple interpolation by sharp length count

If each label has a detecting set at its cost, all length
inequalities are forced equalities. Thus every detecting set
of exact size yields unique interpolation of element values.
Such interpolation extends to endomorphism values.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {I J Λ : Type} {D : Sheet} {W : D.Ob}


private lemma arr_of_preimage [D.Reg] (f g : D.Arr) (ht : g.tgt = f.tgt)
    (b : D.El → D.El) (U : D.Cut) (hu : U ≤ f.src.full)
    (hker : U ⊓ f.ker = ⊥) (hb : ∀ x, b x ∈ U) (he : ∀ x, f (b x) = g x) :
    ∃ a : D.Arr, (a :ₒ g.src ⟶ f.src) ∧ ∀ x, a x = b x := by
  have inj (x) (hx : x ∈ U) (e : f x = 0) : x = 0 := by
    have : x ∈ U ⊓ f.ker := ⟨hx, Arr.mem_ker.mpr ⟨hu hx,e⟩⟩
    rwa [hker] at this
  let j := f.src.incl U
  have jm : j.Mono := Ob.mono_incl _ _
  have mem (z) : j z ∈ U := Ob.incl_apply_mem _ _ _
  have hm : (f ⊚ j).Mono := by
    refine bot_unique fun z hz => ?_
    have hp := Arr.mem_ker.mp hz
    have : z ∈ j.ker := Arr.mem_ker.mpr ⟨hp.1, inj _ (mem z) hp.2⟩
    erw [show j.ker = ⊥ from jm] at this
    exact this
  have hi : g.im ≤ (f ⊚ j).im := by
    rw [Arr.im_comp, show j.im = U from Ob.im_incl hu]
    intro y hy
    obtain ⟨x,_,rfl⟩ := Arr.mem_im.mp hy
    exact Arr.mem_map.mpr ⟨_,hb x,he x⟩
  refine ⟨j ⊚ g.into (f ⊚ j), ⟨Arr.src_into .., Ob.tgt_incl ..⟩, fun x => ?_⟩
  refine sub_eq_zero.mp (inj _ (Cut.sub_mem _ (mem _) (hb _)) ?_)
  rw [map_sub, he, sub_eq_zero]
  exact Arr.apply_into_apply hm ht hi x

variable {sel : Selector W.End Λ} {K : Finset I → D.Cut}
variable {t : Λ} {f g : I → D.El} {S T : Finset I}

lemma res_le (a : S ⊆ T) :
    (W.colsRes a).map (piece sel K t T) ≤ (sel.cols S).cut {t} := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Arr.mem_map.mp hy
  obtain ⟨f,hf,rfl⟩ := piece_unpack hx
  rw [res_pack]
  exact pack_fixed hf.fixed

variable [D.Length]

lemma target_len (sel : Selector W.End Λ) (t) (S : Finset I) :
    len ((sel.cols S).cut {t}) = S.card * len (sel.cut {t}) := by
  rw [sel.cut_cols S, Stack.len_box _ (fun i => sel.cut_le_full _)]
  simp

variable [Fintype Λ]

structure Perfect (sel : Selector W.End Λ) (K : Finset I → D.Cut)
    (Big : Finset I → Prop) (cost : Λ → ℤ) : Prop extends Coherent sel K Big cost where
  bound (t : Λ) : ∃ S, Separates sel K t S ∧ S.card = cost t

namespace Perfect
variable [D.Ranked]
variable {Big : Finset I → Prop} {cost : Λ → ℤ} (h : Perfect sel K Big cost)
include h

lemma len_piece (hS : Big S) (t) :
    len (piece sel K t S) = cost t * len (sel.cut {t}) := by
  refine (Finset.sum_eq_sum_iff_of_le ?_).mp (h.sum_len hS) t (Finset.mem_univ t)
  intro i _
  obtain ⟨R,sep,c⟩ := h.bound i
  obtain ⟨U,a,hU⟩ := h.cofinal (S ∪ R)
  have b : R ⊆ U := Finset.subset_union_right.trans a
  rw [← h.same_len i hS hU (Finset.subset_union_left.trans a),
    ← (h.finSep sep hU b).len b, ← c, Int.cast_natCast, ← target_len]
  exact len_mono (res_le b)

lemma fill (hs : Separates sel K t S) (hc : S.card = cost t)
    (f : I → D.El) (hf : ∀ i, f i ∈ sel.cut {t}) :
    ∃ g, Tuple sel K t g ∧ ∀ i ∈ S, g i = f i := by
  obtain ⟨U,a,hU⟩ := h.cofinal S
  have onto : (W.colsRes a).map (piece sel K t U) = (sel.cols S).cut {t} := by
    refine len_eq (res_le a) ?_
    rw [(h.finSep hs hU a).len a, h.len_piece hU, target_len, ← hc, Int.cast_natCast]
  have : pack W S f ∈ (W.colsRes a).map (piece sel K t U) := onto.symm ▸ pack_fixed hf
  obtain ⟨x,hx,he⟩ := Arr.mem_map.mp this
  obtain ⟨g,hg,rfl⟩ := piece_unpack hx
  rw [res_pack] at he
  obtain ⟨k,hk,hke⟩ := h.lift_tuple hU hg
  exact ⟨k,hk,fun i hi => (hke i (a hi)).trans
    (pack_ext hg.full (fun j => sel.cut_le_full _ (hf j)) he i hi)⟩

lemma op_fill [D.Reg] (hs : Separates sel K t S) (hc : S.card = cost t)
    (x : I → W.End) (hx : ∀ i, sel {t} * x i = x i) :
    ∃ y, OpTuple sel K t y ∧ ∀ i ∈ S, y i = x i := by
  have fixed (z) (i) : (x i).arr z ∈ sel.cut {t} := by
    rw [sel.mem_cut]
    change (sel {t} * x i).arr z = _
    rw [hx]
  choose g hg he using fun z => h.fill hs hc _ (fixed z)
  suffices ex : ∀ i, ∃ p : W.End, ∀ z, p.arr z = g z i by
    choose p hp using ex
    refine ⟨p, fun z => ?_, fun i hi => end_ext fun z => (hp i z).trans (he z i hi)⟩
    simpa only [hp] using hg z
  intro i
  obtain ⟨U,a,hU⟩ := h.cofinal (insert i S)
  have b := (Finset.subset_insert _ _).trans a
  let p := (W.colsStack S).lift W fun j => (x j).arr
  have ep (z) : W.colsRes b (pack W U (g z)) = p z := by
    rw [res_pack, pack_congr (he z)]
    exact ((W.colsStack S).lift_apply (fun j => (x j).on) z).symm
  obtain ⟨m,hm,em⟩ := arr_of_preimage (W.colsRes b) p (Stack.tgt_lift ..)
    (fun z => pack W U (g z)) _ (piece_le sel K t U)
    ((h.finSep hs hU b).ker b) (fun z => (hg z U).piece_mem) ep
  let j : U := ⟨i,a (Finset.mem_insert_self ..)⟩
  let q := (W.colsStack U).pr j
  refine ⟨⟨q ⊚ m, hm.src.trans (Stack.src_lift ..), Stack.tgt_pr ..⟩, fun z => ?_⟩
  change q (m z) = _
  rw [em]
  exact pack_pr (hg z).full j

end Perfect
end OAI.NumberTheory.BSD.RADCOM.C11.XY
