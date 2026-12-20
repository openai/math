module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Exactness criteria and canonical PP structure

* `F.midExact_of_kernel`: preserves some kernels (as exact pairs),
  preserves epis.
* `F.midExact_of_exactOn`: preserves short exact, source abelian and
  domain closed under subobjects and quotients.
* `F.canonicalPP` from preservation of exact pairs for regular source
  with domain closed under subobjects.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr

variable {C D : Sheet} (F : C.Map D)

theorem midExact_of_kernel
    (epi : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → f.Epi → (F.arr f).Epi)
    (kernel : ∀ g : C.Arr, F.Dom g.src → F.Dom g.tgt →
      ∃ i : C.Arr, F.Dom i.src ∧ i.Mono ∧ Exact i g ∧ Exact (F.arr i) (F.arr g)) :
    F.MidExact where
  mid {f g} h d e k := by
    obtain ⟨i, s, m, p, q⟩ := kernel g (h.mid ▸ e) k
    have t := p.mid.trans h.mid.symm
    have u : f.im = i.im := h.eq.trans p.eq.symm
    have z := epi (f.into i) (by wt) (by wt) (epi_into m t.symm u)
    rwₒ [← comp_into m t.symm u.le, arr_comp]
    exact q.pre z (by wt)

theorem epi_arr_of_exactOn [C.Reg] [F.ClosedSub] [F.ExactOn] {f : C.Arr}
    (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Epi := by
  have p : ShortExact (f.src.incl f.ker) f :=
    ⟨⟨by wt, im_incl (by wt)⟩, by wt, h⟩
  exact (F.shortExact_arr p (by wt) (by wt) e).epi

theorem mono_arr_of_exactOn [C.Coker] [F.ClosedQuot] [F.ExactOn] {f : C.Arr}
    (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Mono := by
  have p : ShortExact f (f.tgt.proj f.im) :=
    ⟨⟨by wt, (ker_proj (by wt)).symm⟩, h, by wt⟩
  exact (F.shortExact_arr p d e (by wt)).mono

theorem midExact_of_exactOn [C.Ab] [F.ClosedSub] [F.ClosedQuot] [F.ExactOn] :
    F.MidExact := by
  apply F.midExact_of_kernel (fun _ d e h => F.epi_arr_of_exactOn h d e)
  intro g d e
  let p := g.src.proj g.ker
  have r : g.ker = p.ker := (ker_proj (by wt)).symm
  have q := F.shortExact_arr (g.src.shortExact g.ker) (by wt) (by wt) (by wt)
  unfold p at r
  have m := F.mono_arr_of_exactOn (mono_outOf (by wt) (by wt) r) (by wt) (by wt)
  have k := q.toExact.post m (by wt)
  rwₒ [← arr_comp, outOf_comp (by wt) (by wt) r.ge] at k
  exact ⟨_, by wt, by wt, ⟨by wt, im_incl (by wt)⟩, k⟩

/-! ## Recovering PP -/

private theorem comap_im_formula {f g : C.Arr} (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  apply Cut.ext
  intro x
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, e⟩ := mem_im.mp h
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨by simp, ?_⟩, by simp [id_apply hx]⟩
    simp [t, e]
  · rintro ⟨z, hz, rfl⟩
    have k := (mem_ker.mp hz).2
    rw [copair_apply t] at k
    refine ⟨fst_mem .., ?_⟩
    rw [eq_neg_of_add_eq_zero_left k]
    exact Cut.neg_mem _ (g.apply_mem_im _)

variable [C.Reg]

namespace Canonical

def act (X : C.Ob) (U : C.Cut) : D.Cut := (F.arr (X.incl U)).im

variable [F.MidExact] [F.ClosedSub]
variable {X : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem image (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) :
    act F X f.im = (F.arr f).im := by
  have h : f.im = (X.incl f.im).im := (im_incl (by wt)).symm
  have k := F.epi_arr (epi_into (by wt) (by wt) h) (by wt) (by wt)
  rwₒ [act, ← k.im_comp, ← F.arr_comp, comp_into (by wt) (by wt) h.le]

theorem kernel (d : F.Dom f.src) (e : F.Dom f.tgt) (t : f.src = X) :
    act F X f.ker = (F.arr f).ker := by
  subst X
  have p : Exact (f.src.incl f.ker) f := ⟨by wt, im_incl (by wt)⟩
  exact (F.exact_arr p (by wt) (by wt) e).eq

theorem map (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) (U : C.Cut) :
    act F X (f.map U) = (F.arr f).map (act F f.src U) := by
  rwₒ [← im_comp_incl (X := f.src), image, arr_comp, im_comp, act]

theorem comap_im (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (t : g.tgt = f.tgt) :
    act F f.src (f.comap g.im) = (F.arr f).comap (F.arr g).im := by
  rwₒ [comap_im_formula, map, kernel, ← copair_addator, ker_comp, ← fst_addator,
    map_comp, Epi.map_comap, comap_im_formula, src_arr, src_arr]

theorem inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊓ V) = act F X U ⊓ act F X V := by
  rwₒ [← im_incl u, ← im_incl v, ← map_comap, map, comap_im, map_comap, image, image]

theorem sup (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊔ V) = act F X U ⊔ act F X V := by
  rwₒ [← im_incl u, ← im_incl v, ← im_copair, image, ← copair_addator,
    Epi.im_comp, im_copair, image, image]

def data : F.PPData where
  cut := act F
  bot {X} _ := by rwₒ [← im_zero X X, image, arr_zero, im_zero]
  full {X} _ := by rwₒ [← im_id X, image, arr_id, im_id]
  inf := inf F
  sup := sup F
  map d e _ := map F d e rfl _
  comap _ _ u := by rwₒ [← im_incl u, comap_im, image]

end Canonical

@[instance_reducible]
def canonicalPP [F.MidExact] [F.ClosedSub] : F.PP :=
  (Canonical.data F).pp

theorem cut_eq_im [F.PP] {X : C.Ob} {U} (d : F.Dom X) (e : F.Dom (X.sub U))
    (u : U ≤ X.full) :
    F.cut U = (F.arr (X.incl U)).im := by rwₒ [← cut_im, im_incl]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
