module
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval

/-!
# The interval tensor arrow

Maps tensor products of cut-intervals to the interval of the product with
top edge the box and bottom edge the corner. All intervals (not necessarily
ordered). The map is surjective; it is bijective on a tensor-flat stage
(or for ordered intervals assuming injectivity on the upper box).

To state the laws we use a small general predicate `ToInterval`: a map to
an interval is given on representatives (a span). It is helpful e.g. for
easy coherence calculations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj Function

variable {C : Stage} {P X A : C.Obj} {D N : X.Cut}

/-- The map `f` to an interval acts on representatives: composing with `p` is
taking class along `i`. -/
structure ToInterval (i : P ⟶ₒ X) (p : P ⟶ₒ A) (f : A ⟶ₒ D.interval N) : Prop where
  range_le : i.range ≤ N
  w : f ∘ₒ p = D.cls N ∘ₒ i.restrict N range_le

namespace ToInterval

theorem cls (D N : X.Cut) : ToInterval N.incl (D.cls N) (D.interval N).id :=
  ⟨N.range_incl.le, rfl⟩

variable {i : P ⟶ₒ X} {p : P ⟶ₒ A} {f : A ⟶ₒ D.interval N}

theorem apply (h : ToInterval i p f) (x : P) :
    f (p x) = D.cls N ⟨i x, h.range_le (i.range_mem x)⟩ :=
  DFunLike.congr_fun h.w x

theorem unique (h : ToInterval i p f) {g : A ⟶ₒ D.interval N}
    (k : ToInterval i p g) (hp : Surjective p) : f = g :=
  (Hom.cancel_right hp).mp (h.w.trans k.w.symm)

theorem ker_comp (h : ToInterval i p f) :
    (f ∘ₒ p).ker = i.comap D := by
  ext x
  rw [Hom.mem_ker, Hom.comp_apply, h.apply, Cut.cls_eq_zero]; rfl

theorem injective (h : ToInterval i p f) (hp : Surjective p)
    (hle : i.comap D ≤ p.ker) : Injective f := by
  rw [← Hom.ker_eq_bot, ← le_bot_iff,
    ← Hom.map_comap_of_surjective hp f.ker, Hom.map_le, ← Hom.ker_comp, h.ker_comp]
  exact hle

theorem injective_of_injective (h : ToInterval i p f) (hp : Surjective p)
    (hi : Injective i) (hle : D ≤ i.map p.ker) : Injective f :=
  h.injective hp ((i.comap_mono hle).trans_eq (Hom.comap_map_of_injective hi _))

theorem map (h : ToInterval i p f) (U : P.Cut) :
    f.map (p.map U) = D.part N (i.map U) := by
  rw [← Hom.comp_map, h.w, Hom.comp_map, Cut.part]
  have e : i = N.incl ∘ₒ i.restrict N h.range_le := rfl
  conv => rhs; rw [e, Hom.comp_map, Hom.comap_map_of_injective N.incl_injective]

theorem pre_map (h : ToInterval i p f) (U : P.Cut) :
    D.pre N (f.map (p.map U)) = N ⊓ D ⊔ i.map U := by
  rw [h.map, Cut.pre_part,
    inf_eq_right.mpr ((i.map_le_range U).trans h.range_le)]

theorem surjective (h : ToInterval i p f) (hi : i.range = N) : Surjective f := by
  rw [← Hom.range_eq_top, ← top_le_iff]
  apply le_trans _ (f.map_le_range (p.map ⊤))
  rw [← D.pre_le_pre N, Cut.pre_top, h.pre_map, Hom.map_top, hi]
  exact le_sup_right

variable {P' X' A' : C.Obj} {D' N' : X'.Cut}

theorem of_sq {i' : P' ⟶ₒ X} {p' : P' ⟶ₒ A'} {a : A ⟶ₒ A'}
    {f' : A' ⟶ₒ D.interval N} (h : ToInterval i' p' f')
    {r : P ⟶ₒ P'} {i : P ⟶ₒ X}
    (hi : i' ∘ₒ r = i) (hp : Sq p p' r a) :
    ToInterval i p (f' ∘ₒ a) := by
  subst i
  refine ⟨?_, ?_⟩
  · rw [Hom.range_comp]
    exact (i'.map_le_range _).trans h.range_le
  · rw [Hom.assoc, ←hp.w, ←Hom.assoc, h.w]
    rfl

theorem intervalMap (h : ToInterval i p f)
    {a : X ⟶ₒ X'} (hd : a.map D ≤ D') (hn : a.map N ≤ N') :
    ToInterval (a ∘ₒ i) p (a.intervalMap D N D' N' hd hn ∘ₒ f) := by
  refine ⟨?_, ?_⟩
  · rw [Hom.range_comp]
    exact (a.map_mono h.range_le).trans hn
  · rw [Hom.assoc, h.w]
    rfl

theorem sq (h : ToInterval i p f)
    {i' : P' ⟶ₒ X'} {p' : P' ⟶ₒ A'} {f' : A' ⟶ₒ D'.interval N'}
    (h' : ToInterval i' p' f') (hp : Surjective p)
    {r : P ⟶ₒ P'} {a : A ⟶ₒ A'} {x : X ⟶ₒ X'}
    (hi : Sq i i' r x) (ha : Sq p p' r a)
    (hd : x.map D ≤ D') (hn : x.map N ≤ N') :
    Sq f f' a (x.intervalMap D N D' N' hd hn) :=
  ⟨(h'.of_sq hi.w ha).unique (h.intervalMap hd hn) hp⟩

/-- The class arrow always exists if the representative's projection
is onto and its kernel maps into the lower endpoint. -/
theorem exists_hom (hp : Surjective p)
    (hd : i.map p.ker ≤ D) (hn : i.range ≤ N) :
    ∃ f : A ⟶ₒ D.interval N, ToInterval i p f := by
  let e := p.quotIso hp rfl
  let g := D.cls N ∘ₒ i.restrict N hn
  have hg : p.ker ≤ g.ker := fun x hx =>
    Hom.mem_ker.mpr ((D.cls_eq_zero N _).mpr (hd (i.map_mem hx)))
  refine ⟨g.descend _ hg ∘ₒ e.symm.hom, hn, Hom.ext fun x => ?_⟩
  change (g.descend _ hg) (e.symm (e (p.ker.proj x))) = g x
  rw [Iso.symm_apply_apply, Hom.descend_proj]

end ToInterval

namespace ToInterval

open AddFun
variable {C' : Stage} {F : AddFun C C'} [F.LExact] [F.RExact]
variable {P' X' A' : C'.Obj} {D' N' : X'.Cut}
variable {l : F.Link P P'} {m : F.Link X X'} {n : F.Link A A'}
variable {i : P ⟶ₒ X} {p : P ⟶ₒ A} {f : A ⟶ₒ D.interval N}
variable {i' : P' ⟶ₒ X'} {p' : P' ⟶ₒ A'} {f' : A' ⟶ₒ D'.interval N'}

theorem relHom (h : ToInterval i p f) (h' : ToInterval i' p' f') (hp : Surjective p)
    (hi : l.relHom m i i') (ha : l.relHom n p p')
    (hd : m.relCut D D') (hn : m.relCut N N') :
    n.relHom (m.interval hd hn) f f' := by
  apply ha.cancel_right (ha.surjective hp)
  rw [h.w, h'.w]
  exact (Link.rel_cls hd hn).comp (hi.restrict hn h.range_le)

end ToInterval

namespace Obj.Cut

theorem cls_ker_eq (D N : X.Cut) : (D.cls N).ker = N.incl.comap D := by
  ext x
  exact D.cls_eq_zero N x

end Obj.Cut

/-! ## Tensor product of intervals -/

variable [C.Tensor] {Y Q B : C.Obj}
variable (D N) (E M : Y.Cut) {s t : (X ⊗ₒ Y).Cut}
variable (hs : s = D ⊗ₛ M ⊔ N ⊗ₛ E) (ht : t = N ⊗ₛ M)

namespace Obj.Cut

theorem cls_tens_surjective : Surjective (D.cls N ⊗ₕ E.cls M) :=
  Hom.tens_surjective (D.cls_surjective N) (E.cls_surjective M)

theorem map_ker_cls_tens :
    (N.incl ⊗ₕ M.incl).map (D.cls N ⊗ₕ E.cls M).ker =
      (N ⊓ D) ⊗ₛ M ⊔ N ⊗ₛ (M ⊓ E) := by
  rw [Hom.ker_tens_of_surjective (D.cls_surjective N) (E.cls_surjective M)]
  simp [cross, cls_ker_eq, Hom.map_sup, Hom.map_comap]

include hs ht in
theorem exists_intervalTens :
    ∃ f : D.interval N ⊗ₒ E.interval M ⟶ₒ s.interval t,
      ToInterval (N.incl ⊗ₕ M.incl) (D.cls N ⊗ₕ E.cls M) f := by
  apply ToInterval.exists_hom (cls_tens_surjective D N E M) _ ht.ge
  rw [map_ker_cls_tens, hs]
  exact sup_le_sup (tens_mono inf_le_right le_rfl) (tens_mono le_rfl inf_le_right)

/-- The canonical surjection from the tensor of intervals to
the interval between the corner and the box. -/
def intervalTens : D.interval N ⊗ₒ E.interval M ⟶ₒ s.interval t :=
  (exists_intervalTens D N E M hs ht).choose

end Obj.Cut

theorem ToInterval.intervalTens :
    ToInterval (N.incl ⊗ₕ M.incl) (D.cls N ⊗ₕ E.cls M) (D.intervalTens N E M hs ht) :=
  (Cut.exists_intervalTens D N E M hs ht).choose_spec

namespace Obj.Cut

@[simp] theorem intervalTens_comp_cls :
    D.intervalTens N E M hs ht ∘ₒ (D.cls N ⊗ₕ E.cls M) =
      s.cls t ∘ₒ (N.incl ⊗ₕ M.incl).restrict t ht.ge :=
  (ToInterval.intervalTens D N E M hs ht).w

@[simp] theorem intervalTens_apply (x) :
    D.intervalTens N E M hs ht ((D.cls N ⊗ₕ E.cls M) x) =
      s.cls t ⟨(N.incl ⊗ₕ M.incl) x, ht.ge ((N.incl ⊗ₕ M.incl).range_mem x)⟩ :=
  (ToInterval.intervalTens D N E M hs ht).apply x

theorem intervalTens_surjective : Surjective (D.intervalTens N E M hs ht) :=
  (ToInterval.intervalTens D N E M hs ht).surjective ht.symm

theorem intervalTens_injective_of_injective (hd : D ≤ N) (he : E ≤ M)
    (h : Injective (N.incl ⊗ₕ M.incl)) :
    Injective (D.intervalTens N E M hs ht) := by
  apply (ToInterval.intervalTens D N E M hs ht).injective_of_injective (cls_tens_surjective D N E M) h
  rw [map_ker_cls_tens, inf_eq_right.mpr hd, inf_eq_right.mpr he, hs]

theorem intervalTens_injective [C.TensorFlat] :
    Injective (D.intervalTens N E M hs ht) := by
  apply (ToInterval.intervalTens D N E M hs ht).injective (cls_tens_surjective D N E M)
  rw [Hom.ker_tens, cls_ker_eq, cls_ker_eq, ←Hom.comap_cross]
  apply Hom.comap_mono
  rw [hs]
  exact sup_le (tens_le_cross_left ..) (tens_le_cross_right ..)

/-- Canonical iso from the tensor of intervals to
the interval between the corner and the box. -/
def intervalTensIso [C.TensorFlat] :
    D.interval N ⊗ₒ E.interval M ≅ₒ s.interval t :=
  ⟨D.intervalTens N E M hs ht, intervalTens_injective D N E M hs ht, intervalTens_surjective D N E M hs ht⟩

theorem intervalTensIso_hom [C.TensorFlat] :
    (D.intervalTensIso N E M hs ht).hom = D.intervalTens N E M hs ht := rfl

@[simp] theorem intervalTensIso_apply [C.TensorFlat] (x) :
    D.intervalTensIso N E M hs ht ((D.cls N ⊗ₕ E.cls M) x) =
      s.cls t ⟨(N.incl ⊗ₕ M.incl) x, ht.ge ((N.incl ⊗ₕ M.incl).range_mem x)⟩ :=
  intervalTens_apply D N E M hs ht x

end Obj.Cut

section
variable {D N E M}

/-- The key rule for the coherence of iterated tensor products. -/
theorem ToInterval.tens
    {i : P ⟶ₒ X} {p : P ⟶ₒ A} {f : A ⟶ₒ D.interval N}
    {j : Q ⟶ₒ Y} {q : Q ⟶ₒ B} {g : B ⟶ₒ E.interval M}
    (h : ToInterval i p f) (k : ToInterval j q g)
    (hs : s = D ⊗ₛ M ⊔ N ⊗ₛ E) (ht : t = N ⊗ₛ M) :
    ToInterval (i ⊗ₕ j) (p ⊗ₕ q) (D.intervalTens N E M hs ht ∘ₒ (f ⊗ₕ g)) :=
  (ToInterval.intervalTens D N E M hs ht).of_sq
    (by rw [Hom.tens_comp_tens]; rfl)
    ((show Sq p (D.cls N) _ f from ⟨h.w.symm⟩).tens
      (show Sq q (E.cls M) _ g from ⟨k.w.symm⟩))

end

namespace Obj.Cut
variable (u : (D.interval N).Cut) (v : (E.interval M).Cut)

/-- Maps boxes to the boxes on the slice. -/
theorem intervalTens_map_tens :
    (D.intervalTens N E M hs ht).map (u ⊗ₛ v) =
      s.part t (D.pre N u ⊗ₛ E.pre M v) := by
  have h := (ToInterval.intervalTens D N E M hs ht).map
    ((D.cls N).comap u ⊗ₛ (E.cls M).comap v)
  rw [Hom.map_tens, Hom.map_tens, Hom.map_comap_of_surjective (D.cls_surjective N),
    Hom.map_comap_of_surjective (E.cls_surjective M)] at h
  exact h

theorem pre_intervalTens_map_tens :
    s.pre t ((D.intervalTens N E M hs ht).map (u ⊗ₛ v)) =
      t ⊓ s ⊔ D.pre N u ⊗ₛ E.pre M v := by
  have h : D.pre N u ⊗ₛ E.pre M v ≤ t :=
    (tens_mono (D.pre_le ..) (E.pre_le ..)).trans ht.ge
  rw [intervalTens_map_tens, pre_part, inf_eq_right.mpr h]

theorem pre_intervalTens_map_cross :
    s.pre t ((D.intervalTens N E M hs ht).map (u.cross v)) =
      t ⊓ s ⊔ (D.pre N u ⊗ₛ M ⊔ N ⊗ₛ E.pre M v) := by
  rw [cross, Hom.map_sup, pre_sup, pre_intervalTens_map_tens,
    pre_intervalTens_map_tens, pre_top, pre_top, sup_sup_sup_comm, sup_idem]

/-- Taking the part of a box. -/
theorem intervalTens_map_part_tens [C.TensorFlat] (U : X.Cut) (V : Y.Cut) :
    (D.intervalTens N E M hs ht).map (D.part N U ⊗ₛ E.part M V) =
      s.part t (U ⊗ₛ V) := by
  apply pre_injective s t
  rw [part, part, ←Hom.map_tens,
    (ToInterval.intervalTens D N E M hs ht).pre_map,
    Hom.map_tens, Hom.map_comap, Hom.map_comap, range_incl, range_incl, pre_part,
    tens_inf_inf, ←ht]

/-- Taking the part of a cross. -/
theorem intervalTens_map_part_cross [C.TensorFlat] (U : X.Cut) (V : Y.Cut) :
    (D.intervalTens N E M hs ht).map ((D.part N U).cross (E.part M V)) =
      s.part t (U.cross V) := by
  apply pre_injective s t
  rw [part, part, ←Hom.map_cross_of_surjective (D.cls_surjective N) (E.cls_surjective M),
    (ToInterval.intervalTens D N E M hs ht).pre_map,
    ←Hom.comap_cross, Hom.map_comap, pre_part]
  change _ ⊔ (N ⊗ₛ M ⊓ _) = _
  rw [←ht]

/-- Naturality. -/
theorem intervalTens_sq
    {X' Y' : C.Obj} {D' N' : X'.Cut} {E' M' : Y'.Cut} {s' t' : (X' ⊗ₒ Y').Cut}
    (hs' : s' = D' ⊗ₛ M' ⊔ N' ⊗ₛ E') (ht' : t' = N' ⊗ₛ M')
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hd : f.map D ≤ D') (hn : f.map N ≤ N') (he : g.map E ≤ E') (hm : g.map M ≤ M') :
    Sq (D.intervalTens N E M hs ht) (D'.intervalTens N' E' M' hs' ht')
      (f.intervalMap _ _ _ _ hd hn ⊗ₕ g.intervalMap _ _ _ _ he hm)
      ((f ⊗ₕ g).intervalMap s t s' t'
        (by rw [hs, hs', Hom.map_sup, Hom.map_tens, Hom.map_tens]; gcongr)
        (by rw [ht, ht', Hom.map_tens]; exact tens_mono hn hm)) := by
  apply (ToInterval.intervalTens D N E M hs ht).sq
    (r := f.subMap _ _ hn ⊗ₕ g.subMap _ _ hm)
    (ToInterval.intervalTens D' N' E' M' hs' ht') (cls_tens_surjective D N E M)
  · exact Sq.tens ⟨rfl⟩ ⟨rfl⟩
  · exact Sq.tens ⟨rfl⟩ ⟨rfl⟩

end Obj.Cut

namespace AddFun.Link

variable {C' : Stage} [C'.Tensor] {F : AddFun C C'} [F.Monoidal] [F.LExact] [F.RExact]
variable {X' Y' : C'.Obj} {D' N' : X'.Cut} {E' M' : Y'.Cut} {s' t' : (X' ⊗ₒ Y').Cut}
variable {D N E M}
variable {l : F.Link X X'} {k : F.Link Y Y'}
variable (hd : l.relCut D D') (hn : l.relCut N N') (he : k.relCut E E') (hm : k.relCut M M')
variable (hr : (l.tens k).relCut s s') (hu : (l.tens k).relCut t t')

@[xfer] theorem rel_intervalTens :
    ((l.interval hd hn).tens (k.interval he hm)).relHom
      ((l.tens k).interval hr hu) (D.intervalTens N E M hs ht)
      (D'.intervalTens N' E' M'
        (hr.congr_eq ((hd.tens hm).sup (hn.tens he)) hs)
        (hu.congr_eq (hn.tens hm) ht)) :=
  (ToInterval.intervalTens D N E M hs ht).relHom
    (ToInterval.intervalTens D' N' E' M' _ _) (Cut.cls_tens_surjective D N E M)
    ((l.rel_incl hn).tens (k.rel_incl hm))
    ((rel_cls hd hn).tens (rel_cls he hm))
    hr hu

@[xfer] theorem rel_intervalTensIso [C.TensorFlat] [C'.TensorFlat] :
    ((l.interval hd hn).tens (k.interval he hm)).relIso
      ((l.tens k).interval hr hu) (D.intervalTensIso N E M hs ht)
      (D'.intervalTensIso N' E' M'
        (hr.congr_eq ((hd.tens hm).sup (hn.tens he)) hs)
        (hu.congr_eq (hn.tens hm) ht)) :=
  rel_intervalTens hs ht hd hn he hm hr hu

end AddFun.Link

end OAI.NumberTheory.ShaFiniteness.Stage
