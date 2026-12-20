module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskerCoherence
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Pure ranks, rectangle action and interchange
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr

namespace Whiskering.Lift
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (l : t.Lift w)
variable {X Y Z : C.Ob} {U V W : C.Cut} {f g : C.Arr}

def box (X Y) (U V) := (l.R Y).cut U ⊓ (l.L X).cut V

theorem box_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    l.box X Y U V = t.rect X Y U V := by
  rw [box, l.cutR _ hu, l.cutL _ hv]; rfl

theorem box_full_left (X) (hv : V ≤ Y.full) :
    l.box X Y X.full V = (l.L X).cut V := by
  rw [box, l.fullR, inf_eq_right.mpr (l.leL X hv)]

theorem box_full_right (hu : U ≤ X.full) (Y) :
    l.box X Y U Y.full = (l.R Y).cut U := by
  rw [box, l.fullL, inf_eq_left.mpr (l.leR Y hu)]

theorem box_le (hu : U ≤ X.full) (Y V) :
    l.box X Y U V ≤ (t.prod X Y).full :=
  inf_le_left.trans (l.leR Y hu)

theorem box_mono (X Y) (h : U ≤ V) (W) : l.box X Y U W ≤ l.box X Y V W :=
  inf_le_inf (Map.cut_mono _ h) le_rfl

theorem swap_box (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (t.braid X Y).map (l.box X Y U V) = l.box Y X V U := by
  rw [box, box, map_inf, l.swapR Y hu, l.swapL X hv, inf_comm]
  rw [(l.iso_braid X Y).1]; exact bot_le

theorem box_inf (hu : U ≤ X.full) (hv : V ≤ X.full) (Y W) :
    l.box X Y (U ⊓ V) W = l.box X Y U W ⊓ l.box X Y V W := by
  rw [box, Map.cut_infT _ hu hv, box, box, inf_inf_inf_comm, inf_idem]

theorem box_assoc (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Z.full) :
    l.box (t.prod X Y) Z (l.box X Y U V) W =
      l.box X (t.prod Y Z) U (l.box Y Z V W) := by
  unfold box
  rw [Map.cut_infT _ (l.leR Y hu) (l.leL X hv), Map.cut_infT _ (l.leR Z hv) (l.leL Y hw),
    l.RRcut Y Z hu, l.RLcut X Z hv, l.LLcut X Y hw, inf_assoc]

theorem ker_box (hu : U ≤ f.src.full) (Y V) :
    l.box f.src Y U V ⊓ ((l.R Y).arr f).ker = l.box f.src Y (U ⊓ f.ker) V := by
  rw [box, box, ← Map.cut_kerT, Map.cut_infT _ hu (ker_le_full _),
    inf_right_comm]

theorem comap_box (hf : l.Slides f) (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    l.box f.src Y (f.comap U) V = (l.L f.src).cut V ⊓
      ((l.R Y).arr f).comap (l.box f.tgt Y U V) := by
  have le : (l.L f.src).cut V ≤ ((l.R Y).arr f).src.full := by
    rw [Map.src_arr, l.obR]
    exact l.leL _ hv
  rw [box, box, Map.cut_comapT _ hu, comap_inf, inf_left_comm ((l.L f.src).cut V),
    inf_eq_left.mpr ((map_le_iff_le_comap le).mp (hf hv))]

open OAI.NumberTheory.HeckeWeil.AR
variable [C.Length] (r : t.RankTest len)
include r

theorem box_len (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (l.box X Y U V) = len U * len V := by rw [l.box_eq hu hv, r hu hv]

variable [C.Ranked]

omit r in
private theorem eq (h : U ≤ V) (e : len U = len V) : U = V :=
  h.eq_or_lt.resolve_right fun h => (Ranked.strict h).ne e

theorem box_sup (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    l.box X Y (U ⊔ V) W = l.box X Y U W ⊔ l.box X Y V W := by
  symm
  refine eq (sup_le (l.box_mono X Y le_sup_left W) (l.box_mono X Y le_sup_right W)) ?_
  apply add_left_cancel (a := len (l.box X Y U W ⊓ l.box X Y V W))
  rw [len_val, ← l.box_inf hu hv, l.box_len r hu hw, l.box_len r hv hw,
    l.box_len r (inf_le_left.trans hu) hw, l.box_len r (sup_le hu hv) hw,
    ← add_mul, ← add_mul, len_val]

omit [C.Ranked] r in
private theorem nullity (hu : U ≤ f.src.full) : len (f.map U) + len (U ⊓ f.ker) = len U :=
  (Length.charge C).map f hu

theorem map_box_of (hf : l.Slides f) (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    ((l.R Y).arr f).map (l.box f.src Y U V) = l.box f.tgt Y (f.map U) V := by
  apply eq
  · apply le_inf
    · rw [Map.cut_mapT _ hu]
      exact map_mono _ inf_le_left
    · exact (map_mono _ inf_le_right).trans (hf hv)
  · have le : l.box f.src Y U V ≤ ((l.R Y).arr f).src.full := by
      rw [Map.src_arr, l.obR]; exact l.box_le hu Y V
    apply add_right_cancel (b := len (l.box f.src Y U V ⊓ ((l.R Y).arr f).ker))
    rw [nullity le, l.ker_box hu, l.box_len r hu hv, l.box_len r (map_le_full ..) hv,
      l.box_len r (inf_le_left.trans hu) hv, ← add_mul, nullity hu]

/-- Sliding arbitrary arrows, using a covering test. -/
theorem slides (f) : l.Slides f := by
  intro Y V hv
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  have e := l.map_box_of r (l.slides_wire wa) h.full hv
  rw [h.surj, h.src, l.box_full_left _ hv] at e
  rw [← e]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [(h.pp (l.R Y)).eq x hx.1, ← h.tgt]
  have hx' : x ∈ (l.L b.src).cut V := by rw [← h.mid]; exact hx.2
  exact l.slides_wire wb hv ⟨x,hx',rfl⟩

theorem inter (f g) : l.Inter f g :=
  l.inter_of_slides (l.slides r f) g

theorem mapR_box (hu : U ≤ f.src.full) (hv : V ≤ Y.full) :
    ((l.R Y).arr f).map (l.box f.src Y U V) = l.box f.tgt Y (f.map U) V :=
  l.map_box_of r (l.slides r _) hu hv

theorem mapL_box (hu : U ≤ X.full) (hv : V ≤ g.src.full) :
    ((l.L X).arr g).map (l.box X g.src U V) = l.box X g.tgt U (g.map V) := by
  rw [← l.swap_box hv hu, ← map_comp, ← l.braidR, map_comp, l.mapR_box r hv hu,
    l.swap_box (map_le_full ..) hu]

end Whiskering.Lift

end OAI.NumberTheory.BSD.RADCOM.Builder
