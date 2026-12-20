module

public import OAI.NumberTheory.BSD.C08.Slot.Defs
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Slot actions

API for `Slot.end` (ring hom on endomorphisms) and `Slot.cut` (cylinder on cuts).
These actions tensor by the identity on the spectator (for cuts: by the top
cut there). In particular `cut` preserves lattice operations and multiplies
lengths by spectator volume.

Main content: the actions don't depend on the chosen factorization for a
slot. Indeed, they're characterized by the swap map:

* `Slot.swap_end_sq`: conjugating `f ⊗ 1` by `swap` gives `1 ⊗ p.end f`.
* `Slot.map_swap_cut`: mapping `U ⊗ ⊤` by `swap` gives `⊤ ⊗ p.cut U`.

In a rank tensor category with strict length (typeclasses `TensorFlat`,
`TensorVol`, `Strict`) tensoring by any positive-volume object is faithful.
If the slot source has volume zero then so does the target, so these
characterizations still give unique actions.

This yields `Slot.of_end`, `Slot.of_cut` (actions can be computed with
any factorization realizing the slot), then action laws `comp_end`,
`comp_cut`, etc.

Simp policy: normalize Slot expressions and distribute actions. Depending on
imports (especially other Slot modules), some simp rules can overlap; when a
specific expansion is wanted use `rw` or `simp only`.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

open Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor]
variable {X Y Z X' Y' S : C.Obj}
variable (p : Slot X Y)

/-- The internal swap is an involution. -/
theorem swap_comp_swap : p.swap ∘ₒ p.swap = (X ⊗ₒ Y).id := by
  obtain ⟨S, e, rfl⟩ := p.rep
  change swapOf e ∘ₒ swapOf e = _
  have h : e.hom ∘ₒ e.symm.hom = _ := Hom.ext (g := Y.id) e.apply_symm_apply
  have h' : e.symm.hom ∘ₒ e.hom = _ := Hom.ext (g := (X ⊗ₒ S).id) e.symm_apply_apply
  apply Hom.ext; intro x
  simp only [swapOf, Hom.comp_apply, Hom.tens_tens_apply, h, h', Hom.id_comp,
    id_tens_id, id_apply, braid_braid, Iso.hom_apply, Iso.symm_apply_apply, Iso.apply_symm_apply]

theorem swap_bijective : Function.Bijective p.swap :=
  Function.Involutive.bijective (fun _ => DFunLike.congr_fun p.swap_comp_swap _)

theorem Backed.vol [C.TensorVol] {p : Slot X Y} (h : p.Backed S) :
    Y.vol = X.vol * S.vol := by
  obtain ⟨e, _⟩ := h
  rw [← TensorVol.vol_tens]
  exact e.vol_eq.symm

theorem backed_aux : p.Backed p.aux := ⟨p.fac, p.of_fac⟩

theorem vol [C.TensorVol] : Y.vol = X.vol * p.aux.vol :=
  p.backed_aux.vol

include p in
theorem vol_pos [C.TensorVol] (h : 0 < Y.vol) : 0 < X.vol := by
  rw [p.vol] at h
  exact pos_of_mul_pos_left h p.aux.vol_nonneg

/-! ## Action on endomorphisms -/

private theorem swapOf_end_sq {e : X ⊗ₒ S ≅ₒ Y} {f : X ⟶ₒ X} {g : Y ⟶ₒ Y}
    (h : Sq e.hom e.hom (f ⊗ₕ S.id) g) :
    Sq (swapOf e) (swapOf e) (f ⊗ₕ Y.id) (X.id ⊗ₕ g) := by
  have s := (Sq.vid f).tens (Sq.hid e.symm.hom)
  rw [← id_tens_id X S] at s
  exact s.vert <| (assoc_sq f X.id S.id).vinv.vert <|
    ((braid_sq f X.id).tens (.vid S.id)).vert <|
    (assoc_sq X.id f S.id).vert <|
    (Sq.vid X.id).tens h

theorem fac_end_sq (f : X ⟶ₒ X) :
    Sq p.fac.hom p.fac.hom (f ⊗ₕ p.aux.id) (p.end f) :=
  ((facLink p.fac).relHom_iff_sq (facLink p.fac) f (p.end f)).mp rfl

theorem swap_end_sq (f : X ⟶ₒ X) :
    Sq p.swap p.swap (f ⊗ₕ Y.id) (X.id ⊗ₕ p.end f) := by
  rw [← show swapOf p.fac = p.swap from congrArg swap p.of_fac]
  exact swapOf_end_sq (p.fac_end_sq f)

section

variable [C.TensorVol] [C.Strict]

private theorem tensor_inj (p : Slot X Y) :
    Function.Injective (fun f : Y ⟶ₒ Y => X.id ⊗ₕ f) := by
  rcases Y.vol_nonneg.eq_or_lt with hz | hp
  · let := Obj.vol_eq_zero.mp hz.symm
    exact fun _ _ _ => Hom.ext (fun _ => Subsingleton.elim ..)
  · let := X.scales_tensLeft.faithful (p.vol_pos hp).ne'
    exact X.tensLeft.injective_map

theorem end_unique {f : X ⟶ₒ X} {g : Y ⟶ₒ Y}
    (h : Sq p.swap p.swap (f ⊗ₕ Y.id) (X.id ⊗ₕ g)) : p.end f = g := by
  apply tensor_inj p
  apply Hom.ext; intro y
  obtain ⟨x, rfl⟩ := p.swap_bijective.2 y
  exact ((p.swap_end_sq f).w_apply x).symm.trans (h.w_apply x)

theorem of_end_eq_of_sq {e : X ⊗ₒ S ≅ₒ Y} {f : X ⟶ₒ X} {g : Y ⟶ₒ Y}
    (h : Sq e.hom e.hom (f ⊗ₕ S.id) g) : (of e).end f = g :=
  (of e).end_unique (swapOf_end_sq h)

theorem of_end_facLink (e : X ⊗ₒ S ≅ₒ Y) (f : X ⟶ₒ X) :
    (of e).end f = (facLink e).map (facLink e) f :=
  of_end_eq_of_sq (((facLink e).relHom_iff_sq (facLink e) f _).mp rfl)

theorem of_end_sq (e : X ⊗ₒ S ≅ₒ Y) (f : X ⟶ₒ X) :
    Sq e.hom e.hom (f ⊗ₕ S.id) ((of e).end f) :=
  ((facLink e).relHom_iff_sq (facLink e) f _).mp (of_end_facLink e f).symm

theorem of_end (e : X ⊗ₒ S ≅ₒ Y) (f : X ⟶ₒ X) :
    (of e).end f = e.hom ∘ₒ f ⊗ₕ S.id ∘ₒ e.symm.hom :=
  of_end_facLink e f

@[simp] theorem left_end (f : X ⟶ₒ X) (Y : C.Obj) :
    (left X Y).end f = f ⊗ₕ Y.id :=
  of_end_eq_of_sq (.vid _)

@[simp] theorem right_end (X : C.Obj) (g : Y ⟶ₒ Y) :
    (right X Y).end g = X.id ⊗ₕ g :=
  of_end_eq_of_sq (braid_sq g X.id)

theorem iso_end_eq_of_sq {e : X ≅ₒ Y} {f : X ⟶ₒ X} {g : Y ⟶ₒ Y}
    (h : Sq e.hom e.hom f g) : (iso e).end f = g :=
  of_end_eq_of_sq ((unitRight_sq f).vert h)

@[simp] theorem iso_end (e : X ≅ₒ Y) (f : X ⟶ₒ X) :
    (iso e).end f = e.hom ∘ₒ f ∘ₒ e.symm.hom :=
  iso_end_eq_of_sq (Sq.of_apply (by
    intro x
    simp only [Hom.comp_apply, Iso.hom_apply, Iso.symm_apply_apply]))

@[simp] theorem id_end (f : X ⟶ₒ X) : (id X).end f = f :=
  iso_end_eq_of_sq (.vid f)

@[simp] theorem comp_end (q : Slot Y Z) (p : Slot X Y) (f : X ⟶ₒ X) :
    (q.comp p).end f = q.end (p.end f) := by
  apply of_end_eq_of_sq
  rw [← id_tens_id p.aux q.aux]
  exact (assoc_sq f p.aux.id q.aux.id).vinv.vert <|
    ((p.fac_end_sq f).tens (.vid q.aux.id)).vert <|
    q.fac_end_sq _

@[simp] theorem tens_end (q : Slot X' Y') (f : X ⟶ₒ X) (g : X' ⟶ₒ X') :
    (p.tens q).end (f ⊗ₕ g) = p.end f ⊗ₕ q.end g := by
  apply of_end_eq_of_sq
  rw [← id_tens_id p.aux q.aux]
  have mid := (assoc_sq g p.aux.id q.aux.id).vinv.vert <|
    ((braid_sq g p.aux.id).tens (.vid q.aux.id)).vert <|
    assoc_sq p.aux.id g q.aux.id
  exact (assoc_sq f g (p.aux.id ⊗ₕ q.aux.id)).vert <|
    ((Sq.vid f).tens mid).vert <|
    (assoc_sq f p.aux.id (g ⊗ₕ q.aux.id)).vinv.vert <|
    (p.fac_end_sq f).tens (q.fac_end_sq g)

end

/-! ## Action on cuts -/

section

theorem cut_mono : Monotone p.cut := (facLink p.fac).cut_mono

@[simp] theorem cut_top : p.cut ⊤ = ⊤ := (facLink p.fac).cut_top

@[simp] theorem cut_bot : p.cut ⊥ = ⊥ := (facLink p.fac).cut_bot

@[simp] theorem cut_sup (U V : X.Cut) :
    p.cut (U ⊔ V) = p.cut U ⊔ p.cut V :=
  (facLink p.fac).cut_sup U V

theorem cut_map (f : X ⟶ₒ X) (U : X.Cut) :
    p.cut (f.map U) = (p.end f).map (p.cut U) :=
  (facLink p.fac).cut_map (facLink p.fac) f U

theorem cut_range (f : X ⟶ₒ X) :
    p.cut f.range = (p.end f).range :=
  (facLink p.fac).cut_range (facLink p.fac) f

variable [C.TensorFlat]

@[simp] theorem cut_inf (U V : X.Cut) :
    p.cut (U ⊓ V) = p.cut U ⊓ p.cut V :=
  (facLink p.fac).cut_inf U V

theorem cut_comap (f : X ⟶ₒ X) (U : X.Cut) :
    p.cut (f.comap U) = (p.end f).comap (p.cut U) :=
  (facLink p.fac).cut_comap (facLink p.fac) f U

theorem cut_ker (f : X ⟶ₒ X) :
    p.cut f.ker = (p.end f).ker :=
  (facLink p.fac).cut_ker (facLink p.fac) f

end

theorem facLink_cut (e : X ⊗ₒ S ≅ₒ Y) (U : X.Cut) :
    (facLink e).cut U = e.hom.map (U ⊗ₛ ⊤) := by
  change e.hom.map (S.tensRight.cut U) = _
  rw [tensRight_cut]

theorem cut_eq (U : X.Cut) : p.cut U = p.fac.hom.map (U ⊗ₛ ⊤) :=
  facLink_cut p.fac U

private theorem map_swapOf_cut (e : X ⊗ₒ S ≅ₒ Y) (U : X.Cut) :
    (swapOf e).map (U ⊗ₛ ⊤) = ⊤ ⊗ₛ e.hom.map (U ⊗ₛ ⊤) := by
  rw [swapOf, Hom.comp_map, Hom.comp_map, Hom.comp_map, Hom.comp_map,
      Hom.map_tens, Hom.id_map]
  rw [show e.symm.hom.map ⊤ = (⊤ : X.Cut) ⊗ₛ ⊤ by simp]
  rw [map_assoc_symm_tens, Hom.map_tens, map_braid_tens, Hom.id_map,
    map_assoc_tens, Hom.map_tens, Hom.id_map]

theorem map_swap_cut (U : X.Cut) :
    p.swap.map (U ⊗ₛ ⊤) = ⊤ ⊗ₛ p.cut U := by
  rw [← show swapOf p.fac = p.swap from congrArg swap p.of_fac,
      map_swapOf_cut, cut_eq]

variable [C.TensorVol] [C.Strict]

theorem cut_unique {U : X.Cut} {V : Y.Cut}
    (h : p.swap.map (U ⊗ₛ ⊤) = ⊤ ⊗ₛ V) : p.cut U = V := by
  rw [p.map_swap_cut, ← tensLeft_cut, ← tensLeft_cut] at h
  rcases Y.vol_nonneg.eq_or_lt with hz | hp
  · let := Obj.vol_eq_zero.mp hz.symm
    exact Subsingleton.elim ..
  · let := X.scales_tensLeft.faithful (p.vol_pos hp).ne'
    exact X.tensLeft.injective_cut h

theorem of_cut (e : X ⊗ₒ S ≅ₒ Y) (U : X.Cut) :
    (of e).cut U = e.hom.map (U ⊗ₛ ⊤) :=
  (of e).cut_unique (map_swapOf_cut e U)

theorem of_cut_facLink (e : X ⊗ₒ S ≅ₒ Y) (U : X.Cut) :
    (of e).cut U = (facLink e).cut U := by
  rw [of_cut, facLink_cut]

@[simp] theorem left_cut (U : X.Cut) (Y : C.Obj) :
    (left X Y).cut U = U ⊗ₛ ⊤ := by
  rw [left, of_cut]
  exact Hom.id_map ..

@[simp] theorem right_cut (X : C.Obj) (V : Y.Cut) :
    (right X Y).cut V = ⊤ ⊗ₛ V := by
  rw [right, of_cut, map_braid_tens]

@[simp] theorem iso_cut (e : X ≅ₒ Y) (U : X.Cut) :
    (iso e).cut U = e.hom.map U := by
  rw [iso, of_cut]
  change (e.hom ∘ₒ X.unitRight.hom).map _ = _
  rw [Hom.comp_map, map_unitRight_tens]

@[simp] theorem id_cut (U : X.Cut) : (id X).cut U = U := by
  rw [id, iso_cut]
  exact Hom.id_map ..

@[simp] theorem comp_cut (q : Slot Y Z) (p : Slot X Y) (U : X.Cut) :
    (q.comp p).cut U = q.cut (p.cut U) := by
  rw [comp, of_cut, cut_eq q, cut_eq p,
    ← Cut.top_tens_top (X := p.aux) (Y := q.aux)]
  change (q.fac.hom ∘ₒ p.fac.hom ⊗ₕ q.aux.id ∘ₒ
    (assoc X _ _).symm.hom).map _ = _
  rw [Hom.comp_map, Hom.comp_map, map_assoc_symm_tens, Hom.map_tens, Hom.id_map]

@[simp] theorem tens_cut (q : Slot X' Y') (U : X.Cut) (V : X'.Cut) :
    (p.tens q).cut (U ⊗ₛ V) = p.cut U ⊗ₛ q.cut V := by
  rw [tens, of_cut, cut_eq p, cut_eq q,
    ← Cut.top_tens_top (X := p.aux) (Y := q.aux)]
  let mid :=
    (assoc p.aux X' q.aux).hom ∘ₒ
    (braid X' p.aux).hom ⊗ₕ q.aux.id ∘ₒ
    (assoc X' p.aux q.aux).symm.hom
  change (p.fac.hom ⊗ₕ q.fac.hom ∘ₒ (assoc X _ _).symm.hom ∘ₒ
    X.id ⊗ₕ mid ∘ₒ (assoc X X' _).hom).map _ = _
  simp only [mid, Hom.comp_map, map_assoc_tens, map_assoc_symm_tens,
    map_braid_tens, Hom.map_tens, Hom.id_map]

@[simp] theorem tens_cut_cross (q : Slot X' Y') (U : X.Cut) (V : X'.Cut) :
    (p.tens q).cut (U.cross V) = (p.cut U).cross (q.cut V) := by
  simp only [Cut.cross, cut_sup, tens_cut, cut_top]

/-! ## Length -/

namespace Backed

variable {p : Slot X Y}

theorem len_cut (h : p.Backed S) (U : X.Cut) :
    len (p.cut U) = len U * S.vol := by
  obtain ⟨e, rfl⟩ := h
  rw [of_cut_facLink, mul_comm]
  exact (facLink e).len_cut_of_scales S.scales_tensRight U

variable [C.TensorFlat]

theorem gap_cut (h : p.Backed S) (U V : X.Cut) :
    gap (p.cut U) (p.cut V) = gap U V * S.vol := by
  rw [gap, gap, ← cut_inf, h.len_cut, h.len_cut, sub_mul]

theorem d1_cut (h : p.Backed S) (U V : X.Cut) :
    d1 (p.cut U) (p.cut V) = d1 U V * S.vol := by
  rw [d1, d1, h.gap_cut, h.gap_cut, add_mul]

theorem dist_cut (h : p.Backed S) (U V : X.Cut) :
    dist (p.cut U) (p.cut V) = dist U V * S.vol :=
  h.d1_cut U V

end Backed

theorem len_cut (U : X.Cut) :
    len (p.cut U) = len U * p.aux.vol :=
  p.backed_aux.len_cut U

variable [C.TensorFlat]

theorem gap_cut (U V : X.Cut) :
    gap (p.cut U) (p.cut V) = gap U V * p.aux.vol :=
  p.backed_aux.gap_cut U V

theorem d1_cut (U V : X.Cut) :
    d1 (p.cut U) (p.cut V) = d1 U V * p.aux.vol :=
  p.backed_aux.d1_cut U V

theorem dist_cut (U V : X.Cut) :
    dist (p.cut U) (p.cut V) = dist U V * p.aux.vol :=
  p.backed_aux.dist_cut U V

theorem lipschitzWith_cut : LipschitzWith ⟨p.aux.vol, p.aux.vol_nonneg⟩ p.cut :=
  LipschitzWith.of_dist_le_mul (fun U V => (p.dist_cut U V).trans (mul_comm ..) |>.le)

theorem continuous_cut : Continuous p.cut := p.lipschitzWith_cut.continuous

omit [C.TensorFlat] [C.Strict] in
theorem aux_vol_pos (h : 0 < Y.vol) : 0 < p.aux.vol :=
  pos_of_mul_pos_right (p.vol ▸ h) X.vol_nonneg

theorem cut_injective (h : 0 < Y.vol) : Function.Injective p.cut := by
  intro U V e
  have hd := p.dist_cut U V
  rw [e, dist_self] at hd
  exact dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right (p.aux_vol_pos h).ne')

theorem cut_le_cut_iff (h : 0 < Y.vol) {U V : X.Cut} :
    p.cut U ≤ p.cut V ↔ U ≤ V := by
  rw [← inf_eq_left, ← cut_inf, (p.cut_injective h).eq_iff, inf_eq_left]

omit [C.TensorFlat] in
theorem end_injective (h : 0 < Y.vol) : Function.Injective p.end := by
  let := p.aux.scales_tensRight.faithful (p.aux_vol_pos h).ne'
  exact (facLink p.fac).injective_map (facLink p.fac)

section
omit [C.Strict]
variable [C.Full] {ι : Sort*}

@[simp] theorem cut_iSup (U : ι → X.Cut) :
    p.cut (⨆ i, U i) = ⨆ i, p.cut (U i) :=
  BSD.map_iSup_of_continuous p.continuous_cut p.cut_bot p.cut_sup U

@[simp] theorem cut_iInf (U : ι → X.Cut) :
    p.cut (⨅ i, U i) = ⨅ i, p.cut (U i) :=
  BSD.map_iInf_of_continuous p.continuous_cut p.cut_top p.cut_inf U

end
end OAI.NumberTheory.ShaFiniteness.Stage.Slot
