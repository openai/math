module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Basic

/-!
# Action on cuts

If N has rectangle products of cuts, the corresponding action rectangle
products are also associative and unital, functorial, and distribute over
joins. Additional exactness properties also transfer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Action
open Ob Arr Cut

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor] [N.Rectangle] (a : R.Action N)
    {X : R.Ob} {Y : N.Ob} {U U' : R.Cut} {V V' : N.Cut}

private def piece (X : R.Ob) (Y : N.Ob) (U : R.Cut) (V : N.Cut) : R.Cut :=
  (X.incl U ⋆[a] Y.incl V).im

omit [N.Rectangle] in
private theorem piece_le : piece a X Y U V ≤ (X ⋆[a] Y).full := by
  unfold piece; wt

private theorem forget_piece (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    a.forget.cut (piece a X Y U V) = a.forget.cut U * V := by
  rwₒ [piece, Map.cut_im, arr_star, im_mul, ← Map.cut_im, im_incl hu, im_incl hv]

private theorem piece_bot (hu : U ≤ X.full) (Y : N.Ob) : piece a X Y U ⊥ = ⊥ := by
  apply a.ext_cut _ (piece_le a) bot_le
  rw [forget_piece a hu bot_le, mul_bot_cut, Map.cut_bot]

private def inner (X : R.Ob) (U : R.Cut) : N.Cut → R.Cut :=
  extend fun Y V => piece a X Y U V

private theorem inner_le (hu : U ≤ X.full) {t} :
    inner a X U V ≤ t ↔ ∀ Y, piece a X Y U (V ⊓ Y.full) ≤ t :=
  extend_le _ (piece_bot a hu)

private theorem inner_bot (V : N.Cut) (X : R.Ob) : inner a X ⊥ V = ⊥ := by
  apply bot_unique
  rw [inner_le a bot_le]
  intro Y
  apply le_of_eq
  apply a.ext_cut _ (piece_le a) bot_le
  rw [forget_piece a bot_le inf_le_right, Map.cut_bot, bot_mul_cut]

private theorem star_cut_le {t} :
    U ⋆[a] V ≤ t ↔ ∀ X Y, piece a X Y (U ⊓ X.full) (V ⊓ Y.full) ≤ t := by
  refine (extend_le (fun X U => inner a X U V) (inner_bot a V)).trans ?_
  exact forall_congr' fun X => inner_le a inf_le_right

private theorem single (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U ⋆[a] V = piece a X Y U V :=
  (extend_single (fun X U => inner a X U V) (inner_bot a V) hu).trans
    (extend_single _ (piece_bot a hu) hv)

omit [N.Rectangle] in
@[simp] theorem bot_star_cut (V : N.Cut) : (⊥ : R.Cut) ⋆[a] V = ⊥ :=
  extend_bot (fun X U => inner a X U V)

omit [N.Rectangle] in
@[simp] theorem star_bot_cut (U : R.Cut) : U ⋆[a] (⊥ : N.Cut) = ⊥ := by
  change cut a U ⊥ = _
  simp [cut, extend]

theorem sup_star_cut (U U' : R.Cut) (V : N.Cut) :
    (U ⊔ U') ⋆[a] V = U ⋆[a] V ⊔ U' ⋆[a] V := by
  apply eq_of_forall_ge_iff
  intro t
  rw [sup_le_iff, star_cut_le, star_cut_le, star_cut_le, ← forall_and]
  refine forall_congr' fun X => ?_
  rw [← forall_and]
  refine forall_congr' fun Y => ?_
  rw [sup_inf_full_distrib, ← sup_le_iff]
  apply iff_of_eq
  congr 1
  apply a.ext_cut _ (piece_le a) (sup_le (piece_le a) (piece_le a))
  rwₒ [Map.cut_sup, forget_piece, forget_piece, forget_piece, Map.cut_sup, sup_mul_cut]

theorem star_sup_cut (U : R.Cut) (V V' : N.Cut) :
    U ⋆[a] (V ⊔ V') = U ⋆[a] V ⊔ U ⋆[a] V' := by
  apply eq_of_forall_ge_iff
  intro t
  rw [sup_le_iff, star_cut_le, star_cut_le, star_cut_le, ← forall_and]
  refine forall_congr' fun X => ?_
  rw [← forall_and]
  refine forall_congr' fun Y => ?_
  rw [sup_inf_full_distrib, ← sup_le_iff]
  apply iff_of_eq
  congr 1
  apply a.ext_cut _ (piece_le a) (sup_le (piece_le a) (piece_le a))
  rwₒ [Map.cut_sup, forget_piece, forget_piece, forget_piece, mul_sup_cut]

theorem star_cut_mono (hu : U ≤ U') (hv : V ≤ V') : U ⋆[a] V ≤ U' ⋆[a] V' := by
  rw [← sup_eq_right.mpr hu, ← sup_eq_right.mpr hv,
    sup_star_cut, star_sup_cut]
  exact le_sup_left.trans le_sup_left

@[wt] theorem star_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    U ⋆[a] V ≤ (X ⋆[a] Y).full := by
  rw [single a hu hv]
  exact piece_le a

@[simp] theorem cut_star (U : R.Cut) (V : N.Cut) :
    a.forget.cut (U ⋆[a] V) = a.forget.cut U * V := by
  induction U using Cut.induction_sup with
  | single X U hu =>
    induction V using Cut.induction_sup with
    | single Y V hv => rw [single a hu hv, forget_piece a hu hv]
    | sup _ _ i j => rw [star_sup_cut, Map.cut_sup, i, j, mul_sup_cut]
  | sup _ _ i j => rw [sup_star_cut, Map.cut_sup, i, j, Map.cut_sup, sup_mul_cut]

theorem full_star (X : R.Ob) (Y : N.Ob) :
    (X ⋆[a] Y).full = X.full ⋆[a] Y.full := by
  refine a.ext_cut _ le_rfl (a.star_le_full le_rfl le_rfl) ?_
  rwₒ [Map.cut_full, ob_star, full_mul, cut_star, Map.cut_full]

theorem assoc_cut (U : R.Cut) (V W : N.Cut) :
    U ⋆[a] V ⋆[a] W = U ⋆[a] (V * W) := by
  induction U using Cut.induction_sup with
  | sup _ _ i j => rw [sup_star_cut, sup_star_cut, i, j, sup_star_cut]
  | single X U hu =>
    induction V using Cut.induction_sup with
    | sup _ _ i j => rw [star_sup_cut, sup_star_cut, i, j, sup_mul_cut, star_sup_cut]
    | single Y V hv =>
      induction W using Cut.induction_sup with
      | sup _ _ i j => rw [star_sup_cut, i, j, mul_sup_cut, star_sup_cut]
      | single Z W hw =>
        refine a.ext_cut _ (a.star_le_full (a.star_le_full hu hv) hw) ?_ ?_
        · rw [assoc_ob]; wt
        · rw [cut_star, cut_star, cut_star, mul_assoc]

@[simp] theorem unit_cut (U : R.Cut) : U ⋆[a] 1 = U := by
  induction U using Cut.induction_sup with
  | sup _ _ i j => rw [sup_star_cut, i, j]
  | single X U hu =>
    apply a.ext_cut _ _ hu
    · rw [cut_star, mul_one]
    · simpa only [unit_ob] using a.star_le_full hu (one_le_full (C := N))

variable {f : R.Arr} {g : N.Arr}

theorem map_star_cut (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f ⋆[a] g).map (U ⋆[a] V) = f.map U ⋆[a] g.map V := by
  refine a.ext_cut (f.tgt ⋆[a] g.tgt) (by wt) (by wt) ?_
  rwₒ [Map.cut_map, arr_star, cut_star, map_mul_cut, cut_star, Map.cut_map]

theorem im_star (f : R.Arr) (g : N.Arr) :
    (f ⋆[a] g).im = f.im ⋆[a] g.im := by
  rw [im, src_star, full_star, map_star_cut a le_rfl le_rfl]
  rfl

variable [N.PureRects]

theorem star_inf_star_cut (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U ⋆[a] V ⊓ U' ⋆[a] V' = (U ⊓ U') ⋆[a] (V ⊓ V') := by
  refine a.ext_cut (X ⋆[a] Y) (by wt) (by wt) ?_
  rwₒ [a.forget.cut_inf (a.forget.dom_all (X ⋆[a] Y)), cut_star, cut_star, cut_star,
    a.forget.cut_inf (a.forget.dom_all X)]
  exact mul_inf_mul_cut (a.forget.cut_le_full (by wt) hu)
    (a.forget.cut_le_full (by wt) hu') hv hv'

theorem comap_star_id (hu : U ≤ f.tgt.full) (Y : N.Ob) :
    (f ⋆[a] Y.id).comap (U ⋆[a] Y.full) = f.comap U ⋆[a] Y.full := by
  refine a.ext_cut (f.src ⋆[a] Y) (by wt) (by wt) ?_
  rwₒ [Map.cut_comap, cut_star, cut_star, arr_star, Map.cut_comap, comap_mul_id]

theorem comap_id_star (X : R.Ob) (hv : V ≤ g.tgt.full) :
    (X.id ⋆[a] g).comap (X.full ⋆[a] V) = X.full ⋆[a] g.comap V := by
  refine a.ext_cut (X ⋆[a] g.src) (by wt) (by wt) ?_
  rwₒ [Map.cut_comap, cut_star, cut_star, arr_star, Map.cut_full, Map.arr_id, comap_id_mul]

instance (Y : N.Ob) : (a.right Y).PP where
  cut U := U ⋆[a] Y.full
  bot := bot_star_cut ..
  sup _ _ := sup_star_cut ..
  full X _ := (a.full_star X Y).symm
  inf _ _ _ _ h k := by rw [a.star_inf_star_cut h k le_rfl le_rfl, inf_idem]
  map f U _ _ h := by rwₒ [right_arr, map_star_cut, map_id, inf_idem]
  comap f U _ _ h := (a.comap_star_id h Y).symm

instance (X : R.Ob) : (a.left X).PP where
  cut V := X.full ⋆[a] V
  bot := star_bot_cut ..
  sup _ _ := star_sup_cut ..
  full Y _ := (a.full_star X Y).symm
  inf _ _ _ _ h k := by rw [a.star_inf_star_cut le_rfl le_rfl h k, inf_idem]
  map g V _ _ h := by rwₒ [left_arr, map_star_cut, map_id, inf_idem]
  comap g V _ _ h := (a.comap_id_star X h).symm

@[simp] theorem right_cut (Y : N.Ob) (U : R.Cut) :
    (a.right Y).cut U = U ⋆[a] Y.full := rfl

@[simp] theorem left_cut (X : R.Ob) (V : N.Cut) :
    (a.left X).cut V = X.full ⋆[a] V := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Action
