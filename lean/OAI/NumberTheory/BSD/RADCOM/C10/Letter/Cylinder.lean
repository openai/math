module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Root
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Bloat
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops

/-!
# Cylinders on root templates
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Root
open Sheet Ob Arr Finset

variable {s : Kit} (r : Root s)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {Y Z : s.N.Ob}

attribute [local wt] letter_def

theorem cyl_mono (i : I ↪ J) : Monotone (r.cyl (Y := Y) i) :=
  fun _ _ h => Term.map_mono (Term.amp_mono (Term.lift_mono h _) _) _ _

@[simp] theorem cyl_bot (i : I ↪ J) :
    r.cyl i (⊥ : r.Tpl I Y) = ⊥ := by
  rw [cyl, Term.lift_bot, Term.amp_bot, Term.map_bot]

@[simp] theorem cyl_top (i : I ↪ J) :
    r.cyl i (⊤ : r.Tpl I Y) = ⊤ := by
  rwₒ [cyl, Term.lift_top, Term.amp_top, Term.map_top_of_epi]

theorem cyl_sup (i : I ↪ J) (U V : r.Tpl I Y) :
    r.cyl i (U ⊔ V) = r.cyl i U ⊔ r.cyl i V := by
  rw [cyl, Term.lift_sup, Term.amp_sup, Term.map_sup]; rfl

theorem cyl_inf [s.N.FlatRects] (i : I ↪ J) (U V : r.Tpl I Y) :
    r.cyl i (U ⊓ V) = r.cyl i U ⊓ r.cyl i V := by
  rwₒ [cyl, Term.lift_inf, Term.amp_inf, Term.map_inf_of_mono]; rfl

theorem cyl_finset_sup (i : I ↪ J) {α : Type*} (a : Finset α) (U : α → r.Tpl I Y) :
    r.cyl i (a.sup U) = a.sup (fun k => r.cyl i (U k)) := by
  classical
  induction a using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [sup_insert, sup_insert, cyl_sup, ih]

theorem cyl_finset_inf [s.N.FlatRects] (i : I ↪ J) {α : Type*}
    (a : Finset α) (U : α → r.Tpl I Y) :
    r.cyl i (a.inf U) = a.inf (fun k => r.cyl i (U k)) := by
  classical
  induction a using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [inf_insert, inf_insert, cyl_inf, ih]

theorem map_extract_cyl (i : I ↪ J) (U : r.Tpl I Y) :
    (r.cyl i U).map _ (r.Cf.extract i Y) =
      (U.lift (r.geo.P.repeatEmb i)).amp (r.Cf.letter (Rest i) 1) := by
  rwₒ [cyl, Term.map_map, (iso_extract ..).comp_inv, tgt_extract, Term.map_id]

theorem eval_extract_cyl (i : I ↪ J) (U : r.Tpl I Y) (c : Ctx (r.geo.P.repeat J)) :
    ((c.board s).id * r.Cf.extract i Y).map ((r.cyl i U).eval c) =
      U.eval (c.restrict (r.geo.P.repeatEmb i)) * (r.Cf.letter (Rest i) 1).full := by
  have h := congrArg (fun V => Term.eval V c) (r.map_extract_cyl i U)
  change Term.eval _ _ = _ at h
  rwₒ [Term.eval_map] at h
  exact h

theorem cyl_equiv (e : I ≃ J) (U : r.Tpl I Y) :
    r.cyl e.toEmbedding U =
      (U.lift (r.geo.P.repeatEmb e.toEmbedding)).map _ (r.Cf.rename e Y).inv := by
  rw [cyl, letter_empty (I := Rest e.toEmbedding), Term.amp_one, Term.map_cast, extract_equiv]

theorem map_rename_cyl (e : I ≃ J) (U : r.Tpl I Y) :
    (r.cyl e.toEmbedding U).map _ (r.Cf.rename e Y) = U.lift (r.geo.P.repeatEmb e.toEmbedding) := by
  rwₒ [cyl_equiv, Term.map_map, (iso_rename ..).comp_inv, tgt_rename, Term.map_id]

@[simp] theorem cyl_refl (U : r.Tpl I Y) : r.cyl (.refl I) U = U := by
  have h := r.map_rename_cyl (.refl I) U
  rw [rename_refl, Term.map_id] at h
  exact h

attribute [local wt] Term.eval_le_full

private theorem board_restrict {P : Pins I} {Q : Pins J} (e : PinEmb P Q) (c : Ctx Q) :
    (c.restrict e).board s = c.board s := rfl

attribute [local wt] board_restrict

theorem cyl_trans (i : I ↪ J) (j : J ↪ K) (U : r.Tpl I Y) :
    r.cyl (i.trans j) U = r.cyl j (r.cyl i U) := by
  obtain ⟨f,hf,fi,eq⟩ := r.Cf.extract_extract i j Y
  apply Term.ext; intro c
  have m : ((c.board s).id * (r.Cf.extract i Y * (r.Cf.letter (Rest j) 1).id ⊚
      r.Cf.extract j Y)).Iso := by wt
  apply (m.mono.map_inj (by wt) (by wt)).mp
  have h := r.eval_extract_cyl i U (c.restrict (r.geo.P.repeatEmb j))
  rw [board_restrict] at h
  nth_rw 1 [eq]
  rwₒ [id_mul_comp, Arr.map_comp, eval_extract_cyl, ← mul_assoc, ← id_mul,
    map_id_mul, map_full, fi.epi, hf.tgt, full_mul, ← mul_assoc,
    id_mul_comp, Arr.map_comp, eval_extract_cyl, ← mul_assoc (c.board s).id,
    map_mul_id, h]
  rfl

private theorem ext_extract (i : I ↪ J) {U V : r.Tpl J Y}
    (h : ∀ c : Ctx (r.geo.P.repeat J),
      ((c.board s).id * r.Cf.extract i Y).map (U.eval c) =
        ((c.board s).id * r.Cf.extract i Y).map (V.eval c)) :
    U = V := Term.ext fun c =>
  ((show ((c.board s).id * r.Cf.extract i Y).Mono by wt).map_inj (by wt) (by wt)).mp (h c)

theorem cyl_image (i : I ↪ J) {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (U : r.Tpl I Y) :
    r.cyl i (r.image Z f U) = r.image Z f (r.cyl i U) := by
  apply r.ext_extract i; intro c
  rwₒ [eval_extract_cyl, image, Term.eval_map, board_restrict, image, Term.eval_map,
    ← Arr.map_comp, ← id_mul_comp, extract_withCoeff_on r.Cf i hf, id_mul_comp,
    Arr.map_comp, eval_extract_cyl, ← mul_assoc, map_mul_id]

theorem cyl_extCut (i : I ↪ J) {u : s.N.Cut} (hu : u ≤ (r.Cf.letter I Y).full) :
    r.cyl (Y := Y) i (Term.extCut s _ _ u) = Term.extCut s _ _ (r.Cf.bloat i Y u) := by
  apply r.ext_extract i; intro c
  have h := c.core_le s
  rwₒ [eval_extract_cyl, Term.eval_extCut, inf_of_le_left hu,
    Term.eval_extCut, inf_of_le_left (bloat_le_full ..), map_id_mul,
    map_extract_bloat, mul_assoc]
  rfl

theorem cyl_ext (i : I ↪ J) {u : s.N.Cut} (hu : u ≤ Y.full) :
    r.cyl i (r.ext I Y u) = r.ext J Y u := by
  unfold ext; rwₒ [cyl_extCut, bloat_exterior r.Cf i hu]

theorem cyl_amp (i : I ↪ J) (Z : s.N.Ob) (U : r.Tpl I Y) :
    r.cyl i (r.amp Z U) = r.amp Z (r.cyl i U) := by
  apply r.ext_extract i; intro c
  rwₒ [eval_extract_cyl, amp, Term.eval_cast, Term.eval_amp,
    amp, Term.eval_cast, Term.eval_amp, extract_mul, id_mul_comp, Arr.map_comp,
    ← mul_assoc (c.board s).id _ Z.id, map_mul_id, eval_extract_cyl,
    ← mul_assoc (c.board s).id, ← id_mul, mul_assoc, mul_assoc, map_id_mul,
    map_swap_mul le_rfl le_rfl]

theorem cyl_cast (i : I ↪ J) (U : r.Tpl I Y) (h : Y = Z) :
    r.cyl i (U.cast (congrArg _ h)) = (r.cyl i U).cast (congrArg _ h) := by cases h; rfl

theorem cyl_coeff (i : I ↪ J) (Z : s.N.Ob) (U : r.Tpl I 1) :
    r.cyl i (r.coeff Z U) = r.coeff Z (r.cyl i U) := by
  rw [coeff, cyl_cast r _ _ (one_mul Z), cyl_amp]; rfl

theorem cyl_pair [s.N.FlatRects] {L : Type} [Fintype L]
    (i : I ↪ K) (j : J ↪ K) (k : K ↪ L) (U : r.Tpl I 1) (V : r.Tpl J Y) :
    r.cyl k (r.pair i j U V) = r.pair (i.trans k) (j.trans k) U V := by
  rw [pair, pair, cyl_inf, cyl_coeff, cyl_trans, cyl_trans]

section
variable (e : I ⊕ J ≃ K)
local notation "L" => Function.Embedding.inl.trans e.toEmbedding
local notation "R" => Function.Embedding.inr.trans e.toEmbedding

theorem map_peel_cyl_left (U : r.Tpl I Y) :
    (r.cyl L U).map _ (r.Cf.peel e Y 1) =
      (U.lift (r.geo.P.repeatEmb L)).amp (r.Cf.letter J 1) := by
  apply Term.ext; intro c
  rwₒ [Term.eval_map, peel_eq_extract r.Cf e L (fun _ => rfl),
    id_mul_comp, Arr.map_comp, eval_extract_cyl, ← mul_assoc, ← id_mul,
    map_id_mul, map_full, (iso_rename ..).epi, tgt_rename]; rfl

theorem map_peel_cyl_right (V : r.Tpl J Z) :
    (r.cyl R V).map _ (r.Cf.peel e 1 Z) =
      (V.lift (r.geo.P.repeatEmb R)).lamp (r.Cf.letter I 1) := by
  let e' := (Equiv.sumComm ..).trans e
  have h : r.Cf.peel e 1 Z =
      (r.Cf.letter J Z).swap (r.Cf.letter I 1) ⊚ r.Cf.peel e' Z 1 := by
    rwₒ [swap_peel, swap_one_right, withCoeff_id, comp_id]
    congr 1
    ext (_|_) <;> rfl
  rwₒ [h, ← Term.map_map (Y := r.Cf.letter J Z * r.Cf.letter I 1) (r.cyl R V)]
  exact congrArg (fun W => Term.map W _ ((r.Cf.letter J Z).swap _))
    (r.map_peel_cyl_left e' V)

theorem map_peel_amp (U : r.Tpl I Y) (Z : s.N.Ob) :
    (r.amp Z (r.cyl L U)).map _ (r.Cf.peel e Y Z) =
      (U.lift (r.geo.P.repeatEmb L)).amp (r.Cf.letter J Z) := by
  apply Term.ext; intro c
  have h := congrArg (fun W => Term.eval W c) (r.map_peel_cyl_left e U)
  change Term.eval _ _ = _ at h
  rwₒ [Term.eval_map] at h
  rwₒ [Term.eval_map, amp, Term.eval_cast, Term.eval_amp, peel_right, ← mul_assoc, map_mul_id, h]
  rw [Term.eval_amp, Term.eval_amp, mul_assoc, ← full_mul, letter_one r.Cf J]
  rfl

theorem map_peel_coeff (U : r.Tpl I 1) (Z : s.N.Ob) :
    (r.coeff Z (r.cyl L U)).map _ (r.Cf.peel e 1 Z) =
      (U.lift (r.geo.P.repeatEmb L)).amp (r.Cf.letter J Z) := by
  rw [coeff, Term.map_cast, map_peel_amp]

theorem map_peel_pair [s.N.FlatRects] (U : r.Tpl I 1) (V : r.Tpl J Z) :
    (r.pair L R U V).map _ (r.Cf.peel e 1 Z) =
      (U.lift (r.geo.P.repeatEmb L)).amp (r.Cf.letter J Z) ⊓
      (V.lift (r.geo.P.repeatEmb R)).lamp (r.Cf.letter I 1) := by
  rwₒ [pair, Term.map_inf_of_mono, map_peel_coeff, map_peel_cyl_right]

end

end OAI.NumberTheory.BSD.RADCOM.C10.Root
