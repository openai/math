module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Render
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Defs

/-!
# Render calculus

Formulas compare symbols, arrows, cuts with their renderings on arbitrary
links. The link-lifting lemma for iso wires is useful e.g. for making
a variable wire go to literal identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Render

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {G : Sheet} [G.Tensor] [G.Rectangle] [G.Length]
variable (R : P.Render G) {A B C D : S.Obj}

@[simp] lemma src (l : R.Link A) (m : R.Link B) (f) :
    (R.arr l m f).src = R.ob l := (R.arr_on l m f).src

@[simp] lemma tgt (l : R.Link A) (m : R.Link B) (f) :
    (R.arr l m f).tgt = R.ob m := (R.arr_on l m f).tgt

section
variable (l : R.Link A) (m : R.Link B)

def arrRun (x : G.El) : S.Hom A B →+ G.El :=
  AddMonoidHom.mk' (fun f => R.arr l m f x) (by
    intro f g
    rw [arr_add]
    exact Arr.add_apply ((R.arr_on ..).par (R.arr_on ..)) x)

lemma arr_zero : R.arr l m 0 = (R.ob l).zero (R.ob m) :=
  Arr.ext (R.src ..) (R.tgt ..) fun x => map_zero (R.arrRun l m x)

lemma arr_neg (f) : R.arr l m (-f) = - R.arr l m f :=
  Arr.ext (by simp) (by simp) fun x => map_neg (R.arrRun l m x) f

lemma arr_sub (f g) : R.arr l m (f - g) = R.arr l m f - R.arr l m g := by
  rw [sub_eq_add_neg, arr_add, arr_neg]; rfl

lemma arr_fst : R.arr (R.plus l m) l (S.fst A B) = (R.ob l).fst (R.ob m) := by
  apply Arr.src_plus_ext ((R.src ..).trans (R.ob_plus ..)) rfl
  · rw [Ob.fst_inl, ← R.arr_inl, ← R.arr_comp, S.fst_inl, R.arr_id]
  · rw [Ob.fst_inr, ← R.arr_inr, ← R.arr_comp, S.fst_inr, R.arr_zero]

lemma arr_snd : R.arr (R.plus l m) m (S.snd A B) = (R.ob l).snd (R.ob m) := by
  apply Arr.src_plus_ext ((R.src ..).trans (R.ob_plus ..)) rfl
  · rw [Ob.snd_inl, ← R.arr_inl, ← R.arr_comp, S.snd_inl, R.arr_zero]
  · rw [Ob.snd_inr, ← R.arr_inr, ← R.arr_comp, S.snd_inr, R.arr_id]

variable (n : R.Link C) (p : R.Link D)

lemma arr_pair (f g) :
    R.arr n (R.plus l m) (S.pair f g) = (R.arr n l f).pair (R.arr n m g) := by
  rw [Builder.Preadd.pair, arr_add, R.arr_comp l, R.arr_comp m, arr_inl, arr_inr,
    Arr.pair, tgt, tgt]

lemma arr_copair (f g) :
    R.arr (R.plus l m) n (S.copair f g) = (R.arr l n f).copair (R.arr m n g) := by
  rw [Builder.Preadd.copair, arr_add, R.arr_comp l, R.arr_comp m, arr_fst, arr_snd,
    Arr.copair, src, src]

lemma arr_plusMap (f g) :
    R.arr (R.plus l m) (R.plus n p) (S.plusMap f g) = R.arr l n f ⊞ R.arr m p g := by
  rw [Builder.Preadd.plusMap, arr_pair, R.arr_comp l, R.arr_comp m, arr_fst, arr_snd,
    Arr.plus_eq_pair, src, src]

lemma arr_whisker (g) :
    R.arr (R.mul l m) (R.mul l n) (S.whisker A g) = (R.ob l).id * R.arr m n g := by
  rw [Studio.whisker, arr_tensor, arr_id]

lemma arr_iso {f} (h : S.IsIso f) : (R.arr l m f).Iso := by
  constructor
  · apply Arr.mono_of_left_inv (g := R.arr m l h.inv)
    rw [← arr_comp, h.inv_comp, arr_id, src]
  · apply Arr.epi_of_right_inv (g := R.arr m l h.inv)
    rw [← arr_comp, h.comp_inv, arr_id, tgt]

lemma arr_inv {f : S.Hom A B} (h : S.IsIso f) : R.arr m l h.inv = (R.arr l m f).inv := by
  symm
  apply (R.arr_iso l m h).inv_eq_of_left (by simp)
  rw [← arr_comp, h.inv_comp, arr_id, src]

lemma link_ext {m m' : R.Link B} {f} (h : S.IsIso f)
    (e : R.arr l m f = R.arr l m' f) : m = m' := by
  apply R.ext_link
  rw [← h.comp_inv, R.arr_comp l, ← e, ← arr_comp, h.comp_inv, arr_id]

lemma lift_wire {f : S.Hom A B} (h : S.IsIso f) (g : G.Arr) (hg : g.Iso)
    (hs : g.src = R.ob l) :
    ∃ m, R.arr l m f = g := by
  let m := R.pick B
  obtain ⟨p, hp⟩ := R.lift_iso m (g ⊚ R.arr m l h.inv)
    (hg.comp (R.arr_iso m l h.inv_iso) (by simp [hs])) (by simp)
  refine ⟨p, ?_⟩
  rw [← S.id_comp f, R.arr_comp m, hp, Arr.comp_assoc, ← arr_comp, h.inv_comp,
    arr_id, Arr.comp_id hs]

lemma lift_id {f : S.Hom A B} (h : S.IsIso f) :
    ∃ m, R.arr l m f = (R.ob l).id :=
  R.lift_wire l h _ (Ob.iso_id _) rfl

end

section
variable (l : R.Link A)

def castLink (e : A = B) : R.Link B := e ▸ l

lemma ob_castLink (e : A = B) : R.ob (R.castLink l e) = R.ob l := by
  subst e; rfl

lemma arr_castLink (e : A = B) :
    R.arr l (R.castLink l e) (S.transport e) = (R.ob l).id := by
  subst e
  exact R.arr_id l

lemma castLink_eq {m : R.Link B} (e : A = B)
    (h : R.arr l m (S.transport e) = (R.ob l).id) : R.castLink l e = m :=
  R.link_ext l (S.transport_iso e) ((R.arr_castLink l e).trans h.symm)

lemma cast_one_mul : R.castLink (R.mul R.one l) (one_mul A) = l := by
  apply castLink_eq; rw [coherence_one_mul, ob_mul, ob_one, one_mul]

lemma cast_mul_one : R.castLink (R.mul l R.one) (mul_one A) = l := by
  apply castLink_eq; rw [coherence_mul_one, ob_mul, ob_one, mul_one]

lemma cast_mul_assoc (m : R.Link B) (n : R.Link C) :
    R.castLink (R.mul (R.mul l m) n) (mul_assoc A B C) = R.mul l (R.mul m n) := by
  apply castLink_eq; rw [coherence_mul_assoc, ob_mul, ob_mul]

end

section
variable (l : R.Link A)

lemma cut_le (x) : R.cut l x ≤ (R.ob l).full := by
  rw [← cut_top, cut_le_cut]; exact le_top

lemma cut_injective : Function.Injective (R.cut l) :=
  fun _ _ h => le_antisymm ((R.cut_le_cut ..).mp h.le) ((R.cut_le_cut ..).mp h.ge)

def back (u : G.Cut) : P.Cut A := (R.cut_surj l (u := u ⊓ (R.ob l).full) inf_le_right).choose

lemma cut_back_eq (u : G.Cut) : R.cut l (R.back l u) = u ⊓ (R.ob l).full :=
  (R.cut_surj l inf_le_right).choose_spec

lemma cut_back {u : G.Cut} (h : u ≤ (R.ob l).full) : R.cut l (R.back l u) = u := by
  rw [cut_back_eq, inf_of_le_left h]

lemma back_cut (x) : R.back l (R.cut l x) = x :=
  R.cut_injective l (R.cut_back l (R.cut_le ..))

def cutEquiv : P.Cut A ≃o Set.Iic (R.ob l).full where
  toFun x := ⟨_, R.cut_le l x⟩
  invFun u := R.back l u
  left_inv := R.back_cut l
  right_inv u := Subtype.ext (R.cut_back l u.2)
  map_rel_iff' := R.cut_le_cut ..

lemma cut_le_iff (x u) : R.cut l x ≤ u ↔ x ≤ R.back l u := by
  rw [← R.cut_le_cut, cut_back_eq, le_inf_iff, and_iff_left (R.cut_le ..)]

lemma cut_bot : R.cut l ⊥ = ⊥ := bot_unique ((R.cut_le_iff ..).mpr bot_le)

lemma cut_sup (x y) : R.cut l (x ⊔ y) = R.cut l x ⊔ R.cut l y :=
  congrArg Subtype.val ((R.cutEquiv l).map_sup x y)

lemma cut_inf (x y) : R.cut l (x ⊓ y) = R.cut l x ⊓ R.cut l y :=
  congrArg Subtype.val ((R.cutEquiv l).map_inf x y)

lemma rk : (R.ob l).rk = P.rk A := by
  rw [Ob.rk, ← cut_top, len_cut]

lemma gap_cut (x y) : gap (R.cut l x) (R.cut l y) = gap x y := by
  rw [gap_eq, ← cut_inf, len_cut, len_cut, ← gap_eq]

lemma dist_cut (x y) : dist (R.cut l x) (R.cut l y) = dist x y := by
  rw [Cut.dist_eq, dist_eq_d1]
  simp only [d1, gap_cut]

lemma isometry_cut : Isometry (R.cut l) := .of_dist_eq (R.dist_cut l)

lemma lipschitz_back : LipschitzWith 1 (R.back l) :=
  .of_dist_le_mul fun u v => by
    rw [← R.dist_cut l, cut_back_eq, cut_back_eq, NNReal.coe_one, one_mul]
    exact d1_inf_right_le ..

variable (m : R.Link B)

lemma cut_comap (f : S.Hom A B) (y) :
    R.cut l (P.comap f y) = (R.arr l m f).comap (R.cut m y) := by
  obtain ⟨z, hz⟩ := R.cut_surj l (u := (R.arr l m f).comap (R.cut m y))
    (by rw [← R.src l m f]; exact Arr.comap_le_full ..)
  rw [← hz]
  apply congrArg (R.cut l)
  exact eq_of_forall_le_iff fun x => by
    rw [← P.gc, ← R.cut_le_cut m, R.cut_map l m, ← R.cut_le_cut l x z, hz,
      Arr.map_le_iff_le_comap (by rw [src]; exact R.cut_le ..)]

lemma cut_plus (x y) :
    R.cut (R.plus l m) (P.plus x y) = (R.ob l).box (R.ob m) (R.cut l x) (R.cut m y) := by
  rw [Carpet.plus, block, cut_sup, R.cut_map l, R.cut_map m, arr_inl, arr_inr]
  rfl

lemma cut_graph (f) :
    R.cut (R.plus l m) (P.graph f) = (R.arr l m f).graph := by
  rw [graph, R.cut_map l, cut_top, arr_pair, arr_id,
    Arr.graph, src, Arr.im]
  rfl

lemma cut_right (x) :
    R.cut (R.mul l m) (P.right x B) = R.cut l x * (R.ob m).full := by
  rw [← box_top, cut_box, cut_top]

lemma cut_left (y) :
    R.cut (R.mul l m) (P.left A y) = (R.ob l).full * R.cut m y := by
  rw [← top_box, cut_box, cut_top]

lemma cut_elbow (x x' y y') :
    R.cut (R.mul l m) (P.elbow x x' y y') =
      R.cut l x * R.cut m y' ⊔ R.cut l x' * R.cut m y := by
  rw [elbow, cut_sup, cut_box, cut_box]

end

section
variable (l : R.Link A) (m : R.Link B) (n : R.Link C)

lemma arr_flip :
    R.arr (R.plus l m) (R.plus m l) (S.flip A B) = (R.ob l).plusSwap (R.ob m) := by
  have e : S.flip A B = S.pair (S.snd A B) (S.fst A B) := by
    apply S.copair_ext <;> apply S.pair_ext <;>
      simp [Studio.flip, S.pair_comp]
  rw [e, arr_pair, arr_snd, arr_fst]
  rfl

lemma arr_tailFlip :
    R.arr (R.plus l (R.plus m n)) (R.plus l (R.plus n m)) (S.tailFlip A B C) =
      (R.ob l).id ⊞ (R.ob m).plusSwap (R.ob n) := by
  rw [Studio.tailFlip, arr_plusMap, arr_id, arr_flip]

lemma arr_plusAssoc :
    R.arr (R.plus (R.plus l m) n) (R.plus l (R.plus m n)) (S.plusAssoc A B C) =
      (R.ob l).plusAssoc (R.ob m) (R.ob n) := by
  have e : S.plusAssoc A B C =
      S.pair (S.comp (S.fst ..) (S.fst ..))
        (S.pair (S.comp (S.snd ..) (S.fst ..)) (S.snd ..)) := by
    apply S.pair_ext
    case' h₂ => apply S.pair_ext
    all_goals
      simp [Studio.plusAssoc, S.comp_copair, ← S.comp_assoc]
      apply S.copair_ext
      · apply S.copair_ext <;> simp [S.comp_assoc]
      · simp [S.comp_assoc]
  rw [e, arr_pair, arr_pair, R.arr_comp (R.plus l m), R.arr_comp (R.plus l m)]
  simp only [arr_fst, arr_snd, ob_plus]
  rfl

private lemma copair_inv {i : S.Hom A C} {j : S.Hom B C} {p q} (d : S.Double i j p q) :
    d.copair_iso.inv = S.pair p q :=
  d.copair_iso.cancel_left (by rw [d.copair_iso.comp_inv, S.copair_pair, d.sum])

lemma arr_disLeft_inv :
    R.arr (R.mul l (R.plus m n)) (R.plus (R.mul l m) (R.mul l n))
        (S.disLeft_iso A B C).inv =
      (R.ob l).mulPlus (R.ob m) (R.ob n) := by
  have e : (S.disLeft_iso A B C).inv = _ := copair_inv ((S.double B C).whisker A)
  rw [e, arr_pair, arr_whisker, arr_whisker, arr_fst, arr_snd]
  rfl

lemma arr_disRight_inv :
    R.arr (R.mul (R.plus l m) n) (R.plus (R.mul l n) (R.mul m n))
        (S.disRight_iso A B C).inv =
      (R.ob l).plusMul (R.ob m) (R.ob n) := by
  have e : (S.disRight_iso A B C).inv = _ := copair_inv ((S.double A B).tensor C)
  rw [e, arr_pair, arr_tensor, arr_tensor, arr_fst, arr_snd, arr_id]
  rfl

end

end OAI.NumberTheory.BSD.RADCOM.Carpet.Render
