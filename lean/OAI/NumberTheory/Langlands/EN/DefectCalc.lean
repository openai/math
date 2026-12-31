module

public import OAI.NumberTheory.Langlands.EN.Defect
public import OAI.NumberTheory.Langlands.GradeDefs
import OAI.NumberTheory.Langlands.EN.Grade
import Mathlib.Tactic.LinearCombination

/-!
# Defect calculus

Entropy (strong) subadditivity via grades. Triangle inequality for
composable defects via first forming a column defect. Row and column
bounds; products and transport. See `Wv:gates:defect`.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {S A B C : Lab K}

section Entropy

lemma entropy_grade_fst_le (x : State G (A.prod B)) (p : Piece A C) :
    entropy p (grade x).1 ≤ entropy (p.comp (.fst ..)) x := by
  have h := entropy_grade_le x p (.empty _)
  rw [entropy_empty, add_zero] at h
  refine h.trans_eq (entropy_eq _ _ (fun a b => ?_) _)
  rw [Piece.prod_eq_iff]; simp

/-- Subadditivity (`Wv:gates:entropy2`). Test with grades along the
joint reading; then apply subadditivity for the quotient product. -/
lemma entropy_subadd (p : Piece S (A.prod B)) (x : State G S) :
    entropy p x ≤ entropy ((Piece.fst ..).comp p) x + entropy ((Piece.snd ..).comp p) x := by
  let z := push p.coord x
  have h {C} (q : Piece (A.prod B) C) : entropy q (grade z).1 ≤ entropy (q.comp p) x :=
    (entropy_grade_fst_le z q).trans_eq (entropy_push_of _ _ _ (fun _ _ => Iff.rfl) x)
  have he := entropy_fst_plus_snd (grade z).1
  rw [lon_grade_fst, neg_neg, entropy_coord] at he
  exact he.trans (add_le_add (h _) (h _))

/-- Strong subadditivity in exhausting coordinates
(`Wv:gates:entropy3`). Last factor is common. -/
lemma entropy_strong (x : State G (A.prod (B.prod C))) :
    entropy ((Piece.snd ..).comp (.snd ..)) x - lon x ≤
      entropy ((Piece.all _).prod (.snd ..)) x + entropy (.snd ..) x := by
  let e := (Gate.assoc A B C).symm.trans (.swap ..)
  let z := push e x
  have h₁ := entropy_grade_le z (.all _) (.fst ..)
  rw [entropy_all, entropy_push_of e ((Piece.all _).prod (.snd ..)) _
    (fun _ _ => by rw [Piece.prod_eq_iff, Piece.prod_eq_iff]; exact and_comm)] at h₁
  have h₂ := entropy_grade_le z (.all _) (.snd ..)
  rw [entropy_all, entropy_push_of e (.snd ..) _
    (fun _ _ => by rw [Piece.prod_eq_iff, Piece.snd_apply, Piece.snd_apply, Prod.ext_iff]; exact and_comm)] at h₂
  have he : -lon (grade z).1 = entropy ((Piece.snd ..).comp (.snd ..)) x := by
    rw [lon_grade_fst, neg_neg]
    exact entropy_push_of e _ _ (fun _ _ => Iff.rfl) x
  have hl : lon (grade z).1 + lon (grade z).2 = lon x := (lon_grade z).trans (lon_push ..)
  linear_combination h₁ + h₂ + entropy_fst_plus_snd (grade z).2 - he + hl

lemma entropy_relabel (p : Piece A B) (e : Gate B C) (x : State G A) :
    entropy (p.relabel e) x = entropy p x :=
  entropy_eq (p.relabel e) p (fun _ _ => e.injective.eq_iff) _

end Entropy

section Transport

lemma defect_transport (T U : ALab K) (f : Map A T.lab) (g : Map B U.lab)
    (e : Gate A B) (i : Gate T.lab U.lab)
    (h : ∀ (a : A) (b : T), i (b + (f a : T)) = (i b : U) + (g (e a) : U))
    (x : State G A) (y : State G T.lab) :
    defect U g (push e x) (push i y) = defect T f x y := by
  have he (z) : diffPiece U g (e.prod i z) = i (diffPiece T f z) := by
    rw [diffPiece_apply, diffPiece_apply, sub_eq_iff_eq_add]
    simpa only [sub_add_cancel] using! h z.1 ((z.2 : T) - (f z.1 : T))
  rw [defect_eq, defect_eq, lon_push, ← push_prod,
    entropy_push_of _ (diffPiece T f) _ (fun _ _ => by rw [he, he, i.injective.eq_iff])]

lemma defect_push (T : ALab K) (g : Map B T.lab) (e : Gate A B)
    (x : State G A) (y : State G T.lab) :
    defect T g (push e x) y = defect T (g.comp e.toMap) x y := by
  simpa only [push_refl] using
    defect_transport T T (g.comp e.toMap) g e (.refl _) (fun _ _ => rfl) x y

lemma defect_neg_right (T : ALab K) (f : Map A T.lab) (x : State G A) (y : State G T.lab) :
    defect T (valueNeg T f) x y = defect T f x (push (negGate T) y) := by
  symm
  simpa only [push_refl] using
    defect_transport T T (valueNeg T f) f (.refl _) (negGate T)
      (by intro a b; simp; exact add_comm (f a : T) _) x y

lemma defect_neg_left (S T : ALab K) (f : S.Hom T) (x : State G S.lab) (y : State G T.lab) :
    defect T (valueNeg T f.toMap) x y = defect T f.toMap (push (negGate S) x) y := by
  have he : f.toMap.comp (negGate S).toMap = valueNeg T f.toMap :=
    Map.ext (map_neg f)
  rw [defect_push, he]

lemma IsEven.defect_neg_right {T : ALab K} {y : State G T.lab} (h : IsEven T y)
    (f : Map A T.lab) (x : State G A) :
    defect T (valueNeg T f) x y = defect T f x y := by
  rw [EN.defect_neg_right, h.eq]

lemma IsEven.defect_neg_left {S : ALab K} {x : State G S.lab} (h : IsEven S x)
    (T : ALab K) (f : S.Hom T) (y : State G T.lab) :
    defect T (valueNeg T f.toMap) x y = defect T f.toMap x y := by
  rw [EN.defect_neg_left, h.eq]

lemma defect_zero_map (T : ALab K) (x : State G A) (y : State G T.lab) :
    defect T (.const A T.lab (0 : T)) x y = 0 :=
  (emit_zero ..).defect_zero

lemma defect_prod (T U : ALab K) (f : Map A T.lab) (g : Map B U.lab)
    (x : State G A) (y : State G T.lab) (u : State G B) (v : State G U.lab) :
    defect (T.prod U) (f.prod g) (x ⊗ₑ u) (y ⊗ₑ v) = defect T f x y + defect U g u v := by
  rw [defect_eq, defect_eq, defect_eq, lon_tens, ← push_shuffle,
    entropy_push_of _ ((diffPiece T f).prod (diffPiece U g)) _ (fun _ _ => Iff.rfl),
    entropy_prod, add_add_add_comm]

lemma defect_snd (T : ALab K) (f : Map A T.lab)
    (x : State G A) (y : State G T.lab) (z : State G B) :
    defect T (f.comp (.snd ..)) (z ⊗ₑ x) y = defect T f x y := by
  rw [defect_eq, defect_eq, ← push_assoc_symm,
    entropy_push_of _ ((diffPiece T f).comp (.snd ..)) _ (fun _ _ => Iff.rfl),
    entropy_comp_snd]

lemma defect_fst (T : ALab K) (f : Map A T.lab)
    (x : State G A) (y : State G T.lab) (z : State G B) :
    defect T (f.comp (.fst ..)) (x ⊗ₑ z) y = defect T f x y := by
  rw [← push_swap, defect_push]
  exact defect_snd ..

end Transport

section Column

variable (T U : ALab K) (f : Map A T.lab) (g : Map A U.lab)
  (x : State G A) (y : State G T.lab) (z : State G U.lab)

/-- Difference of the target pair against a column. -/
@[expose]
def diffColumn : Piece (A.prod (T.lab.prod U.lab)) (T.lab.prod U.lab) :=
  diffPiece (T.prod U) (f.pair g)

lemma diffColumn_apply (a : A) (b : T) (c : U) :
    diffColumn T U f g (a,b,c) = (b - (f a : T), c - (g a : U)) := by
  rw [diffColumn, diffPiece_apply]
  rfl

lemma defect_pair_eq : defect (T.prod U) (f.pair g) x (y ⊗ₑ z) =
    entropy (diffColumn T U f g) (x ⊗ₑ y ⊗ₑ z) + (lon y + lon z) := by
  rw [defect_eq, diffColumn, lon_tens]

lemma entropy_diffColumn_fst :
    entropy ((Piece.fst ..).comp (diffColumn T U f g)) (x ⊗ₑ y ⊗ₑ z) =
      entropy (diffPiece T f) (x ⊗ₑ y) := by
  rw [← push_assoc,
    entropy_push_of _ ((diffPiece T f).comp (.fst ..)) _ (fun _ _ => Iff.rfl), entropy_comp_fst]

lemma entropy_diffColumn_snd :
    entropy ((Piece.snd ..).comp (diffColumn T U f g)) (x ⊗ₑ y ⊗ₑ z) =
      entropy (diffPiece U g) (x ⊗ₑ z) := by
  rw [← push_swap12,
    entropy_push_of _ ((diffPiece U g).comp (.snd ..)) _ (fun _ _ => Iff.rfl), entropy_comp_snd]

lemma defect_column_le :
    defect (T.prod U) (f.pair g) x (y ⊗ₑ z) ≤ defect T f x y + defect U g x z := by
  have h := entropy_subadd (diffColumn T U f g) (x ⊗ₑ y ⊗ₑ z)
  rw [entropy_diffColumn_fst, entropy_diffColumn_snd] at h
  rw [defect_pair_eq, defect_eq, defect_eq]
  linear_combination h

lemma snd_le_defect_column :
    defect U g x z ≤ defect (T.prod U) (f.pair g) x (y ⊗ₑ z) := by
  let e : Gate (A.prod (T.lab.prod U.lab)) (A.prod (T.lab.prod U.lab)) :=
    (shear (T.prod U) (f.pair g)).symm
  let k := (Piece.all A).prod (.snd T.lab U.lab)
  have h : entropy k (push e (x ⊗ₑ y ⊗ₑ z)) = -(lon x + lon z) := by
    have he (a) : k (e a) = (shear U g).symm (k a) := rfl
    rw [entropy_push_of _ k _ (fun _ _ => by rw [he, he, (shear U g).symm.injective.eq_iff])]
    dsimp [k]
    rw [entropy_prod, entropy_all, entropy_snd, neg_add]
  have he := entropy_strong (push e (x ⊗ₑ y ⊗ₑ z))
  rw [h, lon_push, lon_tens, lon_tens,
    entropy_push_of _ ((Piece.snd ..).comp (diffColumn T U f g)) _ (fun _ _ => Iff.rfl),
    entropy_diffColumn_snd,
    entropy_push_of _ (diffColumn T U f g) _ (fun _ _ => Iff.rfl)] at he
  rw [defect_pair_eq, defect_eq]
  linear_combination he

lemma fst_le_defect_column :
    defect T f x y ≤ defect (T.prod U) (f.pair g) x (y ⊗ₑ z) := by
  have h := defect_transport (T.prod U) (U.prod T) (f.pair g) (g.pair f)
    (.refl _) (.swap T.lab U.lab) (fun _ _ => rfl) x (y ⊗ₑ z)
  rw [push_refl, push_swap] at h
  exact (snd_le_defect_column ..).trans_eq h

lemma defect_inl :
    defect (T.prod U) (f.pair (.const _ U.lab (0 : U))) x (y ⊗ₑ z) = defect T f x y := by
  refine le_antisymm ((defect_column_le ..).trans_eq ?_) (fst_le_defect_column ..)
  rw [defect_zero_map, add_zero]

lemma defect_inr :
    defect (T.prod U) ((Map.const _ T.lab (0 : T)).pair g) x (y ⊗ₑ z) = defect U g x z := by
  refine le_antisymm ((defect_column_le ..).trans_eq ?_) (snd_le_defect_column ..)
  rw [defect_zero_map, zero_add]

lemma defect_comp (g : T.Hom U) :
    defect U (g.toMap.comp f) x z ≤ defect T f x y + defect U g.toMap y z := by
  let p := diffColumn T U f (g.toMap.comp f)
  let q := p.relabel (shear U g.toMap).symm
  have he (a : A) (b : T) (c : U) : (q (a,b,c)).2 = c - g b := by
    dsimp only [q, p]
    rw [Piece.relabel_apply, diffColumn_apply, shear_symm_apply]
    change c - g (f a) - g (b - (f a : T)) = c - g b
    rw [map_sub, sub_sub_sub_cancel_right]
  have h := entropy_subadd q (x ⊗ₑ y ⊗ₑ z)
  rw [entropy_relabel,
    entropy_eq ((Piece.fst ..).comp q) ((Piece.fst ..).comp p) (fun _ _ => Iff.rfl),
    entropy_eq ((Piece.snd ..).comp q) ((diffPiece U g.toMap).comp (.snd ..)),
    entropy_comp_snd] at h
  · refine (snd_le_defect_column T U f (g.toMap.comp f) x y z).trans ?_
    dsimp only [p] at h
    rw [entropy_diffColumn_fst] at h
    rw [defect_pair_eq, defect_eq, defect_eq]
    linear_combination h
  · rintro ⟨a,b,c⟩ ⟨a',b',c'⟩
    simp [he]

end Column

lemma gapD_triangle (T : ALab K) (x y z : State G T.lab) :
    gapD T z x ≤ gapD T z y + gapD T y x := by
  rw [add_comm]
  exact defect_comp T T (.id _) x y z (.id T)

section Row

variable (T : ALab K) (f : Map A T.lab) (g : Map B T.lab)
  (x : State G A) (y : State G B) (z : State G T.lab)

lemma defect_row :
    max (defect T f x z) (defect T g y z) ≤ defect T (valueRow T f g) (x ⊗ₑ y) z ∧
    defect T (valueRow T f g) (x ⊗ₑ y) z ≤ defect T f x z + defect T g y z := by
  let e := ((Gate.assoc ..).symm.trans (shear T (valueRow T f g)).symm).trans (.assoc ..)
  have he (a : A) (b : B) (c : T) :
      e (a,b,c) = (a,b,c - ((f a : T) + (g b : T))) := by rw [sub_eq_add_neg]; rfl
  let w := push e (x ⊗ₑ y ⊗ₑ z)
  let p := (Piece.all A).prod (.snd B T.lab)
  let q := Piece.snd A (B.prod T.lab)
  let r := (Piece.snd ..).comp q
  have dr : defect T (valueRow T f g) (x ⊗ₑ y) z = entropy r w + lon z := by
    dsimp only [w, e]
    rw [push_trans, push_trans, push_assoc_symm,
      entropy_push_of _ (.snd ..) _ (fun _ _ => Iff.rfl), defect, entropy_snd, sub_neg_eq_add]
  have lp : entropy p w = -lon x + entropy (diffPiece T g) (y ⊗ₑ z) := by
    let P := (Piece.all A).prod (diffPiece T g)
    have hp (u) : p (e u) = (shear T f).symm (P u) := by
      obtain ⟨a,b,c⟩ := u
      rw [he, shear_symm_apply]
      dsimp only [P]
      rw [Piece.prod_apply, Piece.prod_apply, diffPiece_apply]
      exact Prod.ext rfl (sub_add_eq_sub_sub_swap _ _ _)
    refine (entropy_push_of e P p
      (fun _ _ => by rw [hp, hp, (shear T f).symm.injective.eq_iff]) _).trans ?_
    rw [entropy_prod, entropy_all]
  have lq : entropy q w = -lon y + entropy (diffPiece T f) (x ⊗ₑ z) := by
    let Q := (Piece.all B).prod (diffPiece T f)
    have hq (u) : q (e (Gate.swap12 B A T.lab u)) = (shear T g).symm (Q u) := by
      obtain ⟨b,a,c⟩ := u
      change q (e (a,b,c)) = _
      rw [he, shear_symm_apply]
      dsimp only [Q]
      rw [Piece.prod_apply, diffPiece_apply]
      exact Prod.ext rfl (sub_add_eq_sub_sub ..)
    dsimp only [w]
    rw [← push_swap12, ← push_trans, entropy_push_of _ Q q
      (fun _ _ => by simp only [Gate.trans_apply, hq, (shear T g).symm.injective.eq_iff]),
      entropy_prod, entropy_all]
  rw [dr, defect_eq, defect_eq, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hf : entropy ((Piece.fst ..).comp q) w = -lon y :=
      (entropy_push_of e ((Piece.fst ..).comp (.snd ..)) _ (fun _ _ => Iff.rfl) _).trans (by
        rw [entropy_comp_snd, entropy_fst])
    have h := entropy_subadd q w
    rw [lq, hf] at h
    dsimp only [r]
    linear_combination h
  · have hg : entropy ((Piece.fst ..).comp p) w = -lon x :=
      (entropy_push_of e (.fst ..) _ (fun _ _ => Iff.rfl) _).trans (entropy_fst ..)
    have h := entropy_subadd p w
    rw [lp, hg, entropy_eq ((Piece.snd ..).comp p) r (fun _ _ => Iff.rfl)] at h
    linear_combination h
  · have h : entropy r w - lon w ≤ entropy p w + entropy q w := entropy_strong w
    rw [lp, lq, lon_push, lon_tens, lon_tens] at h
    linear_combination h

lemma defect_row_le : defect T (valueRow T f g) (x ⊗ₑ y) z ≤ defect T f x z + defect T g y z :=
  (defect_row ..).2

end Row

end OAI.NumberTheory.Langlands.EN
