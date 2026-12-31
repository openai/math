module

public import OAI.NumberTheory.Langlands.FlagGrade
public import OAI.NumberTheory.Langlands.EN.Defect
import Mathlib.Tactic.LinearCombination

/-!
# Flag theorem: transfer

Transfer of displacement, defect and emissions under grading; cap bounds.
See `Wflag:prop:EN1-grade`, `Wv:gates:flagtheorem`.
For simultaneous transfer along two flags we allow a general value map
compatible with the flags (intertwines shifts and respects quotients; the
induced kernel map is additive but the quotient map need not be).
Target kernel restriction also works without caps and from an arbitrary label.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K}
  {S S' S'' : Lab K} {T T' T'' : ALab K}

/-- Both displacement and defect drop from one arrow test to another. -/
structure ArrowDrop (T : ALab K) (f : Map S T.lab) (x : State G S) (y : State G T.lab)
    (T' : ALab K) (f' : Map S' T'.lab) (x' : State G S') (y' : State G T'.lab) : Prop where
  disp_le : disp T' f' x' y' ≤ disp T f x y
  defect_le : defect T' f' x' y' ≤ defect T f x y

/-- Splitting bound for an arrow test. -/
structure ArrowPairDrop (T : ALab K) (f : Map S T.lab) (x : State G S) (y : State G T.lab)
    (T' : ALab K) (f' : Map S' T'.lab) (x' : State G S') (y' : State G T'.lab)
    (T'' : ALab K) (f'' : Map S'' T''.lab) (x'' : State G S'') (y'' : State G T''.lab) : Prop where
  disp_sq_le : disp T' f' x' y' ^ 2 + disp T'' f'' x'' y'' ^ 2 ≤ disp T f x y ^ 2
  defect_le : defect T' f' x' y' + defect T'' f'' x'' y'' ≤ defect T f x y

variable {f : Map S T.lab} {x : State G S} {y : State G T.lab}
  {f' : Map S' T'.lab} {x' : State G S'} {y' : State G T'.lab}
  {f'' : Map S'' T''.lab} {x'' : State G S''} {y'' : State G T''.lab}

lemma ArrowDrop.emit (h : ArrowDrop T f x y T' f' x' y') (k : Emit T f x y) : Emit T' f' x' y' :=
  disp_eq_zero.mp (le_antisymm (h.disp_le.trans_eq k.disp_zero) (disp_nonneg ..))

lemma ArrowDrop.refl (T : ALab K) (f : Map S T.lab) (x : State G S) (y : State G T.lab) :
    ArrowDrop T f x y T f x y := ⟨le_rfl, le_rfl⟩

lemma ArrowDrop.trans (h : ArrowDrop T f x y T' f' x' y') (k : ArrowDrop T' f' x' y' T'' f'' x'' y'') :
    ArrowDrop T f x y T'' f'' x'' y'' :=
  ⟨k.disp_le.trans h.disp_le, k.defect_le.trans h.defect_le⟩

variable (h : ArrowPairDrop T f x y T' f' x' y' T'' f'' x'' y'')
include h

lemma ArrowPairDrop.fst : ArrowDrop T f x y T' f' x' y' where
  disp_le := (sq_le_sq₀ (disp_nonneg ..) (disp_nonneg ..)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans h.disp_sq_le)
  defect_le := (le_add_of_nonneg_right (defect_nonneg ..)).trans h.defect_le

lemma ArrowPairDrop.snd : ArrowDrop T f x y T'' f'' x'' y'' where
  disp_le := (sq_le_sq₀ (disp_nonneg ..) (disp_nonneg ..)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans h.disp_sq_le)
  defect_le := (le_add_of_nonneg_left (defect_nonneg ..)).trans h.defect_le

lemma ArrowPairDrop.emit (k : Emit T f x y) : Emit T' f' x' y' ∧ Emit T'' f'' x'' y'' :=
  ⟨h.fst.emit k, h.snd.emit k⟩

end OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.ALab.Flag

open EN Lab

variable {K : LabelKit} {G : Geo K} {A L Q A' L' Q' : ALab K}
  {f : Flag A L Q} {g : Flag A' L' Q'}

/-- A map respecting the flags. -/
structure Respects (f : Flag A L Q) (g : Flag A' L' Q') (v : Map L.lab L'.lab)
    (w : Map Q.lab Q'.lab) (k : Map A.lab A'.lab) : Prop where
  quotient : ∀ a, g.p (v a) = w (f.p a)
  shift : ∀ a : L, ∀ b : A, v (a + f.i b) = (v a : L') + g.i (k b)

lemma respects_hom (f : Flag A L Q) (g : Flag A' L' Q') (v : L.Hom L')
    (w : Map Q.lab Q'.lab) (k : Map A.lab A'.lab)
    (hp : ∀ a, g.p (v a) = w (f.p a)) (hi : ∀ b, v (f.i b) = g.i (k b)) :
    f.Respects g v.toMap w k :=
  ⟨hp, fun _ _ => (map_add v _ _).trans (by rw [hi]; rfl)⟩

lemma entropy_target_grades (f : Flag A L Q) (g : Flag A' L' Q')
    (z : State G (L.lab.prod L'.lab)) :
    entropy (.snd Q.lab Q'.lab) ((f.prod g).quot z) +
      entropy (.snd A.lab A'.lab) ((f.prod g).ker z) ≤
      entropy (.snd ..) z := by
  refine (entropy_grade_le (push (f.prod g).coord z) (.snd Q.lab Q'.lab) (.snd A.lab A'.lab)).trans_eq ?_
  refine entropy_push_of _ _ _ (fun a b => ?_) z
  rw [prod_coord_apply, prod_coord_apply]
  exact g.coord.injective.eq_iff.symm

section Joint

variable [Control G] [Split G] {v : Map L.lab L'.lab} {w : Map Q.lab Q'.lab} {k : Map A.lab A'.lab}
  {x : State G L.lab} {y : State G L'.lab}

lemma Respects.transfer (h : f.Respects g v w k) (hx : Capped L x) (hy : Capped L' y) :
    ArrowPairDrop L' v x y Q' w (f.quot x) (g.quot y) A' k (f.ker x) (g.ker y) := by
  have he : (f.prod g).quot (push (shear L' v).symm (x ⊗ₑ y)) =
        push (shear Q' w).symm ((f.prod g).quot (x ⊗ₑ y)) ∧
      (f.prod g).ker (push (shear L' v).symm (x ⊗ₑ y)) =
        push (shear A' k).symm ((f.prod g).ker (x ⊗ₑ y)) := by
    refine (f.prod g).grades_push _ _ _ _ ?_ ?_ (hx.prod hy)
    · rintro ⟨a,b⟩
      rw [shear_symm_apply, shear_symm_apply]
      refine Prod.ext rfl ?_
      change g.p (b - (v a : L')) = g.p b - (w (f.p a) : Q')
      rw [map_sub, h.quotient]
    · rintro ⟨a,b⟩ ⟨c,d⟩
      rw [shear_symm_apply, shear_symm_apply, shear_symm_apply]
      refine Prod.ext rfl ?_
      change b + g.i d - (v (a + f.i c) : L') = b - (v a : L') + g.i (d - (k c : A'))
      rw [h.shift, map_sub, add_sub_add_comm]
  constructor
  · have d := (f.prod g).dist_sq_grades (push (shear L' v).symm (x ⊗ₑ y)) (x ⊗ₑ y)
    rw [he.1, he.2, quot_prod, ker_prod] at d
    unfold disp
    rw [← displacement_symm, ← displacement_symm (shear A' k),
      ← displacement_symm (shear L' v)]
    exact d
  · have t := entropy_target_grades f g (push (shear L' v).symm (x ⊗ₑ y))
    rw [he.1, he.2, quot_prod, ker_prod] at t
    simp only [defect, entropy_snd]
    linear_combination t + lon_grades g y

lemma transfer_id (f : Flag A L Q) {z : State G L.lab}
    (hx : Capped L x) (hz : Capped L z) :
    ArrowPairDrop L (.id _) x z
      Q (.id _) (f.quot x) (f.quot z) A (.id _) (f.ker x) (f.ker z) :=
  Respects.transfer (f := f) (g := f) ⟨fun _ => rfl, fun _ _ => rfl⟩ hx hz

lemma _root_.OAI.NumberTheory.Langlands.EN.Caps.grades {l u : ℝ} (h : Caps L x l u) (f : Flag A L Q) :
    Caps Q (f.quot x) l u ∧ Caps A (f.ker x) l u := by
  have hl := (f.transfer_id h.capped (caps_anchor _ _ l).capped).emit h.low
  have hu := (f.transfer_id (caps_anchor _ _ u).capped h.capped).emit h.high
  rw [quot_anchor, ker_anchor] at hl hu
  exact ⟨⟨h.le, hl.1, hu.1⟩, ⟨h.le, hl.2, hu.2⟩⟩

lemma _root_.OAI.NumberTheory.Langlands.EN.Capped.quot (h : Capped L x) (f : Flag A L Q) : Capped Q (f.quot x) := by
  obtain ⟨_,_,h⟩ := h
  exact (h.grades f).1.capped

lemma _root_.OAI.NumberTheory.Langlands.EN.Capped.ker (h : Capped L x) (f : Flag A L Q) : Capped A (f.ker x) := by
  obtain ⟨_,_,h⟩ := h
  exact (h.grades f).2.capped

lemma source_ker_of (f : Flag A L Q) (v : Map L.lab L'.lab) (k : Map A.lab L'.lab)
    (hi : ∀ a : L, ∀ b : A, v (a + f.i b) = (v a : L') + (k b : L'))
    (hx : Capped L x) (hy : Capped L' y) :
    ArrowDrop L' v x y L' k (f.ker x) y := by
  have h : f.Respects (full L') v (.const _ _ ()) k := ⟨fun _ => rfl, hi⟩
  simpa only [full_ker] using (h.transfer hx hy).snd

lemma source_ker (f : Flag A L Q) (v : L.Hom L') (hx : Capped L x) (hy : Capped L' y) :
    ArrowDrop L' v.toMap x y L' (v.toMap.comp f.i.toMap) (f.ker x) y :=
  f.source_ker_of _ _ (fun _ _ => map_add v ..) hx hy

lemma target_quot (g : Flag A' L' Q') (v : Map L.lab L'.lab)
    (hx : Capped L x) (hy : Capped L' y) :
    ArrowDrop L' v x y Q' (g.p.toMap.comp v) x (g.quot y) := by
  have h : (bot L).Respects g v (g.p.toMap.comp v) (.const _ _ (0 : A')) := by
    refine ⟨fun _ => rfl, fun a _ => ?_⟩
    change v (a+0) = (v a : L') + g.i 0
    rw [add_zero, map_zero, add_zero]
  simpa only [bot_quot] using (h.transfer hx hy).fst

end Joint

variable [Split G]

lemma source_quot (f : Flag A L Q) (T : ALab K) (w : Map Q.lab T.lab)
    (x : State G L.lab) (y : State G T.lab) :
    ArrowDrop T (w.comp f.p.toMap) x y T w (f.quot x) y := by
  have R := splitRetraction_grade G
  constructor
  · have h := R.test_fst (push f.coord x) T w y
    have he : (w.comp (.fst ..)).comp f.coord.toMap = w.comp f.p.toMap :=
      Map.ext (fun a => congrArg w (f.coord_fst a))
    rwa [disp_push, he] at h
  · let z := push (.swap23 ..) (push f.coord x ⊗ₑ y)
    have h := entropy_grade_le z (diffPiece T w) (.empty _)
    have c := ((Carries.of_push f.coord x).prod (.refl y)).trans (.of_push (.swap23 ..) _)
    have e := c.entropy_eq (diffPiece T (w.comp f.p.toMap)) ((diffPiece T w).prod (.empty _))
      (by intro a b; rw [Piece.prod_eq_iff]; simp)
    rw [entropy_empty, add_zero, ← e] at h
    rw [show grade z = (f.quot x ⊗ₑ y, f.ker x) from R.append_fst (push f.coord x) y] at h
    rw [defect_eq, defect_eq]
    exact add_le_add_left h _

lemma target_ker (f : Flag A L Q) {S : Lab K} (k : Map S A.lab)
    (x : State G S) (y : State G L.lab) :
    ArrowDrop L (f.i.toMap.comp k) x y A k x (f.ker y) := by
  have R := splitRetraction_grade G
  let z := push (.swap12 ..) (x ⊗ₑ push f.coord y)

  have c := ((Carries.refl x).prod (.of_push f.coord y)).trans (.of_push (.swap12 ..) _)
  have hg : grade z = (f.quot y, x ⊗ₑ f.ker y) := R.prepend_snd (push f.coord y) x
  constructor
  · have h := R.disp_snd_le z (shear A k)
    rw [hg] at h
    refine h.trans_eq (c.displacement_eq ?_).symm
    rintro ⟨a,b⟩
    change ((f.coord ((b : L) + f.i (k a))).1, a, (f.coord ((b : L) + f.i (k a))).2) =
      ((f.coord b).1, a, ((f.coord b).2 : A) + (k a : A))
    rw [coord_add_i, coord_fst]
  · have h := entropy_grade_le z (.all _) (diffPiece A k)
    have eqn (a : S) (b : L) : f.coord (b - f.i (k a)) =
        ((f.coord b).1, ((f.coord b).2 : A) - (k a : A)) := by
      rw [sub_eq_add_neg, ← map_neg, coord_add_i, coord_fst, sub_eq_add_neg]
    have e := c.entropy_eq (diffPiece L (f.i.toMap.comp k)) ((Piece.all _).prod (diffPiece A k))
      (by
        rintro ⟨a,b⟩ ⟨a',b'⟩
        simp only [Piece.prod_apply, Piece.all_apply, diffPiece_apply]
        change ((b : L) - f.i (k a) = (b' : L) - f.i (k a')) ↔ _
        rw [← f.coord.injective.eq_iff, eqn, eqn]
        rfl)
    rw [hg, entropy_all, ← e] at h
    dsimp only at h
    rw [defect_eq, defect_eq]
    linear_combination h + lon_grades f y

end OAI.NumberTheory.Langlands.ALab.Flag

namespace OAI.NumberTheory.Langlands.ALab.Flag

variable {K : LabelKit} {A L Q T : ALab K} (f : Flag A L Q)

lemma exists_factor_p (v : L.Hom T) (h : ∀ a, v (f.i a) = 0) :
    ∃ w : Q.Hom T, ∀ z, v z = w (f.p z) := by
  let w (q : Q) := v (f.σ q)
  have e (z : L) : v z = w (f.p z) := by
    simpa only [map_add, h, add_zero] using (congrArg v (f.decomp z)).symm
  refine ⟨⟨{ toFun := w, map_zero' := ?_, map_add' := ?_ }, v.isMap.comp f.σ.isMap⟩, e⟩
  · simpa using (e 0).symm
  · intro x y
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    rw [← map_add, ← e, ← e, ← e, map_add]

lemma exists_factor_i (v : T.Hom L) (h : ∀ z, f.p (v z) = 0) :
    ∃ k : T.Hom A, ∀ z, v z = f.i (k z) := by
  let k (z : T) := (f.coord (f.σ 0 + v z)).2
  have e (z : T) : v z = f.i (k z) := by
    have d := f.decomp (f.σ 0 + v z)
    rw [map_add, sec, h, add_zero] at d
    exact add_left_cancel d.symm
  have m : Lab.IsMap T.lab A.lab k :=
    (f.coord.isMap.comp ((Lab.IsMap.const _ _ (f.σ 0)).add L v.isMap)).snd_comp
  refine ⟨⟨{ toFun := k, map_zero' := ?_, map_add' := ?_ }, m⟩, e⟩
  · apply f.injective
    rw [← e, map_zero, map_zero]
  · intro x y
    apply f.injective
    rw [← e, map_add, map_add, ← e, ← e]

lemma exists_respects {A' L' Q' : ALab K} (g : Flag A' L' Q') (v : L.Hom L')
    (h : ∀ a, g.p (v (f.i a)) = 0) :
    ∃ w : Q.Hom Q', ∃ k : A.Hom A',
      (∀ a, g.p (v a) = w (f.p a)) ∧ (∀ b, v (f.i b) = g.i (k b)) ∧
      f.Respects g v.toMap w.toMap k.toMap := by
  obtain ⟨w, hw⟩ := f.exists_factor_p (g.p.comp v) h
  obtain ⟨k, hk⟩ := g.exists_factor_i (v.comp f.i) h
  exact ⟨w, k, hw, hk, respects_hom f g v _ _ hw hk⟩

end OAI.NumberTheory.Langlands.ALab.Flag
