module

public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-!
# External product of Chow classes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Good (pt k)]
variable {X Y Z : Space k} [Good X] [Good Y]

/-- External product (use `Space.prod` square, or any isomorphic choice). -/
def chProd {a : Z ⟶ X} {b : Z ⟶ Y} (s : IsPullback a b (toPt X) (toPt Y)) :
    CH X →ₗ[ℚ] CH Y →ₗ[ℚ] CH Z :=
  Op.actₗ s ∘ₗ ofCH X

variable [ChowPointAPI k] {a : Z ⟶ X} {b : Z ⟶ Y}
variable (s : IsPullback a b (toPt X) (toPt Y))

lemma chProd_graded {i j : ℤ} {x : CH X} {y : CH Y}
    (hx : x ∈ grade X i) (hy : y ∈ grade Y j) :
    chProd s x y ∈ grade Z (i + j) := by
  rw [add_comm, ← sub_neg_eq_add]
  exact ofCH_degree hx s hy

lemma chProd_flip (x : CH X) (y : CH Y) : chProd s.flip y x = chProd s x y := by
  have := (ofCH Y y).exchange (ofCH X x) s.flip (ptClass k)
  rwa [ofCH_eval, ofCH_eval] at this

lemma chProd_pt (x : CH X) :
    chProd (show IsPullback (𝟙 X) (toPt X) (toPt X) (toPt (pt k)) from
      .id_horiz _) x (ptClass k) = x :=
  ofCH_eval x

variable {Y' Z' : Space k} [Good Y'] {a' : Z' ⟶ X} {b' : Z' ⟶ Y'}
variable (t : IsPullback a' b' (toPt X) (toPt Y'))
variable {f : Y' ⟶ Y} {g : Z' ⟶ Z}

omit [Good X] [ChowPointAPI k] in
lemma chProd_push (hf : BProper f)
    (ha : g ≫ a = a') (hb : g ≫ b = b' ≫ f) (x : CH X) (y : CH Y') :
    chProd s x (push f y) = push g (chProd t x y) :=
  (ofCH X x).natural t s hf rfl ha hb y

omit [Good X] [ChowPointAPI k] in
lemma chProd_eval [Good Z] (h : IsPullback b' g f b) (ha : g ≫ a = a')
    (α : Op f) (x : CH X) (y : CH Y) :
    chProd t x (α.eval y) = α.act h (chProd s x y) := by
  subst a'
  exact (ofCH X x).comm α (.of_good _) s (.id_horiz _) h.flip y

lemma ofCH_eval_op (α : Op f) (y : CH Y) :
    ofCH Y' (α.eval y) = (ofCH Y y).thenAs α (Subsingleton.elim _ (toPt Y')) := by
  apply (pt_duality k).ext
  rw [ofCH_eval, Op.thenAs_eval _ _ _ (.of_good _), ofCH_eval]

omit [Good X] in
lemma ofCH_chProd [Good Z] (x : CH X) (y : CH Y) :
    ofCH Z (chProd s x y) =
      (ofCH Y y).thenAs ((ofCH X x).base s) (Subsingleton.elim _ (toPt Z)) := by
  rw [← ofCH_eval_op, Op.base_eval]
  rfl

omit [Good X] in
lemma chProd_assoc [Good Z]
    {W : Space k} [Good W]
    {c : Y' ⟶ Y} {d : Y' ⟶ W} {f : Z' ⟶ Z} {g : Z' ⟶ W}
    (h : IsPullback c d (toPt Y) (toPt W))
    (k' : IsPullback f g (toPt Z) (toPt W))
    (ha : f ≫ a = a') (hb : f ≫ b = b' ≫ c) (hd : b' ≫ d = g)
    (x : CH X) (y : CH Y) (w : CH W) :
    chProd k' (chProd s x y) w = chProd t x (chProd h y w) := by
  have sq : IsPullback b' f c b := by
    refine IsPullback.of_right ?_ hb.symm h.flip
    subst g
    exact k'.flip
  subst a' g
  unfold chProd
  rw [LinearMap.comp_apply, Op.actₗ_apply]
  rw [show (Op.actₗ s ∘ₗ ofCH X) x y = chProd s x y from rfl, ofCH_chProd]
  rw [Op.thenAs_act _ _ (.of_good _) (.of_good _) h sq.flip rfl, Op.base_act]
  rfl

lemma chProd_fundamental_left [Orientation k] [FlatBasic k] {d : ℕ}
    (hx : BFlat (toPt X) d) (y : CH Y) :
    chProd s (fundamental X) y = (flatOp b).eval y := by
  rw [chProd, LinearMap.comp_apply, ofCH_fundamental, Op.actₗ_apply, flatOp_act hx]

omit [ChowPointAPI k] in
lemma fundamental_flat [Orientation k] [FlatBasic k] {d e : ℕ}
    (hy : BFlat (toPt Y) d) (hf : BFlat f e) :
    (flatOp f).eval (fundamental Y) = fundamental Y' := by
  rw [fundamental, fundamental, ← flatOp_thenAs hy hf (Subsingleton.elim _ (toPt Y')),
    Op.thenAs_eval _ _ _ (.of_good _)]

lemma chProd_fundamental [Orientation k] [FlatBasic k] {d e : ℕ}
    (hx : BFlat (toPt X) d) (hy : BFlat (toPt Y) e) :
    chProd s (fundamental X) (fundamental Y) = fundamental Z := by
  have := hx.rep s
  rw [chProd_fundamental_left s hx, fundamental_flat hy (hx.base s)]

end OAI.NumberTheory.Langlands.AG
