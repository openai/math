module

public import OAI.NumberTheory.Langlands.AG.Op.Poincare

/-! # Return transform and sweep identity -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {L Y D A : Space k} {p : D ⟶ A} {a : A ⟶ L} {q : D ⟶ Y}
variable {θ : Op a} {β : Op (prod.lift q (p ≫ a))}
variable {d e : ℤ} (h : θ.Strong d) (b : β.Calibrated e) (y : BRep Y.toPt)
variable {Z D' : Space k} {g : Z ⟶ Y} {r : D' ⟶ D} {q' : D' ⟶ Z}

omit [BM (Space k)] [Biv (Space k)] in
private lemma change_cart :
    IsPullback (prod.fst (X := Z)) (prod.map g (𝟙 L)) g prod.fst :=
  .of_bot (prod.isPullback ..) rfl (prod.isPullback ..)

include h b y
lemma poincare_post {p' : D' ⟶ A} {β' : Op (prod.lift q' (p' ≫ a))}
    (b' : β'.Calibrated e) (hg : BProper g) (er : r ≫ p = p')
    (s : IsPullback r (prod.lift q' (p' ≫ a)) (prod.lift q (p ≫ a))
      (prod.map g (𝟙 L)))
    (eb : β.base s = β') (x : Op Z.toPt) :
    poincare θ β (x.post g rfl) = (poincare θ β' x).post r er := by
  have z : BRep Z.toPt := hg.rep.comp y
  have t := change_cart (g := g) (L := L)

  have er' : r ≫ p ≫ a = p' ≫ a := by subst p'; rfl
  apply h.injective (poincare_rep h b y) rfl
  dsimp only
  erw [thenAs_post _ _ h.rep ((hg.base t).base s.flip) (poincare_rep h b y)
    er rfl rfl er', poincare_rule h b y, poincare_rule h b' z,
    post_base _ hg y _ t rfl (prod.isPullback Z L),
    post_thenAs _ _ (hg.base t) (y.base (prod.isPullback Y L)) b.rep s
      rfl rfl rfl er', eb]
  rfl

/-- Sweep identity with incidence support kept. `S` a correspondence between
arenas `A` and `A'`, with classes for both directions satisfying transpose
duality. `Z` an enhancement of the mark by the correspondence datum;
`D'` then enhances `D` equally well on the mark side or the arena side.
Assume compatibility `co` of correspondence actions on `D` these two ways.

Sweep the marked operation by the correspondence and then take Poincaré:
this agrees with taking Poincaré first and sweeping across the arena.
-/
lemma poincare_sweep {A' S : Space k} {a' : A' ⟶ L} {p' : D' ⟶ A'}
    {θ' : Op a'} {β' : Op (prod.lift q' (p' ≫ a'))}
    {d' : ℤ} (h' : θ'.Strong d') (b' : β'.Calibrated e)
    {u : S ⟶ A} {v : S ⟶ A'} {m : D' ⟶ S}
    (hu : BRep u) (hv : BRep v) (hg : BRep g)
    (square : IsPullback r m p u) (ep : m ≫ v = p')
    (comm : u ≫ a = v ≫ a')
    (t : IsPullback r (prod.lift q' (p' ≫ a')) (prod.lift q (p ≫ a))
      (prod.map g (𝟙 L)))
    (eb : β.base t = β')
    (t' : IsPullback q' r g q)
    {forward : Op u} {back : Op v} {dir : Op g}
    (tr : θ.thenAs forward comm = θ'.thenAs back rfl)
    (co : forward.base square.flip = dir.base t') (x : Op Y.toPt) :
    poincare θ' β' (x.thenAs dir rfl) = back.thenAs ((poincare θ β x).base square) ep := by
  have z : BRep Z.toPt := hg.comp y
  have hp := poincare_rep h b y
  have em : m ≫ v ≫ a' = p' ≫ a' := by rw [← Category.assoc, ep]
  have er : r ≫ p ≫ a = p' ≫ a' := by
    rw [← Category.assoc, square.w, Category.assoc, comm, em]
  apply h'.injective (poincare_rep h' b' z) rfl
  dsimp only
  have cart := change_cart (g := g) (L := L)
  have hz : (dir.base cart).base t.flip = forward.base square.flip := by
    rw [co, base_base]
    rfl
  erw [poincare_rule h' b' z,
    thenAs_base _ _ y hg (prod.isPullback Y L) cart rfl,
    ← assoc _ _ _ h'.rep hv (hp.base square) rfl em ep rfl,
    ← tr,
    assoc _ _ _ h.rep hu (hp.base square) comm em square.w.symm
      (by rw [Category.assoc, er]),
    interchange (poincare θ β x) _ hp hu square rfl square.w.symm,
    ← assoc _ _ _ h.rep hp (hu.base square.flip) rfl er rfl _,
    poincare_rule h b y,
    ← hz,
    assoc _ _ _ (y.base (prod.isPullback Y L)) b.rep ((hg.base cart).base t.flip)
      rfl er t.w rfl,
    ← interchange β _ b.rep (hg.base cart) t t.w rfl, eb]
  exact assoc _ _ _ (y.base (prod.isPullback Y L)) (hg.base cart) b'.rep _ _ _ _

end OAI.NumberTheory.Langlands.AG.Op

