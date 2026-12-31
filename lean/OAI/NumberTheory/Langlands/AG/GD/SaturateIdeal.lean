module

public import OAI.NumberTheory.Langlands.AG.FiberIdeal
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.VanishIdeal
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Saturating finite-type ideals for affine-product arrows -/

namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k}

/-- The functor of points requiring that every arrow out of x lands
in the zero scheme. -/
private def AllIn (G : GD X) (I : QIdeal X) {A} (x : X A) : Prop :=
  ∀ {B} (f : A ⟶ B) (a : G.arr B), G.src.app a = X.map f x → I.val (G.tgt.app a) = ⊥

private lemma ideal_allIn (G : GD X) {R : CommAlgCat.{0} k} (p : G.arr ⟶ Spec R)
    [IsIso (prod.lift G.src p)] (I : QIdeal X) (hi : I.FG) :
    ∃ J : QIdeal X, J.FG ∧ ∀ {A} (x : X A), J.val x = ⊥ ↔ AllIn G I x := by
  let e := asIso (prod.lift G.src p)
  obtain ⟨J, fg, s⟩ := QIdeal.fiber_fg _ (hi.pull (e.inv ≫ G.tgt))
  refine ⟨J, fg, fun x => (s x).trans ⟨?_, ?_⟩⟩
  · intro h B f a r
    have z := h f (p.app a)
    rw [← r] at z
    change I.val (G.tgt.app (e.inv.app (e.hom.app a))) = ⊥ at z
    simpa only [inv_hom_app] using z
  · exact fun h B f r => h f _ (congrArg Prod.fst (hom_inv_app e (X.map f x, r)))


/-- If a stable support is cut out by a (possibly nonequivariant) ideal
of finite type, it is cut out by an equivariant such. -/
public lemma saturateIdeal [ChartedAPI k] (G : GD X) (hx : Charted X) (ha : Charted G.arr)
    (triv : ∃ R : CommAlgCat.{0} k, ∃ a : G.arr ⟶ Spec R, IsIso (prod.lift G.src a))
    (I : QIdeal X) (hi : I.FG) (st : G.Stable I.vanishing) :
    ∃ J : QIdeal X, G.KeepsIdeal J ∧ J.FG ∧ J.vanishing = I.vanishing := by
  obtain ⟨R, p, _⟩ := triv
  obtain ⟨J, fg, s⟩ := ideal_allIn G p I hi
  refine ⟨J, keepsIdeal_of_le ?_, fg, Set.Subset.antisymm ?_ ?_⟩
  · rw [← QIdeal.zeros_le_iff]
    intro A a hz
    apply (s _).mpr
    intro B f b e
    have t := (s _).mp hz f (G.comp (G.arr.map f a) b (by rw [e, G.tgt.naturality]))
      (by rw [G.src_comp, G.src.naturality])
    simpa only [G.tgt_comp] using t
  · have le : I ≤ J := QIdeal.zeros_le_iff.mp (by
      intro A x hz
      have t := (s _).mp hz (𝟙 _) (G.id.app x) (by simp)
      rwa [G.tgt_id] at t)
    intro z
    cases z with
    | point A x p => exact fun h => (le x).trans h
  · -- Let Y be the reduction. All arrows out of Y go to I
    -- as schemes, since true on points and that arrow family is reduced.
    let i := (X.red I.vanishing).ι
    have y := hx.red I.isClosed_vanishing.isLocallyClosed

    have z : I.pull (pb.fst G.src i ≫ G.tgt) = ⊥ := by
      apply QIdeal.bot_vanishing (ha.pb y hx _ _).reduced
      intro r
      rw [QIdeal.vanishing_pull, Set.mem_preimage, ptMap_comp, ← st,
        ← ptMap_comp, pb.condition, ptMap_comp]
      exact (range_red I.vanishing).subset ⟨_, rfl⟩
    have z' : J.pull i = ⊥ := by
      exact QIdeal.ext fun x => (s _).mpr fun f a e => by
        rw [← i.naturality] at e
        obtain ⟨b, rfl, -⟩ := (pb.isPullback ..).exists_app _ _ e
        exact congrArg (fun L => L.val b) z
    rw [← range_red I.vanishing]
    rintro _ ⟨r, rfl⟩
    change r ∈ ptMap i ⁻¹' J.vanishing
    rw [← QIdeal.vanishing_pull, z']
    cases r
    rw [QIdeal.mem_vanishing, QIdeal.val_bot]; exact bot_le

end OAI.NumberTheory.Langlands.AG.GD
