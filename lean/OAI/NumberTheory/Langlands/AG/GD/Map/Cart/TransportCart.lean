module

public import OAI.NumberTheory.Langlands.AG.GD.Cart

/-!
# Collision lifting for cartesian GD morphisms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Map.Cart

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [CommRing k] {X B Z : Space k} {G : GD X} {H : GD B} {K : GD Z}
  {f : X ⟶ B} {F : Map G H f}

private theorem liftapp {P Q : Space k}
    {p : P ⟶ X} {q : P ⟶ Q} {g : Q ⟶ B}
    (h : IsPullback p q f g)
    (x : Z ⟶ X) (y : Z ⟶ Q)
    (e : ∀ {A} (a : Z A), f.app (x.app a) = g.app (y.app a)) :
    ∃ w : Z ⟶ P, (∀ {A} (a : Z A), p.app (w.app a) = x.app a) ∧
      (∀ {A} (a : Z A), q.app (w.app a) = y.app a) := by
  have c : x ≫ f = y ≫ g := hom_ext fun _ a => e a
  refine ⟨h.lift x y c, fun a => ?_, fun a => ?_⟩
  · rw [← comp_app, h.lift_fst]
  · rw [← comp_app, h.lift_snd]

/-- A natural transformation out of the projection of a generalized point
lifts to one out of the point itself. -/
theorem transport (h : F.Cart)
    {x : Z ⟶ X} {U : Map K G x} {v : Z ⟶ B} {V : Map K H v}
    (α : Transform (U.trans F) V) :
    ∃ (w : Z ⟶ X) (W : Map K G w) (β : Transform U W),
      w ≫ f = v ∧ W.arr ≫ F.arr = V.arr ∧ β.obj ≫ F.arr = α.obj := by
  obtain ⟨b,bf,bs⟩ := liftapp h.sq α.obj x (fun a => (α.edge a).src)
  let w := b ≫ G.tgt
  have wf {A} (a : Z A) : f.app (w.app a) = v.app a := by
    rw [comp_app, ← F.tgt, bf, (α.edge _).tgt]
  obtain ⟨r,rf,rs⟩ := liftapp h.sq V.arr (K.src ≫ w)
    (fun a => by rw [V.src, comp_app, wf])
  simp only [comp_app] at rs
  have square {A} (a : K.arr A) :
      G.comp (b.app (K.src.app a)) (r.app a) (by rw [rs]; rfl) =
      G.comp (U.arr.app a) (b.app (K.tgt.app a)) (by rw [U.tgt, bs]) := by
    apply h.sq.app_ext
    · rw [F.comp, F.comp]
      refine .trans ?_ ((α.natural a).trans ?_)
      · exact H.comp_congr (bf _) (rf _)
      · exact H.comp_congr rfl (bf _).symm
    · rw [G.src_comp, G.src_comp, U.src, bs]
  have rt {A} (a : K.arr A) : G.tgt.app (r.app a) = w.app (K.tgt.app a) := by
    simpa only [G.tgt_comp, w, comp_app] using congrArg G.tgt.app (square a)
  let W : Map K G w := ⟨r,rs,rt,fun a c _ => by
    apply h.sq.app_ext
    · rw [rf, F.comp, V.comp]; exact H.comp_congr (rf _).symm (rf _).symm
    · rw [rs, K.src_comp, G.src_comp, rs]⟩
  exact ⟨w,W,⟨b,fun a => ⟨bs _,rfl⟩,square⟩, hom_ext fun _ => wf,
    hom_ext fun _ => rf, hom_ext fun _ => bf⟩

variable {P Y : Space k} {D : GD P} {I : GD Y}
  {p : P ⟶ X} {q : P ⟶ Y} {g : Y ⟶ B}
  {M : Map D G p} {N : Map D I q} {J : Map I H g}

theorem arrowback (h : F.Cart)
    (sq : IsPullback p q f g) (e : M.arr ≫ F.arr = N.arr ≫ J.arr)
    (h' : N.Cart) :
    IsPullback M.arr N.arr F.arr J.arr := by
  have ew {A} (a : D.arr A) :
      F.arr.app (M.arr.app a) = J.arr.app (N.arr.app a) := by
    rw [← comp_app, e, comp_app]
  apply isPullback_of_app e
  · intro A a b em en
    apply h'.sq.app_ext en
    apply sq.app_ext
    · rw [← M.src, ← M.src, em]
    · rw [← N.src, ← N.src, en]
  · intro A a b eab
    obtain ⟨z,za,zb⟩ := sq.exists_app (G.src.app a) (I.src.app b)
      (by rw [← F.src, ← J.src, eab])
    obtain ⟨c,cb,cz⟩ := h'.sq.exists_app b z zb.symm
    refine ⟨c,h.sq.app_ext ?_ ?_,cb⟩
    · rw [ew, cb, eab]
    · rw [M.src, cz, za]

variable {x : Z ⟶ X} {y : Z ⟶ Y}
  {U : Map K G x} {V : Map K I y}

/-- Lift in the presence of a strict cone. -/
theorem strict_cone
    (sq : IsPullback p q f g) (arr : IsPullback M.arr N.arr F.arr J.arr)
    {z : Z ⟶ P} (zm : z ≫ p = x) (zn : z ≫ q = y)
    (c : U.arr ≫ F.arr = V.arr ≫ J.arr) :
    ∃ W : Map K D z, W.arr ≫ M.arr = U.arr ∧ W.arr ≫ N.arr = V.arr := by
  subst x y
  obtain ⟨r,rm,rn⟩ := liftapp arr U.arr V.arr (fun a => by rw [← comp_app, c, comp_app])
  refine ⟨⟨r,?_,?_,?_⟩,hom_ext fun _ => rm,hom_ext fun _ => rn⟩
  · exact fun a => sq.app_ext (by rw [← M.src, rm, U.src, comp_app])
      (by rw [← N.src, rn, V.src, comp_app])
  · exact fun a => sq.app_ext (by rw [← M.tgt, rm, U.tgt, comp_app])
      (by rw [← N.tgt, rn, V.tgt, comp_app])
  · intro A a b _
    apply arr.app_ext
    · rw [rm, U.comp, M.comp]
      exact G.comp_congr (rm _).symm (rm _).symm
    · rw [rn, V.comp, N.comp]
      exact I.comp_congr (rn _).symm (rn _).symm
/-- Given a cone commuting up to a transformation, lift with a
transformation on one projection, strict on the other. -/
theorem cone (h : F.Cart)
    (sq : IsPullback p q f g) (e : M.arr ≫ F.arr = N.arr ≫ J.arr)
    (h' : N.Cart)
    (α : Transform (U.trans F) (V.trans J)) :
    ∃ (z : Z ⟶ P) (W : Map K D z) (β : Transform U (W.trans M)),
      z ≫ q = y ∧ W.arr ≫ N.arr = V.arr ∧ β.obj ≫ F.arr = α.obj := by
  obtain ⟨x',U',β,c₀,c₁,c₂⟩ := h.transport α
  obtain ⟨z,z₁,z₂⟩ : ∃ z : Z ⟶ P, z ≫ p = x' ∧ z ≫ q = y :=
    ⟨sq.lift x' y c₀,sq.lift_fst ..,sq.lift_snd ..⟩
  change _ = V.arr ≫ J.arr at c₁
  obtain ⟨W,wm,wn⟩ := strict_cone sq (h.arrowback sq e h') z₁ z₂ c₁
  subst x'
  have : W.trans M = U' := by
    change (W.trans M).arr = U'.arr at wm
    generalize W.trans M = d at *
    cases d
    cases U'
    cases wm
    rfl
  subst U'
  exact ⟨z,W,β,z₂,wn,c₂⟩

end OAI.NumberTheory.Langlands.AG.GD.Map.Cart
