module

public import OAI.NumberTheory.Langlands.BUP.Send
public import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Transporting diagrams of endomaps to a bounded ultraproduct

The lift is through diagram squares.
This is at the level of categories of enhancements, not enhanced functoriality
in the parameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open CategoryTheory DG



variable {A : Type} [SmallCategory A]

section
variable {C D : DGCat.{0}} (p : A ⥤ Enh C C) (q : A ⥤ Enh D D)

/-- Intertwining over g. -/
def square (g : Enh C D) : Prop :=
  Nonempty (p ⋙ (g.post C.bar).h ≅ q ⋙ (g.pre D).h)

variable {p q}

theorem square.iso {g} (h : square p q g) (a : A) :
    Nonempty (g.comp (p.obj a) ≅ (q.obj a).comp g) :=
  by obtain ⟨i⟩ := h; exact ⟨i.app a⟩

private def pointV {K : Shape} {f g : Diag K C}
    (i : f ≅ g) (x) : f.ob x ≅ g.ob x where
  hom := atV i.hom x
  inv := atV i.inv x
  hom_inv_id := atV_hom_inv_id i x
  inv_hom_id := atV_inv_hom_id i x

/-- Pointwise certificate for use after descent. -/
theorem square.on {g} (h : square p q g) (x : C.Obj) :
    ∃ i : ∀ a : A, g.ob ((p.obj a).ob x) ≅ (q.obj a).ob (g.ob x),
      ∀ ⦃a b : A⦄ (f : a ⟶ b), g.h.map (atV (p.map f) x) ≫ (i b).hom =
        (i a).hom ≫ atV (q.map f) (g.ob x) := by
  obtain ⟨i⟩ := h
  refine ⟨fun a => pointV (i.app a) x,?_⟩
  intro a b f
  rw [← atV_post_enh,← atV_pre]
  simpa only [Functor.comp_map,atV_comp] using!
    congrArg (fun t => atV t x) (i.hom.naturality f)

end

private theorem gather {I B : Type} [SmallCategory B]
    {D : I → Type} [∀ i, SmallCategory (D i)]
    (T : ∀ i, B ⥤ D i)
    (full : ∀ {x y} (f : ∀ i, (T i).obj x ⟶ (T i).obj y), ∃ g, ∀ i, (T i).map g = f i)
    (faith : ∀ {x y} {f g : x ⟶ y}, (∀ i, (T i).map f = (T i).map g) → f = g)
    (p : ∀ i, A ⥤ D i) (b : A → B)
    (h : ∀ i x, Nonempty ((T i).obj (b x) ≅ (p i).obj x)) :
    ∃ q : A ⥤ B, q.obj = b ∧ ∀ i, Nonempty (q ⋙ T i ≅ p i) := by
  let j i x := (h i x).some
  choose g m using fun x y (f : x ⟶ y) =>
    full (fun i => (j i x).hom ≫ (p i).map f ≫ (j i y).inv)
  let q : A ⥤ B := {
    obj := b
    map := g _ _
    map_id _ := faith fun i => by simp [m]
    map_comp _ _ := faith fun i => by simp [m]
  }
  refine ⟨q,rfl,fun i => ⟨NatIso.ofComponents (j i) ?_⟩⟩
  intro x y f
  change (T i).map (g _ _ f) ≫ _ = _
  simp [m]

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable (K : BUP U C) (p : ∀ i, A ⥤ Enh (C i) (C i))
  (q : A ⥤ Enh K.cat K.cat)

/-- A lift through the bounded ultraproduct. -/
def Points : Prop :=
  ∃ r : A ⥤ Enh K.pre K.pre, (∀ i, square r (p i) (K.eval i).enh) ∧ square r q K.q

variable {K p q}

/-- Compatibility at each vertex. -/
theorem Points.via (h : K.Points p q) (a : A) :
    K.Via K id (fun i => DMap.mk ((p i).obj a)) (DMap.mk (q.obj a)) := by
  obtain ⟨r,g,t⟩ := h
  refine ⟨DMap.mk (r.obj a),fun i => ?_,?_⟩
  · exact DMap.mk_eq.mpr ((g i).iso a)
  · exact DMap.mk_eq.mpr (t.iso a)

private theorem datum (v : K.Valid) (a : A)
    (t : K.Admits K id (fun i => DMap.mk ((p i).obj a))) :
    ∃ (f : Enh K.pre K.pre) (g : Enh K.cat K.cat),
      (∀ i, Nonempty ((K.look i).h.obj f ≅
        ((K.eval i).enh.pre _).h.obj ((p i).obj a))) ∧
      Nonempty ((K.q.pre _).h.obj g ≅ (K.q.post _).h.obj f) := by
  have h := t.via v v
  rw [← DMap.mk_rep (K.send ..)] at h
  obtain ⟨F,m,b⟩ := h
  induction F using DMap.ind with | _ f =>
  simp only [small,Strict.arr,← DMap.mk_comp,DMap.mk_eq,id_eq,Strict.enh_comp] at m
  exact ⟨f, _,m,DMap.mk_eq.mp b.symm⟩

variable (p)

/-- Lifting diagrams of endomaps under vertexwise admissibility. -/
theorem exists_points (v : K.Valid)
    (t : ∀ a, K.Admits K id (fun i => DMap.mk ((p i).obj a))) :
    ∃ q, K.Points p q := by
  choose f g m b using fun a => datum v a (t a)
  obtain ⟨r,rf,er⟩ := gather (fun i => (K.look i).h)
    K.hom_exists K.look_hom_ext
    (fun i => p i ⋙ ((K.eval i).enh.pre _).h)
    f (fun i a => m a i)
  let := v.verdier.full K.cat
  let := v.verdier.faithful K.cat
  let R := (K.q.pre K.cat).h
  subst f
  obtain ⟨q,-,eq⟩ := gather (fun _ : Unit => R)
    (by
      intro _ _ d
      obtain ⟨c,h⟩ := R.map_surjective (d ())
      exact ⟨c, by rintro ⟨⟩; exact h⟩)
    (by intro _ _ _ _ h; exact R.map_injective (h ()))
    (fun _ => r ⋙ (K.q.post _).h)
    g (fun _ a => b a)
  refine ⟨q,r,fun i => ?_,⟨(eq ()).some.symm⟩⟩
  rw [square,Strict.enh_post,Strict.enh_h]
  exact er i

omit [∀ i, Stable (C i)] in
theorem square.vert {r : A ⥤ Enh K.pre K.pre}
    (e : ∀ i, square r (p i) (K.eval i).enh) (a : A)
    (h : ∀ i, Nonempty ((p i).obj a ≅ (C i).eta)) :
    Nonempty (r.obj a ≅ K.pre.eta) := by
  apply DMap.mk_eq.mp
  refine K.small_ext (fun i => ?_)
  have m := DMap.mk_eq.mpr ((e i).iso a)
  rw [DMap.mk_comp,DMap.mk_comp,DMap.mk_eq.mpr (h i)] at m
  change _ ≫ _ = _ ≫ 𝟙 _ at m
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]
  exact m.trans (Category.comp_id _)

variable {p}

theorem Points.vert (h : K.Points p q) (v : K.Valid) (a : A)
    (e : ∀ i, Nonempty ((p i).obj a ≅ (C i).eta)) :
    Nonempty (q.obj a ≅ K.cat.eta) := by
  obtain ⟨r,m,u⟩ := h
  apply DMap.mk_eq.mp
  refine v.promote_cancel ?_
  have n := DMap.mk_eq.mpr (u.iso a)
  rw [DMap.mk_comp,DMap.mk_comp,DMap.mk_eq.mpr (square.vert p m a e)] at n
  change 𝟙 _ ≫ _ = _ at n
  change _ = _ ≫ 𝟙 _
  rw [Category.comp_id]
  exact n.symm.trans (Category.id_comp _)

end OAI.NumberTheory.Langlands.BUP
