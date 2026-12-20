module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Segre
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec

/-!
Application of the parallelogram identity on an abelian variety. Translating
a pair of opposite points, taking projective coordinates and applying the
Segre embedding gives a new projective embedding. The associated line bundle
is the same regardless of translating point, even over a field extension.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods PSpace

variable {K F : Type} [Field K] [Field F]
variable {A : AGp (Sp K)} {ι : Type} {p : A.alg.X ⟶ PSpace ι}
variable {s : (Sp K).pt F} {x : A.pt s} {A' : Scheme} {b : A' ⟶ A.alg.X}
variable {π' : A' ⟶ Sp F}

lemma pic_joinP {Z : Scheme.{0}} (p q : Z ⟶ PSpace ι) :
    (joinP p q).picMap ((PSpace _).pic (O1 _)) =
      p.picMap ((PSpace ι).pic (O1 _)) + q.picMap ((PSpace ι).pic (O1 _)) := by
  unfold joinP
  rw [← Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_pic,
    (Scheme.pic_eq _).mpr (lineMap_segre ι ι), Scheme.pic_mul]
  rw [map_add, ← Scheme.Hom.picMap_pic, ← Scheme.Hom.picMap_pic]
  simp only [Scheme.Hom.picMap_picMap,prod.lift_fst,prod.lift_snd]

private lemma mono_translate (p : A.alg.X ⟶ PSpace ι) [Mono (prod.lift A.alg.π p)]
    (sq : IsPullback b π' A.alg.π s.hom)
    (C D : Sec A (π' ≫ s.hom))
    (l : Sp F ⟶ A.alg.X) (h : C.hom = π' ≫ l) (e : D.hom = b)
    (q : A' ⟶ PSpace ι) :
    Mono (prod.lift π' (joinP ((C + D).hom ≫ p) q)) := by
  rw [prod_mono]
  intro R _ x y r t
  rw [pt_joinP,pt_joinP,Scheme.pt.pt_comp,Scheme.pt.pt_comp] at t
  have r' : (π' ≫ s.hom).pt y = (π' ≫ s.hom).pt x := by simp only [Scheme.pt.pt_comp, r]
  have a : Sec.atPt x rfl (C + D) = Sec.atPt y r' (C + D) := by
    apply Subtype.ext
    exact (prod_mono A.alg.π p).mp inferInstance
      ((Sec.atPt x rfl (C+D)).property.trans (Sec.atPt y r' (C+D)).property.symm)
      (joinPt_injective t).1
  have z : Sec.atPt x rfl C = Sec.atPt y r' C := by
    apply Subtype.ext
    change C.hom.pt x = C.hom.pt y
    simp only [h,Scheme.pt.pt_comp,r]
  rw [map_add,map_add,z,add_right_inj] at a
  exact sq.pt_ext (by rw [← e]; exact congrArg Subtype.val a) r

theorem cube_translate [AGp.DualTheory] (a : A.AbVar)
    (p : A.alg.X ⟶ PSpace ι) [Mono (prod.lift A.alg.π p)]
    (sq : IsPullback b π' A.alg.π s.hom) (x : A.pt s) :
    ∃ (L : A.alg.X.Line) (g : A' ⟶ PSpace (ι × ι)), Mono (prod.lift π' g) ∧
      (g.lineMap (O1 _)).Isomorphic (b.lineMap L) ∧
      ∀ {R : Type} [CommRing R] {t : (Sp K).pt R} (φ : F →+* R)
        (h : s.map φ = t) (z : A.pt t),
        ∃ y : A'.pt R, b.pt y = z.val ∧ (π'.pt y).toRingHom = φ ∧
          g.pt y = joinPt (p.pt (A.map φ h x + z).val) (p.pt (A.map φ h x + -z).val) := by
  let C : Sec A (π' ≫ s.hom) := Sec.pull π' rfl (Sec.ofPt x)
  let D : Sec A (π' ≫ s.hom) := ⟨b,sq.w⟩
  have hc : C.hom = π' ≫ x.val.hom := rfl
  let N := p.picMap ((PSpace ι).pic (O1 _))
  obtain ⟨L,eq⟩ := A.alg.X.pic_surjective (N + (-Sec.identity A).hom.picMap N)
  refine ⟨L,joinP ((C + D).hom ≫ p) ((C - D).hom ≫ p),
    mono_translate p sq C D _ hc rfl _,?_,?_⟩
  · have := (Sp F).pic_subsingleton
    have z : C.hom.picMap N = 0 := by
      rw [hc, ← Scheme.Hom.picMap_picMap, Subsingleton.elim (x.val.hom.picMap N) 0, map_zero]
    have m : (-D).hom = b ≫ (-Sec.identity A).hom := by
      have w := (Sec.pull_identity D)
      exact congrArg Sec.hom (show -D = Sec.pull _ D.over (-Sec.identity A) by rw [map_neg,w])
    rw [← Scheme.pic_eq, ← Scheme.Hom.picMap_pic, ← Scheme.Hom.picMap_pic, pic_joinP,
      ← Scheme.Hom.picMap_picMap, ← Scheme.Hom.picMap_picMap,
      AGp.DualTheory.cube a N, z, add_zero, zero_add, eq, map_add, m,
      ← Scheme.Hom.picMap_picMap b]
  · intro R _ t φ h z
    let y := sq.ptLift z.val (Sp.pt φ) (z.property.trans h.symm)
    have i : b.pt y = z.val := sq.ptLift_fst ..
    have j : π'.pt y = Sp.pt φ := sq.ptLift_snd ..
    refine ⟨y,i,by rw [j,Sp.toRingHom_pt],?_⟩
    have r : (π' ≫ s.hom).pt y = t := by rw [Scheme.pt.pt_comp,j]; exact h
    have x' : Sec.atPt y r C = A.map φ h x := by
      apply Subtype.ext
      change C.hom.pt y = _
      rw [hc, Scheme.pt.pt_comp, j]
      rfl
    have z' : Sec.atPt y r D = z := Subtype.ext i
    rw [pt_joinP, Scheme.pt.pt_comp,Scheme.pt.pt_comp,
      ← x', ← z', ← map_neg, ← map_add, ← map_add, ← sub_eq_add_neg]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
