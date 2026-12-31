module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MV
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit

/-! # Low-degree nonvanishing mechanism -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory Limits Function

variable {X Y Z : Spc}

section Coeff

variable {A B C D : Coeff X}

lemma detects_difference (φ : A.Hom D)
    (f : Y ⟶ X) (g : Z ⟶ X) (s t : Z ⟶ Y) (hs : s ≫ f = g) (ht : t ≫ f = g)
    (surj : Surjective ((D.ρ f).H 0)) (inj : Injective ((φ.app g).H 0))
    (x) (hx : A.Ob.d 1 x = 0) (y)
    (hy : (A.val f).d 0 y = (A.ρ f).f 1 x)
    (ne : (A.res s hs).f 0 y ≠ (A.res t ht).f 0 y) :
    φ.atX.H 1 (A.Ob.cls x hx) ≠ 0 := by
  rw [Cx.Hom.H_cls]
  intro z
  obtain ⟨v,hv⟩ := D.Ob.exact_of_cls z
  have cc : (D.val f).d 0 ((φ.app f).f 0 y - (D.ρ f).f 0 v) = 0 := by
    rw [map_sub,Cx.Hom.comm,Cx.Hom.comm,hy,hv]
    exact sub_eq_zero.mpr (φ.natural (𝟙 X) f 1 x).symm
  obtain ⟨u,hu⟩ := surj ((D.val f).cls _ cc)
  replace hu := congrArg (D.val f).H0 hu
  rw [Cx.Hom.H0,Cx.H0_cls] at hu
  have e : (φ.app f).f 0 y = (D.ρ f).f 0 (D.Ob.H0 u + v) := by
    rw [map_add, hu, sub_add_cancel]
  have c : (A.val g).d 0 ((A.res s hs).f 0 y - (A.res t ht).f 0 y) = 0 := by
    rw [map_sub,Cx.Hom.comm,Cx.Hom.comm,hy,Coeff.res_ρ,Coeff.res_ρ,sub_self]
  apply ne
  rw [← sub_eq_zero]
  refine (A.val g).eq_zero_of_cls (hx := c) (inj ?_)
  rw [map_zero,Cx.Hom.H_cls,← (D.val g).cls_zero]
  apply Cx.cls_congr
  rw [map_sub, ← φ.res, ← φ.res, e, Coeff.res_ρ,Coeff.res_ρ,sub_self]

lemma detects_root {a : A.Hom B} {b : B.Hom C} (ses : Coeff.SES a b) (φ : A.Hom D)
    (f : Y ⟶ X) (g : Z ⟶ X) (s t : Z ⟶ Y) (hs : s ≫ f = g) (ht : t ≫ f = g)
    (surj : Surjective ((D.ρ f).H 0)) (inj : Injective ((φ.app g).H 0))
    (c) (hc : C.Ob.d 0 c = 0)
    (r) (hr : (B.val f).d 0 r = 0) (lift : (b.app f).f 0 r = (C.ρ f).f 0 c)
    (ne : (B.res s hs).f 0 r ≠ (B.res t ht).f 0 r) :
    ∃ x, φ.atX.H 1 x ≠ 0 := by
  obtain ⟨u,rfl⟩ := (ses (𝟙 X) 0).surj c
  obtain ⟨x,hx⟩ := ((ses (𝟙 X) 1).exact (B.Ob.d 0 u)).mp (by rw [← Cx.Hom.comm]; exact hc)
  have cc : A.Ob.d 1 x = 0 := by
    apply (ses (𝟙 X) 2).inj
    rw [map_zero,← Cx.Hom.comm,hx,Cx.d_d]
  obtain ⟨y,hy⟩ := ((ses f 0).exact ((B.ρ f).f 0 u - r)).mp (by
    rw [map_sub,lift]; exact sub_eq_zero.mpr (b.natural (𝟙 X) f 0 u).symm)
  refine ⟨_, detects_difference φ f g s t hs ht surj inj x cc y ?_ ?_⟩
  · apply (ses f 1).inj
    rw [← Cx.Hom.comm,hy,map_sub,hr,sub_zero,Cx.Hom.comm,← hx]
    exact a.natural _ _ _ _
  · intro h
    replace h := congrArg ((a.app g).f 0) h
    rw [← a.res, ← a.res,hy,map_sub,map_sub,Coeff.res_ρ,Coeff.res_ρ] at h
    exact ne (sub_right_inj.mp h)

lemma detects_mv {W : Spc} (φ : A.Hom D)
    {u : Y ⟶ X} {v : Z ⟶ X} {l : W ⟶ Y} {r : W ⟶ Z}
    {e : r ≫ v = l ≫ u}
    (mv : Cx.MV (A.ρ u) (A.ρ v) (A.r u l) (A.res r e))
    (mv' : Cx.MV (D.ρ u) (D.ρ v) (D.r u l) (D.res r e))
    (L : ∀ x : (D.val u).H 1, x = 0)
    (R : ∀ x : (D.val v).H 1, x = 0)
    (ne : ∃ x, (φ.app (l ≫ u)).H 1 x ≠ 0) :
    ∃ x, φ.atX.H 2 x ≠ 0 := by
  obtain ⟨x,h⟩ := ne
  have c := mv.naturality mv' φ.atX (φ.app u) (φ.app v) (φ.app _)
    (φ.natural _ _) (φ.natural _ _) (φ.natural _ _) (φ.res _ e) 1 x
  refine ⟨mv.δ 1 x, fun z => ?_⟩
  obtain ⟨a,b,t⟩ := (mv'.exact_right _ _).mp (c.trans z)
  rw [L a,R b,map_zero,map_zero,sub_self] at t
  exact h t.symm

end Coeff

section Sheaves

variable {S : Site} {A B C : Psh X} {D : Coeff X}

lemma include_res (f : Y ⟶ X) {g : Z ⟶ X} (s : Z ⟶ Y) (hs : s ≫ f = g) (x) :
    ((A.derived S).res s hs).f 0 ((A.pull f).includeCycles S x) =
      ((A.pull g).includeCycles S (A.res s hs x)).val := by
  subst g
  exact (A.pull f).pullR_include S s x

lemma detects_presheaf {a : A.Hom B} {b : B.Hom C}
    (se : Coeff.SES (a.derived S) (b.derived S)) (φ : A.one.Hom D)
    (f : Y ⟶ X) (g : Z ⟶ X) (s t : Z ⟶ Y) (hs : s ≫ f = g) (ht : t ≫ f = g)
    (ef : Surjective ((D.pull f).enter S 0))
    (p : S.Pt Z) (hp : p.Split)
    (surj : Surjective ((D.ρ f).H 0)) (inj : Injective ((φ.app g).f 0))
    (c : C.Ob)
    (r) (lift : b.app f r = C.ρ f c)
    (ne : B.res s hs r ≠ B.res t ht r) :
    ∃ x, φ.HH S 1 x ≠ 0 := by
  have surj' : Surjective (D.pullH S f 0) := by
    intro u
    obtain ⟨v,rfl⟩ := ef u
    obtain ⟨w,rfl⟩ := surj v
    exact ⟨_, D.pullH_enter S f 0 w⟩
  have ig := ((D.pull g).split_enter p hp 0).1
  have injZ : Injective ((φ.pull g).HH S 0) := by
    intro x y e
    obtain ⟨x,rfl⟩ := ((A.one.pull g).split_enter p hp 0).2 x
    obtain ⟨y,rfl⟩ := ((A.one.pull g).split_enter p hp 0).2 y
    rw [Coeff.Hom.HH_enter,Coeff.Hom.HH_enter] at e
    replace e := congrArg (D.pull g).Ob.H0 (ig e)
    rw [Cx.Hom.H0,Cx.Hom.H0] at e
    exact congrArg _ ((Cx.H0_inj _) (inj e))
  refine detects_root se (φ.derived S) f g s t hs ht surj' injZ
    (C.includeCycles S c).val (C.includeCycles S c).property
    ((B.pull f).includeCycles S r).val ((B.pull f).includeCycles S r).property ?_ ?_
  · exact ((b.pull f).R_include S r).trans
      ((congrArg (fun x => ((C.pull f).includeCycles S x).val) lift).trans
        (C.pullR_include S f c).symm)
  · rw [include_res,include_res]
    intro h
    let K := (B.pull g).one
    have m : K.Ob.cls (i := 0) (B.res s hs r) rfl =
        K.Ob.cls (i := 0) (B.res t ht r) rfl :=
      (K.split_enter p hp 0).1 ((K.R S).cls_congr h)
    exact ne (congrArg K.Ob.H0 m)

end Sheaves

lemma detects_binary {S : Site} {A D : Coeff X} (φ : A.Hom D)
    {W : Spc} {u : Y ⟶ X} {v : Z ⟶ X} {l : W ⟶ Y} {r : W ⟶ Z}
    (cover : S.Binary u v) (sq : IsPullback l r u v)
    (L : ∀ x : (D.pull u).HH S 1, x = 0)
    (R : ∀ x : (D.pull v).HH S 1, x = 0)
    (ne : ∃ x, (φ.pull (l ≫ u)).HH S 1 x ≠ 0) :
    ∃ x, φ.HH S 2 x ≠ 0 :=
  detects_mv (φ.derived S) (e := sq.w.symm) (cover.coeff sq A) (cover.coeff sq D) L R ne

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
