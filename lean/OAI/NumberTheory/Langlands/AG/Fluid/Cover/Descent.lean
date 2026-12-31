module

public import OAI.NumberTheory.Langlands.AG.Fluid.Cover
import OAI.NumberTheory.Langlands.AG.Fluid.Upward
import OAI.NumberTheory.Langlands.AG.Fluid.Cover.Twin

/-!
# Gluing from cover data
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Fluid.Cover

variable {k : Type} [CommRing k] {X F : Fluid k} {H : Cover X}
  {M : H.Data F} {P : Pool F} [Free X] [Moves F]

private lemma legs (hc : H.Valid) (d : M.Valid P)
    {A} {y : X.obj A} (hy : H.region.has y) :
    ∃ (m : F.obj A) (l : ∀ {i}, X.hom (H.x i) y → F.hom (M.x i) m),
      P.ok m ∧ (∀ {i} (a : X.hom (H.x i) y), Cart (l a)) ∧
      ∀ {i j} (a : X.hom (H.x i) y) (b : X.hom (H.x j) y), Twin a b (l a) (l b) := by
  obtain ⟨i,⟨a⟩⟩ := hy
  obtain ⟨m,v,hv,cv,hm⟩ := P.lift (d.good i) ⌊a⌋ₐ
  choose l t using fun {j} (b : X.hom (H.x j) y) => Twin.exists_left hc d b hv
  exact ⟨m,l,hm, fun b => (t b).cart hc d hm cv, fun b c => (t b).link hc d (t c)⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma build (hc : H.Valid) (d : M.Valid P) :
    ∃ D : Diagram H.region F, D.Good P ∧ D.Strong ∧
      ∃ β : M.Hom (H.part D), ∀ i, Cart (β.v i) := by
  choose m l g c t using fun {A} {y : X.obj A} => legs hc d (y := y)
  have extend {A B} {y : X.obj A} {z : X.obj B} (f : X.hom y z)
      (h : H.region.has y) (k : H.region.has z) :
      ∃ r : F.hom (m h) (m k), ⌊r⌋ₐ = ⌊f⌋ₐ ∧ Cart r ∧
        ∀ {i} (a : X.hom (H.x i) y), l h a ≫ₐ r = l k (a ≫ₐ f) := by
    obtain ⟨j,⟨b⟩⟩ := show H.region.has y from h
    obtain ⟨r,hr,e⟩ := (c h b).lift ⌊f⌋ₐ (l k (b ≫ₐ f))
      (by rw [(t h b b).left,(t k (b ≫ₐ f) (b ≫ₐ f)).left,base_comp])
    refine ⟨r,hr,(c h b).of_comp (by rw [e]; apply c),fun a => ?_⟩
    have := (t h a b).post f r hr
    rw [e] at this
    exact this.unique hc d (t k _ _)
  choose r hr cr e using @extend
  let D : Diagram H.region F := {
    obj := m
    arr := r
    base := hr
    comp := fun a b h _ _ => by
      rename_i k v
      obtain ⟨_,⟨i⟩⟩ := show H.region.has _ from h
      apply (c h i).ext (by simp [hr])
      rw [e,← F.assoc,e,e,X.assoc]
    }
  refine ⟨D,@g,@cr,?_⟩
  have hs {i j} (p : H.E i j) :=
    (t (region_w p) (H.l p) (H.r p)).now ⟨p,X.id _,by simp,by simp⟩
  change ∀ {i j} (p : H.E i j), ∃ v, ⌊v⌋ₐ = ⌊X.id (H.w p)⌋ₐ ∧
    M.l p ≫ₐ v = l (region_w p) (H.l p) ∧ M.r p ≫ₐ v = l (region_w p) (H.r p) at hs
  choose w hw u v using @hs
  refine ⟨⟨fun i => l (H.region_x i) (X.id _),w,?_,?_,?_,?_⟩,fun i => c _ _⟩
  · intro i
    exact (t _ (X.id (H.x i)) (X.id (H.x i))).left.trans (X.base_id _)
  · intro i j p; exact (hw p).trans (X.base_id _)
  · intro i j p
    exact (u p).trans (by simpa using!
      (e (H.l p) (H.region_x i) (region_w p) (X.id _)).symm)
  · intro i j p
    exact (v p).trans (by simpa using!
      (e (H.r p) (H.region_x j) (region_w p) (X.id _)).symm)

/-- Effective descent from hypercover data. -/
lemma descend (hc : H.Valid) (d : M.Valid P) :
    ∃ D : Diag X F, D.Good P ∧ D.Strong ∧
      ∃ β : M.Hom (H.data D), ∀ i, Cart (β.v i) := by
  obtain ⟨N,g,c,α,h⟩ := build hc d
  obtain ⟨D,g,c,f,hf⟩ := (extend_top P hc.seed H.region_up).object g c
  exact ⟨D,g,c,α.then (mark f),fun i => (h i).comp (hf _)⟩

section Hom
variable {D N : Diagram H.region F}

set_option backward.isDefEq.respectTransparency.types false in
omit [Free X] [Moves F] in
private lemma marked (hc : H.Valid) [Moves X]
    (g : D.Good P) (s : D.Strong) (w : N.AlongFlat)
    (t : (H.part D).Hom (H.part N)) :
    ∃ f : D.Nat N, ∀ i, f.app (H.region_x i) = t.v i := by
  have point {A} {y : X.obj A} (h : H.region.has y) :
      ∃ u : F.hom (D.obj h) (N.obj h), ⌊u⌋ₐ = 𝟙 _ ∧ ∀ {i} (a : X.hom (H.x i) y),
        D.arr a (H.region_x i) h ≫ₐ u = t.v i ≫ₐ N.arr a (H.region_x i) h := by
    obtain ⟨j,⟨b⟩⟩ := show H.region.has y from h
    obtain ⟨u,hu,eu⟩ := (s b (H.region_x j) h).lift (𝟙 _)
      (t.v j ≫ₐ N.arr b (H.region_x j) h) (by erw [base_comp,t.base, N.base, D.base]; simp)
    refine ⟨u,hu,fun {i} a => ?_⟩
    refine P.detect (g (H.region_x i)) ?_ ((hc.cover a b).mono ?_)
    · erw [base_comp,base_comp,t.base, N.base, D.base,hu]; simp
    intro B φ p ff
    obtain ⟨z,f,rfl,-⟩ := move y φ
    obtain ⟨⟨e,d,l,r⟩⟩ := p f rfl
    have k : H.region.has z := H.region_up f h
    refine ⟨_,_,N.base f h k,w f h k ff,?_⟩
    obtain ⟨v,hv,tv⟩ := (s f h k).lift (𝟙 _) (u ≫ₐ N.arr f h k) (by simp [hu])
    have ey : D.arr d (region_w e) k ≫ₐ v = t.e e ≫ₐ N.arr d (region_w e) k := by
      apply (s (H.r e) (H.region_x j) (region_w e)).ext
      · erw [base_comp,base_comp,t.base_edge,N.base,D.base,hv]; simp
      erw [← assoc, ← assoc, t.right, ← D.comp, assoc, ← N.comp,r,
        D.comp b f _ h, assoc,tv,← assoc,eu,assoc,← N.comp]
    erw [assoc, assoc, ← N.comp, ← tv, ← assoc, ← D.comp, ← l,
      D.comp (H.l e) d _ (region_w e), assoc, ey, ← assoc, t.left, assoc, ← N.comp]
  choose u hu e using @point
  refine ⟨⟨u,hu,?_⟩,?_⟩
  · intro A B y z a i j
    obtain ⟨_,⟨b⟩⟩ := show H.region.has y from i
    apply (s b (H.region_x _) i).ext (by simp [hu])
    erw [← assoc,← assoc, ← D.comp,e,e, assoc,← N.comp]
    rfl
  · intro i
    have := e (H.region_x i) (X.id _)
    erw [D.id_of_cart _ (s _ _ _), N.id_of_cart _ (w _ _ _ (by
      rw [base_id]; exact RingHom.Flat.id _)),id_comp,comp_id] at this
    exact this

end Hom

omit [Moves F] in
lemma liftHom (hc : H.Valid) {D N : Diag X F}
    (g : D.Good P) (s : D.Strong) (w : N.AlongFlat)
    (t : (H.data D).Hom (H.data N)) :
    ∃ f : D.Nat N, ∀ i, f.app (x := H.x i) trivial = t.v i := by
  obtain ⟨f,e⟩ := marked (D := D.pull le_top) (N := N.pull le_top) (P := P) hc
    (fun _ _ _ => g _) (fun _ _ _ _ a _ _ => s a _ _) (fun _ _ _ _ a _ _ => w a _ _) t
  obtain ⟨f,rfl⟩ := ((extend_top P hc.seed H.region_up).hom g s w).2 f
  exact ⟨f,e⟩

omit [Moves F] in
lemma hom_ext (hc : H.Valid) {D N : Diag X F}
    (g : D.Good P) (s : D.Strong) (w : N.AlongFlat)
    {f f' : D.Nat N} (e : ∀ i, f.app (x := H.x i) trivial = f'.app trivial) : f = f' := by
  apply ((extend_top P hc.seed H.region_up).hom g s w).1
  apply Diagram.Nat.ext
  rintro A y ⟨i,⟨a⟩⟩
  change f.app (x := y) trivial = f'.app trivial
  apply (s a trivial trivial).ext (by simp)
  exact (f.nat a _ _).trans ((congrArg (· ≫ₐ _) (e i)).trans (f'.nat a _ _).symm)

end Fluid.Cover
end OAI.NumberTheory.Langlands.AG
