import OAI.CategoryTheory.DG.CoherentSections.Existence
import OAI.CategoryTheory.DG.CoherentSections.SectionSystem

/-!
Under the tensor Segal condition, morphisms on singleton slots extend to coherent morphisms of
sections and transport along context arrows.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections

open MonoidalCategory BarGluing

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : SplitDiagram J C) (Φ : C ⥤ DG.DGCat) [Φ.LaxBraided]

section

variable {A B : DG.DGCat} {X : Cochain}

namespace ConstantDegreeZero
variable {S : Type u} {f : S → BundledGrassmannHom A}

lemma homogeneous (h : ConstantDegreeZero f) (s : S) : (f s).Homogeneous 0 := by
  obtain ⟨_, hm, e⟩ := h
  rw [e]; exact hm

lemma eq (h : ConstantDegreeZero f) (s t : S) : f s = f t := by
  obtain ⟨_, _, e⟩ := h
  rw [e, e]

end ConstantDegreeZero

namespace InducedByHomology

variable {f : GrassmannH X → BundledGrassmannHom A}

lemma at_endpoints (h : InducedByHomology f)
    {x y : A.Obj} (l : (f 0).src = x) (r : (f 0).dst = y) :
    ∃ k : Morita.CohomologyMap X (A.homComplex x y), ∀ v, f v = BundledGrassmannHom.put
      (GrassmannH.map k v) := by
  obtain ⟨a, b, k, e⟩ := h
  rw [e, BundledGrassmannHom.put_src] at l
  rw [e, BundledGrassmannHom.put_dst] at r
  subst x y
  exact ⟨k, e⟩

lemma pushforward (h : InducedByHomology f) (g : A ⟶ B) :
    InducedByHomology (fun v => (f v).map g) := by
  obtain ⟨x, y, k, e⟩ := h
  refine ⟨_, _, (Morita.CohomologyMap.ofMap (Grassmann.viaHom g x y)).comp k, fun v => ?_⟩
  dsimp only
  rw [e, BundledGrassmannHom.map_put, GrassmannH.map_comp]
  rfl

lemma of_pushforward {g : A ⟶ B}
    (h : InducedByHomology (fun v => (f v).map g))
    (ff : DGCat.QuasiFullyFaithful g) (x y : A.Obj)
    (l : ∀ v, (f v).src = x) (r : ∀ v, (f v).dst = y) :
    InducedByHomology f := by
  obtain ⟨k, e⟩ := h.at_endpoints (congrArg g.obj (l 0)) (congrArg g.obj (r 0))
  let m := Morita.CohomologyMap.ofMap (Grassmann.viaHom g x y)
  have b := (GrassmannH.map_bij m).mp (BundledGrassmannHom.via_bij ff x y)
  refine ⟨x, y, (m.inv b).comp k, fun v => BundledGrassmannHom.same ff (l v) (r v) ?_⟩
  rw [e, BundledGrassmannHom.map_put, GrassmannH.map_comp]
  exact congrArg BundledGrassmannHom.put (Grassmann.ext (fun _ => (m.apply_inv b _).symm))

private theorem at_left
    {Y Z U : Cochain} (p : Pairing Y Z U)
    {a : GrassmannH Y} (h : GrassmannH.IsPure 0 a) (k : Morita.CohomologyMap X Z)
      (v : GrassmannH X) :
    GrassmannH.post p a (GrassmannH.map k v) =
      GrassmannH.map ((Morita.CohomologyMap.atLeft p h.1).comp k) v := by
  rw [GrassmannH.map_comp, ← GrassmannH.post_pure_left p h.1, h.rest]

private theorem at_right
    {Y Z U : Cochain} (p : Pairing Y Z U)
    {a : GrassmannH Z} (h : GrassmannH.IsPure 0 a) (k : Morita.CohomologyMap X Y)
      (v : GrassmannH X) :
    GrassmannH.post p (GrassmannH.map k v) a =
      GrassmannH.map ((Morita.CohomologyMap.atRight p h.1).comp k) v := by
  rw [GrassmannH.map_comp, ← GrassmannH.post_pure_right p _ h.1, h.rest]

lemma compose (h : InducedByHomology f) {u : BundledGrassmannHom A} (hm : u.Homogeneous 0)
    (e : ∀ v, (f v).dst = u.src) :
    InducedByHomology (fun v => (f v).compTotal u) := by
  obtain ⟨k, i⟩ := h.at_endpoints rfl (e 0)
  let p := (Morita.IndexedCategory.ofCategory A).compPair (f 0).src u.src u.dst
  refine ⟨_, _, (Morita.CohomologyMap.atLeft p hm.1).comp k, fun v => ?_⟩
  dsimp only
  rw [i v]
  exact (BundledGrassmannHom.put_compTotal _ u.val).trans (congrArg BundledGrassmannHom.put
      (at_left p hm k v))

lemma prefix_compose (h : InducedByHomology f) {u : BundledGrassmannHom A} (hm : u.Homogeneous 0)
    (e : ∀ v, u.dst = (f v).src) :
    InducedByHomology (fun v => u.compTotal (f v)) := by
  obtain ⟨k, i⟩ := h.at_endpoints (e 0).symm rfl
  let p := (Morita.IndexedCategory.ofCategory A).compPair u.src u.dst (f 0).dst
  refine ⟨_, _, (Morita.CohomologyMap.atRight p hm.1).comp k, fun v => ?_⟩
  dsimp only
  rw [i v]
  exact (BundledGrassmannHom.put_compTotal u.val _).trans (congrArg BundledGrassmannHom.put
      (at_right p hm k v))

lemma pair_right (h : InducedByHomology f) {g : GrassmannH X → BundledGrassmannHom B}
    (j : ConstantDegreeZero g) :
    InducedByHomology (fun v => (f v).pair (g v)) := by
  obtain ⟨x, y, k, i⟩ := h
  obtain ⟨u, hm, j⟩ := j
  let p := product (A.homComplex x y) (B.homComplex u.src u.dst)
  refine ⟨(x, u.src), (y, u.dst), (Morita.CohomologyMap.atRight p hm.1).comp k, fun v => ?_⟩
  dsimp only
  rw [i, j]
  exact congrArg BundledGrassmannHom.put ((GrassmannH.post_product _ _).symm.trans
      (at_right p hm k v))

end InducedByHomology
end

variable {F Φ} {x y : J} {T U : Section F Φ x}

lemma Invertible.homogeneous {A : DG.DGCat} {v : BundledGrassmannHom A} (b : Invertible v) :
    v.Homogeneous 0 := by
  obtain ⟨_, h⟩ := b; exact h.homogeneous

private lemma degreeZero_compose {A : DG.DGCat} {a b : BundledGrassmannHom A}
    (ha : a.Homogeneous 0) (hb : b.Homogeneous 0) (e : a.dst = b.src) :
    (a.compTotal b).Homogeneous 0 := by simpa using ha.compTotal hb e

namespace Hom

lemma invert_sq (s : CoherentSections.Hom T U) {a b : J} {p : y ⟶ a} {q : y ⟶ b}
    (f : x ⟶ y) (c : Cuts p q) {i} (hi : InversePair (U.splitIso f c) i) :
    (s.component f).map (Φ.map (F.split c)) =
      ((T.splitIso f c).compTotal (tensorArrow Φ (s.component (f ≫ p))
            (s.component (f ≫ q)))).compTotal i := by
  rw [← square]
  exact (hi.cancel' _ (by rw [BundledGrassmannHom.map_dst, s.dst, U.src])).symm

theorem homogeneous (g : TensorSegal F Φ) (s : CoherentSections.Hom T U)
    (h : ∀ p : UnaryProjection x, (s.component p.map).Homogeneous 0) :
    ∀ {y} (f : x ⟶ y), (s.component f).Homogeneous 0 := by
  refine unary_induction (M := fun f => (s.component f).Homogeneous 0) h ?_ ?_ ?_
  · intro _ p e
    rw [s.blank p e]; exact BundledGrassmannHom.homogeneous_one _
  · intro _ _ _ f p q c _ _ hl hr
    obtain ⟨i, hi⟩ := U.invertible f c
    apply BundledGrassmannHom.of_map_homogeneous (g.split c).1

    rw [s.invert_sq f c hi]
    refine degreeZero_compose (degreeZero_compose (T.invertible _ _).homogeneous ?_ ?_)
      hi.homogeneous' ?_
    · apply BundledGrassmannHom.Homogeneous.map
      simpa using hl.pair hr
    · rw [tensorArrow_src, T.dst, s.src, s.src]
    · rw [BundledGrassmannHom.compTotal_dst, tensorArrow_dst, s.dst, s.dst, ← hi.at_dst, U.dst]
  · intro _ _ p u _ hu m
    rw [s.natural p hu]
    exact m.map _

theorem constantDegreeZero (g : TensorSegal F Φ) {X : Cochain}
    (s : GrassmannH X → CoherentSections.Hom T U)
    (h : ∀ p : UnaryProjection x, ConstantDegreeZero (fun v => (s v).component p.map))
    (f : x ⟶ y) :
    ConstantDegreeZero (fun v => (s v).component f) := by
  have he (v : GrassmannH X) : s v = s 0 :=
    ext_singles g _ _ (fun p => (h p).eq v 0)
  exact ⟨_, homogeneous g (s 0) (fun p => (h p).homogeneous 0) f, fun v => by dsimp only; rw [he v]⟩

theorem inducedByHomology (g : TensorSegal F Φ) {X : Cochain}
    (s : GrassmannH X → CoherentSections.Hom T U)
    (p : UnaryProjection x) (ha : InducedByHomology (fun v => (s v).component p.map))
    (hi : ∀ q : UnaryProjection x, q ≠ p → ConstantDegreeZero (fun v => (s v).component q.map)) :
    InducedByHomology (fun v => (s v).head) := by
  let r := ProjectionFrom.get x (live p.map)ᶜ
  have c : Cuts p.map r.map := ⟨p.good, r.good, ProjectionFrom.live_get _ _⟩
  have rt : ConstantDegreeZero (fun v => (s v).component r.map) := by
    have tleg (u : UnaryProjection r.obj) :
        ConstantDegreeZero (fun v => ((s v).push r.map).component u.map) := by

      let q : UnaryProjection x := ⟨r.comp u.toProjectionFrom, u.size⟩
      refine hi q ?_
      intro e
      have k : live q.map ⊆ live r.map := live_comp_le _ _
      rw [e, c.compl] at k
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (p.inert.ncard_live.trans p.size)
      have m : w ∈ live p.map := hw.symm ▸ Set.mem_singleton _
      exact k m m
    have b := constantDegreeZero g (fun v => (s v).push r.map) tleg (𝟙 _)
    simpa only [Hom.push_component, comp_id] using b
  obtain ⟨i, d⟩ := U.invertible (𝟙 _) c
  have k : InducedByHomology (fun v =>
      tensorArrow Φ ((s v).component (𝟙 _ ≫ p.map)) ((s v).component (𝟙 _ ≫ r.map))) := by
    rw [id_comp, id_comp]
    exact (ha.pair_right rt).pushforward _
  refine InducedByHomology.of_pushforward ?_ (g.split c).1 (T.val _) (U.val _)
    (fun v => (s v).src _) (fun v => (s v).dst _)
  simp_rw [Hom.head, Hom.invert_sq _ _ _ d]
  refine (k.prefix_compose (T.invertible _ _).homogeneous ?_).compose d.homogeneous' ?_
  · intro v; rw [T.dst, tensorArrow_src, src, src]
  · intro v
    rw [BundledGrassmannHom.compTotal_dst, tensorArrow_dst, dst, dst, ← d.at_dst, U.dst]

end Hom

lemma Section.head_push (t : Section F Φ x) (f : x ⟶ y) :
    (t.push f).head = t.val f := by simp [Section.head]

variable (F Φ) in
structure Arrow (x : J) where
  src : Section F Φ x
  dst : Section F Φ x
  hom : CoherentSections.Hom src dst

namespace Arrow

abbrev head (s : Arrow F Φ x) : BundledGrassmannHom (dgFiber F Φ x) := s.hom.head

def push (s : Arrow F Φ x) (f : x ⟶ y) : Arrow F Φ y :=
  ⟨s.src.push f, s.dst.push f, s.hom.push f⟩

lemma head_push (s : Arrow F Φ x) (f : x ⟶ y) :
    (s.push f).head = s.hom.component f := by
  simp [push, head, Hom.head]

theorem ext {s t : Arrow F Φ x} (hs : s.src = t.src) (hd : s.dst = t.dst)
    (h : ∀ {y} (f : x ⟶ y), s.hom.component f = t.hom.component f) :
    s = t := by
  cases s; cases t; cases hs; cases hd
  congr 1
  exact Hom.ext (by funext; apply h)

theorem push_id (s : Arrow F Φ x) : s.push (𝟙 x) = s := by
  refine ext s.src.push_id s.dst.push_id ?_
  simp [push]

theorem push_comp (s : Arrow F Φ x) {z : J} (f : x ⟶ y) (g : y ⟶ z) :
    s.push (f ≫ g) = (s.push f).push g :=
  ext (s.src.push_comp _ _) (s.dst.push_comp _ _) (by simp [push])

lemma as_hom (s : Arrow F Φ x) (hs : s.src = T) (hd : s.dst = U) :
    ∃ t : CoherentSections.Hom T U, s = ⟨T,U,t⟩ := by subst T U; exact ⟨s.hom,rfl⟩

end Arrow

def TensorSegal.sectionSystem (g : TensorSegal F Φ) : SectionSystem.{max u v} J where
  dgFiber := dgFiber F Φ
  activeMap h := Φ.map (F.map h)
  activeMap_id x := by rw [F.map_id,Φ.map_id]
  activeMap_comp _ _ := by rw [F.map_comp,Φ.map_comp]
  LiftedObject := Section F Φ
  objectVal := Section.head
  push := Section.push
  push_id := Section.push_id
  push_comp := Section.push_comp
  push_objectVal t _ h := by
    rw [Section.head_push]
    simpa only [id_comp] using t.map_active (𝟙 _) h
  LiftedArrow := Arrow F Φ
  src := Arrow.src
  dst := Arrow.dst
  arrowVal := Arrow.head
  arrowVal_src s := s.hom.src _
  arrowVal_dst s := s.hom.dst _
  send := Arrow.push
  send_src _ _ := rfl
  send_dst _ _ := rfl
  send_id := Arrow.push_id
  send_comp s := s.push_comp
  send_arrowVal s _ h := by
    rw [Arrow.head_push]
    simpa only [id_comp] using s.hom.natural (𝟙 _) h
  blank s e := s.hom.blank _ e
  refl_exists t :=
    ⟨⟨t, t, Hom.refl t⟩, rfl, rfl, fun f => by rw [Arrow.head_push, Section.head_push]; rfl⟩
  compose_exists := by
    rintro _ ⟨_, _, s⟩ ⟨_, _, t⟩ e
    cases e
    exact ⟨⟨_, _, s.compose t⟩, rfl, rfl, fun _ => rfl⟩

  liftObjects L := by
    simpa only [Section.head_push] using section_exists g L
  liftArrows e e' L hs hd := by
    simp only [Section.head_push] at hs hd
    obtain ⟨s, h⟩ := hom_exists (T := e) (U := e') g (fun p => ⟨L p, hs p, hd p⟩)
    refine ⟨⟨_, _, s⟩, rfl, rfl, fun p => ?_⟩
    rw [Arrow.head_push]
    exact h p
  liftedArrow_ext := by
    rintro _ ⟨_, _, s⟩ ⟨_, _, t⟩ a b h
    cases a
    cases b
    simp only [Arrow.head_push] at h
    obtain rfl := Hom.ext_singles g s t h
    rfl
  homogeneous s h := by
    simp only [Arrow.head_push] at h
    exact Hom.homogeneous g s.hom h _
  inducedByHomology _ _ _ s hs hd p ha hi := by
    choose t ht using fun v => (s v).as_hom (hs v) (hd v)
    simp_rw [ht, Arrow.head_push] at ha hi
    simp_rw [ht]
    exact Hom.inducedByHomology g t p ha hi

end CoherentSections

end

end OAI.CategoryTheory.DG
