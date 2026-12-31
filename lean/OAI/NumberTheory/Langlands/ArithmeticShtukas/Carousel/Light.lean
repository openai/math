module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Binds
public import OAI.NumberTheory.Langlands.LatticeModifications.Seal.Relative
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Close pairs separate. Spotted lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

set_option backward.isDefEq.lazyProjDelta false

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {A : Set (Price C.triCat)} {H : Set (Price D.triCat)}
    {p : Enh C D} {F G : Enh s.S C}

lemma ClosePair.under (c : ClosePair s A F G) : s.Under F G :=
  fun _ _ _ _ h l => (c.cut h l).noNeg

lemma light (t : Track s m) (a : Finish A) (c : ClosePair s A F G) :
    Separates s F G where
  noNeg := t.spec.neg_under (c.first.echo a) (c.second.echo a) c.under (c.gen_neg t)
  ext {u v} e := by
    apply t.spec.injective_under (c.first.echo a) (c.second.echo a) c.under (c.second.orth t a)
    change preMap s.gen u = preMap s.gen v
    exact c.gen_ext t fun i => by rw [atV_preMap,atV_preMap]; exact e i

lemma ClosePair.relative (c : ClosePair s A F G) (t : Track s m)
    (a : Finish A) (b : Finish H) (d : Displays A H p) :
    s.Relative m p F G where
  echoF := c.first.echo a
  echoG := c.second.echo a
  echoPF := (c.post d).first.echo b
  echoPG := (c.post d).second.echo b
  orth := (c.post d).second.orth t b
  cut i _ _ _ h l := ⟨(c.post d).under i h l,(c.cut h l).injective d⟩
  seed := (c.post d).gen_neg t

lemma flash [Seal.RelativeLaw]
    (t : Track s m) (a : Finish A) (b : Finish H) (d : Displays A H p)
    (c : ClosePair s A F G) : Spots s p F G where
  after := light t b (c.post d)
  lift v u ok := by
    obtain ⟨w,e⟩ := lift_vertices c t d v u ok
    have z : Aligned (postMap p w) (preMap s.gen v) := by
      have h := Aligned.adj (postMap p w)
        (p.comp_assoc F s.gen).symm (p.comp_assoc G s.gen).symm
      refine h.symm.trans (Aligned.of_eq ((c.post d).gen_ext t ?_))
      intro i
      have hi := h.vertex i
      rw [atV_postMap, e, ok] at hi
      rw [atV_preMap]
      exact hi.eq
    obtain ⟨f,⟨hf,_⟩,_⟩ := (c.relative t a b d).pulls t.spec w v z
    exact ⟨f,fun i => by rw [← atV_preMap, hf, e]⟩
  faithful := by
    intro f g h
    change postMap p f = postMap p g at h
    apply (light t a c).ext
    intro i
    apply (c.seed t i i).injective d
    dsimp only
    rw [← atV_postMap,← atV_postMap,h]

namespace Upgrade

variable {o : Seal B} {d : Enh o.S s.S} (u : Upgrade o s d)
include u

lemma seed_point (i) : Nonempty (d.ob (o.gen.ob i) ≅ s.gen.ob i) :=
  ⟨(vert s.S i).h.mapIso u.compare.some⟩

lemma direct : Track o .direct where
  spec := u.original
  graph := u.pin.graph
  regular i := (u.display i).regular (u.pin.regular i)
  narrow a b ε he := by
    obtain ⟨i,t,h,l⟩ := u.pin.narrow a b ε he
    exact ⟨i,t,(u.display i).high_iff.mp ((s.price i).high_iso h (u.seed_point a).some.symm),
         (u.display i).low_iff.mp ((s.price i).low_iso l (u.seed_point b).some.symm)⟩

lemma covers : Covers o s d :=
  fun i => ⟨i,u.display i⟩

lemma before (a : Finish A) (c : ClosePair s A F G) :
    Separates o (F.comp d) (G.comp d) := light u.direct a (c.pre u.covers)

lemma injects (a : Finish A) (c : ClosePair s A F G) :
    Function.Injective (fun f : F ⟶ G => preMap d f) := by
  intro f g h
  dsimp only at h
  apply (light u.pin a c).ext
  intro i
  obtain ⟨e⟩ := u.seed_point i
  rw [← cancel_epi (F.h.map e.hom), atV_nat, atV_nat]
  rw [← atV_preMap, ← atV_preMap d g, h]

open Function

omit u in
private lemma step {U V W : Type} [Category U] [Category V] [Category W]
    (R : U ⥤ V) (S : V ⥤ W) (T : U ⥤ W) (e : T ≅ R ⋙ S) (x : U)
    (k : Surjective (fun f : x ⟶ x => T.map f))
    (j : Injective (fun f : R.obj x ⟶ R.obj x => S.map f)) :
    Surjective (fun f : x ⟶ x => R.map f) := by
  intro g
  obtain ⟨f,h⟩ := k (e.hom.app x ≫ S.map g ≫ e.inv.app x)
  dsimp only at h
  refine ⟨f,j (show (R ⋙ S).map f = S.map g from ?_)⟩
  rw [← cancel_epi (e.hom.app x), ← e.hom.naturality,h]
  have hh : e.inv.app x ≫ e.hom.app x = 𝟙 _ := (e.app x).inv_hom_id
  erw [Category.assoc,Category.assoc,hh,Category.comp_id]

lemma surj (a : Finish A) (c : Poised s A F) :
    Surjective (fun f : F ⟶ F => preMap d f) := by
  have e : Nonempty ((d.pre C).h ⋙ o.restrict C ≅ s.restrict C) := by
    -- as in ../../LatticeModifications/Seal/Transfer
    unfold Seal.restrict
    rw [← Strict.comp_h, ← DGCat.Obj.comp_pre]
    exact ⟨NatIso.ofComponents (fun g => (g.post _).h.mapIso u.compare.some)
      (fun f => (DG.interchange f _).symm)⟩
  have b := c.pre u.covers
  exact step _ _ _ e.some.symm F
    (u.pin.spec.bijective (c.echo a) (c.echo a) (c.orth u.pin a)).2
    (u.original.bijective (b.echo a) (b.echo a) (b.orth u.direct a)).1

lemma caught [Seal.RelativeLaw] (a : Finish A) (b : Finish H)
    (c : ClosePair s A F G) (r : Displays A H p)
    (f : F.comp d ⟶ G.comp d) (v : p.comp F ⟶ p.comp G)
    (h : Aligned (postMap p f) (preMap d v)) :
    ∃ g : F ⟶ G, preMap d g = f := by
  have val (x) : p.h.map (atV f x) = atV v (d.ob x) := by
    have e := h.vertex x
    rw [atV_postMap, atV_preMap] at e
    exact e.eq
  let w (i) := (u.seed_point i).some
  let z (i) : F.ob (s.gen.ob i) ⟶ G.ob (s.gen.ob i) :=
    F.h.map (w i).inv ≫ atV f (o.gen.ob i) ≫ G.h.map (w i).hom
  have ok (i) : p.h.map (z i) = atV v (s.gen.ob i) := by
    unfold z
    rw [p.h.map_comp,p.h.map_comp,val]
    rw [← DGCat.Obj.comp_h_map,← DGCat.Obj.comp_h_map]
    rw [← atV_nat, ← Category.assoc, ← Functor.map_comp,
        Iso.inv_hom_id, (p.comp F).h.map_id]
    erw [Category.id_comp]
  obtain ⟨g,t⟩ := (flash u.pin a b r c).lift v z ok
  refine ⟨g,(u.before a c).ext fun i => ?_⟩
  rw [atV_preMap, ← cancel_epi (F.h.map (w i).inv), atV_nat, t]
  unfold z
  rw [Category.assoc,Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id,G.h.map_id]
  erw [Category.comp_id]

end Upgrade

section
variable {T : Type} [Category T] {X Y X' Y' X'' Y'' : T}

/-- Heterogeneous arrow factorization, weaker than isomorphism. -/
def Taken (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∃ i j, f = i ≫ g ≫ j

variable {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}

lemma Taken.refl (f : X ⟶ Y) : Taken f f := ⟨𝟙 _,𝟙 _,by simp⟩

lemma Taken.align (h : Aligned f g) : Taken f g := by cases h; exact .refl f

lemma Taken.trans (h : Taken f g) (h' : Taken g k) : Taken f k := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨l,r,rfl⟩ := h'
  exact ⟨i ≫ l,r ≫ j,by simp⟩

lemma Taken.map (h : Taken f g) {W : Type} [Category W] (R : T ⥤ W) :
    Taken (R.map f) (R.map g) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨_,_,by rw [R.map_comp,R.map_comp]⟩

open Function

lemma Taken.fill {W : Type} [Category W] (R : T ⥤ W)
    (x : Surjective (fun a : X ⟶ X => R.map a))
    (y : Surjective (fun a : Y ⟶ Y => R.map a))
    {u : R.obj X ⟶ R.obj Y} (i : X ≅ X') (j : Y ≅ Y')
    (h : Taken u (R.map g)) : ∃ v : X ⟶ Y, u = R.map v := by
  have h' : Taken g (i.hom ≫ g ≫ j.inv) := ⟨i.inv,j.hom,by simp⟩
  obtain ⟨a,b,rfl⟩ := h.trans (h'.map R)
  obtain ⟨z,rfl⟩ := x a
  obtain ⟨w,rfl⟩ := y b
  exact ⟨z ≫ (i.hom ≫ g ≫ j.inv) ≫ w, by simp⟩

end

lemma Upgrade.lure [Seal.RelativeLaw]
    {o : Seal B} {d : Enh o.S s.S} (u : Upgrade o s d)
    (a : Finish A) (b : Finish H)
    (c : ClosePair s A F G) (r : Displays A H p)
    (f : F.comp d ⟶ G.comp d) {X Y : Enh s.S D} (v : X ⟶ Y)
    (x : Nonempty (p.comp F ≅ X)) (y : Nonempty (p.comp G ≅ Y))
    (h : Taken (postMap p f) (preMap d v)) :
    ∃ g : F ⟶ G, preMap d g = f := by
  have z := Aligned.adj (postMap p f) (p.comp_assoc F d).symm (p.comp_assoc G d).symm
  obtain ⟨w,e⟩ := Taken.fill (R := (d.pre D).h) (g := v)
    (u.surj b (c.post r).first) (u.surj b (c.post r).second)
    x.some y.some ((Taken.align z).trans h)
  exact u.caught a b c r f w (z.symm.trans (Aligned.of_eq e))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
