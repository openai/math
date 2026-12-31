module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.DG.PostH

/-! Comparing pictures along a common mint. The comparison respects sightlines on *every* live packet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications

open scoped Ac

namespace Overlap

open CategoryTheory.Functor

variable {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode} {b : ℕ}
variable {M N : Metal}

section Observation

variable (S : Test ι)

private def mapObserve (F : Enh M.C N.C) :
    (F.post S.T.bar).h ⋙ S.observe N.C ≅
    S.observe M.C ⋙ (whiskeringRight ..).obj F.h := by
  refine NatIso.ofComponents (fun X => NatIso.ofComponents (fun t => Iso.refl _) ?_) ?_
  · intro p q f
    erw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    exact F.comp_h_map X (S.gen.map f)
  · intro X Y f
    apply NatTrans.ext
    funext t
    rw [NatTrans.comp_app,NatTrans.comp_app]
    have e := atV_post_enh F f (S.gen.obj t)
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id,Category.id_comp]
    exact e

theorem postObserve (F : M.C ⟶ N.C) :
    Nonempty ((F.diag S.T.bar).h ⋙ S.observe N.C ≅
      S.observe M.C ⋙ (whiskeringRight ..).obj F.h) :=
  ⟨isoWhiskerRight (DMap.hMk _) _ ≪≫ mapObserve S F.rep⟩

end Observation

variable [CanvasLaw] (v : U.Valid L b)

include v in
theorem testerShows {F : M.C ⟶ N.C} {r}
    (m : M.Good) (n : N.Good) (f : F.Shows M.price N.price r)
    {hm : U.test.Feasible M.C} {hn : U.test.Feasible N.C}
    {z} (hz : z ∈ L.tube) :
    (F.diag U.test.T.bar).Shows ((U.test.venue M.price hm).P.price z)
      ((U.test.venue N.price hn).P.price z) r := by
  obtain ⟨σ,_,d,s,P,c,-⟩ := v.plank
  obtain ⟨w,hw,rfl⟩ := c hz
  apply DMap.shows_of_trans ((P.shines N v.rich v.inside hw hz).shows n)
  have e : F.diag U.test.T.bar ≫ P.light N = Light.post (P.light M) F :=
    F.diag_pull P.arm.barMap
  rw [e,mul_comm]
  exact ((P.shines M v.rich v.inside hw hz).post hw m f).shows n

omit [CanvasLaw] in
private theorem meet {A B W C : Type} [Category* A] [Category* B] [Category* W] [Category* C]
    {g : Graph} (H : g.Rep A) (P : Portrait W B C) (clean : P.Clean)
    (F G : A ⥤ B)
    (extend : ∀ i : H.post F ≅ H.post G,
      ∃ j : F ≅ G, ∀ v, j.hom.app (H.obj v) = i.hom.app v)
    {R : Roll g W C} (pos : P.Positive R)
    {S T : A ⥤ W ⥤ C}
    (i : F ⋙ P.view ≅ S) (j : G ⋙ P.view ≅ T)
    (a : R.Frame (H.post S)) (b : R.Frame (H.post T)) :
    ∃ k : S ≅ T, ∀ v t h,
      (k.hom.app (H.obj v)).app t ≫ ((b.vertex v).iso t h).hom =
        ((a.vertex v).iso t h).hom := by
  let O := P.view
  obtain ⟨u,hu⟩ := clean.agree pos (x := H.post F) (y := H.post G)
    (a.ofIso (H.postIso i)) (b.ofIso (H.postIso j))
  obtain ⟨k,hk⟩ := extend u
  refine ⟨i.symm ≪≫ isoWhiskerRight k O ≪≫ j,fun v t h => ?_⟩
  let X := H.obj v
  let α := (a.vertex v).iso t h
  let β := (b.vertex v).iso t h
  let l := (i.app X).app t
  let m := (j.app X).app t
  change (l.inv ≫ (O.map (k.hom.app X)).app t ≫ m.hom) ≫ β.hom = α.hom
  rw [← cancel_epi l.hom, Category.assoc l.inv, Iso.hom_inv_id_assoc]
  have e : k.hom.app X = u.hom.app v := hk v
  rw [e,Category.assoc]
  exact hu v t h

private abbrev face (U : Studio ι) (L : Lab ι) (c : Seal.Mode)
    {Y : Mint U.heart} (F : Y.metal.C ⟶ M.C) :=
  U.sight L c Y ⋙ (whiskeringRight ..).obj F.h

include v

private theorem side (c : Seal.Mode) {Y : Mint U.heart} {F : Y.metal.C ⟶ M.C}
    (m : M.Good) {r s} (y : Y.Good r) (f : F.Shows Y.metal.price M.price s)
    (h : U.test.Feasible M.C) :
    ∃ g, (U.stage L).Runs c (U.test.venue M.price h).P.price (r*s) g ∧
      Nonempty (g.h ⋙ U.test.observe M.C ≅ face U L c F) := by
  refine ⟨U.look Y L c ≫ F.diag _, ?_, ?_⟩
  · intro z hz
    exact ((v.look c y).shows hz).trans (testerShows v y.metal m f hz)
  · exact ⟨isoWhiskerRight (DMap.hComp ..) _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (postObserve U.test F).some ≪≫ (associator _ _ _).symm⟩

/-- Comparison over common metal. -/
theorem faces {Y Z : Mint U.heart} {F : Y.metal.C ⟶ M.C} {G : Z.metal.C ⟶ M.C}
    (m : M.Good)
    {r s r' s'} (y : Y.Good r) (z : Z.Good r')
    (f : F.Shows Y.metal.price M.price s) (g : G.Shows Z.metal.price M.price s')
    (l : U.Sightline L c Y) (t : U.Sightline L c Z)
    (e : Y.up ⋙ F.h ≅ Z.up ⋙ G.h) (p : U.test.Packet) :
    ∃ k : U.seen L c Y p ⋙ F.h ≅ U.seen L c Z p ⋙ G.h, ∀ x h,
      k.hom.app (((U.stage L).gen c).obj x) ≫ G.h.map (t.iso x p h).hom =
        F.h.map (l.iso x p h).hom ≫ e.hom.app (U.roll.obj x p) := by
  have hm := v.rich.priced m.complete
  obtain ⟨S,a,⟨i⟩⟩ := side v c m y f hm.feasible
  obtain ⟨T,o,⟨j⟩⟩ := side v c m z g hm.feasible
  have pos : (U.test.portrait M).Positive (U.roll.post (Z.up ⋙ G.h)) := by
    refine ⟨v.tail,?_⟩
    intro x h _
    have q := (Z.lift (U.roll.obj x h)).2
    exact ⟨g.high q.1,g.low q.2⟩
  have complete : ∀ ⦃w⦄, w ∈ L.tube → c.Complete ((U.test.venue M.price hm.feasible).P.price w) :=
    fun _ h => ⟨fun _ => (hm.complete (v.inside h)).directComplete,
      fun _ => (hm.complete (v.inside h)).inverseComplete⟩
  obtain ⟨k,hk⟩ := meet ((U.stage L).gen c) (U.test.portrait M)
    (Test.clean v.rich.resolves) S.h T.h (v.ready.isoH complete a o) pos i j
    ((l.post F.h).restrict (U.roll.matchPost e)) (t.post G.h)
  exact ⟨isoWhiskerRight k ((CategoryTheory.evaluation ..).obj p),fun x h => hk x p h⟩

end Overlap
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
