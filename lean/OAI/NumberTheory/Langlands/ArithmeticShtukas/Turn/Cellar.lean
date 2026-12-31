module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Cellophone
import OAI.NumberTheory.Langlands.DG.MapTrans

/-!
# Lift on one crate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Cellar

open _root_.CategoryTheory DG LatticeModifications PIT Shuttle Supply

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}

abbrev pour (B : Crate H.st.F) : B.cells H v ⥤ Raw H v :=
  B.pour _ _ Finset.Subset.rfl

abbrev atGrain (B : Crate H.st.F) (a : B.cells H v) :=
  index ((pour B).obj a)

section

variable {A D : Type} [Category.{0} A] [Category.{0} D]
  [Preadditive A] [Preadditive D] [Linear ℚ A] [Linear ℚ D]

private lemma mapped (F : A ⥤ D) [F.Additive] :
    Nonempty (cpx.ι A ⋙ (cpx.map F).h ≅ F ⋙ cpx.ι D) := by
  refine ⟨NatIso.ofComponents (cpx.mappedSingleIso F) (fun {a b} u => ?_)⟩
  have h := congrArg (cpx D).π (cpx.mappedSingle_app F u)
  rw [DGCat.π_zcomp, DGCat.π_zcomp] at h
  exact h

end

lemma splice {A : Type} [Category.{0} A] {a b c a' b' c' : A}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
    (p : f ≫ u' = u ≫ g) (q : g ≫ v' = v ≫ h) :
    f ≫ u' ≫ v' = (u ≫ v) ≫ h := by
  rw [← Category.assoc, p, Category.assoc, q, Category.assoc]

section

variable {D : DGCat.{0}} {j : Enh (cpx (Raw H v)) D}
    {x : H.grove.graph.Rep D.Obj} (B : Crate H.st.F)

set_option backward.isDefEq.lazyProjDelta false in
private lemma spelling (read : ReadsRaw x j) :
    ∃ η : ∀ a : B.cells H v,
      (B.restrict Finset.Subset.rfl j).h.obj ((cpx.ι _).obj a) ≅ x.obj (atGrain B a),
    ∀ a b l,
      (B.restrict Finset.Subset.rfl j).h.map ((cpx.ι _).map (catchEdge a b l)) ≫ (η b).hom =
        (η a).hom ≫ @x.map (atGrain B a) (atGrain B b) l := by
  unfold Crate.restrict
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  obtain ⟨r⟩ := read
  obtain ⟨t⟩ := mapped (pour (v := v) B)
  let w := Functor.isoWhiskerRight t j.h
  refine ⟨fun a => w.app a ≪≫ Graph.Rep.isoAt r (atGrain B a), fun a b l => ?_⟩
  exact splice (w.hom.naturality (catchEdge a b l))
    (@r.hom.naturality (atGrain B a) (atGrain B b) l)

end

section

variable {D T : DGCat.{0}} [Stable D] [Stable T]
    {S : D.Obj → Prop} [Stable (D.full S)]
    {x : H.grove.graph.Rep D.Obj} {j : Enh (cpx (Raw H v)) D}
    {P : Price D.triCat} {P' : Price (D.full S).triCat}
    {Q : Price T.triCat} {F G : Enh (D.full S) T}

abbrev vm (mem : ∀ a, S (x.obj a)) (a : H.grove.graph.Obj) : (D.full S).Obj := ⟨x.obj a, mem a⟩

lemma compares [RoofLaw] {θ} (B : Crate H.st.F)
    (up : FaceGoal Finset.Subset.rfl P j θ)
    (read : ReadsRaw x j) (hinged : Hinged H v)
    (stable : D.triCat.Stable S)
    (mem : ∀ a, S (x.obj a))
    (d : P.DirectComplete) (s : P'.Display P (D.ι S).h) (q : Q.DirectComplete)
    (f : P'.MapBounded Q F.h) (g : P'.MapBounded Q G.h)
    (n : ∀ a b : B.cells H v, T.NoNeg
      (G.h.obj (vm mem (atGrain B a))) (G.h.obj (vm mem (atGrain B b))))
    (e : ∀ a : B.cells H v,
      F.h.obj (vm mem (atGrain B a)) ≅ G.h.obj (vm mem (atGrain B a)))
    (law : ∀ a b l (w : vm mem (atGrain B a) ⟶ vm mem (atGrain B b)),
      (D.ι S).h.map w = x.map l →
      F.h.map w ≫ (e b).hom = (e a).hom ≫ G.h.map w) :
    ∃ i : F ≅ G, ∀ a, atV i.hom (vm mem (atGrain B a)) = (e a).hom := by
  obtain ⟨η,p⟩ := spelling B read
  refine Cellophone.lift_cells (up.box B) (fun _ h => h.2)
    stable d s q f g (fun a => vm mem (atGrain B a)) η n e ?_
  intro a b u w hw
  rcases hinged.split u with rfl | ⟨l,rfl⟩
  · have := (D.ι_qff S).faithful
    have : w = 0 := (D.ι S).h.map_injective <| by
      rw [Functor.map_zero]
      exact (cancel_epi (η a).hom).mp <| hw.symm.trans (by
        simp only [Functor.map_zero, Limits.zero_comp]
        exact Limits.comp_zero.symm)
    simp [this]
  exact law a b l w ((cancel_epi (η a).hom).mp (hw.symm.trans (p a b l)))

/-- The law and prescription may refer simply to the hot seeds; then one
has agreement at least on seeds inside the chosen hot box. -/
lemma throat [RoofLaw] {θ} {F G : (D.full S).Obj ⥤ T.Obj}
    (up : FaceGoal Finset.Subset.rfl P j θ)
    (read : ReadsRaw x j) (hinged : Hinged H v)
    (stable : D.triCat.Stable S)
    (mem : ∀ a, S (x.obj a))
    (d : P.DirectComplete) (s : P'.Display P (D.ι S).h) (q : Q.DirectComplete)
    (f : P'.MapBounded Q F) (g : P'.MapBounded Q G)
    (ef : ∃ J : Enh (D.full S) T, J.h = F) (eg : ∃ J : Enh (D.full S) T, J.h = G)
    (hot : Raw H v → Prop)
    (n : ∀ a b, hot a → hot b → T.NoNeg
      (G.obj (vm mem (index a))) (G.obj (vm mem (index b))))
    (e : ∀ a, hot a →
      (F.obj (vm mem (index a)) ≅ G.obj (vm mem (index a))))
    (law : ∀ a b ha hb l (w : vm mem (index a) ⟶ vm mem (index b)),
      (D.ι S).h.map w = x.map l →
      F.map w ≫ (e b hb).hom = (e a ha).hom ≫ G.map w)
    (B : Crate H.st.F)
    (inside : ∀ a, B.inside a.grain.width → hot a) :
    ∃ i : F ≅ G, ∀ a h, i.hom.app (vm mem (index a)) = (e a (inside a h)).hom := by
  obtain ⟨_,rfl⟩ := ef
  obtain ⟨_,rfl⟩ := eg
  have k (a : B.cells H v) : hot ((pour B).obj a) := inside _ a.grown.2
  obtain ⟨i,r⟩ := compares B up read hinged stable mem d s q f g
    (fun a b => n _ _ (k a) (k b))
    (fun a => e _ (k a)) (fun a b => law _ _ (k a) (k b))
  exact ⟨underlyingIso i,fun a h => r ⟨a.grain, a.grown, h⟩⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Cellar
