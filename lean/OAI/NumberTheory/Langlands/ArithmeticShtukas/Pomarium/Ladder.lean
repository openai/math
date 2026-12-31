module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Promotes.Knot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Turns
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.DG.Linear

/-!
# Using promotion for retracts and crossings

Applications of the promotion principle (`Promotes` from `Promotes.Knot`):

* A split inclusion of one functor in finitely many copies of another.
  Such data on seeds can be extended to **all** objects (both functors
  bounded enhanced into a directly complete category; no-negative-Ext
  hypotheses as in `Promotes.split`).
* Crossing an endofunctor U past a transformation β : S ⟶ T, i.e.,
  identifying Uβ with βU up to isomorphism. We use an enhancement of
  β and promote such crossings from seeds: see `Promotes.cross` for
  the precise hypotheses. Crossing T itself past β implies the
  all-powers statement `Turns` (see `turns_of_cross`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open CategoryTheory DG

section Promote

variable {A : Type} [Category.{0} A]
variable {C D : DGCat.{0}} [Stable C] [Stable D]

variable {J : A ⥤ C.Obj} {P : Price C.triCat}

lemma Promotes.split (pro : Promotes J P)
    {Q : Price D.triCat} (qc : Q.DirectComplete)
    {F G : C.Obj ⥤ D.Obj}
    (ef : ∃ F' : Enh C D, F'.h = F) (eg : ∃ G' : Enh C D, G'.h = G)
    (f : P.MapBounded Q F) (g : P.MapBounded Q G)
    (ff : ∀ a b, D.NoNeg (F.obj (J.obj a)) (F.obj (J.obj b)))
    (fg : ∀ a b, D.NoNeg (F.obj (J.obj a)) (G.obj (J.obj b)))
    (gf : ∀ a b, D.NoNeg (G.obj (J.obj a)) (F.obj (J.obj b)))
    {n} (s : Split n (J ⋙ F) (J ⋙ G)) :
    ∃ t : Split n F G,
      (∀ i a, (t.up i).app (J.obj a) = (s.up i).app a) ∧
      (∀ i a, (t.down i).app (J.obj a) = (s.down i).app a) := by
  obtain ⟨F, rfl⟩ := ef
  obtain ⟨G, rfl⟩ := eg
  choose u hu using fun i => pro.lift qc f g fg (s.up i).app (fun k => (s.up i).naturality k)
  choose d hd using fun i => pro.lift qc g f gf (s.down i).app (fun k => (s.down i).naturality k)
  have sum (X) :
      atV (∑ i, u i ≫ d i) X = ∑ i, atV (u i) X ≫ atV (d i) X := by
    simp only [← atV_comp]
    exact (vert D X).h.map_sum _ _
  -- Check one enhanced identity on generators; then specialize everywhere.
  have e : ∑ i, u i ≫ d i = 𝟙 F := by
    refine pro.uniq qc f f ff fun a => ?_
    rw [sum, atV_id]
    simp only [hu, hd]
    exact s.total a
  refine ⟨⟨fun i => (underlying C D).map (u i), fun i => (underlying C D).map (d i), fun X => ?_⟩,
    hu, hd⟩
  have h := sum X
  rw [e, atV_id] at h
  exact h.symm

lemma Promotes.cross (pro : Promotes J P) {S T U : Enh C C} (b : S ⟶ T)
    (f : P.MapBounded P S.h) (g : P.MapBounded P T.h) (h : P.MapBounded P U.h)
    (l : ∀ i j, C.NoNeg (U.ob (S.ob (J.obj i))) (S.ob (U.ob (J.obj j))))
    (m : ∀ i j, C.NoNeg (U.ob (S.ob (J.obj i))) (T.ob (U.ob (J.obj j))))
    (r : ∀ i j, C.NoNeg (U.ob (T.ob (J.obj i))) (T.ob (U.ob (J.obj j))))
    (x : ∀ i, Adder S.h T.h ((underlying C C).map b) U.h (J.obj i))
    (z : ∀ {i j} (k : i ⟶ j), Adder.Motion (J.map k) (x i) (x j)) :
    ∃ d : ∀ X, Adder S.h T.h ((underlying C C).map b) U.h X,
      ∀ (X Y) (a : X ⟶ Y), Adder.Motion a (d X) (d Y) := by
  have fh : P.MapBounded P (U.comp S).h := by rw [DGCat.Obj.comp_h]; exact f.trans h
  have hf : P.MapBounded P (S.comp U).h := by rw [DGCat.Obj.comp_h]; exact h.trans f
  have gh : P.MapBounded P (U.comp T).h := by rw [DGCat.Obj.comp_h]; exact g.trans h
  have hg : P.MapBounded P (T.comp U).h := by rw [DGCat.Obj.comp_h]; exact h.trans g
  obtain ⟨s, hs⟩ := pro.liftIso pro.dc fh hf l (fun i => (x i).left)
    (fun k => by rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map]; exact (z k).1)
  obtain ⟨t, ht⟩ := pro.liftIso pro.dc gh hg r (fun i => (x i).right)
    (fun k => by rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map]; exact (z k).2)
  -- Promote the square as an equality of enhanced transformations.
  let u : U.comp S ⟶ U.comp T := (U.post _).h.map b
  let v : S.comp U ⟶ T.comp U := (U.pre _).h.map b
  have au X : atV u X = U.h.map (atV b X) := atV_post_enh U b X
  have av X : atV v X = atV b (U.ob X) := atV_pre U b X
  have e : u ≫ t.hom = s.hom ≫ v := by
    refine pro.uniq pro.dc fh hg m fun i => ?_
    rw [atV_comp, atV_comp, au, av, hs, ht]
    exact (x i).square
  refine ⟨fun X => ⟨isoV s X, isoV t X, ?_⟩, ?_⟩
  · have a := congrArg (fun h => atV h X) e
    beta_reduce at a
    rw [atV_comp, atV_comp, au, av] at a
    exact a
  · intro X Y a
    have h := atV_nat s.hom a
    rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map] at h
    have k := atV_nat t.hom a
    rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map] at k
    exact ⟨h, k⟩

end Promote

section Power

variable {C : TriCat.{0}}

/-- B can be moved past the given bow step. -/
private def Skips (a : Bow C) (B : C ⥤ C) :=
  ∃ (d : a.A ⋙ B ≅ B ⋙ a.A) (e : a.T ⋙ B ≅ B ⋙ a.T),
    ∀ X, B.map (a.β.app X) ≫ e.hom.app X =
      d.hom.app X ≫ a.β.app (B.obj X)

variable {a b : Bow C} {B D : C ⥤ C}

private lemma Skips.arrow (s : Skips a B) (X) :
    Nonempty (Arrow.mk (a.β.app (B.obj X)) ≅ Arrow.mk (B.map (a.β.app X))) := by
  obtain ⟨d, e, h⟩ := s
  exact ⟨(Arrow.isoMk (d.app X) (e.app X) (h X).symm).symm⟩

private lemma Skips.comp (s : Skips a B) (t : Skips a D) : Skips a (B ⋙ D) := by
  obtain ⟨d, e, h⟩ := s
  obtain ⟨d', e', h'⟩ := t
  refine ⟨Functor.isoWhiskerRight d D ≪≫ Functor.isoWhiskerLeft B d',
    Functor.isoWhiskerRight e D ≪≫ Functor.isoWhiskerLeft B e', fun X => ?_⟩
  change D.map (B.map _) ≫ D.map (e.hom.app X) ≫ e'.hom.app (B.obj X) =
    (D.map (d.hom.app X) ≫ d'.hom.app (B.obj X)) ≫ _
  erw [← Category.assoc, ← D.map_comp, h, D.map_comp, Category.assoc, h', Category.assoc]
  rfl

private lemma Skips.mul (s : Skips a B) (t : Skips b B) : Skips (a * b) B := by
  obtain ⟨d, e, h⟩ := s
  obtain ⟨d', e', h'⟩ := t
  refine ⟨Functor.isoWhiskerLeft a.A d' ≪≫ Functor.isoWhiskerRight d b.A,
    Functor.isoWhiskerLeft a.T e' ≪≫ Functor.isoWhiskerRight e b.T, fun X => ?_⟩
  change _ ≫ e'.hom.app (a.T.obj X) ≫ b.T.map (e.hom.app X) =
    (d'.hom.app (a.A.obj X) ≫ b.A.map (d.hom.app X)) ≫ _
  have p : B.map (b.A.map (a.β.app X)) ≫ d'.hom.app (a.T.obj X) =
      d'.hom.app (a.A.obj X) ≫ b.A.map (B.map (a.β.app X)) :=
    d'.hom.naturality _
  erw [Bow.mul_beta, Bow.mul_beta, B.map_comp, Category.assoc,
    ← Category.assoc (B.map (b.β.app _)), h', Category.assoc,
    ← Category.assoc, p, Category.assoc, ← b.β.naturality, ← Category.assoc (b.A.map _),
    ← b.A.map_comp, h, b.A.map_comp, Category.assoc, Category.assoc]
  rfl

/-- Local interchange, natural on all objects, suffices for all powers. -/
lemma turns_of_cross
    (x : ∀ X, Adder a.A a.T a.β a.T X)
    (z : ∀ (X Y) (k : X ⟶ Y), Adder.Motion k (x X) (x Y)) :
    Turns a := by
  have one : Skips a a.T :=
    ⟨NatIso.ofComponents (fun i => (x i).left) (fun k => (z _ _ k).1),
     NatIso.ofComponents (fun i => (x i).right) (fun k => (z _ _ k).2),
     fun X => (x X).square⟩
  intro i
  have h : Skips a (a ^ i).T := by
    induction i with
    | zero =>
      rw [pow_zero]
      refine ⟨Iso.refl a.A, Iso.refl a.T, fun X => ?_⟩
      exact (Category.comp_id (a.β.app X)).trans (Category.id_comp _).symm
    | succ n ih => rw [pow_succ]; exact ih.comp one
  intro j X
  apply Skips.arrow
  induction j with
  | zero =>
    rw [pow_zero]
    refine ⟨Iso.refl (a ^ i).T, Iso.refl (a ^ i).T, fun Y => ?_⟩
    change (a ^ i).T.map (𝟙 Y) ≫ 𝟙 _ = 𝟙 ((a ^ i).T.obj Y) ≫ 𝟙 _
    rw [(a ^ i).T.map_id]
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Power

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
