module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FrameLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Inc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Roofs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Spectator

/-!
# Propagation by a centralizer test

Suppose X, Y are two inkings (here views of any quiver) in the spectator
category. Suppose we have an isomorphism of the views at the nominal
spectator placement only. Is there still an iso at another page?

It suffices if the given iso respects all natural endomorphisms of evaluation
at nominal. Indeed this last *equivariant* isomorphism property propagates
to sums of copies and retracts; use the unary width calculus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.P4.Tide

open Rect Motion

namespace Central

variable {Q : Type} [Quiver.{0} Q]
  {A B : Type*} [Category* A] [Category* B] [Preadditive B]
  {X Y : View Q A} {F G : A ⥤ B}

def Square (f : X.post F ⟶ Y.post F) : Prop :=
  ∀ (t : F ⟶ F) (i), t.app (X.obj i) ≫ f.app i = f.app i ≫ t.app (Y.obj i)

variable {I : Type} [Fintype I] (u : I → (G ⟶ F)) (v : I → (F ⟶ G))
  (h : ∑ i, u i ≫ v i = 𝟙 G)

def lift (f : X.post F ⟶ Y.post F) : X.post G ⟶ Y.post G where
  app i := ∑ k, (u k).app (X.obj i) ≫ f.app i ≫ (v k).app (Y.obj i)
  naturality {i j} e := by
    simp only [comp_sum, sum_comp]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    erw [NatTrans.naturality_assoc, f.naturality_assoc, NatTrans.naturality,
      Category.assoc, Category.assoc]

section

include h

private lemma sum_app (a) : ∑ i, (u i).app a ≫ (v i).app a = 𝟙 _ := by
  have k := congrArg ((evaluation A B).obj a).map h
  rw [Functor.map_sum] at k
  exact k

private lemma ext (a) {Z : B} {p q : G.obj a ⟶ Z}
    (e : ∀ k, (v k).app a ≫ p = (v k).app a ≫ q) : p = q := by
  rw [← Category.id_comp p, ← Category.id_comp q, ← sum_app u v h]
  simp only [sum_comp, Category.assoc, e]

variable {f : X.post F ⟶ Y.post F}

lemma lift_in (hf : Square f) (a : F ⟶ G) (i) :
    a.app (X.obj i) ≫ (lift u v f).app i = f.app i ≫ a.app (Y.obj i) := by
  rw [← Category.comp_id (a.app (Y.obj i)), ← sum_app u v h]
  simp only [lift, comp_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Category.assoc, ← Category.assoc, ← NatTrans.comp_app, hf, NatTrans.comp_app]
  simp only [Category.assoc]

lemma lift_sq (hf : Square f) : Square (lift u v f) := by
  intro t i
  refine ext u v h _ (fun k => ?_)
  rw [← Category.assoc, ← NatTrans.comp_app, lift_in u v h hf, NatTrans.comp_app,
    ← Category.assoc ((v k).app _) _ _, lift_in u v h hf, Category.assoc]

private lemma lift_comp {g : Y.post F ⟶ X.post F} (hf : Square f) (hg : Square g)
    (e : f ≫ g = 𝟙 _) : lift u v f ≫ lift u v g = 𝟙 _ := by
  ext i
  rw [View.comp_app, View.id_app]
  refine ext u v h _ (fun k => ?_)
  rw [← Category.assoc, lift_in u v h hf, Category.assoc, lift_in u v h hg,
    ← Category.assoc, ← View.comp_app, e, View.id_app, Category.id_comp, Category.comp_id]

end

def Equivariant (X Y : View Q A) (F : A ⥤ B) :=
  ∃ f : X.post F ≅ Y.post F, Square f.hom

include h in
theorem transfer (e : Equivariant X Y F) : Equivariant X Y G := by
  obtain ⟨f, hf⟩ := e
  have g : Square f.inv := by
    intro t i
    rw [← cancel_epi (f.hom.app i), ← Category.assoc, ← hf, Category.assoc,
      ← View.comp_app, Iso.hom_inv_id, View.id_app, Category.comp_id,
      ← Category.assoc, ← View.comp_app, Iso.hom_inv_id, View.id_app, Category.id_comp]
  exact ⟨⟨_, _, lift_comp u v h hf g f.hom_inv_id, lift_comp u v h g hf f.inv_hom_id⟩,
    lift_sq u v h hf⟩

end Central

open Central Audience

variable {Q : Type} [Quiver.{0} Q] {I P : Type} [AddCommGroup P] [Lattice P] [P2.Mass P ℝ]
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

structure Track (X : Page I P → View Q C) where
  coat (i : Q) : Binder (fun p => (X p).obj i)
  comm {i j : Q} (f : i ⟶ j) {p r} (e : p ≤ r) :
    (coat i).go e ≫ (X r).map f = (X p).map f ≫ (coat j).go e

namespace Track

abbrev Seat (I P : Type) [AddCommGroup P] [Lattice P] [P2.Mass P ℝ]
    (C : Type*) [Category* C] [Preadditive C] [HasFiniteBiproducts C] :=
  Crowd (J := Page I P) C Page.Split

abbrev seat {F : Page I P → C} (b : Binder F) : Seat I P C :=
  ⟨⟨F, fun _ _ e => b.go e.le⟩, fun h => b.sum h⟩

def pass {F G : Page I P → C} (a : Binder F) (b : Binder G) (f : ∀ p, F p ⟶ G p)
    (h : ∀ {p r} (e : p ≤ r), a.go e ≫ f r = f p ≫ b.go e) :
    seat a ⟶ seat b :=
  ⟨⟨f, funext fun _ => funext fun _ => funext fun e => h e.le⟩⟩

variable {X Y : Page I P → View Q C}

def tower (t : Track X) : View Q (Seat I P C) where
  obj i := seat (t.coat i)
  map f := pass _ _ _ (t.comm f)

def Agrees (t : Track X) (s : Track Y) {n : Page I P} (e : X n ≅ Y n) (i : Q) :=
  ∃ f : ∀ p, (X p).obj i ⟶ (Y p).obj i,
    (∀ {p r} (h : p ≤ r), (t.coat i).go h ≫ f r = f p ≫ (s.coat i).go h) ∧
    f n = e.hom.app i

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

theorem compare [Fintype I] [P2.Rect.Flexible P] [IsOrderedAddMonoid P]
    (t : Track X) (s : Track Y) {n} (e : X n ≅ Y n)
    (ext : ∀ a b : Y n ⟶ Y n, (∀ i, t.Agrees s e i → a.app i = b.app i) → a = b)
    (p : Page I P) : Nonempty (X p ≅ Y p) := by
  suffices Equivariant t.tower s.tower (row C p) from ⟨this.choose⟩
  refine (binder C).anywhere _ (fun h _ => transfer _ _ biproduct.total h)
    (fun r => transfer (fun _ : Unit => r.i) (fun _ => r.r) (by simp)) p (y := n) ⟨e, ?_⟩
  intro z i
  let a : X n ⟶ X n := t.tower.whisker z
  let b : Y n ⟶ Y n := s.tower.whisker z
  suffices a ≫ e.hom = e.hom ≫ b from View.congr_app this i
  apply (cancel_epi e.inv).mp
  refine ext _ _ ?_
  intro j hj
  simp only [View.comp_app]
  congr 1
  obtain ⟨f, hf, he⟩ := hj
  rw [← he]
  exact (z.naturality (pass _ _ f hf)).symm

end Track

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D]
  [HasFiniteBiproducts D]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

def post {F : Page I P → D} (b : Binder F) (G : D ⥤ C) [G.Additive] :
    Binder (fun p => G.obj (F p)) where
  go h := G.map (b.go h)
  sum {k i j} h hi hj := by
    have := b.sum h hi hj
    rw [← biprod.mapBiprod_inv_map_desc]
    infer_instance

abbrev attach (X : View Q E) {F : Page I P → D} (b : Binder F) (G : D ⥤ E ⥤ C)
    [G.Additive] :
    Track (fun p => X.post (G.obj (F p))) where
  coat i := post b (G ⋙ (evaluation _ _).obj (X.obj i))
  comm f _ _ e := ((G.map (b.go e)).naturality (X.map f)).symm

end BSD.P4.Tide

/-! ## Checking equivariance on seeds

Two endomorphisms of an inking are equal if they agree at the base
and at all valid high vertices.
-/

namespace BSD.P4.Rect

variable {p : Cfg} {M : Type} {C : Type*} [Category* C] [Abelian C]
  {r : Rate p}

theorem FrameLaw.on_high {X : Raw p C} (h : FrameLaw X r) (a b : X ⟶ X)
    (hh : ∀ s c u, r.High s c u → a.app (.high s c u) = b.app (.high s c u)) :
    a = b := by
  let H i := a.app i = b.app i
  have go {i j} (f : i ⟶ j) (e : Epi (X.map f)) (hi : H i) : H j := by
    apply (cancel_epi (X.map f)).mp
    rw [a.naturality, b.naturality, hi]
  have step s I : H (.eye (.step s I)) := by
    obtain neg | pos := le_total I.hi I.lo
    · exact (h.step_empty s I neg).eq_of_src _ _
    obtain ⟨u, hu⟩ := (r.eventually_high s I.hi).exists
    exact go (Frame.Edge.see s I.hi u I) (h.see_ses pos hu).epi (hh _ _ _ hu)
  ext i
  cases i with
  | high s c u =>
      by_cases hu : r.High s c u
      · exact hh _ _ _ hu
      · exact (h.high_out hu).eq_of_src _ _
  | band s v k l =>
      obtain ⟨u, hu, ek, g⟩ := (h.wide s 0).exists_epi_read v k l
      exact go (Frame.Edge.expand s 0 u v k l ek.le) g (hh _ _ _ hu)
  | eye i =>
      cases i with
      | step s I => exact step ..
      | cell A =>
          refine h.joint (.small A one_pos) ?_

          intro B ab _ _ sm
          obtain ⟨s, th⟩ := sm.exists_thick p
          have k := go (Frame.Edge.eyeEdge (.showCell th)) (h.epi_showCell th) (step _ _)
          let f := Frame.Edge.eyeEdge (p := p) (.act ab)
          change _ ≫ X.map f = _ ≫ X.map f
          rw [← a.naturality, ← b.naturality, k]

/-- Slightly generalized to matrix inks with a faithful realization. -/
theorem ink_ext {D : Type*} [Category* D] {X : Inks p M D}
    (F : D ⥤ C) [F.Faithful]
    (h : ∀ c, FrameLaw ((X.post F).pigment c) r) (a b : X ⟶ X)
    (base : a.app .base = b.app .base)
    (hh : ∀ t s c u, r.High s c u →
      a.app (.hue t (.high s c u)) = b.app (.hue t (.high s c u))) :
    a = b := by
  ext i
  cases i with
  | base => exact base
  | hue c i =>
    apply F.map_injective
    exact View.congr_app ((h c).on_high ((a.post F).pigment c) ((b.post F).pigment c)
      (fun _ _ _ hi => congrArg F.map (hh _ _ _ _ hi))) i

end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
