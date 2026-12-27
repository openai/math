module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Lifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Spell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plain.Plain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Principal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Subdivision.SubdivLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face

/-!
# Lifting on short faces

Take the scalar principal-parts SES in IP to PIP, still short
exact on stars and still with the tests needed for exactness on
faces. Compute on just the plain stars of the given length bound.
Thus compatible values modulo expansions lift locally. Mostly
bookkeeping (finite biproducts; reindexing) to call to Stars.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open BSDSpec Laurent Laurent.Impact
open _root_.CategoryTheory CategoryTheory Limits

namespace Plain

open SharedCat Stars

variable {C : Type 1} [LargeCategory C]
    [Abelian C] {V : Type}

section

variable {A : Type} [Preorder A]

private def LiftsOne {X Y : A ⥤ C} (f : X ⟶ Y) (q : A → Prop) : Prop :=
  ∀ {Z} (x : ∀ a, q a → (Z ⟶ Y.obj a)),
    (∀ a b (h : a ⟶ b) ha hb,
      ∃ d, x a ha ≫ Y.map h - x b hb = d ≫ f.app b) →
    ∃ Z', ∃ e : Z' ⟶ Z, Epi e ∧
      ∃ y : ∀ a, q a → (Z' ⟶ Y.obj a),
        (∀ a ha, ∃ d, y a ha - e ≫ x a ha = d ≫ f.app a) ∧
        ∀ a b (h : a ⟶ b) ha hb, y a ha ≫ Y.map h = y b hb

/-- Tuple version, after renaming. -/
private def LiftsTuple {A' : Type} [Preorder A']
    (X : A' → C) (Y : V → A' → C)
    (f : ∀ a v, X a ⟶ Y v a)
    (go : ∀ {a b : A'}, a ≤ b → ∀ v, Y v a ⟶ Y v b)
    (q : A' → Prop) : Prop :=
  ∀ {Z} (x : ∀ a, q a → ∀ v, Z ⟶ Y v a),
    (∀ a b (h : a ≤ b) ha hb,
      ∃ d, ∀ v, x a ha v ≫ go h v - x b hb v = d ≫ f b v) →
    ∃ Z', ∃ e : Z' ⟶ Z, Epi e ∧
      ∃ y : ∀ a, q a → ∀ v, Z' ⟶ Y v a,
        (∀ a ha, ∃ d, ∀ v, y a ha v - e ≫ x a ha v = d ≫ f a v) ∧
        ∀ a b (h : a ≤ b) ha hb v, y a ha v ≫ go h v = y b hb v

variable {X : A ⥤ C} {Y : V → A ⥤ C}

private lemma tuples {W : A ⥤ C} {q : A → Prop} (p : Parts Y W)
    (f : ∀ v, X ⟶ Y v) (lift : LiftsOne (p.lift f) q) :
    LiftsTuple X.obj (fun v => (Y v).obj) (fun a v => (f v).app a)
      (fun h v => (Y v).map (homOfLE h)) q := by
  intro Z x hx
  let t a := p.map ((evaluation A C).obj a)
  let x' (a) (ha) : Z ⟶ W.obj a := (t a).lift (x a ha)
  have xp (a ha v) : x' a ha ≫ (p.π v).app a = x a ha v := (t a).lift_π _ v
  have fp (a v) : (p.lift f).app a ≫ (p.π v).app a = (f v).app a :=
    NatTrans.congr_app (p.lift_π f v) a
  obtain ⟨Z',e,he,y,hy,k⟩ := lift x' (by
    intro a b h ha hb
    obtain ⟨d,hd⟩ := hx a b h.le ha hb
    refine ⟨d,(t b).π_ext fun v => ?_⟩
    change _ ≫ (p.π v).app b = _ ≫ (p.π v).app b
    rw [Preadditive.sub_comp, xp, Category.assoc, Category.assoc d, fp, NatTrans.naturality,
      ← Category.assoc, xp]
    exact hd v)
  refine ⟨Z',e,he,fun a ha v => y a ha ≫ (p.π v).app a, ?_, ?_⟩
  · intro a ha
    obtain ⟨d,h⟩ := hy a ha
    refine ⟨d, fun v => ?_⟩
    rw [← xp, ← Category.assoc e, ← Preadditive.sub_comp, h, Category.assoc, fp]
  · intro a b h ha hb v
    rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, k a b (homOfLE h) ha hb]

private lemma rename {A' : Type} [Preorder A'] {f : ∀ v, X ⟶ Y v}
    {q : A → Prop} (r : A' → A) (br : Function.Bijective r)
    (er : ∀ a b, r a ≤ r b ↔ a ≤ b)
    (lift : LiftsTuple X.obj (fun v => (Y v).obj) (fun a v => (f v).app a)
      (fun h v => (Y v).map (homOfLE h)) q)
    (go : ∀ {a b : A'}, a ≤ b → ∀ v, (Y v).obj (r a) ⟶ (Y v).obj (r b))
    (eg : ∀ a b (h : a ≤ b) v, go h v = (Y v).map (homOfLE ((er _ _).mpr h))) :
    LiftsTuple (fun a => X.obj (r a)) (fun v a => (Y v).obj (r a)) (fun a v => (f v).app (r a))
      go (fun a => q (r a)) := by
  intro Z x
  obtain ⟨z,e⟩ := (Equiv.piCongrLeft
    (fun a => q a → ∀ v, Z ⟶ (Y v).obj a) (Equiv.ofBijective r br)).symm.surjective x
  change (fun a => z (r a)) = x at e
  subst x
  intro h
  obtain ⟨Z',t,ht,y,hy,k⟩ := lift z (by
    intro a b w
    obtain ⟨a,rfl⟩ := br.2 a
    obtain ⟨b,rfl⟩ := br.2 b
    intro ha hb
    simpa only [eg] using h a b ((er a b).mp w) ha hb)
  refine ⟨_,t,ht,fun a => y (r a),fun _ => hy _,fun a b w ha hb v => ?_⟩
  dsimp only
  rw [eg]
  exact k _ _ ((er _ _).mpr w) ha hb v

end

section

variable [HasLimits C] [AB5Star C] {p : Aster ℝ Laurent.G → Prop}
    {b : Base ℝ Laurent.G} {s : Finset ℝ}

/-- Either face universal property. -/
private def locus (q : Subtype p → Prop) (s : Finset ℝ) : Prop :=
  q = (fun a => a.val.face = s) ∨ s.Nonempty ∧ q = (fun a => s ⊆ a.val.face)

private lemma lifts_one {X Y Q : Subtype p ⥤ C}
    (hX : Regular X b) (hY : Subdivision Y) (hQ : Subdivision Q)
    {f : X ⟶ Y} {g : Y ⟶ Q} (h : IsSES f g)
    {q : Subtype p → Prop} (hq : locus q s) :
    LiftsOne f q := by
  let F := FaceLimit.chosen hX.domain hX.subdiv
  let H := FaceLimit.chosen hX.domain hY
  let K := FaceLimit.chosen hX.domain hQ
  have epi : Epi ((H.map K g).app s) :=
    ((F.isSES H K hX hY hQ h).app s).epi
  intro Z x hx
  have le a : q a → s ⊆ a.val.face := by
    rcases hq with rfl|⟨-,rfl⟩
    · exact fun e => e.ge
    · exact id
  have k a c (u : a ⟶ c) ha hc :
      (x a ha ≫ g.app a) ≫ Q.map u = x c hc ≫ g.app c := by
    obtain ⟨d,e⟩ := hx a c u ha hc
    rw [Category.assoc, ← g.naturality, ← Category.assoc, ← sub_eq_zero,
      ← Preadditive.sub_comp, e, Category.assoc, (h.app c).zero, comp_zero]
  obtain ⟨z,hz⟩ : ∃ z, ∀ a ha, z ≫ K.proj a (le a ha) = x a ha ≫ g.app a := by
    rcases hq with rfl|⟨hs,rfl⟩
    · exact K.liftExists (fun a ha => x a ha ≫ g.app a) (k _ _)
    · exact K.postExists hs (fun a ha => x a ha ≫ g.app a)
        (fun u ha => k _ _ u ha _)
  obtain ⟨Z',e,he,y,u⟩ :=
    surjective_up_to_refinements_of_epi ((H.map K g).app s) z
  refine ⟨Z',e,he,fun a ha => y ≫ H.proj a (le a ha), ?_, ?_⟩
  · intro a ha
    have zero : (y ≫ H.proj a (le a ha) - e ≫ x a ha) ≫ g.app a = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← H.map_app_proj K g,
        ← Category.assoc, ← u, Category.assoc, hz a ha, sub_self]
    exact ⟨_, ((h.app a).lift_f _ zero).symm⟩
  · intro a c v ha hc
    rw [Category.assoc, H.proj_map]

private lemma lifts_many [Finite V] {X Q : Subtype p ⥤ C}
    {Y : V → Subtype p ⥤ C}
    (hX : Regular X b) (hY : ∀ v, Subdivision (Y v)) (hQ : Subdivision Q)
    {f : ∀ v, X ⟶ Y v} {g : ∀ v, Y v ⟶ Q} (h : RowSES f g)
    {q : Subtype p → Prop} (hq : locus q s) :
    LiftsTuple X.obj (fun v => (Y v).obj) (fun a v => (f v).app a)
      (fun h v => (Y v).map (homOfLE h)) q :=
  tuples (Parts.pi Y) f (lifts_one hX (Subdivision.pi hY) hQ (h _) hq)

end

open Raw Formal

variable {S : Finset Nat.Primes} {R : P4.Context} {I : Finset ℝ} {ℓ : ℝ}
    (D : Sheet R) (live : ↑I ⊆ R.model.axes) (B : FiniteAb)
    (k : ℓ ≤ reach S)

private abbrev mSys :=
  (Stars.restrict (ok live k)).obj (D.systemVC _ (ab B) .f) ⋙ SharedCat.Pro.const

include live in
private lemma okLocal (v : (world S).V) :
    (base I).Short ℓ ≤ (Node.laur v.val).Ok R.model.axes :=
  fun _ h => valid_le live _ _ h.1

private abbrev lSys (v : (world S).V) :=
  (Stars.restrict (okLocal (ℓ := ℓ) live v)).obj
    (D.systemVC _ (ab B) .f) ⋙ SharedCat.Pro.const

private abbrev pSys :=
  (Stars.restrict (ok live k)).obj (D.systemYC _ (ab B) .f) ⋙ SharedCat.Pro.const

private abbrev unit (a : Subtype ((base I).Short ℓ)) : Wheel R (.glob S) :=
  ⟨a.val, ok live k _ a.prop⟩

private abbrev inc (v : (world S).V) : mSys D live B k ⟶ lSys D live B v where
  app a := SharedCat.Pro.const.map ((D.localFlowC .f v).push (unit live k a) (ab B))
  naturality a b t := by
    change SharedCat.Pro.const.map _ ≫ _ = _ ≫ SharedCat.Pro.const.map _
    rw [← SharedCat.Pro.const.map_comp, ← SharedCat.Pro.const.map_comp]
    exact congrArg SharedCat.Pro.const.map
      ((D.localFlowC .f v).res_push (show unit live k a ≤ unit live k b from t.le) (ab B))

private abbrev pr (v : (world S).V) : lSys D live B v ⟶ pSys D live B k where
  app a := SharedCat.Pro.const.map ((D.quotFlowC .f v).push (unit live k a) (ab B))
  naturality a b t := by
    change SharedCat.Pro.const.map _ ≫ _ = _ ≫ SharedCat.Pro.const.map _
    rw [← SharedCat.Pro.const.map_comp, ← SharedCat.Pro.const.map_comp]
    exact congrArg SharedCat.Pro.const.map
      ((D.quotFlowC .f v).res_push (show unit live k a ≤ unit live k b from t.le) (ab B))

private lemma seq : RowSES (inc D live B k) (pr D live B k) :=
  .of_app fun a => (D.principalSES_child (unit live k a) (ab B) .f).map SharedCat.Pro.const

private lemma regular (pos : 0 < ℓ) : Regular (mSys D live B k) (base I) := by
  obtain ⟨s,t,-⟩ := D.testsVC (.glob S) (ab B) .f
  exact ((AcyclicShrink.regular t (Node.domain _ _) s).restrict (.short _ pos)
    (ok live k) (valid_le live _)).post _

private lemma subdiv_l (v : (world S).V) : Subdivision (lSys (ℓ := ℓ) D live B v) :=
  ((D.testsVC _ _ _).1.restrict _).post _

private lemma subdiv_p : Subdivision (pSys D live B k) :=
  ((D.testsYC _ _ _).1.restrict _).post _

private lemma go {a b : Lifts.Test (world S) I ℓ} (h : a ≤ b)
    (v : (world S).V) :
    Lifts.go (spell S D live) B h v =
      (lSys D live B v).map
        (homOfLE (show turn a ≤ turn b from spokes_le.mpr h)) :=
  congrArg SharedCat.Pro.const.map
    (FTag.Maps.child_congr _ _ (by rw [D.systemV_map]) .f)

include k in
private lemma on (pos : 0 < ℓ)
    (q : Subtype ((base I).Short ℓ) → Prop) (s : Finset ℝ) (hq : locus q s) :
    Lifts.On (spell S D live) B
      (fun a : Lifts.Test (world S) I ℓ => q (turn a)) :=
  rename turn (bijective k) (fun _ _ => spokes_le)
    (lifts_many (regular D live B k pos) (subdiv_l D live B)
      (subdiv_p D live B k) (seq D live B k) hq)
    (Lifts.go (spell S D live) B) (fun _ _ => go D live B)

end Plain

/-- Lifting property on short faces. -/
public theorem exact_faces (S : Finset Nat.Primes) {R : P4.Context} {I : Finset ℝ}
    (D : Raw.Sheet R) (live : ↑I ⊆ R.model.axes) : ExactFaces (spell S D live) :=
  fun B _ pos k s hs =>
    ⟨Plain.on D live B k pos (fun a => a.val.face = s) s (.inl rfl),
      Plain.on D live B k pos (fun a => s ⊆ a.val.face) s (.inr ⟨hs,rfl⟩)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
