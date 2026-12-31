module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Stain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.RingCompare

/-!
Ambient comparison agrees on evaluating opens and equations
on all generalized functions in all powers of the leg.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {A : C} {n : ℕ}

namespace Tower

variable {G : Type} [Group G] {F : Frame k G}
variable {p : F.site.Sh ⥤ C} [IsSite F.site]
variable (S : Tower p) {a : Bool}

def pose (X : (F.stage a (free G n)).Test) (i : Fin n) :
    S.obj (F.under X) ⟶ leg p a :=
  S.legPt a ((F.label X).label i).toOne

/-- Domain A in slice over leg^n, function on A. Sightings on realized
test points. Thus In ideal = belongs by evaluation on these points.
Within open = all such points lie there (regardless of function). -/
def ink (t : Fin n → (A ⟶ leg p a)) (x : S.Func A) : Stain (F.stage a (free G n)) :=
  fun X z => ∃ f : S.obj (F.under X) ⟶ A,
    (∀ i, f ≫ t i = S.pose X i) ∧ S.atPt f x = z

end Tower

namespace Seal

variable {F : Aff l ⥤ C}
variable {P Q : Aff l} (x : Seal F P)

def spill (f : x.obj ⟶ F.obj Q) : P ⟶ Q := (x.bij.2 f).choose
lemma go_spill (f : x.obj ⟶ F.obj Q) : x.go ≫ F.map (x.spill f) = f := (x.bij.2 f).choose_spec

lemma spill_pre {R} {y : Seal F R} (f : x.obj ⟶ y.obj) (g : y.obj ⟶ F.obj Q) :
    x.spill (f ≫ g) = read f ≫ y.spill g :=
  x.bij.1 (by
    dsimp only
    rw [x.go_spill,F.map_comp,← Category.assoc,← natural f,Category.assoc,y.go_spill])

end Seal

namespace Bank

variable {F : Aff l ⥤ C} (b : Bank F)

lemma drop {X} {Q} (u : A ⟶ b.S.aff.obj Q) (x : Q.unop) (f : b.S.obj X ⟶ A) :
    coeff ((b.stamp X).spill (f ≫ u ≫ (b.a Q).hom)) x =
      b.S.atPt f (b.S.sendFunc u x) := by
  let p : X.base ⟶ Q := b.S.read (Y := b.S.low Q) (f ≫ u)
  have e : (b.stamp X).spill (f ≫ u ≫ (b.a Q).hom) = b.e.map p := by
    apply (b.stamp X).bij.1
    dsimp only
    rw [(b.stamp X).go_spill]
    exact (b.push p).trans (by unfold p; erw [b.S.emit_read,Category.assoc]) |>.symm
  rw [e]
  rfl

end Bank

namespace Dock

variable {F : Aff l ⥤ C} (N : Dock F)

abbrev pallet (Z : C) (n : ℕ) := cargo N.realize Z n

variable {Z : C}
variable {Q : Aff l} (t : Fin n → (A ⟶ Z)) (u : A ⟶ F.obj Q) (x : Q.unop)

abbrev receiver (X : (N.pallet Z n).site.Test) := N.mark ((N.pallet Z n).proj.obj X)

abbrev stamp (X : (N.pallet Z n).site.Test) : Fin n → ((N.receiver X).obj ⟶ Z) :=
  (N.pallet Z n).label X

def paint : Stain (N.pallet Z n).site :=
  fun X z => ∃ f : (N.receiver X).obj ⟶ A,
    (∀ i, f ≫ t i = N.stamp X i) ∧ coeff ((N.receiver X).spill (f ≫ u)) x = z

lemma paint_stable : Stain.Stable (N.paint t u x) := by
  rintro X Y g _ ⟨f,h,rfl⟩
  let v : (N.receiver X).obj ⟶ (N.receiver Y).obj := g.hom
  have hv : N.stamp X = fun i => v ≫ N.stamp Y i := g.good
  exact ⟨v ≫ f, by simp [hv,h], by rw [Category.assoc,(N.receiver X).spill_pre]; rfl⟩

lemma paint_detects (X : (N.pallet Z n).site.Test)
    (w : (N.receiver X).obj ⟶ F.obj Q)
    (t : Fin n → ((N.receiver X).obj ⟶ Z)) (h : t = N.stamp X)
    (x : Q.unop) :
    Stain.Detects (N.paint t w x) X (coeff ((N.receiver X).spill w) x) := by
  subst t
  apply Stain.detects
  · exact ⟨𝟙 _,by simp,by rw [Category.id_comp]⟩
  · rintro Y _ ⟨f,h,rfl⟩
    exact ⟨⟨f,funext fun i => (h i).symm⟩,by rw [(N.receiver Y).spill_pre]; rfl⟩

end Dock

variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable [IsSite F.site] [IsSite F'.site]
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {a b : Bool}

namespace Link

variable (w : Link p q)

lemma paint_left (y : leg p a ≅ leg q b) (t : Fin n → (A ⟶ leg p a))
    {Q} (u : A ⟶ w.s.aff.obj Q) (x : Q.unop) :
    Stain.Along (w.dock.paint (fun i => t i ≫ y.hom) (u ≫ w.σ.hom.app Q) x)
      ((w.left y).load n)
      (w.s.ink t (w.s.sendFunc u x)) := by
  intro X z
  unfold Dock.paint Tower.ink
  apply exists_congr
  intro f
  apply and_congr
  · refine forall_congr' fun i => ?_
    change f ≫ t i ≫ y.hom = 𝟙 _ ≫ w.s.pose X i ≫ y.hom ↔ _
    erw [Category.id_comp,← Category.assoc,cancel_mono]
    rfl
  · exact iff_of_eq (congrArg (· = z) ((w.dock.b false).drop (X := F.under X) u x f))

lemma paint_right (t : Fin n → (A ⟶ leg q b))
    {Q} (u : A ⟶ w.t.aff.obj Q) (x : Q.unop) :
    Stain.Along (w.dock.paint t u x)
      ((w.right b).load n)
      (w.t.ink t (w.t.sendFunc u x)) := by
  intro X z
  unfold Dock.paint Tower.ink
  apply exists_congr
  intro f
  apply and_congr
  · refine forall_congr' fun i => ?_
    change f ≫ t i = 𝟙 _ ≫ w.t.pose X i ≫ 𝟙 _ ↔ _
    erw [Category.id_comp,Category.comp_id]
    rfl
  · have h := (w.dock.b true).drop (X := F'.under X) u x f
    change coeff (((w.dock.b true).stamp (F'.under X)).spill (f ≫ u ≫ 𝟙 _)) x = _ at h
    erw [Category.comp_id] at h
    exact iff_of_eq (congrArg (· = z) h)

lemma paint_detects_right (X : (F'.stage b (free H.Z n)).Test) (x : X.base.unop) :
    Stain.Detects
      (w.t.ink (w.t.pose X) (w.t.sendFunc (w.t.port (F'.under X)) x)) X x := by
  let Y := ((w.right b).load n).obj X
  let z := w.dock.receiver Y
  let u := w.t.port (F'.under X)
  have e : z.spill u = 𝟙 _ := by
    apply z.bij.1
    dsimp only
    erw [z.go_spill,w.t.aff.map_id,Category.comp_id]
    exact (Category.comp_id u).symm
  have h : w.t.pose X = w.dock.stamp Y := by
    funext i
    change _ = 𝟙 _ ≫ w.t.pose X i ≫ 𝟙 _
    simp
  apply Stain.Stable.detects (w.dock.paint_stable _ _ _) (w.paint_right _ u x)
  have := w.dock.paint_detects Y u _ h x
  erw [e] at this
  exact this

/-- For the structure-ring comparison compatible with affine coordinates
(unique, isomorphism under recognition hypotheses), all function stain
memberships agree. -/
theorem coherent :
    ∃ c : w.s.OMap w.t.toScene,
      (∀ {Q A} (u : A ⟶ w.s.aff.obj Q) (x : Q.unop),
        c.app A (w.s.sendFunc u x) =
          w.t.sendFunc (Q := w.e.obj Q) (u ≫ w.σ.hom.app Q) x) ∧
      ∀ {n a b} (y : leg p a ≅ leg q b)
        {A} (t : Fin n → (A ⟶ leg p a)) (x : w.s.Func A),
        Stain.Coheres (w.s.ink t x) (w.t.ink (fun i => t i ≫ y.hom) (c.app A x))
          (across ((w.left y).load n) ((w.right b).load n)) := by
  obtain ⟨c,h⟩ := Scene.ring_of_compare w.σ
  refine ⟨c,@h,?_⟩
  intro n a b y A t x
  obtain ⟨u,rfl⟩ := w.s.represent_bij.2 x
  rw [Scene.represent,h]
  exact Stain.Stable.simultaneous (w.dock.paint_stable _ _ _)
    (w.paint_left _ _ _ _) (w.paint_right _ _ _)

end Link

/-- On domain the realization of a slice test, membership detectable
on that test itself, for arbitrary coordinate. Thus the stain
interpretation directly reads the original equations and opens
(on every test of the stage). -/
theorem Tower.ink_detects (S : Tower p) (X : (F.stage a (free G.Z n)).Test) (x : X.base.unop) :
    Stain.Detects
      (S.ink (S.pose X) (S.sendFunc (S.port (F.under X)) x)) X x :=
  (show Link p p from ⟨S,S,Retag.refl _,Iso.refl _⟩).paint_detects_right X x
