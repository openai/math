module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local

/-!
# Realizing additive generators of stalks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y : Land} {A B : Box X}
variable (S : X.Pt → DG)
  (P : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, S (f y)) → Prop)

/-- Germ represented by a section-family with property P. -/
def Heard (x) (a : S x) : Prop :=
  ∃ (Y : Land) (f : Y ⟶ X) (s : ∀ y, S (f y)) (y : Y.Pt) (e : f y = x),
    Et f ∧ P f s ∧ alongDG S e (s y) = a

/-- Every germ is represented. -/
def Loud : Prop :=
  ∀ x a, Heard S P x a

/-- A sufficient condition for addition of realized germs. -/
structure Wave : Prop where
  zero : ∀ ⦃Y⦄ (f : Y ⟶ X), P f (fun _ ↦ 0)
  add : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s t⦄, P f s → P f t → P f (fun y ↦ s y + t y)
  res : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s⦄, P f s →
    ∀ ⦃Z⦄ (a : Z ⟶ Y), P (a ≫ f) (fun z ↦ s (a z))

variable {S P}

theorem heard {f : Y ⟶ X} (hf : Et f) {s} (hs : P f s) (y) :
    Heard S P (f y) (s y) :=
  ⟨_,_,_,_,rfl,hf,hs,rfl⟩

namespace Wave

theorem heard_zero (w : Wave S P) (x) : Heard S P x 0 :=
  heard (.id _) (w.zero _) x

theorem restrict (w : Wave S P) {f : Y ⟶ X} {s} (hs : P f s)
    {Z} (a : Z ⟶ Y) {g} (e : a ≫ f = g) :
    P g (fun z ↦ alongDG S (atPt e z) (s (a z))) := by
  cases e; exact w.res f hs a

theorem heard_add (w : Wave S P) {x a b}
    (ha : Heard S P x a) (hb : Heard S P x b) : Heard S P x (a+b) := by
  obtain ⟨Y,f,s,y,rfl,hf,hs,rfl⟩ := ha
  obtain ⟨Z,g,t,z,e,hg,ht,rfl⟩ := hb
  obtain ⟨V,c,d,v,hd,h,rfl,rfl⟩ := hg.common f e
  exact heard (hd.comp hf) (w.add _ (w.res _ hs d) (w.restrict ht c h)) v

theorem realize (w : Wave S P) (h : Loud S P) (f : Y ⟶ X)
    (Q : ∀ y, S (f y) → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ s, P (g ≫ f) s → ∀ z, Q (g z) (s z)) :
    ∀ y a, Q y a := by
  intro y a
  obtain ⟨Z,g,t,z,e,hg,ht,rfl⟩ := h (f y) a
  obtain ⟨V,c,d,v,hd,h,rfl,rfl⟩ := hg.common f e
  exact k d hd _ (w.restrict ht c h) v

theorem and {R : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, S (f y)) → Prop}
    (w : Wave S P) (v : Wave S R) :
    Wave S (fun _ f s ↦ P f s ∧ R f s) where
  zero _ f := ⟨w.zero f, v.zero f⟩
  add _ f _ _ p q := ⟨w.add f p.1 q.1, v.add f p.2 q.2⟩
  res _ f _ p _ a := ⟨w.res f p.1 a, v.res f p.2 a⟩

theorem test (m : ∀ x, S x →+ B.stalk x) :
    Wave S (fun _ f s ↦ B.Gl f (fun y ↦ m (f y) (s y))) where
  zero _ f := (B.gl_zero f).congr fun _ ↦ (map_zero _).symm
  add _ _ _ _ p q := (p.add q).congr fun _ ↦ (map_add _ _ _).symm
  res _ _ _ p _ a := p.res a

end Wave

theorem wave_gl (A : Box X) : Wave A.stalk A.Gl :=
  Wave.test (B := A) fun _ ↦ .id _

theorem passes_of_loud {m : ∀ x, A.stalk x → B.stalk x}
    (h : Loud A.stalk (fun _ f s ↦ A.Gl f s ∧ B.Gl f (fun y ↦ m (f y) (s y)))) :
    Passes A B m := by
  intro Y f s hs
  refine B.descent _ <| hs.loc (fun _ g t ↦ B.Gl g (fun y ↦ m (g y) (t y)))
    (fun _ _ _ p _ a ↦ p.res a) fun Q k x a ↦ ?_
  obtain ⟨_,g,t,z,rfl,hg,⟨p,q⟩,rfl⟩ := h x a
  exact k g hg t p q z

theorem law_of_injective (m : ∀ x, (S x).Hom (B.stalk x))
    (inj : ∀ x, Function.Injective (m x))
    (h : Loud S (fun _ f s ↦ B.Gl f (fun y ↦ m (f y) (s y)))) :
    Law S (fun _ f s ↦ B.Gl f (fun y ↦ m (f y) (s y))) :=
  have w := Wave.test (fun x ↦ (m x).toAddMonoidHom)
  { bdd := B.bdd.imp fun _ lo x _ lt _ d ↦ inj x ((lo x lt ((m x).deg₀ d)).trans (map_zero _).symm)
    gl_zero := w.zero
    gl_add := w.add
    gl_neg := fun _ _ _ p ↦ p.neg.congr fun _ ↦ (map_neg _ _).symm
    gl_d := fun _ _ _ p ↦ p.d.congr fun _ ↦ DG.Hom.d_apply₀ ..
    gl_part := fun _ _ _ p i ↦ (p.part i).congr fun _ ↦ DG.Hom.part_apply₀ ..
    gl_res := w.res
    realize := fun _ ↦ w.realize h
    sep := fun _ _ _ p Q k y e ↦ p.sep Q (fun _ g hg l ↦
      k g hg (fun z ↦ inj _ ((l z).trans (map_zero _).symm))) y (by rw [e, map_zero])
    descent := fun _ _ _ p ↦ B.descent _ p }

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
