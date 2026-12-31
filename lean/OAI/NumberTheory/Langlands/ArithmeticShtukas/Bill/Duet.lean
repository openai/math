module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Cast

/-!
# Contact duet

Pairs, at an aperture and label:

* an inter-slot action with full arrow via the lens, and offset taps;
* a same-slot full arrow for preparation.

The ribbon normalization action has already been applied.

Two levels (`Duplex`):
the pin O, on which cable, wage and signal data will be available;
the stage H where we can measure many pin readings at once.
A square from H to O for each pin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay

structure Duet (M : Type) (X Y : RatSlot) (t : ℚ) where
  S : X.Act ⥤ Y.Act
  L : X.Coef ⥤ Y.Act
  β : (X.Γ t ⋙ L) ⟶ S
  tap : M → (S ⟶ S)
  bow : Bow X.Act

variable {M : Type} {t : ℚ}

def Shutter {D : TriCat.{0}} {v : D} (e : v ⟶ v) (w : D) : Prop :=
  ∃ (p : v ⟶ w) (i : w ⟶ v), i ≫ p = 𝟙 _ ∧ p ≫ i = e

/-- Same-slot action square. -/
def Sync {X Y : TriCat.{0}} (a : Bow X) (b : Bow Y) (f : X ⥤ Y) : Prop :=
  ∃ (src : a.A ⋙ f ≅ f ⋙ b.A) (dst : a.T ⋙ f ≅ f ⋙ b.T),
    ∀ v, f.map (a.β.app v) ≫ dst.hom.app v = src.hom.app v ≫ b.β.app (f.obj v)

structure Duplex (M : Type) (X Y : Cast) (t : ℚ) where
  pin : Duet M X.O Y.O t
  stage : Duet M X.H Y.H t


/-- Boolean packet, only requested over a given whole. -/
structure Switch [GeneralizedBooleanAlgebra M] {D : TriCat.{0}} {v : D} (Ω : M)
    (f : M → (v ⟶ v)) : Prop where
  bot : f ⊥ = 0
  whole : f Ω = 𝟙 _
  mult {a b} : a ≤ Ω → b ≤ Ω → f a ≫ f b = f (a ⊓ b)
  sum {a b} : a ≤ Ω → b ≤ Ω → Disjoint a b → f (a ⊔ b) = f a + f b

variable {X Y : Cast}

structure Duplex.Matched [GeneralizedBooleanAlgebra M]
    (d : Duplex M X Y t) (Ω : M) : Prop where
  stageL : TriCat.Exact d.stage.L
  stageS : TriCat.Exact d.stage.S
  pinS : TriCat.Exact d.pin.S
  switch (v) : Switch Ω (fun m => (d.stage.tap m).app v)
  plainL v : v ∈ Coals X.H (X.H.Q.mass v) → Y.plain (d.stage.L.obj v)
  plainS v : X.plain v → Y.plain (d.stage.S.obj v)
  plainT v : X.plain v → X.plain (d.stage.bow.T.obj v)
  sync i : Sync d.stage.bow d.pin.bow (X.right i)
  square i :
    ∃ (ev : ∀ v : X.H.Act,
        (X.fiber i).obj ((X.H.Γ t).obj v) ≅ (X.O.Γ t).obj ((X.right i).obj v))
      (seed : d.stage.L ⋙ Y.right i ≅ X.fiber i ⋙ d.pin.L)
      (dst : ∀ v, (Y.right i).obj (d.stage.S.obj v) ≅ d.pin.S.obj ((X.right i).obj v)),

      (∀ v, (Y.right i).map (d.stage.β.app v) ≫ (dst v).hom =
        seed.hom.app _ ≫ d.pin.L.map (ev v).hom ≫ d.pin.β.app _) ∧
      (∀ m, m ≤ Ω → ∀ v,
        (Y.right i).map ((d.stage.tap m).app v) ≫ (dst v).hom =
          (dst v).hom ≫ (d.pin.tap m).app ((X.right i).obj v))

variable {G : Grid} {n : ℕ}

@[instance_reducible]
def Duet.edge {X Y : RatSlot} (a : Duet M X Y (G.label n)) : Edge G X Y n :=
  ⟨a.S,a.L,a.β⟩

