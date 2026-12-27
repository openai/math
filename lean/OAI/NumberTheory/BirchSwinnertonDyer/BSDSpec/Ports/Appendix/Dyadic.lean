module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.CostProxy


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory Filter
open scoped ENNReal Topology
open BSDSpec Laurent Volumes

variable {P : Plaza} {L : Alphabet P}
variable {k : Type} [RCLike k] {B : Board L k}

variable {W : Type}

/-- Tight fillings, i.e. diminishing sectional filling costs uniformly. -/
def Fills {R : W → ZMod 2 → B.C} (F : ∀ i, Grid B (R i)) : Prop :=
  ∀ j (ε : ℝ≥0∞), 0 < ε → ∃ t, ∀ i, (F i).charge j t ≤ ε

/-- Tamed on a single row. -/
def Supported {X Y : B.C} (f : X ⟶ Y) :=
  Tamed (fun _ : Unit => f)

/-- Tame on a single row. -/
def SmallPert {R} (G : Grid B R) :=
  Tame (fun _ : Unit => G)

def CloseBlocks {X Y : ℕ → B.C} (f g : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ t, Tendsto (fun i => B.cost (f i - g i) t) atTop (𝓝 0)

/-- Differences tend to zero in cost. -/
def CloseTerms {R : ℕ → ZMod 2 → B.C} (F G : ∀ i, Grid B (R i)) : Prop :=
  ∀ j, CloseBlocks (fun i => (F i).a j) (fun i => (G i).a j) ∧
    CloseBlocks (fun i => (F i).b j) (fun i => (G i).b j) ∧
    CloseBlocks (fun i => (F i).c j) (fun i => (G i).c j) ∧
    CloseBlocks (fun i => (F i).p j) (fun i => (G i).p j)

/-- Lane maps intertwining all four blocks. -/
structure Intertwines {R R'} (F : Grid B R) (G : Grid B R') (u : ∀ j, R j ⟶ R' j) : Prop where
  a j : u j ≫ G.a j = F.a j ≫ u (j+1)
  b j : u j ≫ G.b j = F.b j ≫ u (j+1+1)
  c j : u j ≫ G.c j = F.c j ≫ u (j+1)
  p j : u j ≫ G.p j = F.p j ≫ u j

/-- Laws for finite supports, relative torsion and determinant. -/
structure Dyadic (S : Layout B) (H : Haar (page L)) (T : Torsion B) : Prop where

  -- Support ideal
  tight {X Y : B.C} (f : X ⟶ Y) : Tight (fun _ : Unit => f)
  zero {W : Type} (X Y : W → B.C) : Tamed (fun i => (0 : X i ⟶ Y i))
  finite {X Y : B.C} (f : X ⟶ Y) : B.rank X ≠ ⊤ → Supported f
  sub {W : Type} {X Y : W → B.C} (f g : ∀ i, X i ⟶ Y i) :
    Tamed f → Tamed g → Tamed (fun i => f i - g i)
  comp {W : Type} {X Y Z : W → B.C} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    (Tamed f ∧ Tight g ∨ Tight f ∧ Tamed g) → Tamed (fun i => f i ≫ g i)
  rapid {W : Type} {X Y : B.C} (f : W → (X ⟶ Y)) :
    B.WideApprox f → Tight f → Tamed f

  -- Relative torsion theorem
  exact_row {R} (F : Grid B R) :
    F.Acyclic ↔ Fills (fun _ : Unit => F)
  net {W : Type} {R : W → _} (F : ∀ i, Grid B (R i)) :
    Tame F → ∃ A : Net R, A.Supports F
  /-- Bounded row torsions and computation on any common supports.
  Exactness of each row also follows by `exact_row`. -/
  torsion {W : Type} {R : W → _} (F : ∀ i, Grid B (R i)) :
    Tame F → Fills F →
      (∃ C : ℝ, ∀ i, |T.τ (F i)| ≤ C) ∧
      ∀ A : Net R, A.Supports F →
        TendstoUniformly (A.proxy S F) (fun i => T.τ (F i)) atTop

  -- Sequential continuity
  sequential {R : ℕ → _} (F G : ∀ i, Grid B (R i)) :
    Tame F → Tame G → Fills F → Fills G → CloseTerms F G →
      Tendsto (fun i => T.τ (F i) - T.τ (G i)) atTop (𝓝 0)

  -- Pivot formula and algebra
  pivot {R} (F : Grid B R) :
    SmallPert F → (∀ j, IsIso (F.p j)) →
      F.Acyclic ∧ T.τ F = T.L (F.p 1) - T.L (F.p 0)
  L_comp {X : B.C} (f g : X ⟶ X) :
    Supported (f - 𝟙 _) → Supported (g - 𝟙 _) → IsIso f → IsIso g →
      T.L (f ≫ g) = T.L f + T.L g
  /-- Triangular additivity. (SmallPert for both ends follows by the ideal laws.) -/
  add {R R' R''} (F : Grid B R) (G : Grid B R') (J : Grid B R'')
      (s : ∀ j, TwoPieces (R j) (R'' j) (R' j)) :
    Intertwines F G (fun j => (s j).inl) → Intertwines G J (fun j => (s j).snd) →
      SmallPert G → F.Acyclic → J.Acyclic →
        G.Acyclic ∧ T.τ G = T.τ F + T.τ J

  -- Haar comparison
  finite_iff (X : B.C) : B.rank X ≠ ⊤ ↔ LC (space X)
  finite_L {X : B.C} (f : X ⟶ X) :
    B.rank X ≠ ⊤ → IsIso f → T.L f = H.logDet (spaceMap f)
  finite_τ {R} (F : Grid B R) :
    (∀ j, B.rank (R j) ≠ ⊤) → F.Acyclic →
      (∃ v, Contracted S H F v) ∧
      (∃ w, Contracted S H (basic R) w) ∧
      (∀ v w, Contracted S H F v → Contracted S H (basic R) w → T.τ F = v - w)

  -- Comparison with analytic log determinant and regular-pivot limit formulas
  analytic {X : B.C} (f : X ⟶ X) :
    Supported (f - 𝟙 _) → B.Nuclear (f - 𝟙 _) → IsIso f →
      (T.L f : EReal) = B.logDet f
  agrees {R} (F : Grid B R) (x : ℝ) :
    (HasTorsion F x ∨ HasTorsionWide F x) → SmallPert F ∧ x = T.τ F

/-- Restriction to reals does not change the support criterion or invariants. -/
def RealCompatible (C : Chamber L) (T : Torsion C.Z) (T' : Torsion C.R) : Prop :=
  ∃ (q : C.Z.C ⥤ C.R.C) (u : C.Z.draw ≅ q ⋙ C.R.draw),
    q.Additive ∧
    (∀ X (r : ℝ), C.Z.scalar X r ≫ u.hom.app X =
      u.hom.app X ≫ C.R.scalar (q.obj X) r) ∧
    (∀ X r, balls X r = pull (u.hom.app X) (balls (q.obj X) r)) ∧
    (∀ {W : Type} {X Y : W → C.Z.C} (f : ∀ i, X i ⟶ Y i),
      Tamed f ↔ Tamed (fun i => q.map (f i))) ∧
    (∀ {X : C.Z.C} (f : X ⟶ X), Supported (f - 𝟙 _) → IsIso f →
      T.L f = T'.L (q.map f)) ∧
    (∀ {R} (F : Grid C.Z R) (F' : Grid C.R (q.obj ∘ R)),
      (∀ j, F'.a j = q.map (F.a j)) →
      (∀ j, F'.b j = q.map (F.b j)) →
      (∀ j, F'.c j = q.map (F.c j)) →
      (∀ j, F'.p j = q.map (F.p j)) →
      SmallPert F → F.Acyclic → T.τ F = T'.τ F')

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
