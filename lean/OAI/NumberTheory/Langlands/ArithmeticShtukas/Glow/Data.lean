module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow
public import OAI.ArithmeticGeometry.Langlands.Slot
public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.Price.RankDef
public import OAI.NumberTheory.Langlands.Cuts.Coh

/-!
# Shining the degree-zero test down a path

Abstract visibility lemma (core of P5 Glow).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open ArithmeticGeometry.Langlands

open CategoryTheory CategoryTheory.Limits UpperHalfPlane
open scoped Ac

variable {C D E : TriCat.{0}}

structure StableCone (S : D → Prop) : Prop where
  zero {X} : IsZero X → S X
  ext {X Y Z} : D.ext X Y Z → S X → S Z → S Y
  susp {X Y} : D.susp X Y → S X → S Y

/-- Approximation by the stable cone on good seeds. -/
def Generates (R : Price D) (Good : D → Prop) : Prop :=
  ∀ S, StableCone S → Good ≤ S →
    ∀ Y, R.High (-1/3) Y → ∀ ε : ℝ, 0 < ε →
      ∃ X Z, D.ext X Y Z ∧ S X ∧ R.mass (R.lower 1 Z) ≤ ε

/-- Shutter: a test of a Bow, between two coefficient-valued functors. -/
structure Shutter (D E : TriCat.{0}) where
  A : D ⥤ E
  T : D ⥤ E
  β : A ⟶ T
  exactA : TriCat.Exact A
  exactT : TriCat.Exact T

namespace Shutter

variable (b : Shutter D E) (Q : Price E) (Good : D → Prop)

/-- All sources passing the degree bound on good seeds. -/
def Live (Q : Price E) (Good : D → Prop) (S : D ⥤ E) : Prop :=
  TriCat.Exact S ∧ ∀ Y, Good Y → Q.High (-1) (S.obj Y)

variable (J : C ⥤ D)

/-- Jointly epic with ghosts. Ghosts don't have to fit one tuple;
a saturated ideal formulation. -/
def Shines (Y : D) : Prop :=
  ∀ ⦃Z⦄ (q : Mor (Q.H (-1/2) (b.T.obj Y)) Z),
    Q.Hmap (-1/2) (b.β.app Y) ≫ₐ q = 0 →
    (∀ S, Live Q Good S → ∀ g : S ⟶ b.T,
      (∀ X, g.app (J.obj X) = 0) →
      Q.Hmap (-1/2) (g.app Y) ≫ₐ q = 0) →
    q = 0

/-- Degree bound and shining on good seeds. -/
structure Fresh : Prop where
  src : Live Q Good b.A
  tgt : Live Q Good b.T
  shines (Y) : Good Y → b.Shines Q Good J Y

end Shutter

section

/-- Matching Bows after display. Source and target via natural isomorphisms. -/
structure Bridge (a : Bow C) (b : Bow D) (J : C ⥤ D) (F : D ⥤ E) where
  A : J ⋙ b.A ⋙ F ≅ a.A ⋙ J ⋙ F
  T : J ⋙ b.T ⋙ F ≅ a.T ⋙ J ⋙ F
  comm (X) : F.map (b.β.app (J.obj X)) ≫ T.hom.app X =
    A.hom.app X ≫ F.map (J.map (a.β.app X))

/-- The shutter on postcomposing a bow. -/
def shutter (b : Bow D) (G : D ⥤ E) (hg : TriCat.Exact G) : Shutter D E where
  A := b.A ⋙ G
  T := b.T ⋙ G
  β := Functor.whiskerRight b.β G
  exactA := fun _ _ _ _ _ t => hg (b.exactA t)
  exactT := fun _ _ _ _ _ t => hg (b.exactT t)

def center (x : ℝ) : ℍ := ⟨⟨-x,1⟩, zero_lt_one⟩

structure Projector (C : TriCat.{0}) where
  D : TriCat.{0}
  b : Bow D
  J : C ⥤ D
  s : Slot.RatSlot
  F : D ⥤ s.Act
  R : ℝ → Price D
  Good : ℚ → D → Prop

namespace Projector

variable (H : Projector C)

def eval (t : ℚ) := H.F ⋙ H.s.Γ t

/-- Normalized hypotheses (price centers at height 1). All constants in the
conclusion depend only on d, K, bgt, not on δ,j. -/
structure Ready (P : Price C) (a : Bow C) (d K : ℕ) (bgt : Slot.Rates)
    (w δ : ℝ) : Prop where
  weight : 0 < w
  loss : 0 ≤ δ
  budget : H.s.Budget d bgt
  integral : H.s.Q.IsIntegral
  display (x) : (H.R x).Display (H.s.P (center x)) H.F
  bridge : Nonempty (Bridge a H.b H.J H.F)
  exact : TriCat.Exact H.J
  sends (x) : P.Sends (H.R x) H.J K
  mass (X) : (H.R 0).mass (H.J.obj X) ≤ K * P.mass X
  active : P.Sends P a.A 0
  slide : P.Sends P a.T δ
  susp (j : ℕ) (p : ℝ) {X Y} : C.susp X Y →
    P.rk (p+1) ((a^j).β.app Y) = P.rk p ((a^j).β.app X)
  shadow (x) : (H.R x).Sends (H.R x) H.b.T δ
  upper (x) : ∃ M : ℝ, 0 < M ∧ ∀ Y, (H.R x).mass (H.b.T.obj Y) ≤ M * (H.R x).mass Y
  lower (Y) : (1 - δ) * (H.R 0).mass Y ≤ w * (H.R 0).mass (H.b.T.obj Y)
  gen (x : ℝ) (t : ℚ) : x + K < t → Generates (H.R x) (H.Good t)
  fresh (t : ℚ) (h : TriCat.Exact (H.eval t)) :
    (shutter H.b (H.eval t) h).Fresh H.s.Q (H.Good t) H.J
  passive (t : ℚ) {Y Z} (f : Y ⟶ Z) :
    H.s.Q.rk (-1/2) ((H.eval t).map f) = 0 →
    H.s.Q.rk (-1/2) ((H.eval t).map (H.b.A.map f)) = 0

end Projector

end

/-- Quantitative path detection theorem. -/
def Shine : Prop :=
  ∀ (d K : ℕ) (bgt : Slot.Rates), ∃ M : ℝ, 0 < M ∧
    ∀ {C : TriCat.{0}} (P : Price C) (a : Bow C) (H : Projector C)
      {w δ}, H.Ready P a d K bgt w δ →
    ∀ j : ℕ, 1 ≤ j → δ * j ≤ 1/128 →
    ∀ (p : ℝ) (X : C), P.Icc (p + 1/4) (p+1 - 1/4) X →
      (H.R 0).mass (H.J.obj X) ≤ M * w ^ j * P.rk p ((a^j).β.app X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
