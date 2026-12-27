module
public import OAI.NumberTheory.BirchSwinnertonDyer.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDTiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Read


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology Set
namespace BSD.Ad.World
open CAT

variable (S : World) {X Y A : Type}
  [Finite X] [Finite Y] [Nonempty X]

/-- Reading for statistic f and temperatures l≤u; junk if u<l.
In particular a reading ray from anchor zero has the form
`t ↦ S.read f 0 t`. In an efficient codec's coordinates, give
the hot labels a GHZ template with top temperature u, and the residual
labels one with top temperature l. Both templates have the same bottom. -/
noncomputable def read (f : X → A) (l u : ℝ) : S.Sky X := by
  exact S.blockRead f l u

/-- Direction of the reading ray. For all t≥0, flowing the anchor 0
along this direction for time t gives `S.read f 0 t`. -/
@[expose] def lamp (f : X → A) : Direction (S.Sky X) :=
  Classical.epsilon fun d => ∀ t, 0 ≤ t → d.flow (S.beacon X 0) t = S.read f 0 t

namespace Sky
variable {S}

-- Keep entropy sealed to avoid expensive conversion through
-- Busemann limits (even in kernel replay).
private noncomputable opaque hBox :
    { b : {S : World} → {X A : Type} → [Finite X] → [Nonempty X] →
        S.Sky X → (X → A) → ℝ //
      ∀ {S X A} [Finite X] [Nonempty X] (x : Sky S X) (f : X → A),
        b x f = (S.lamp f).bus (S.beacon X 0) x } :=
  ⟨fun {_ _ _} _ _ x f => (lamp _ f).bus (beacon _ _ 0) x,
   fun {_ _ _} _ _ _ _ => rfl⟩

/-- Entropy, i.e., Busemann relative to anchor zero. -/
noncomputable def h (x : S.Sky X) (f : X → A) : ℝ :=
  hBox.val x f

theorem h_def (x : S.Sky X) (f : X → A) :
    x.h f = (S.lamp f).bus (S.beacon X 0) x := by
  exact hBox.property x f

@[expose] section

/-- A lower temperature cap on the label f: f can control an arbitrary
permutation on a fresh beacon at l. -/
def Supplies (x : S.Sky X) (f : X → A) (l : ℝ) : Prop :=
  ∀ ⦃Z : Type⦄ [Finite Z] [Nonempty Z] (g : A → Equiv.Perm Z),
    control (fun a => g (f a)) ◂ₛ (x ⊗ₛ S.beacon Z l) = x ⊗ₛ S.beacon Z l

/-- Lower cap. No group structure needed. -/
def Lower (x : S.Sky X) (l : ℝ) : Prop := x.Supplies id l

section
variable [AddCommGroup Y]

/-- Shear by subtracting f on the second wire fixes the product. -/
def Push (x : S.Sky X) (f : X → Y) (y : S.Sky Y) : Prop :=
  shear f ◂ₛ (x ⊗ₛ y) = x ⊗ₛ y

/-- Displacement under the shear. -/
def disp (x : S.Sky X) (f : X → Y) (y : S.Sky Y) : ℝ :=
  dist (x ⊗ₛ y) (shear f ◂ₛ (x ⊗ₛ y))

/-- Entropy defect; amount by which the entropy of the target label
increases under the shear. -/
def defect (x : S.Sky X) (f : X → Y) (y : S.Sky Y) : ℝ :=
  (x ⊗ₛ y).h (fun z => z.2 - f z.1) + y.len

/-- Excess above. D(y,x), with the target as first argument. -/
def gap (y x : S.Sky Y) : ℝ := x.defect id y

/-- Upper cap: controlled translations from a fresh beacon at u. -/
def Upper (y : S.Sky Y) (u : ℝ) : Prop :=
  ∀ ⦃Z : Type⦄ [Finite Z] [Nonempty Z] (f : Z → Y), (S.beacon Z u).Push f y

/-- Pair of lower and upper caps. -/
structure Caps (y : S.Sky Y) (l u : ℝ) : Prop where
  le : l ≤ u
  lower : y.Lower l
  upper : y.Upper u

/-- Some caps (possibly quite far apart). -/
def Capped (y : S.Sky Y) : Prop := ∃ l u, y.Caps l u

/-- Projection onto the region with the given upper cap. -/
def reynolds (y : S.Sky Y) (u : ℝ) : S.Sky Y :=
  CAT.project {z | z.Upper u} y

end

end

/-! ### Grading

Construction from D6: flow toward the first coordinate, project to
products, shift that coordinate back. Then limit.
-/

variable {Q K : Type} [Finite Q] [Finite K] [Nonempty Q] [Nonempty K]

/-- One step (at arbitrary flow time t≥0). -/
@[expose] def phaseGrade (x : S.Sky (Q × K)) (t : ℝ) :
    WithLp 2 (S.Sky Q × S.Sky K) :=
  let z := (S.lamp Prod.fst).flow x t
  let a : WithLp 2 (S.Sky Q × S.Sky K) :=
    Classical.epsilon fun a => ∀ (y : S.Sky Q) (k : S.Sky K),
      dist z (a.fst ⊗ₛ a.snd) ≤ dist z (y ⊗ₛ k)
  WithLp.toLp 2 (a.fst.shift (-t), a.snd)

-- Keep the limit construction sealed to help checking nested terms.
private noncomputable opaque gradeBox (x : S.Sky (Q × K)) :
    {z // z = limUnder atTop x.phaseGrade} :=
  ⟨_,rfl⟩

noncomputable def gradePair (x : S.Sky (Q × K)) : WithLp 2 (S.Sky Q × S.Sky K) :=
  (gradeBox x).val

theorem gradePair_eq (x : S.Sky (Q × K)) : x.gradePair = limUnder atTop x.phaseGrade :=
  (gradeBox x).property

@[expose] section

/-- First (quotient) grade in coordinates e. -/
def head (x : S.Sky X) (e : X ≃ Q × K) : S.Sky Q :=
  (e ◂ₛ x).gradePair.fst

/-- Second (kernel) grade in coordinates e. -/
def tail (x : S.Sky X) (e : X ≃ Q × K) : S.Sky K :=
  (e ◂ₛ x).gradePair.snd

variable [AddCommGroup Y]

/-- Comparator lower output. -/
def low (x y : S.Sky Y) : S.Sky Y :=
  (x ⊗ₛ y).head (Flag.diff Y).e

/-- Comparator higher output. -/
def high (x y : S.Sky Y) : S.Sky Y :=
  (x ⊗ₛ y).tail (Flag.diff Y).e

end

end BSD.Ad.World.Sky

end OAI.NumberTheory.BirchSwinnertonDyer
