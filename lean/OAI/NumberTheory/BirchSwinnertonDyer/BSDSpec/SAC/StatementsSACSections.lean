module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Poles
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The section category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

/-- Length and tensor exactness conditions on the section category. -/
class Length (C : Type 1) [SmallCategory C] [Abelian C] [MonoidalCategory C] where
  len : C → ℝ
  nonneg (X) : 0 ≤ len X
  faithful (X) : len X = 0 ↔ IsZero X
  invariant {X Y} (e : X ≅ Y) : len X = len Y
  additive (S : ShortComplex C) (h : S.ShortExact) : len S.X₂ = len S.X₁ + len S.X₃
  unit : len (𝟙_ C) = 1
  multiplicative (X Y) : len (X ⊗ Y) = len X * len Y
  tensorLeft (X : C) :
    PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X)
  tensorRight (X : C) :
    PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X)
  complete (X : C) :
    ∃ _ : MetricSpace (Subobject X),
      (∀ A B : Subobject X, dist A B = len ↑(A ⊔ B) - len ↑(A ⊓ B)) ∧
      CompleteSpace (Subobject X)
  joins {X : C} (s : Set (Subobject X)) : ∃ a, IsLUB s a
  meets {X : C} (s : Set (Subobject X)) : ∃ a, IsGLB s a

export Length (len)

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Length C]
variable {X : C}

def size (U : Subobject X) := len (U : C)

def gap (U V : Subobject X) := size (U ⊔ V) - size (U ⊓ V)

/-- Arbitrary joins and meets (`⨆`, `⨅`). -/
abbrev joinSet : SupSet (Subobject X) := ⟨fun s => (Length.joins s).choose⟩

abbrev meetSet : InfSet (Subobject X) := ⟨fun s => (Length.meets s).choose⟩

attribute [local instance] joinSet meetSet


/-! ## One axis -/

variable (w : Weights) (W : Pole ⥤ C)

/-- Inclusion under increasing a pole. -/
def inc {B B' : Pole} (h : B ≤ B') := W.map (homOfLE h)

/-- Sections satisfying the lowering d. -/
def lower (B : Pole) {d : Pole} (hd : 0 ≤ d) : Subobject (W.obj B) :=
  imageSubobject (inc W (sub_le_self B hd))

structure Drop where
  cell : Cell
  depth : ℝ
  nonnegative : 0 ≤ depth

def Drop.pole (x : Drop) := x.depth • x.cell.pole

/-- One may form a full slot evaluation for drop x at B
using any enlargement by an auxiliary nonnegative pole e disjoint from x,
of sufficient mass. -/
structure Auxiliary (B : Pole) (x : Drop) where
  e : Pole
  nonneg : 0 ≤ e
  disjoint (l) : x.pole.val l * e.val l = 0
  ample : w.width x.pole ≤ w.width (B + e)

lemma Drop.nonneg (x : Drop) : 0 ≤ x.pole :=
  fun l => mul_nonneg x.nonnegative (Set.indicator_nonneg (fun _ _ => zero_le_one) l)

def evaluate {B x} (a : Auxiliary w B x) :=
  inc W (le_add_of_nonneg_right a.nonneg) ≫
    cokernel.π (inc W (sub_le_self (B + a.e) x.nonneg))

structure Sections : Prop where
  mono {A B} (h : A ≤ B) : Mono (inc W h)
  length (B) : len (W.obj B) = max (w.width B) 0
  minimum (A B : Pole) :
    ∃ (D : Pole) (hD : D ≤ A), D.val = A.val ⊓ B.val ∧
      ∀ (T : Pole) (ha : A ≤ T) (hb : B ≤ T),
        imageSubobject (inc W ha) ⊓ imageSubobject (inc W hb) =
          imageSubobject (inc W (hD.trans ha))
  auxiliary (B x) : Nonempty (Auxiliary w B x)
  full {B x} (a : Auxiliary w B x) :
    len (cokernel (inc W (sub_le_self (B + a.e) x.nonneg))) = w.width x.pole
  kernel {B x} (a : Auxiliary w B x) :
    kernelSubobject (evaluate w W a) = lower W B x.nonneg
  common_kernel (B : Pole) {I : Type} (x : I → Drop)
      (disjoint : Pairwise fun i j => Disjoint (x i).cell.set (x j).cell.set)
      (a : ∀ i, Auxiliary w B (x i)) :
    ENNReal.ofReal (len (cokernel (⨅ i, kernelSubobject (evaluate w W (a i))).arrow)) =
      min (ENNReal.ofReal (len (W.obj B))) (∑' i, ENNReal.ofReal (w.width (x i).pole))

/-! ## Joint vanishing on two axes -/

structure Test where
  band : Band
  depth : ℝ
  pos : 0 < depth

def Test.drop (x : Test) : Drop := ⟨.time x.band, x.depth, x.pos.le⟩

def margin (s : Seam) (x y : Test) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ u ∈ x.band.set, ∀ v ∈ y.band.set,
      let t := u.1 - v.1
      x.depth + Real.exp (-t) * y.depth + ε ≤ s.val (t, u.2 * v.2⁻¹)

def proj (A : Pole) (x : Test) :=
  cokernel.π (inc W (sub_le_self A x.drop.nonneg))

def jointKernel (s : Seam) (A B : Pole) : Subobject (W.obj A ⊗ W.obj B) :=
  ⨅ x, ⨅ y, ⨅ (_ : margin s x y),
    kernelSubobject (proj W A x ⊗ₘ proj W B y)

structure Vanishing : Prop where
  restriction (s : Seam) (hs : 0 ≤ s) {A B A' B'} (a : A ≤ A') (b : B ≤ B') :
    (Subobject.pullback (inc W a ⊗ₘ inc W b)).obj (jointKernel W s A' B') =
      jointKernel W s A B
  null_length (s : Seam) (hs : 0 ≤ s) (h : w.energy s = 0) (A B : Pole) :
    size (jointKernel W s A B) =
      max (w.width A - w.μ s) 0 * max (w.width B - w.ν s) 0
  tests (s : Seam) (A B : Pole) (F : Level) (p : Gal(F/ℚ) → ℝ → ℝ)
      (h : Presents F.K.val p s) :
    jointKernel W s A B =
      ⨅ x, ⨅ y, ⨅ (_ : margin s x y ∧ x.band.F = F ∧ y.band.F = F),
        kernelSubobject (proj W A x ⊗ₘ proj W B y)


/-! ## Finite tensor notation -/

variable {I : Type}

def tensorList (X : I → C) : List I → C
  | [] => 𝟙_ C
  | i :: l => X i ⊗ tensorList X l

def tensorListMap {X Y : I → C} (f : ∀ i, X i ⟶ Y i) :
    (l : List I) → (tensorList X l ⟶ tensorList Y l)
  | [] => 𝟙 (𝟙_ C)
  | i :: l => f i ⊗ₘ tensorListMap f l

variable [Finite I]

/-- All the indices (arbitrary ordering). -/
def axes (I : Type) [Finite I] : List I :=
  letI := Fintype.ofFinite I
  Finset.univ.toList

def tensorPi (X : I → C) := tensorList X (axes I)

def tensorMap {X Y : I → C} (f : ∀ i, X i ⟶ Y i) : tensorPi X ⟶ tensorPi Y :=
  tensorListMap f (axes I)

/-- Tensor rectangle in this section system. -/
def rectangle (B : I → Pole) := tensorPi (fun i => W.obj (B i))

def transition {A B : I → Pole} (h : A ≤ B) : rectangle W A ⟶ rectangle W B :=
  tensorMap fun i => inc W (h i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
