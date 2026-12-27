module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Across.DensePath

/-!
# Specifying rigidity

* Offset `Align` fixes the two possible incidences, separated or phase-aligned.
* `Sharp`: preserve places; between any two bounded measurable bands of at
  most one possible phase alignment (either actual incidences, `σ = id`,
  or tested in closures, `σ = closure`), intertwine the A_inf
  actions up to the prescribed Frobenius shift. Includes vanishing when not
  aligned.
* `sharp_high`: for Across on charts, to see rigidity on slots it's enough
  to see it on high observed sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rigid

open P3 Set

variable (p : Nat.Primes)

/-- The offset relates an exponent on the left to the corresponding one on the right. -/
def Align (J : Slope) (U V : Set ℝ) (g : ℤ) : Prop :=
  ∃ θ ∈ J, ∃ t ∈ U, ∃ s ∈ V,
    g * Phase.period p - s = -t + Real.log θ

def Certified (J : Slope) (U V : Set ℝ) (out : Option ℤ) : Prop :=
  ∀ g, Align p J U V g → out = some g

end BSD.P4.Rigid

namespace BSD.P4.Rigid
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive P3 P2 Common.Hodge Set

attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Preadditive C]
variable {p : Nat.Primes} {X Y : C}
variable (A : WindowActions p (End X)) (B : WindowActions p (End Y))

/-- Scalars correspond in the indicated lift. For `none`, vacuous: we can
use 1 and 0 to deduce vanishing of the operator. -/
def Related (out : Option ℤ) (a b : AInf p) : Prop :=
  ∀ g, out = some g → b = (AInf.phi ^ g) a

/-- Block of an operator. -/
def block (f : X ⟶ Y) (U V : Set ℝ) :=
  (A.time U).coeHom ≫ f ≫ (B.time V).coeHom

/-- Desired intertwining (including vanishing in the misaligned case). -/
def Obeys (out : Option ℤ) (f : X ⟶ Y) : Prop :=
  ∀ c c', Related out c c' →
    (A.t c).coeHom ≫ f = f ≫ (B.t c').coeHom

variable {A B} {f g : X ⟶ Y} {out : Option ℤ}

lemma Obeys.zero : Obeys A B out 0 := by simp [Obeys]

lemma Obeys.add (hf : Obeys A B out f) (hg : Obeys A B out g) :
    Obeys A B out (f+g) := by
  intro c c' h
  rw [comp_add, add_comp, hf _ _ h, hg _ _ h]

lemma Obeys.none (h : Obeys A B none f) : f = 0 := by
  simpa using h 1 0 (by intro g e; contradiction)

lemma Obeys.some {g : ℤ} (h : Obeys A B (some g) f) (c : AInf p) :
    (A.t c).coeHom ≫ f = f ≫ (B.t ((AInf.phi ^ g) c)).coeHom :=
  h _ _ (by simp [Related])

end BSD.P4.Rigid

namespace BSD.P4.Rigid
open P3 P2 WindowActions Common.Hodge _root_.CategoryTheory CategoryTheory

variable {p : Nat.Primes}

abbrev Code (p : Nat.Primes) := List (Key p)

def code {R : Type*} [Ring R] (a : WindowActions p R) : Code p → R
  | [] => 1
  | k :: l => a.eval k * code a l

theorem code_map {R S : Type*} [Ring R] [Ring S] (a : WindowActions p R) (φ : R →+* S) (l) :
    code (a.map φ) l = φ (code a l) := by
  induction l <;> simp [code, *]

/-- The rigidity equations, in the form afb = cfd. -/
inductive Rule (p : Nat.Primes) (σ : Set ℝ → Set ℝ) (J : Slope) :
    Code p → Code p → Code p → Code p → Prop
  | place (s) : Rule p σ J [.place s] [] [] [.place s]
  | block {U V} (bu : Bornology.IsBounded U) (bv : Bornology.IsBounded V)
      (mu : MeasurableSet U) (mv : MeasurableSet V)
      {out} (cert : Certified p J (σ U) (σ V) out)
      {x y} (rel : Related out x y) :
      Rule p σ J [.time U,.t x] [.time V] [.time U] [.t y,.time V]

variable {C : Type*} [Category* C] [Preadditive C]
  {X Y : C} {J : Slope} {A : WindowActions p (End X)} {B : WindowActions p (End Y)}

variable (σ : Set ℝ → Set ℝ)

def Sharp (J : Slope) (A : WindowActions p (End X)) (B : WindowActions p (End Y)) (f : X ⟶ Y) :=
  ∀ ⦃a b c d⦄, Rule p σ J a b c d →
    (code A a).coeHom ≫ f ≫ (code B b).coeHom =
    (code A c).coeHom ≫ f ≫ (code B d).coeHom

variable {σ} {f : X ⟶ Y}

attribute [-simp] End.one_def End.mul_def

theorem Sharp.place (h : Sharp σ J A B f) (s) :
    (A.place s).coeHom ≫ f = f ≫ (B.place s).coeHom := by
  simpa [code,eval] using h (.place s)

theorem Sharp.obeys (h : Sharp σ J A B f) {U V}
    (bu : Bornology.IsBounded U) (bv : Bornology.IsBounded V)
    (mu : MeasurableSet U) (mv : MeasurableSet V)
    {out} (cert : Certified p J (σ U) (σ V) out) :
    Obeys A B out (block A B f U V) := by
  intro x y r
  simpa [code,eval,block] using h (.block bu bv mu mv cert r)

theorem Sharp.map (h : Sharp σ J A B f)
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Sharp σ J (A.map (F.mapEndRingHom _)) (B.map (F.mapEndRingHom _)) (F.map f) := by
  intro a b c d r
  simp only [code_map]
  exact (by simpa only [Functor.map_comp] using! congrArg F.map (h r))

end BSD.P4.Rigid

namespace BSD.P4.Rigid
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Limits

section Slide

variable {I T C D : Type*} [Finite I] [AddCommGroup T] [Preorder T]
  [IsOrderedAddMonoid T] [Category* C] [Abelian C] [Category* D] [Abelian D]
  {X : Sh I T C} {ps qs rs : List (Cut T)}

namespace ScreenSlot

open TowerEnd

variable (F : C ⥤ D) [F.Additive]
  (u : QSlot.Live X ps qs)

abbrev arrow (a : TowerEnd X ps) (x : T) :=
  (probe F qs u x a).coeHom

variable {F} {C' : Type*} [Category* C'] [Abelian C'] {X' : Sh I T C'} {ps' : List (Cut T)}
  {F' : C' ⥤ D} [F'.Additive] [PreservesFiniteLimits F']
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (v : QSlot.Live X' ps' rs) {r : T → T → Prop}
  (op : Across (Across.charts I F) (Across.charts I F') X X' r)

abbrev window {x y} (h : Corners r qs rs x y) :=
  (op.qslot qs rs).Γ.app x y h

variable {p : Nat.Primes} (σ : Set ℝ → Set ℝ) (J : Slope) (A : WindowActions p (TowerEnd X ps))
  (A' : WindowActions p (TowerEnd X' ps'))

variable {a : TowerEnd X ps}
open Across Filter

abbrev SharpWindow {x y} (h : Corners r qs rs x y) :=
  Sharp σ J (A.map (probe F qs u x)) (A'.map (probe F' rs v y)) (window op h)

variable (F) in
abbrev glass (x : T) :=
  ((charts I F).mapEndRingHom _).comp (TowerEnd.app qs u x)

abbrev SharpChart {x y} (h : Corners r qs rs x y) :=
  Sharp σ J (A.map (glass F u x)) (A'.map (glass F' v y)) ((op.qslot _ _).app x y h)

variable {W : Type} [AddCommGroup W] [PartialOrder W] {R : RayData I W T}

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
lemma glass_bump (x c w) :
    Bumped R c w (glass F u x a).coeHom (glass F u _ a).coeHom :=
  Bumped.map F ((slot qs u a).naturality _)

omit [PreservesFiniteColimits F] in
lemma sec_glass (x) :
    onSections F F (glass F u x a).coeHom = arrow F u a x :=
  onSections_map F ((slot qs u a).app x)


variable [IsOrderedAddMonoid W] [PreservesColimitsOfShape (Cut W) F]

lemma sharp_high (hx : DensePath R (QSlot X qs)) (hy : OpenPath R (QSlot X' rs))
    {x y} (h : Corners r qs rs x y)
    (high : ∀ c, ∀ᶠ w : Cut W in atTop,
      ∃ h' : Corners r qs rs (x+R.bump c w) (y+R.bump c w), SharpWindow u v op σ J A A' h') :
    SharpChart u v op σ J A A' h := by
  intro a b c d r
  simp only [code_map]
  apply arrow_ext_high hx hy
  intro C
  filter_upwards [high C] with w ⟨h',sharp⟩
  have e := (op.qslot _ _).bumped h C w h'
  refine ⟨_,_,
    (glass_bump u _ _ _).comp (e.comp (glass_bump v _ _ _)),
    (glass_bump u _ _ _).comp (e.comp (glass_bump v _ _ _)),?_⟩
  unfold sec
  simp only [onSections_comp,sec_glass]
  simpa only [code_map] using! sharp r

lemma sharp_window {x y} {h : Corners r qs rs x y} (hs : SharpChart u v op σ J A A' h) :
    SharpWindow u v op σ J A A' h := by
  intro a b c d r
  simp only [code_map]
  simpa only [code_map,onSections_comp,sec_glass] using!
    congrArg (onSections F F') (hs r)

end ScreenSlot
end Slide

end BSD.P4.Rigid

end OAI.NumberTheory.BirchSwinnertonDyer
