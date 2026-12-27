module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope

open CategoryTheory SharedCat Stars

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

section ops

variable {ι G : Type} [Group G] [LinearOrder ι]
variable {P : Aster ι G → Prop} {bw : ι → ℝ}

open Real

/-- Shrinking the windows literally (on leaves). -/
structure Subwindows (A B : Aster ι G) : Prop where
  face : A.face = B.face
  root : A.root = B.root
  le : ∀ i, A.Leaf i → B.wind i ≤ A.wind i

/-- Controlled cut. -/
structure Cut (P : Aster ι G → Prop) (c d : ℝ) extends BinaryCut ι G where
  within : toBinaryCut.Within P
  ctrl : toBinaryCut.Within (Aster.Ctrl c d)

namespace Cut
variable {c d : ℝ} (k : Cut P c d)

def top : Subtype P := ⟨k.parent,k.within.parent⟩
def lhs : Subtype P := ⟨k.left,k.within.left⟩
def rhs : Subtype P := ⟨k.right,k.within.right⟩

def L : k.top ⟶ k.lhs := homOfLE k.toLeft
def R : k.top ⟶ k.rhs := homOfLE k.toRight

end Cut

/-- Monochrome insertion on controlled stars, with test on mass gaps. -/
structure Gaps (bw : ι → ℝ) (c d : ℝ) (allowed : Set ℝ) {J : Finset ι}
    (e : Insertion P J) : Prop where
  ctrl : ∀ s, Aster.Ctrl c d (e.stars.obj s).1
  const : ∀ i ∈ J, ∀ g, e.w i g = e.w i 1
  mass : ∀ i ∈ J, (e.w i 1).mass - bw i ∈ allowed

/-- Nearly critical. -/
abbrev Gap (bw : ι → ℝ) (c d : ℝ) {J : Finset ι} (e : Insertion P J) :=
  Gaps bw c d (Set.Icc (exp (-c-d)) (exp (c-d))) e

/-- Positive, separated from zero. -/
abbrev Excess (bw : ι → ℝ) (c d : ℝ) {J : Finset ι} (e : Insertion P J) :=
  Gaps bw c d (Set.Icc (exp (-(d+c))) (exp (d+c))) e

/-- Negative, separated from zero. -/
abbrev Deficit (bw : ι → ℝ) (c d : ℝ) {J : Finset ι} (e : Insertion P J) :=
  Gaps bw c d {x | -x ∈ Set.Icc (exp (-(d+c))) (exp (d+c))} e

omit [LinearOrder ι] in
lemma Gap.excess {c d : ℝ} {J : Finset ι} {e : Insertion P J} (h : Gap bw c d e)
    (hd : 0 ≤ d) : Excess bw c d e :=
  ⟨h.ctrl,h.const,fun i m => Set.Icc_subset_Icc (exp_le_exp.mpr (by linarith))
    (exp_le_exp.mpr (by linarith)) (h.mass i m)⟩

/-- Estimate for sections. -/
def Meter.Split (m : Meter C) {I : Type} (d : I → ℝ) {X Y : I → C}
    (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ g : ∀ i, Y i ⟶ X i, m.Good d g ∧ ∀ i, g i ≫ f i = 𝟙 _

/-- Estimate for removals; the additional residual estimate is
only required under a further condition. -/
def Meter.RemovalBound (m : Meter C) {I : Type} (d : I → ℝ) (p : ℕ) (near : Prop)
    {J : Finset ι} (X : I → Subsets J ⥤ C) : Prop :=
  ∃ R : ∀ i, Removals (X i),
    (∀ j s t (h : AddsFr j s t), m.Good d (fun i => (R i).r h)) ∧
    (near → ∀ l, List.length l = p → l.Nodup → (∀ j ∈ l, j ∈ J) → ∀ t,
      m.Thin d (fun i => ((R i).residual l).app t))

/-- Quantitative estimates for fixed-root operations. `p` is the number of
reserved projections in a thin residual. No condition above the horizon.
All estimates for even large family types `I : Type` (for example the data
space itself). -/
structure Still (m : Meter C) (X : Subtype P ⥤ C) (bw : ι → ℝ) (p : ℕ) : Prop where
  stay {I : Type} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} {A B : I → Subtype P}
      (hA : ∀ i, Aster.Ctrl c (d i) (A i).1)
      (hB : ∀ i, Aster.Ctrl c (d i) (B i).1)
      (root : ∀ i, (A i).val.root = (B i).val.root)
      (f : ∀ i, A i ⟶ B i) :
    m.Good d (fun i => X.map (f i))
  split {I : Type} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} {A B : I → Subtype P}
      (hA : ∀ i, Aster.Ctrl c (d i) (A i).1)
      (hB : ∀ i, Aster.Ctrl c (d i) (B i).1)
      (w : ∀ i, Subwindows (A i).1 (B i).1)
      (f : ∀ i, A i ⟶ B i) :
    m.Split d (fun i => X.map (f i))
  join {I : Type} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ}
      (k : ∀ i, Cut P c (d i)) :
    ∃ (l : ∀ i, X.obj (k i).lhs ⟶ X.obj (k i).top)
      (r : ∀ i, X.obj (k i).rhs ⟶ X.obj (k i).top),
      m.Good d l ∧ m.Good d r ∧
      ∀ i, X.map (k i).L ≫ l i + X.map (k i).R ≫ r i = 𝟙 _
  remove {I : Type} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} {J : Finset ι}
      (e : I → Insertion P J) (he : ∀ i, Excess bw c (d i) (e i)) :
    m.RemovalBound d p (∀ i, Gap bw c (d i) (e i)) (fun i => (e i).diagram X)
  activate {I : Type} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} {J : Finset ι}
      (e : I → Insertion P J) (he : ∀ i, Deficit bw c (d i) (e i))
      {s t : Subsets J} (f : s ⟶ t) :
    m.Split d (fun i => ((e i).diagram X).map f)

/-- Estimates including arbitrary (switching) restrictions. -/
structure Estimates (m : Meter C) (X : Subtype P ⥤ C) (bw : ι → ℝ) (p : ℕ) : Prop
    extends Still m X bw p where
  restrict {I : Type} {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} {A B : I → Subtype P}
      (hA : ∀ i, Aster.Ctrl c (d i) (A i).1)
      (hB : ∀ i, Aster.Ctrl c (d i) (B i).1)
      (f : ∀ i, A i ⟶ B i) :
    m.Good d (fun i => X.map (f i))

end ops

variable [FDel C]

/-- Summability for sparse columns, after precomposing with suitable powers
of a delayed arrow. We require mere existence of such a structure;
the summation operation can be partial. -/
structure Summation (m : Meter C) where
  sums {X Y : C} (f : ℕ → (X ⟶ Y)) (F : X ⟶ Y) : Prop
  unique {X Y} {f : ℕ → (X ⟶ Y)} {F G} : sums f F → sums f G → F = G
  add {X Y} {f g : ℕ → (X ⟶ Y)} {F G} :
    sums f F → sums g G → sums (fun j => f j + g j) (F + G)
  sub {X Y} {f g : ℕ → (X ⟶ Y)} {F G} :
    sums f F → sums g G → sums (fun j => f j - g j) (F - G)
  post {X Y Z} {f : ℕ → (X ⟶ Y)} {F} (g : Y ⟶ Z) :
    sums f F → sums (fun j => f j ≫ g) (F ≫ g)
  pre {X Y Z} {f : ℕ → (Y ⟶ Z)} {F} (g : X ⟶ Y) :
    sums f F → sums (fun j => g ≫ f j) (g ≫ F)
  tail {X Y} {f : ℕ → (X ⟶ Y)} {F} :
    sums f F → sums (fun j => f (j+1)) (F - f 0)
  cost : ℝ → ℝ
  sparse {d Δ : ℝ} (hd : 0 ≤ d) (hΔ : 0 < Δ)
      {X Y Z : C} {p : End X} (hp : Del (cost Δ) p)
      (g : X ⟶ Y) {f : ℕ → (Y ⟶ Z)}
      (hf : m.Sparse (fun j => d + Δ * j) id f) :
    ∃ F, sums (fun j => (p ^ j : End X) ≫ g ≫ f j) F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope
