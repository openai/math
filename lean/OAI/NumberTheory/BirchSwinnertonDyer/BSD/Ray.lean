module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ChartSup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Order.Filter.AtTopBot.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev Sh (I : Type*) (T : Type*) [Category* T] (C : Type*) [Category* C] :=
  T ⥤ Chart I ⥤ C

variable {I T C : Type*} [Category* C]

section

variable [Category* T] [HasLimitsOfShape (Chart I) C]

variable (I C) in
def sections : (Chart I ⥤ C) ⥤ C := lim

variable (I T C) in
def sectionsFunctor : Sh I T C ⥤ T ⥤ C :=
  (Functor.whiskeringRight _ _ _).obj (sections I C)

def Γ (X : Sh I T C) : T ⥤ C := X ⋙ sections I C

def Γmap {X Y : Sh I T C} (f : X ⟶ Y) : Γ X ⟶ Γ Y :=
  (sectionsFunctor I T C).map f

end


section

variable [Category* T] [Abelian C]

def InZero (K : CochainComplex C ℤ) : Prop := K.IsGE 0 ∧ K.IsLE 0

def cohom (R : ChDiagram T C) (n : ℤ) : T ⥤ C :=
  R ⋙ HomologicalComplex.homologyFunctor _ _ n

def H0 (R : ChDiagram T C) : T ⥤ C := cohom R 0

variable [Finite I] [LinearOrder I]

/-- The global Čech complex. -/
def RΓ (X : Sh I T C) : ChDiagram T C := (globalComplex (C := C) T I).obj X

def Concentrated (X : Sh I T C) (d : T) : Prop := InZero ((RΓ X).obj d)

end
variable (I T) in
/-- Two rays per axis, parameterized by widths. -/
@[ext]
structure RayData (I : Type*) (W : Type) (T : Type*)
    [AddCommGroup W] [PartialOrder W] [AddCommGroup T] [Preorder T] where
  ray : I → Bool → W →+o T

namespace RayData

variable {W : Type} [AddCommGroup W] [PartialOrder W] [AddCommGroup T] [Preorder T]
  (r : RayData I W T)

def rayCut (i : I) (b : Bool) (w : Cut W) : Cut T :=
  ⟨r.ray i b w, map_nonneg (r.ray i b) w.2⟩

variable [IsOrderedAddMonoid T]

/-- Single-axis test for the Chinese remainder rule. -/
def Recovers [Abelian C] (R : ChDiagram T C) : Prop :=
  ∀ (i : I) (x y : Cut W) (d : T),
    (((slot (C := C) [r.rayCut i false x, r.rayCut i true y]).obj R).obj d).Acyclic

/-- Cartesian squares for the two rays on one axis. -/
def Pullbacks (F : T ⥤ C) : Prop :=
  ∀ (i : I) (x y : Cut W) (d : T),
    let l := r.rayCut i false x
    let p := r.rayCut i true y
    IsPullback
      (F.map <| homOfLE (show d ≤ d + l.1 from le_add_of_nonneg_right l.2))
      (F.map <| homOfLE (show d ≤ d + p.1 from le_add_of_nonneg_right p.2))
      (F.map <| homOfLE (show d + l.1 ≤ d + l.1 + p.1 from le_add_of_nonneg_right p.2))
      (F.map <| homOfLE (by rw [add_right_comm]; exact le_add_of_nonneg_right l.2))

/-- Weak sheaf condition. -/
structure IsWeak (X : Sh I T C) : Prop where
  invert (d : T) (c : Chart I) (i : I) (b : Bool) (hb : b ∈ (c i).val) (w : Cut W) :
    IsIso ((X.map (homOfLE (show d ≤ d + (r.rayCut i b w).1 from
      le_add_of_nonneg_right (r.rayCut i b w).2))).app c)

variable [Finite I]

/-- Raise all the places indicated by c by w. -/
def bump (c : Chart I) : W →+o T := by
  letI := Fintype.ofFinite I
  exact {
    toFun w := ∑ i, ∑ b ∈ (c i).toFinset, r.ray i b w
    map_zero' := by simp
    map_add' := by intros; simp [Finset.sum_add_distrib]
    monotone' := fun _ _ h =>
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (r.ray _ _).monotone' h }

lemma bump_eq [Fintype I] (c : Chart I) (w : W) :
    r.bump c w = ∑ i, ∑ b ∈ (c i).toFinset, r.ray i b w := by
  unfold bump
  cases Subsingleton.elim (Fintype.ofFinite I) ‹Fintype I›
  rfl

lemma bump_mono {c e : Chart I} (h : c ≤ e) {w : W} (hw : 0 ≤ w) :
    r.bump c w ≤ r.bump e w := by
  let := Fintype.ofFinite I
  rw [r.bump_eq, r.bump_eq]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Patch.toFinset_mono (h i))
      (fun _ _ _ => map_nonneg _ hw)

/-- High along every diagonal chart path. -/
def high : Filter T :=
  ⨆ (d : T) (c : Chart I), map (fun w => d + r.bump c w) atTop

theorem eventually_high {p : T → Prop} :
    (∀ᶠ d in r.high, p d) ↔ ∀ d c, ∀ᶠ w in atTop, p (d + r.bump c w) := by
  simp [high, eventually_iSup, eventually_map]



def ConcentratedHigh [Abelian C] (R : ChDiagram T C) : Prop :=
  ∀ᶠ d in r.high, InZero (R.obj d)

def path (d : T) (c : Chart I) : Cut W ⥤ T :=
  (show Monotone (fun w : Cut W => d + r.bump c w) from
    fun _ _ h => add_le_add_right ((r.bump c).monotone' h) d).functor

def paths : T ⥤ Chart I ⥤ Cut W ⥤ T where
  obj d :=
    { obj := r.path d
      map := fun f => { app := fun w =>
        homOfLE <| add_le_add_right (r.bump_mono f.le w.2) d } }
  map f := { app := fun _ => { app := fun _ => homOfLE (add_le_add_left f.le _) } }

variable [HasColimitsOfShape (Cut W) C]

/-- Localize a twist diagram to charts. -/
def localization : (T ⥤ C) ⥤ Sh I T C :=
  (Functor.whiskeringRight (Cut W) T C) ⋙
  (Functor.whiskeringRight _ _ _).obj colim ⋙
  Functor.whiskeringRight (Chart I) _ _ ⋙
  (Functor.whiskeringLeft _ _ _).obj r.paths

def loc (F : T ⥤ C) : Sh I T C := r.localization.obj F

/-- Chart diagram localized along c in twist d. -/
def locChart (d : T) (c : Chart I) (X : Sh I T C) : Chart I ⥤ C :=
  (r.path d c ⋙ X).flip ⋙ colim


/-- Chart sheaf. `localizes` says that after localizing at the displayed
places of c, adding any of those places to a chart acts invertibly. -/
structure IsSheaf (X : Sh I T C) : Prop extends r.IsWeak X where
  localizes (d : T) (c : Chart I) : c.Inverts (r.locChart d c X)

end RayData

end BSD.P2

namespace BSD.SharedCat.TMap
open P2

variable {I J K T U V : Type*} {W W' W'' : Type}
variable [AddCommGroup T] [Preorder T] [AddCommGroup U] [Preorder U]
variable [AddCommGroup V] [Preorder V]
variable [AddCommGroup W] [PartialOrder W] [AddCommGroup W'] [PartialOrder W']
variable [AddCommGroup W''] [PartialOrder W'']
variable [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V]

/-- Pairs of opposite ray increments go to pairs of opposite ray increments. -/
def Rays (f : TMap T U) (r : RayData I W T) (s : RayData J W' U) : Prop :=
  ∀ (i : I) (x y : Cut W), ∃ (j : J) (x' y' : Cut W'),
    f.cut (r.rayCut i false x) = s.rayCut j false x' ∧
    f.cut (r.rayCut i true y) = s.rayCut j true y'

namespace Rays

variable {f : TMap T U} {g : TMap U V} {r : RayData I W T} {s : RayData J W' U}
variable {t : RayData K W'' V}

theorem trans (hf : f.Rays r s) (hg : g.Rays s t) : (f.trans g).Rays r t := by
  intro i x y
  obtain ⟨j,x',y',hx,hy⟩ := hf i x y
  simpa only [trans_cut, hx, hy] using hg j x' y'

theorem id (r : RayData I W T) : (TMap.id T).Rays r r :=
  fun i x y => ⟨i,x,y,rfl,rfl⟩

theorem shift (hf : f.Rays r s) (u : U) : (f.shift u).Rays r s := hf

theorem translate (r : RayData I W T) (u : T) : (TMap.translate u).Rays r r := id r

end Rays
end BSD.SharedCat.TMap

end OAI.NumberTheory.BirchSwinnertonDyer
