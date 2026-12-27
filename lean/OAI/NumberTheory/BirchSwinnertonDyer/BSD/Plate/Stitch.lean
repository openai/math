module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Heart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathAlgebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve

/-! # Polarized realization, repeated on paths -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


namespace Stitch

open scoped Common.Analytic

variable (A : Shuttle)

abbrev Trip (v) :=
  Arc ((A.x.bc (placeQ ())).tip (arch (placeAlg v)))
    ((A.y.bc (placeQ ())).tip (arch (placeAlg v)))

def Along (X : Cord meshAlg) (x : ∀ v, Trip A v → X v) : Prop :=
  ∃ d f, (A.cord d).Hom X f ∧ ∀ v p, f v (cls ℚ d p) = x v p

lemma one : Along A (unit _) (fun _ _ => (1:ℚ)) :=
  ⟨0,_,A.cord_aug _, fun _ p => aug_cls (R := ℚ) (d := 0) p⟩

variable {A} {X Y : Cord meshAlg}

lemma Along.post {x f} (hx : Along A X x) (hf : X.Hom Y f) :
    Along A Y (fun v p => f v (x v p)) :=
  let ⟨d,_,h,e⟩ := hx
  ⟨d,_,hf.comp h,fun v p => congrArg _ (e v p)⟩


lemma Along.pair {x y} (hx : Along A X x) (hy : Along A Y y) :
    Along A (X.tensor Y) (fun v p => x v p ⊗ₜ[ℚ] y v p) := by
  obtain ⟨d,_,h,e⟩ := hx
  obtain ⟨c,_,r,s⟩ := hy
  refine ⟨d+c,_,(h.tensor r).comp (A.base.path_duplicate placeAlg d c _ _), fun v p => ?_⟩
  erw [LinearMap.comp_apply, duplicate_cls d c p, TensorProduct.map_tmul, e, s]

lemma Along.diag {R : Rise meshAlg} {x} (hx : Along A R.V x) (n) :
    Along A (R.power n) (fun v p => R.diag n (x v p)) := by
  induction n with
  | zero => exact one A
  | succ n ih => exact ih.pair hx


def Hits (A : Shuttle) (R : Rise meshAlg) : Prop :=
  ∃ x : ∀ v, Trip A v → R.level v, Along A R.V (fun v p => (x v p).val)

def Cover (B : Board meshAlg) : Prop :=
  ∀ l : List B.Index, ∃ A, ∀ i ∈ l, Hits A (B.coord i)

variable {B : Board meshAlg}

lemma joint (l : List B.Index) (t : ∀ v, Trip A v → B.Tape v)
    (ht : ∀ i ∈ l, Along A (B.coord i).V (fun v p => (t v p i).val)) :
    Along A (B.joint l).V (fun v p => B.send l (t v p)) := by
  induction l with
  | nil => exact one A
  | cons i l ih =>
    exact (ht i (by simp)).pair (ih (fun _ k => ht _ (List.mem_cons_of_mem _ k)))

lemma repeatAlong (cover : Cover B) {x} (hx : B.Views X x) :
    ∃ (A : Shuttle) (t : ∀ v, Trip A v → B.Tape v), Along A X (fun v p => x v (t v p)) := by
  classical
  obtain ⟨l,n,f,h,e⟩ := hx.multi
  obtain ⟨A,k⟩ := cover l
  choose g r using k
  let t v (p : Trip A v) : B.Tape v := fun i =>
    if hi : i ∈ l then g i hi v p else Classical.ofNonempty
  refine ⟨A,t,?_⟩
  simp_rw [← e]
  refine ((joint l t (fun i hi => ?_)).diag n).post h
  simpa only [t,_root_.dite_eq_left hi] using r i hi

lemma diagram (cover : Cover B) {x} (hx : B.Views X x)
    (b : ∀ v, X v →ₗ[ℚ] ℚ)
    (e : ∀ v p, b v (x v p) = 1) :
    ∃ (A : Shuttle) (d : ℕ) (f : _), (A.cord d).Hom X f ∧
      ∀ v p, b v (f v p) = aug p := by
  obtain ⟨A,t,d,f,h,k⟩ := repeatAlong cover hx
  refine ⟨A,d,f,h,fun v p => ?_⟩
  suffices b v ∘ₗ f v = aug from DFunLike.congr_fun this p
  apply TruncPath.ext
  intro q
  rw [LinearMap.comp_apply,k,e,aug_cls]

end Stitch

open CategoryTheory
open scoped Common.Analytic

/-- One parameter: an open subcurve, two points. -/
structure Stop (Y : QP Qbar) where
  X : QP Qbar
  [curve : X.AffCurve]
  x : X.Seat
  y : X.Seat
  π : X ⟶ Y
  op : AlgebraicGeometry.IsOpenImmersion π.hom.scheme.left

namespace Stop
variable {Y : QP Qbar} (S : Stop Y) (h : ℕ)

attribute [instance] curve

lemma sat (v) : ∃ p : S.X.path placeAlg h S.x S.y v, aug p = 1 :=
  letI : PathConnectedSpace (S.X.pt (arch (placeAlg v))) := curve_pathConnected S.X.space _
  ⟨cls ℚ h (.mk (PathConnectedSpace.somePath _ _)), aug_cls ..⟩

@[instance_reducible]
def path : Rise meshAlg where
  V := S.X.path placeAlg h S.x S.y
  ε _ := aug
  hom := S.X.path_aug ..
  sat := S.sat h

def Slice (A : Shuttle) : Prop :=
  ∃ f : A.base ⟶ S.X, A.x.bc (placeQ ()) ≫ f = S.x ∧ A.y.bc (placeQ ()) ≫ f = S.y

lemma hits (A : Shuttle) (k : S.Slice A) : Stitch.Hits A (S.path h) := by
  obtain ⟨f,l,r⟩ := k
  have hf := f.path placeAlg h l r
  refine ⟨fun v p => ⟨_,?_⟩, h, _,hf,fun v p => rfl⟩
  change aug (mapTo _ _ _ (cls ℚ h p)) = 1
  rw [aug_mapTo,aug_cls]

end Stop

def board (h : ℕ) (Y : QP Qbar) : Board meshAlg where
  Index := Stop Y
  coord S := S.path h

def Sliceable (Y : QP Qbar) : Prop :=
  ∀ l : List (Stop Y), ∃ A, ∀ S ∈ l, S.Slice A

lemma Sliceable.cover {Y} (k : Sliceable Y) (h) : Stitch.Cover (board h Y) := fun l =>
  let ⟨A,g⟩ := k l
  ⟨A,fun (S : Stop Y) m => S.hits h A (g S m)⟩

end BSD.Plate.Ripple

namespace BSD.Plate.QP

open CategoryTheory Ripple Common
open scoped Common.Analytic

variable {Y : QP Qbar} {X : QP Qbar} [X.AffCurve]

/-- Surjectivity on Lie heart. -/
def Reaches (f : X ⟶ Y) (x : X.Seat) {d} (hd : 1 ≤ d) : Prop :=
  ∀ v y, ∃ p : X.LieHeart placeAlg d x v, bearing f x hd v p.val = y

/-- Lift through the Lie heart on the board. -/
def Reel (f : X ⟶ Y) (x : X.Seat) {d} (hd : 1 ≤ d) : Prop :=
  ∃ s, (board (2*d) Y).Reads Y.rudder (X.LieHeart placeAlg d x) s ∧
    ∀ v p y, bearing f x hd v (s v p y).val = y

/-- Through any pool, reel. -/
def Reelable (Y : QP ℚ) : Prop :=
  ∀ c : Y.Pool, ∃ (X : QP Qbar) (_ : X.AffCurve) (x : X.Seat)
    (g : X ⟶ c.obj.bc (placeQ ())), ∀ d (hd : 1 ≤ d),
      Reaches (g ≫ c.ι.bc (placeQ ())) x hd ∧ Reel (g ≫ c.ι.bc (placeQ ())) x hd

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
