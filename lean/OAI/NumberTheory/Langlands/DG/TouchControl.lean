module

public import OAI.NumberTheory.Langlands.DG.Touch
public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.DG.Anchor
import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.MoritaTensor

/-! Touchstones for control of transformations. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory

variable {A B : DGCat.{0}} {K L : Shape}

theorem StrictIso.qffOfStable [Stable A] [Stable B] (e : StrictIso A B) : e.hom.QFF :=
  (Strict.qEquiv_of_cancel e.inv e.left e.right).1

namespace Touch

structure Tight (T : Touch K) (X Y : Diag K A) : Prop where
  rigid : T.Rigid X Y
  noNeg : (K ⤇ A).NoNeg X Y

def PureTest (T : Touch K) : Prop :=
  ∀ {A : DGCat.{0}} [Stable A] {X Y : Diag K A},
    (∀ i j, A.NoNeg (X.ob (T.v i)) (Y.ob (T.v j))) → T.Tight X Y

variable {T : Touch K} {U : Touch L}

theorem PureTest.tight [Stable A] (h : T.PureTest) {X Y : Diag K A}
    (k : ∀ i j, A.NoNeg (X.ob (T.v i)) (Y.ob (T.v j))) : T.Tight X Y := h k

/-- Reduce to slices on the right. -/
theorem PureTest.reduce [Stable A] (h : T.PureTest) {X Y : Diag (K.tensor L) A}
    (k : ∀ i j, U.Tight ((L.inr (T.v i)).act X) ((L.inr (T.v j)).act Y)) :
    (T.tensor U).Tight X Y := by
  have q : T.Tight ((curry ..).obj X) ((curry ..).obj Y) :=
    h (fun i j => (k i j).noNeg)
  exact ⟨q.rigid.tensor (fun i j => (k i j).rigid),
    (curry_qEquiv ..).1.noNeg.mpr q.noNeg⟩

theorem PureTest.tensor (h : T.PureTest) (k : U.PureTest) : (T.tensor U).PureTest :=
  fun n => h.reduce (fun i j => k (fun r s => n (i,r) (j,s)))

@[instance_reducible]
def unit : Touch Shape.one where
  Idx := Unit
  step _ _ := Unit
  v _ := ()
  path _ := .id ()
  src _ := rfl
  tgt _ := rfl
  id _ := ()
  path_id _ := rfl

theorem unit_pure : unit.PureTest := by
  intro A _ X Y n
  let r := (Anchor.one A).symm
  refine ⟨⟨?_,?_⟩, r.qffOfStable.noNeg.mpr (n () ())⟩
  · intro f g q
    exact r.faithful (q ())
  · intro e h _
    refine ⟨r.inv.wire (e ()), Cord.Links.of_wire r ?_, fun _ => r.right_wire (e ())⟩
    rw [r.right_wire]
    exact h ()

end Touch

theorem Cord.trip_id (x : A.Obj) : (id x).trip = .id x :=
  Journey.ext rfl rfl (fun _ => DGCat.Obj.route_id ..)

variable {I : Type}

@[instance_reducible]
def Touch.ofGraph (vert : I → A.Obj) (edge : I → I → Type)
    (arr : ∀ {i j}, edge i j → (vert i ⟶ vert j)) (r : ∀ i, edge i i)
    (hr : ∀ i, arr (r i) = 𝟙 _) : Touch A.bar where
  Idx := I
  v := vert
  step := edge
  path f := (cord (arr f)).trip
  src _ := rfl
  tgt _ := rfl
  id := r
  path_id i := by rw [hr]; exact Cord.trip_id _

/-- Write a square of total arrows as an ordinary naturality equation. -/
theorem Cord.Links.naturality {X Y : Enh A B} {i j : A.Obj} {f : i ⟶ j} {x y : Cord B}
    (l : x.Links (X.ob i) (Y.ob i)) (r : y.Links (X.ob j) (Y.ob j))
    (p : X.route (cord f) ≫ₛ y = x ≫ₛ Y.route (cord f)) :
    X.h.map f ≫ r.iso.hom = l.iso.hom ≫ Y.h.map f := by
  apply Cord.eq
  rw [← Cord.seq_cord, ← Cord.seq_cord, l.iso_cord, r.iso_cord]
  exact p

variable [Category.{0} I]

@[instance_reducible]
def Touch.ofFunctor (j : I ⥤ A.Obj) : Touch A.bar :=
  ofGraph j.obj (fun x y => x ⟶ y) j.map (fun i => 𝟙 i) j.map_id

theorem Control.tight {j : I ⥤ A.Obj} (h : Control A B j) {X Y : Enh A B}
    (n : ∀ i k, B.NoNeg (X.ob (j.obj i)) (Y.ob (j.obj k))) :
    (Touch.ofFunctor j).Tight X Y := by
  refine ⟨⟨fun _ _ => h.ext n, ?_⟩, h.noNeg n⟩
  intro e l p
  obtain ⟨α,w⟩ := h.lift_app n (fun i => (l i).iso.hom)
    (fun f => (l _).naturality (l _) (p f))
  refine ⟨cord α,(Cord.isIso_iff α).mp (h.reflects α ?_),fun i => ?_⟩
  · intro i
    rw [w]
    infer_instance
  · exact (Cord.congr (w i)).trans (l i).iso_cord

end OAI.NumberTheory.Langlands.DG
