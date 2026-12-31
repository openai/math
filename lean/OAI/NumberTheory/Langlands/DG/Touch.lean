module

public import OAI.NumberTheory.Langlands.DG.Cord.CordIso
import OAI.NumberTheory.Langlands.DG.CurryEquiv

/-!
# Touchstones in a shape

A reflexive graph in the shape's journey category; used for testing and
constructing isomorphisms between diagrams. For a pair of diagrams we
call `Rigid` the extension property for natural isomorphisms specified on
this graph, together with detection of arbitrary diagram arrows there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory

variable {K L : Shape} {C : DGCat.{0}}

/-- A test graph through a shape. -/
structure Touch (K : Shape) where
  Idx : Type
  step : Idx → Idx → Type
  v : Idx → K.Obj
  path : ∀ {i j}, step i j → Journey K
  src : ∀ {i j} (f : step i j), (path f).src = v i
  tgt : ∀ {i j} (f : step i j), (path f).tgt = v j
  id : ∀ i, step i i
  path_id : ∀ i, path (id i) = .id (v i)

namespace Touch

variable (T : Touch K)

/-- Arrow along a step. -/
@[instance_reducible]
def go (X : Diag K C) {i j} (f : T.step i j) : Cord C :=
  (T.path f).run X

theorem src_go (X : Diag K C) {i j} (f : T.step i j) :
    (T.go X f).src = X.ob (T.v i) := by rw [go, Journey.src_run, T.src f]

theorem tgt_go (X : Diag K C) {i j} (f : T.step i j) :
    (T.go X f).tgt = X.ob (T.v j) := by rw [go, Journey.tgt_run, T.tgt f]

theorem go_nat (x : Cord (K ⤇ C)) {i j} (f : T.step i j) :
    T.go x.src f ≫ₛ x.tip (T.v j) = x.tip (T.v i) ≫ₛ T.go x.tgt f := by
  have h := (T.path f).nat x
  rw [T.src f, T.tgt f] at h
  exact h

def Detect (X Y : Diag K C) : Prop :=
  ∀ (f g : X ⟶ Y), (∀ i, atV f (T.v i) = atV g (T.v i)) → f = g

/-- Touchstones detect arrows and suffice for building isomorphisms. -/
structure Rigid (X Y : Diag K C) : Prop where
  detect : T.Detect X Y
  link (e : T.Idx → Cord C)
      (h : ∀ i, (e i).Links (X.ob (T.v i)) (Y.ob (T.v i)))
      (nat : ∀ ⦃i j⦄ (f : T.step i j), T.go X f ≫ₛ e j = e i ≫ₛ T.go Y f) :
    ∃ x : Cord (K ⤇ C), x.Links X Y ∧ ∀ i, x.tip (T.v i) = e i

end Touch

theorem Cord.tip_cord {X Y : Diag K C} (f : X ⟶ Y) (i : K.Obj) :
    (cord f).tip i = cord (atV f i) := by
  rfl

namespace Touch

theorem Detect.ext {T : Touch K} {X Y : Diag K C} (h : T.Detect X Y)
    {x y : Cord (K ⤇ C)}
    (s : x.src = X) (t : x.tgt = Y) (s' : y.src = X) (t' : y.tgt = Y)
    (w : ∀ i, x.tip (T.v i) = y.tip (T.v i)) : x = y := by
  rw [← Cord.asHom_cord x s t, ← Cord.asHom_cord y s' t']
  refine Cord.congr (h _ _ (fun i => Cord.eq ?_))
  rw [← Cord.tip_cord, ← Cord.tip_cord, Cord.asHom_cord, Cord.asHom_cord]
  exact w i

end Touch

namespace Journey

theorem run_id (i : K.Obj) (X : Diag K C) : (id i).run X = .id (X.ob i) := rfl

theorem run_id_tensor (i : K.Obj) (v : Journey L) (X : Diag (K.tensor L) C) :
    ((id i).tensor v).run X = v.run ((L.inr i).act X) := by
  have h := Cord.id_seq (v.run ((L.inr i).act X))
  rw [src_run] at h
  rw [run_tensor, run_id]
  exact h

theorem run_tensor_id (u : Journey K) (j : L.Obj) (X : Diag (K.tensor L) C) :
    (u.tensor (id j)).run X = u.run ((K.inl j).act X) := by
  have h := Cord.seq_id (u.run ((K.inl j).act X))
  rw [tgt_run] at h
  rw [run_tensor, run_id]
  exact h

theorem tensor_id (i : K.Obj) (j : L.Obj) : (id i).tensor (id j) = .id (i,j) :=
  ext rfl rfl (by intro _ _; rw [run_tensor_id]; rfl)

end Journey

namespace Touch

variable (T : Touch K) (U : Touch L)

@[instance_reducible]
def tensor : Touch (K.tensor L) where
  Idx := T.Idx × U.Idx
  v i := (T.v i.1, U.v i.2)
  step i j := T.step i.1 j.1 × U.step i.2 j.2
  path f := (T.path f.1).tensor (U.path f.2)
  src f := by rw [Journey.src_tensor, T.src, U.src]
  tgt f := by rw [Journey.tgt_tensor, T.tgt, U.tgt]
  id i := (T.id i.1, U.id i.2)
  path_id i := by rw [T.path_id, U.path_id, Journey.tensor_id]

theorem go_right (X : Diag (K.tensor L) C) (i) {j j'} (g : U.step j j') :
    (T.tensor U).go X (i := (i,j)) (j := (i,j')) (T.id i,g) =
      U.go (((curry ..).obj X).ob (T.v i)) g := by
  change ((T.path (T.id i)).tensor (U.path g)).run X = _
  rw [T.path_id, Journey.run_id_tensor]
  rfl

theorem go_left (X : Diag (K.tensor L) C) {i i'} (f : T.step i i') (j) :
    (T.tensor U).go X (i := (i,j)) (j := (i',j)) (f,U.id j) =
      (T.go ((curry ..).obj X) f).tip (U.v j) := by
  change ((T.path f).tensor (U.path (U.id j))).run X = _
  rw [U.path_id, Journey.run_tensor_id, go, Cord.tip,
    ← Journey.run_post, ← Strict.comp_obj, post_vert_curry]
  rfl

end Touch

theorem Cord.tip_tip_curry (x : Cord (K.tensor L ⤇ C)) (i : K.Obj) (j : L.Obj) :
    (((curry ..).wire x).tip i).tip j = x.tip (i,j) := by
  unfold tip
  rw [← Strict.comp_wire (G := vert _ i), vert_curry, ← Strict.comp_wire,
    Shape.Hom.vert_pull]
  rfl

theorem curry_uncurry_wire (x : Cord (K ⤇ L ⤇ C)) :
    (curry ..).wire ((uncurry ..).wire x) = x := by
  rw [← Strict.comp_wire, curry_uncurry, Strict.id_wire]

theorem uncurry_curry_wire (x : Cord (K.tensor L ⤇ C)) :
    (uncurry ..).wire ((curry ..).wire x) = x := by
  rw [← Strict.comp_wire, uncurry_curry, Strict.id_wire]

namespace Touch

variable {T : Touch K} {U : Touch L} {X Y : Diag (K.tensor L) C}

theorem Detect.tensor (h : T.Detect ((curry ..).obj X) ((curry ..).obj Y))
    (k : ∀ i, U.Detect (((curry ..).obj X).ob (T.v i)) (((curry ..).obj Y).ob (T.v i))) :
    (T.tensor U).Detect X Y := by
  intro f g w
  apply Cord.eq
  suffices (curry ..).wire (cord f) = (curry ..).wire (cord g) by
    rw [← uncurry_curry_wire (cord f), this, uncurry_curry_wire]
  refine h.ext rfl rfl rfl rfl (fun i => (k i).ext rfl rfl rfl rfl (fun j => ?_))
  rw [Cord.tip_tip_curry, Cord.tip_tip_curry, Cord.tip_cord, Cord.tip_cord]
  exact Cord.congr (w (i,j))

/-- Verify rigidity by currying. -/
theorem Rigid.tensor (h : T.Rigid ((curry ..).obj X) ((curry ..).obj Y))
    (k : ∀ i i', U.Rigid (((curry ..).obj X).ob (T.v i)) (((curry ..).obj Y).ob (T.v i'))) :
    (T.tensor U).Rigid X Y where
  detect := h.detect.tensor (fun i => (k i i).detect)
  link e l w := by
    choose z lz ez using fun i => (k i i).link (fun j => e (i,j)) (fun j => l (i,j))
      (fun _ _ g => by rw [← go_right, ← go_right]; exact w _)
    obtain ⟨x,lx,ex⟩ := h.link z lz (by
      intro i i' f
      refine (k i i').detect.ext (src_go ..) (lz i').tgt (lz i).src (tgt_go ..) ?_
      intro j
      rw [Cord.tip_seq _ _ ((tgt_go ..).trans (lz i').src.symm),
        Cord.tip_seq _ _ ((lz i).tgt.trans (src_go ..).symm), ez, ez, ← go_left, ← go_left]
      exact w _)
    refine ⟨(uncurry ..).wire x, ?_, ?_⟩
    · have h := lx.wire (uncurry ..)
      rw [← Strict.comp_obj, ← Strict.comp_obj, uncurry_curry, Strict.id_obj,
        Strict.id_obj] at h
      exact h
    · rintro ⟨i,j⟩
      change ((uncurry ..).wire x).tip (T.v i,U.v j) = e (i,j)
      rw [← Cord.tip_tip_curry, curry_uncurry_wire, ex, ez]

end Touch
end OAI.NumberTheory.Langlands.DG
