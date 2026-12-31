module

public import OAI.NumberTheory.Langlands.DG.Bia
public import OAI.NumberTheory.Langlands.DG.Cord

/-!
# Journeys through a shape

A journey has source and target vertices. On each diagram, it induces
an arrow between those vertices, naturally in diagram morphisms
and compatibly with composition by enhanced functors.

This is useful for evaluating one-cell naturality on polyoperations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory

variable {C D E : DGCat.{0}} {K L M : Shape}

/-- Component at vertex. -/
@[instance_reducible]
def Cord.tip (x : Cord (K ⤇ C)) (i : K.Obj) : Cord C :=
  (vert C i).wire x

@[simp] theorem Cord.src_tip (x : Cord (K ⤇ C)) (i : K.Obj) :
    (x.tip i).src = x.src.ob i := rfl
@[simp] theorem Cord.tgt_tip (x : Cord (K ⤇ C)) (i : K.Obj) :
    (x.tip i).tgt = x.tgt.ob i := rfl

theorem Cord.tip_seq (x y : Cord (K ⤇ C)) (h : x.tgt = y.src) (i : K.Obj) :
    (x ≫ₛ y).tip i = x.tip i ≫ₛ y.tip i := (vert C i).wire_seq x y h

namespace Shape.Hom

variable (r : K.Hom L) (s : L.Hom M)

@[instance_reducible]
def act (X : Diag L C) : Diag K C := (r.pull C).obj X

@[instance_reducible]
def walk (x : Cord (L ⤇ C)) : Cord (K ⤇ C) := (r.pull C).wire x

@[simp] theorem src_walk (x : Cord (L ⤇ C)) : (r.walk x).src = r.act x.src := rfl
@[simp] theorem tgt_walk (x : Cord (L ⤇ C)) : (r.walk x).tgt = r.act x.tgt := rfl

@[simp] theorem act_ob (X : Diag L C) (i) : (r.act X).ob i = X.ob (r.obj i) := rfl
theorem act_barMap (X : Diag L C) : (r.act X).barMap = X.barMap.comp r :=
  r.pull_barMap X

theorem act_comp (F : Enh C D) (X : Diag L C) :
    r.act (F.comp X) = F.comp (r.act X) :=
  DGCat.Obj.pull_comp ..

theorem comp_act (X : Diag M C) : (s.comp r).act X = r.act (s.act X) := by
  unfold act
  rw [comp_pull, Strict.comp_obj]

theorem id_act (X : Diag K C) : (id K).act X = X := by
  rw [act, id_pull, Strict.id_obj]

theorem walk_seq (x y : Cord (L ⤇ C)) (h : x.tgt = y.src) :
    r.walk (x ≫ₛ y) = r.walk x ≫ₛ r.walk y :=
  (r.pull C).wire_seq x y h

theorem walk_id (X : Diag L C) : r.walk (.id X) = .id (r.act X) :=
  (r.pull C).wire_id X

theorem comp_walk (x : Cord (M ⤇ C)) :
    (s.comp r).walk x = r.walk (s.walk x) := by
  unfold walk
  rw [comp_pull, Strict.comp_wire]

theorem id_walk (x : Cord (K ⤇ C)) : (id K).walk x = x := by
  rw [walk, id_pull, Strict.id_wire]

theorem tip_walk (x : Cord (L ⤇ C)) (i : K.Obj) :
    (r.walk x).tip i = x.tip (r.obj i) := by
  unfold Cord.tip walk
  rw [← Strict.comp_wire, vert_pull]

end Shape.Hom

namespace DGCat.Obj

@[instance_reducible]
def route (F : Enh C D) (x : Cord C) : Cord D :=
  Cord.map F.h x

@[simp] theorem src_route (F : Enh C D) (x : Cord C) :
    (F.route x).src = F.ob x.src := rfl
@[simp] theorem tgt_route (F : Enh C D) (x : Cord C) :
    (F.route x).tgt = F.ob x.tgt := rfl

theorem route_seq (F : Enh C D) (x y : Cord C) (h : x.tgt = y.src) :
    F.route (x ≫ₛ y) = F.route x ≫ₛ F.route y :=
  Cord.map_seq F.h x y h

theorem route_id (F : Enh C D) (X : C.Obj) :
    F.route (.id X) = .id (F.ob X) :=
  Cord.map_id F.h X

theorem comp_route (F : Enh C D) (G : Enh D E) (x : Cord C) :
    (G.comp F).route x = G.route (F.route x) :=
  Cord.congr (G.comp_h_map F x.hom)

theorem eta_route (x : Cord C) : C.eta.route x = x :=
  Cord.congr (eta_h_map C x.hom)

end DGCat.Obj

theorem Strict.enh_route (F : Strict C D) (x : Cord C) :
    F.enh.route x = F.wire x := by
  unfold DGCat.Obj.route Strict.wire
  rw [F.enh_h]

/-- Traversal of a shape, assigning to diagrams an arrow between
the objects at the source and target vertices. -/
structure Journey (K : Shape) where
  src : K.Obj
  tgt : K.Obj
  run : ∀ {C : DGCat.{0}}, Diag K C → Cord C
  src_run : ∀ {C} (X : Diag K C), (run X).src = X.ob src
  tgt_run : ∀ {C} (X : Diag K C), (run X).tgt = X.ob tgt
  nat : ∀ {C} (x : Cord (K ⤇ C)), run x.src ≫ₛ x.tip tgt = x.tip src ≫ₛ run x.tgt
  run_comp : ∀ {C D} (F : Enh C D) (X : Diag K C), run (F.comp X) = F.route (run X)

attribute [simp] Journey.src_run Journey.tgt_run

namespace Journey

theorem ext {u v : Journey K} (hs : u.src = v.src) (ht : u.tgt = v.tgt)
    (h : ∀ {C} (X : Diag K C), u.run X = v.run X) : u = v := by
  cases u; cases v
  cases hs; cases ht
  rename_i r₁ _ _ _ _ r₂ _ _ _ _
  have e : @r₁ = @r₂ := by funext _ X; exact h X
  cases e
  rfl

theorem run_post (u : Journey K) (F : Strict C D) (X : Diag K C) :
    u.run ((F.post K).obj X) = F.wire (u.run X) := by
  rw [← F.enh_comp, u.run_comp, F.enh_route]

def id (i : K.Obj) : Journey K where
  src := i
  tgt := i
  run X := .id (X.ob i)
  src_run _ := rfl
  tgt_run _ := rfl
  nat x := (Cord.id_seq (x.tip i)).trans (Cord.seq_id (x.tip i)).symm
  run_comp F X := (F.route_id (X.ob i)).symm

def seq (u v : Journey K) (h : u.tgt = v.src) : Journey K where
  src := u.src
  tgt := v.tgt
  run X := u.run X ≫ₛ v.run X
  src_run X := u.src_run X
  tgt_run X := v.tgt_run X
  nat x := by
    rw [Cord.seq_assoc, v.nat, ← h, ← Cord.seq_assoc, u.nat, Cord.seq_assoc]
  run_comp F X := by rw [u.run_comp, v.run_comp, F.route_seq _ _ (by simp [h])]

end Journey

namespace Shape.Hom

@[instance_reducible]
def push (r : K.Hom L) (u : Journey K) : Journey L where
  src := r.obj u.src
  tgt := r.obj u.tgt
  run X := u.run (r.act X)
  src_run X := u.src_run _
  tgt_run X := u.tgt_run _
  nat x := by
    have h := u.nat (r.walk x)
    rwa [tip_walk, tip_walk] at h
  run_comp F X := by rw [act_comp, u.run_comp]

theorem run_push (r : K.Hom L) (u : Journey K) (X : Diag L C) :
    (r.push u).run X = u.run (r.act X) := rfl

theorem comp_push (r : K.Hom L) (s : L.Hom M) (u : Journey K) :
    (s.comp r).push u = s.push (r.push u) :=
  Journey.ext rfl rfl (by intro _ _; rw [run_push, run_push, run_push, comp_act])

theorem id_push (u : Journey K) : (id K).push u = u :=
  Journey.ext rfl rfl (by intro _ _; rw [run_push, id_act])

end Shape.Hom

namespace Journey

/-- Two axes can be traversed in either order. -/
theorem grid (u : Journey K) (v : Journey L) (X : Diag (K.tensor L) C) :
    u.run ((K.inl v.src).act X) ≫ₛ v.run ((L.inr u.tgt).act X) =
    v.run ((L.inr u.src).act X) ≫ₛ u.run ((K.inl v.tgt).act X) := by
  let Y := (curry K L C).obj X
  have tip (j : L.Obj) : (u.run Y).tip j = u.run ((K.inl j).act X) := by
    rw [Cord.tip, ← run_post]
    unfold Y Shape.Hom.act
    rw [← Strict.comp_obj, post_vert_curry]
  have h := (v.nat (u.run Y)).symm
  rw [tip, tip, src_run, tgt_run] at h
  exact h

@[instance_reducible]
def tensor (u : Journey K) (v : Journey L) : Journey (K.tensor L) :=
  ((K.inl v.src).push u).seq ((L.inr u.tgt).push v) rfl

@[simp] theorem src_tensor (u : Journey K) (v : Journey L) :
    (u.tensor v).src = (u.src, v.src) := rfl

@[simp] theorem tgt_tensor (u : Journey K) (v : Journey L) :
    (u.tensor v).tgt = (u.tgt, v.tgt) := rfl

theorem run_tensor (u : Journey K) (v : Journey L) (X : Diag (K.tensor L) C) :
    (u.tensor v).run X =
      u.run ((K.inl v.src).act X) ≫ₛ v.run ((L.inr u.tgt).act X) := rfl

end Journey

namespace Shape.Hom

theorem tensor_push {K' L' : Shape} (r : K.Hom K') (s : L.Hom L')
    (u : Journey K) (v : Journey L) :
    (r.tensor s).push (u.tensor v) = (r.push u).tensor (s.push v) := by
  refine Journey.ext rfl rfl ?_
  intro _ X
  rw [run_push, Journey.run_tensor, Journey.run_tensor, run_push, run_push,
    ← comp_act, ← comp_act, tensor_inl, tensor_inr, comp_act, comp_act]
  rfl

end Shape.Hom

/-- Any arrow determines a journey on the bar. -/
@[instance_reducible]
def Cord.trip (x : Cord C) : Journey C.bar where
  src := x.src
  tgt := x.tgt
  run F := F.route x
  src_run _ := rfl
  tgt_run _ := rfl
  nat y := calc
    _ = cord (y.src.h.map x.hom ≫ atV y.hom x.tgt) := Cord.seq_cord _ _
    _ = cord (atV y.hom x.src ≫ y.tgt.h.map x.hom) := Cord.congr (atV_nat y.hom x.hom)
    _ = _ := (Cord.seq_cord _ _).symm
  run_comp F X := DGCat.Obj.comp_route X F x

theorem Cord.run_trip (x : Cord C) (F : Enh C D) : x.trip.run F = F.route x := rfl

theorem Cord.run_trip_eta (x : Cord C) : x.trip.run C.eta = x :=
  DGCat.Obj.eta_route x

theorem Journey.trip_run (u : Journey C.bar) : (u.run C.eta).trip = u :=
  Journey.ext (u.src_run C.eta) (u.tgt_run C.eta)
    (by intro _ _; rw [Cord.run_trip, ← u.run_comp, DGCat.Obj.comp_eta])

theorem barMap_push (X : Diag K C) (u : Journey K) :
    X.barMap.push u = (u.run X).trip := by
  rw [← Journey.trip_run (X.barMap.push u), Shape.Hom.run_push,
    Shape.Hom.act, DGCat.Obj.pull_eta]

namespace Bia

/-- Evaluate on total arrows. -/
@[instance_reducible]
def twin (F : Bia C D E) (x : Cord C) (y : Cord D) : Cord E :=
  cord (F.map x.hom y.hom)

variable (F : Bia C D E) (x : Cord C) (y : Cord D)

@[simp] theorem src_twin : (F.twin x y).src = F.obj x.src y.src := rfl
@[simp] theorem tgt_twin : (F.twin x y).tgt = F.obj x.tgt y.tgt := rfl

theorem twin_eq :
    F.twin x y = (F.right y.src).route x ≫ₛ (F.left x.tgt).route y :=
  (Cord.seq_cord ((F.right y.src).h.map x.hom) ((F.left x.tgt).h.map y.hom)).symm

theorem run : (x.trip.tensor y.trip).run F = F.twin x y := (twin_eq ..).symm

theorem run_box (X : Diag K C) (Y : Diag L D) (u : Journey K) (v : Journey L) :
    (u.tensor v).run (F.box X Y) = F.twin (u.run X) (v.run Y) := by
  change (u.tensor v).run ((X.barMap.tensor Y.barMap).act F) = _
  rw [← Shape.Hom.run_push, Shape.Hom.tensor_push, barMap_push, barMap_push, run]

theorem twin_seq (x' : Cord C) (y' : Cord D) (h : x.tgt = x'.src) (k : y.tgt = y'.src) :
    F.twin (x ≫ₛ x') (y ≫ₛ y') = F.twin x y ≫ₛ F.twin x' y' := by
  induction x, x', h using Cord.pair with
  | cords f f' =>
    induction y, y', k using Cord.pair with
    | cords g g' =>
      rw [Cord.seq_cord, Cord.seq_cord]
      exact (Cord.congr (F.map_comp f f' g g')).trans (Cord.seq_cord _ _).symm

theorem twin_id (X Y) : F.twin (.id X) (.id Y) = .id (F.obj X Y) :=
  Cord.congr (F.map_id X Y)

theorem twin_left (X) : F.twin (.id X) y = (F.left X).route y :=
  Cord.congr (F.map_left X y.hom)

theorem twin_right (Y) : F.twin x (.id Y) = (F.right Y).route x :=
  Cord.congr (F.map_right Y x.hom)

theorem twin_bpre {A B : DGCat.{0}} (s : Enh A C) (t : Enh B D)
    (x : Cord A) (y : Cord B) :
    (F.bpre s t).twin x y = F.twin (s.route x) (t.route y) :=
  Cord.congr (F.bpre_map s t x.hom y.hom)

theorem twin_bpost {E' : DGCat.{0}} (s : Enh E E') :
    (F.bpost s).twin x y = s.route (F.twin x y) :=
  Cord.congr (F.bpost_map s x.hom y.hom)

end Bia
end OAI.NumberTheory.Langlands.DG
