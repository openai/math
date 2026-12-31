module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Fan
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Stream
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Pi

/-!
# Coefficient complexes for Riemann–Zariski calculation
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open CategoryTheory Riemann

variable {Ω : Type} [Field Ω] (R : Subring Ω)

structure Beam where
  c : Patch R → Cx
  r {D E} : D ≤ E → (c D).Hom (c E)
  r_id D j x : (r (le_refl D)).f j x = x
  r_r {D E F} (d : D ≤ E) (e : E ≤ F) (j x) :
    (r e).f j ((r d).f j x) = (r (d.trans e)).f j x

variable {R}

namespace Beam

variable (A : Beam R)

@[instance_reducible]
def simplex (s : Cut Ω) : CoCx where
  c n := Cx.pi (fun w : Word s n ↦ A.c (tile R w))
  map f := Cx.Pi.lift (fun w ↦ (A.r (tile_take R w f)).comp (Cx.Pi.eval (w.take f)))
  map_id _ j x := funext (fun w ↦ A.r_id _ j (x w))
  map_comp g f j _ := funext (fun w ↦
    (A.r_r (tile_take R (w.take g) f) (tile_take R w g) j _).symm)


def next {s t : Cut Ω} (h : s ≤ t) : (A.simplex s).Hom (A.simplex t) where
  hom _ := Cx.Pi.lift (fun w ↦ (A.r (tile_restrict R h w)).comp
    (Cx.Pi.eval (w.map (restrict h))))
  comm f j _ := funext (fun w ↦
    (A.r_r (tile_restrict R h (w.take f)) (tile_take R w f) j _).trans
    (A.r_r (tile_take R (w.map (restrict h)) f) (tile_restrict R h w) j _).symm)

open scoped Classical in
instance filtCut (X : Type) : IsFiltered (Cut X) := by infer_instance

@[instance_reducible]
def stream : Stream (Cut Ω) where
  F := A.simplex
  r e := A.next e.le
  ok _ j := {
    id _ x := funext (fun w ↦ A.r_id _ j (x w))
    comp e f _ := funext (fun w ↦
      (A.r_r (tile_restrict R e.le (w.map (restrict f.le))) (tile_restrict R f.le w) j _).symm) }

abbrev Ωlim := A.stream.limit

/-! ## Base -/

def send (s) : (A.c (root R)).Hom ((A.simplex s).c 0) :=
  Cx.Pi.lift (fun _ ↦ Cx.id _)

lemma send_bijective (s j) : Function.Bijective ((A.send s).f j) :=
  ⟨fun _ _ h ↦ congrFun h W.nil,
    fun x ↦ ⟨x W.nil, funext (fun w ↦ by obtain rfl : w = W.nil := Subsingleton.elim ..; rfl)⟩⟩

lemma next_send {s t} (h : s ≤ t) (j x) :
    ((A.next h).hom 0).f j ((A.send s).f j x) = (A.send t).f j x :=
  funext (fun _ ↦ A.r_id (root R) j x)

abbrev start : Cut Ω := ⟨∅⟩

def first : (A.c (root R)).Hom (A.Ωlim.c 0) :=
  ((A.stream.ι start).hom 0).comp (A.send start)

lemma first_eq (s j x) :
    A.first.f j x = ((A.stream.ι s).hom 0).f j ((A.send s).f j x) := by
  let h : (start : Cut Ω) ⟶ s := homOfLE (Finset.empty_subset _)
  rw [← A.next_send h.le]
  exact ((A.stream.colim 0).w h j _).symm

lemma first_bijective (j) : Function.Bijective (A.first.f j) := by
  constructor
  · intro x y h
    obtain ⟨s,e,g⟩ := (A.stream.colim 0 j).eq (i := start) (x := (A.send _).f j x)
      (y := (A.send _).f j y) h
    exact (A.send_bijective s j).1 ((A.next_send e.le _ _).symm.trans
      (g.trans (A.next_send e.le _ _)))
  · intro z
    obtain ⟨s,x,rfl⟩ := (A.stream.colim 0 j).rep z
    obtain ⟨x,rfl⟩ := (A.send_bijective s j).2 x
    exact ⟨_,A.first_eq ..⟩

def dk : (A.c (root R)).Hom A.Ωlim.total :=
  A.Ωlim.aug.comp A.first

lemma dk_eq (s j x) :
    A.dk.f j x = (A.stream.ι s).total.f j
      ((A.simplex s).aug.f j ((A.send s).f j x)) :=
  (congrArg _ (A.first_eq s _ _)).trans ((A.stream.ι s).total_aug ..).symm

variable (B : Beam R)

structure Hom where
  app (D) : (A.c D).Hom (B.c D)
  comm {D E} (h : D ≤ E) (j x) :
    (B.r h).f j ((app D).f j x) = (app E).f j ((A.r h).f j x)

variable {A B} (f : A.Hom B)

namespace Hom

def simplex (s) : (A.simplex s).Hom (B.simplex s) where
  hom _ := Cx.Pi.map (fun _ ↦ f.app _)
  comm _ _ _ := funext (fun _ ↦ f.comm ..)

def lim : A.Ωlim.Hom B.Ωlim :=
  Stream.map f.simplex (fun _ _ _ _ _ _ ↦ funext (fun _ ↦ (f.comm ..).symm))

lemma lim_ι (s n j x) :
    (f.lim.hom n).f j (((A.stream.ι s).hom n).f j x) =
      ((B.stream.ι s).hom n).f j (((f.simplex s).hom n).f j x) :=
  Stream.map_ι ..

lemma lim_first (j x) :
    (f.lim.hom 0).f j (A.first.f j x) = B.first.f j ((f.app _).f j x) :=
  f.lim_ι start ..

lemma lim_dk (j x) :
    f.lim.total.f j (A.dk.f j x) = B.dk.f j ((f.app _).f j x) :=
  (f.lim.total_aug j (A.first.f j x)).trans (congrArg _ (f.lim_first j x))

lemma col_qi (h : ∀ D, (f.app D).QI) (n) : (f.lim.hom n).QI :=
  (A.stream.colim n).qi (B.stream.colim n) _ _
    (fun _ _ _ _ _ ↦ funext (fun _ ↦ f.comm ..))
    (fun s ↦ f.lim_ι s n) (fun _ ↦ Cx.Pi.qi _ (fun _ ↦ h _))

lemma total_qi (h : ∀ D, (f.app D).QI) : f.lim.total.QI :=
  f.lim.total_qi (fun _ ↦ f.col_qi h _)

end Hom

/-! ## Word coefficient of vertical cohomology -/

variable (A) {s t : Cut Ω} {n j : ℕ}

def read (x : ((A.simplex s).c n).H j) (w : Word s n) : (A.c (tile R w)).H j :=
  (Cx.Pi.eval w).H j x

lemma read_bijective :
    Function.Bijective (A.read (s := s) (n := n) (j := j)) :=
  Cx.Pi.H_bijective _

lemma read_zero (w : Word s n) : A.read (j := j) 0 w = 0 := map_zero _

lemma read_next (h : s ≤ t) (x : ((A.simplex s).c n).H j) (w) :
    A.read (((A.next h).hom n).H j x) w =
      (A.r (tile_restrict R h w)).H j (A.read x _) :=
  by unfold read; apply Cx.comm_H; intros; rfl

lemma r_rH {D E F} (d : D ≤ E) (e : E ≤ F) (j x) :
    (A.r e).H j ((A.r d).H j x) = (A.r (d.trans e)).H j x := by
  induction x using Cx.induction
  exact Cx.cls_congr _ (A.r_r ..)

variable {A}

lemma Hom.read_simplex (x : ((A.simplex s).c n).H j) (w : Word s n) :
    B.read (((f.simplex s).hom n).H j x) w =
      (f.app _).H j (A.read x w) := by unfold read; apply Cx.comm_H; intros; rfl

end Beam
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
