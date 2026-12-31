module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Stroke

/-!
# Re-expand both lanes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : x.Spool}

open Press
variable {p} {m : S.Move} {e e' : Stock.Tandem (warehouse p)}
local notation "Rho" => rainbow p

structure Warp (m : S.Move) (e e' : Stock.Tandem (warehouse p)) : Prop where
  left : stretch p m * e.l = e'.l
  right : stretch p m * e.r = e'.r * stretch p m

lemma Warp.join (w : Warp m e e') (f : (Rho).arr X X') (g : (Rho).arr Y Y') :
    (expand p m).map ((Rho).join e f g) = (Rho).join e' f ((expand p m).map g) := by
  change (Rho).stored.move (stretch p m) _ = (Rho).join _ _ ((Rho).stored.move (stretch p m) g)
  unfold Stock.join
  rw [Stored.move_map,← Stored.move_mul,← Stored.move_mul,← Stored.move_mul,w.left,w.right]

abbrev lane (p : SSP.Prize Λ g base core) (s : Stroke S) : Stock.Tandem (warehouse p) :=
  s.tandem U p.κ

abbrev ground (s : Stroke S) (U : UFrame I) : Stock.Tandem (SSP.Depot U S) :=
  Stroke.repeatAnnual s.t U


variable (p)

lemma pigment_join (s : Stroke S) (f : x.Ws.arr X X') (g : x.Ws.arr Y Y') :
    (pigment p).map (x.Ws.join (ground s U) f g) =
      (Rho).join (lane p s) ((pigment p).map f) ((pigment p).map g) := by
  unfold Stock.join
  have l : hum p (lane p s).l = (ground s U).l := hum_cls ..
  have r : hum p (lane p s).r = (ground s U).r := hum_cls ..
  rw [Stock.Fuse.map_map,← pigment_move, ← pigment_move,l,r]

abbrev dualLane (l : (Slots.store p.κ).Move) (m : S.Move) : (warehouse p).Move :=
  U.cls fun _ => (l,m)

lemma dualLane_mul (l r) (m n) :
    dualLane p l m * dualLane p r n = dualLane p (l*r) (m*n) := U.cls_mul ..

lemma stroke_warp {s : Stroke S} (h : s.Reaches m) :
    ∃ s', Warp m (lane p s) (lane p s') := by
  obtain ⟨h,e,d⟩ := h
  refine ⟨{ s with t := ⟨m*s.t.l,h,d⟩ },?_,?_⟩
  · exact (dualLane_mul p 1 _ m s.t.l).trans (by rw [one_mul]; rfl)
  · refine (dualLane_mul p 1 _ m s.t.r).trans (Eq.trans ?_ (dualLane_mul p _ 1 h m).symm)
    rw [one_mul,mul_one,e]


lemma sheen_stretch (i) (n : S.Move) (f : (Rho).arr X Y) :
    sheen p i ((Rho).stored.move (stretch p n) f) =
      (Rho).stored.move (stretch p n) (sheen p i f) :=
  (congrArg (fun a : (Rho).arr X Y => sheen p i a) (p.Z.pull_move x.t f _)).trans
    ((p.perm_move i (fun _ => Function.Embedding.refl _) (fun _ => n) f).symm.trans
      (p.Z.pull_move x.t _ _).symm)

lemma glitter_left {s : Stroke S} {n} (h : s.Left n) (i) (f : (Rho).arr X Y) :
    ∃ a : (Rho).arr X Y, glitter p s.l i ((expand p n).map f) =
      (Rho).stored.move (lane p s).l a := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨(Rho).stored.move (stretch p k) (sheen p i f),?_⟩
  change (Rho).stored.move (dualLane p _ 1) (sheen p i ((Rho).stored.move (stretch p _) f)) = _
  have e : dualLane p (.serial s.l) 1 * stretch p (s.t.l * k) =
      (lane p s).l * stretch p k := by
    refine (dualLane_mul p _ 1 _ (s.t.l*k)).trans
      (Eq.trans ?_ (dualLane_mul p _ 1 s.t.l k).symm)
    rw [one_mul]
  rw [sheen_stretch, ← Stored.move_mul, e, Stored.move_mul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
