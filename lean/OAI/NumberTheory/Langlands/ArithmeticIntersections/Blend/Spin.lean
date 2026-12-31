module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Warp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETransportArray

/-!
# Array tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Packet Arith
open scoped Ac

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {A B : Bundles R} {A' B' : S.Bundle} {L : ℝ}

abbrev columns (A : Bundles R) (k : Mat) : Bundles R := fun i => (A i).array k

namespace Loom

/-- Condition for canonical transport of all arrays along any ticket. -/
structure Spins (M : Loom P Q) : Prop extends M.Rules where
  vary : M.Vary
  closed {A : Bundles R} : M.Can A → ∀ k, M.Can (columns A k)

lemma spins_of_total {w : Warp M} (h : w.Total) (hv : M.Vary) : M.Spins :=
  ⟨h.toRules, hv, fun _ _ => h.can _⟩

namespace Spins

variable (h : M.Spins) (x : M.ticket A A')

/-- Arbitrary tickets at all array arities; strict at arity one. -/
@[implicit_reducible]
def rough (k : Mat) : Σ B', M.ticket (columns A k) B' :=
  match k with
  | .u => ⟨_,x⟩
  | k =>
    let e := h.closed ⟨_,⟨x⟩⟩ k
    ⟨e.choose,e.choose_spec.some⟩

@[implicit_reducible]
def diagram : AF Mat S.C where
  obj k := (h.rough x k).1.obj
  map {k l} r := M.send (h.rough x k).2 (h.rough x l).2 (fun i => (A i).objArrayMat r)
  map_aid k := (congrArg (M.send _ _) (funext fun i => (A i).objArrays.map_aid k)).trans
    (h.aid _)
  map_seq f g := by
    rw [h.seq]
    exact congrArg (M.send _ _) (funext fun i => (A i).objArrays.map_seq f g)
  map_add f g := by
    rw [← h.add]
    exact congrArg (M.send _ _) (funext fun i => (A i).objArrays.map_add f g)

@[implicit_reducible]
def compare : AI (h.diagram x) A'.objArrays := Mat.liftAI _ _ (IsoA.refl _)

lemma ex (k : Mat) : ∃ y : M.ticket (columns A k) (A'.array k),
    M.send (h.rough x k).2 y (fun _ => aid _) = ((h.compare x).app k).hom :=
  h.vary _ _

/-- Chosen array tickets. -/
@[implicit_reducible]
def array (k : Mat) : M.ticket (columns A k) (A'.array k) :=
  match k with
  | .u => x
  | k => (h.ex x k).choose

lemma move (k) :
    M.send (h.rough x k).2 (h.array x k) (fun _ => aid _) = ((h.compare x).app k).hom := by
  cases k
  case u =>
    refine (h.aid x).trans ?_
    exact (congrArg IsoA.hom (Mat.liftIso_one (h.diagram x) A'.objArrays (IsoA.refl _))).symm
  all_goals exact (h.ex x _).choose_spec

lemma mat {k l : Mat} (r : Mor k l) :
    M.send (h.array x k) (h.array x l) (fun i => (A i).objArrayMat r) = A'.objArrayMat r := by
  apply ((h.compare x).app k).hom_isIso.cancel_left.mp
  change _ = _ ≫ₐ A'.objArrays.map r
  rw [← (h.compare x).natural, ← h.move, ← h.move]
  change _ = M.send _ _ _ ≫ₐ _
  erw [h.seq,h.seq]
  exact congrArg (M.send _ _) (funext fun _ => (Mor.aid_seq _).trans (Mor.seq_aid _).symm)

lemma redMat (p) {a b} (hab : a ≤ b) {k l : Mat} (r : Mor k l) :
    M.loc p a b (h.array x k) (h.array x l)
      (fun i => ((P i).place p).redArrayMat _ _ (A i) r) =
        (Q.place p).redArrayMat a b A' r := by
  change _ = (Q.reduce p a b).map (A'.objArrayMat r)
  rw [← h.mat x r, h.reduce _ _ _ _ hab]
  rfl

variable (y : M.ticket B B')

private lemma arr_uniq {C : Ac} (F G : AF Mat C) {f : Mor (F Mat.one) (G Mat.one)}
    (g : ∀ k, Mor (F k) (G k)) (he : g Mat.one = f)
    (hn : ∀ {k l} (r : Mor k l), F.map r ≫ₐ g l = g k ≫ₐ G.map r) (k) :
    g k = Mat.liftStrict F G f k := by
  rw [Mat.liftStrict_eq_lift]
  exact Mat.ext_iota F fun i => by rw [hn, he, Mat.iota_lift]

lemma send (f : Arr A B) (k) :
    M.send (h.array x k) (h.array y k)
      (fun i => (A i).objArrayHom (B i) (f i) k) =
    A'.objArrayHom B' (M.send x y f) k := by
  refine arr_uniq A'.objArrays B'.objArrays (f := M.send x y f)
    (fun k => M.send (h.array x k) (h.array y k) (fun i => (A i).objArrayHom (B i) (f i) k))
    rfl ?_ k
  intro k l r
  change A'.objArrayMat r ≫ₐ _ = _ ≫ₐ B'.objArrayMat r
  erw [← h.mat x, ← h.mat y, h.seq, h.seq]
  exact congrArg (M.send _ _) (funext fun i => (A i).objArrayHom_nat (B i) (f i) r)

lemma loc (p) {a b} (hab : a ≤ b) (f : Loc P M.lens p a b A B) (k) :
    M.loc p a b (h.array x k) (h.array y k)
      (fun i => ((P i).place p).arrayHom _ _ (A i) (B i) (f i) k) =
    (Q.place p).arrayHom a b A' B' (M.loc p a b x y f) k := by
  refine arr_uniq ((Q.place p).redArrays a b A') ((Q.place p).redArrays a b B')
    (f := M.loc p a b x y f)
    (fun k => M.loc p a b (h.array x k) (h.array y k)
      (fun i => ((P i).place p).arrayHom _ _ (A i) (B i) (f i) k)) rfl ?_ k
  intro k l r
  change (Q.place p).redArrayMat a b A' r ≫ₐ _ = _ ≫ₐ (Q.place p).redArrayMat a b B' r
  erw [← h.redMat x p hab, ← h.redMat y p hab, h.loc_seq _ _ _ _ _ _ hab, h.loc_seq _ _ _ _ _ _ hab]
  exact congrArg (M.loc p a b _ _) (funext fun i =>
    ((P i).place p).arrayHom_nat _ _ (A i) (B i) (f i) r)

end Spins

/-- Route extended over arrays. Strictly the original at arity one. -/
@[implicit_reducible] def Route.array {t : ∀ i, ETape (P i) L} {s : ETape Q L}
    (e : M.Route t s) (h : M.Spins) (k : Mat) :
    M.Route (fun i => (t i).array k) (s.array k) where
  mult := by
    simp_rw [ETape.array_mult]
    exact (e.mult.mul' _).congr' fun i => (mul_assoc ..).symm
  slot B w := h.array (e.slot B w) k
  tape hw := h.array (e.tape hw) k
  ev B {w} hw := by
    rw [ETape.array_ev, e.ev _ hw]
    exact (h.send _ _ _ k).symm
  res B C w := by
    rw [ETape.array_res, e.res]
    exact (h.send _ _ _ k).symm
  radT p {u w} hu hw := by
    rw [ETape.array_radT, e.radT _ hu hw]
    exact (h.send _ _ _ k).symm
  radS p B u w := by
    rw [ETape.array_radS, e.radS]
    exact (h.send _ _ _ k).symm
  cross p B C w {a b} hab := by
    rw [ETape.array_cross, e.cross _ _ _ _ hab]
    exact (h.loc _ _ _ hab _ k).symm

end Loom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
