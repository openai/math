module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.Gleam
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionFire

/-! # Pairing a fired packet -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac
namespace AF.Pairs

variable {C D : Ac.{0}} [Abel D] [Measured D] {F : AF C D}
    (P : Pairs F F)

private theorem sum {ι : Type} (s : Finset ι) {X Y}
    {f g : ι → Mor (F X) (F Y)}
    (h : ∀ i, P.rel (f i) (g i)) :
    P.rel (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← AF.map_zero]
    exact P.map _
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact P.add (h _) ih

variable {ι κ : Type} [Finite ι] [Finite κ]
    {X : ι → C} {Y : κ → C}
    (x : BiproData X) (y : BiproData Y)

private theorem row {Z}
    (f g : Mor (F Z) (F y.obj))
    (h : ∀ j, P.rel (f ≫ₐ F.map (y.proj j)) (g ≫ₐ F.map (y.proj j))) :
    P.rel f g := by
  let := Fintype.ofFinite κ
  have e (u : Mor (F Z) (F y.obj)) :
      (∑ j, (u ≫ₐ F.map (y.proj j)) ≫ₐ F.map (y.incl j)) = u := by
    simp_rw [Mor.seq_assoc, ← AF.map_seq]
    rw [← Mor.seq_sum, ← AF.map_sum, y.total, AF.map_aid, Mor.seq_aid]
  rw [← e f, ← e g]
  exact sum P _ fun j => P.seq (h _) (P.map _)

theorem rect (f g : Mor (F x.obj) (F y.obj))
    (h : ∀ i j, P.rel ((F.map (x.incl i) ≫ₐ f) ≫ₐ F.map (y.proj j))
                        ((F.map (x.incl i) ≫ₐ g) ≫ₐ F.map (y.proj j))) :
    P.rel f g := by
  let := Fintype.ofFinite ι
  have e (u : Mor (F x.obj) (F y.obj)) :
      (∑ i, F.map (x.proj i) ≫ₐ F.map (x.incl i) ≫ₐ u) = u := by
    simp_rw [← Mor.seq_assoc, ← AF.map_seq]
    rw [← Mor.sum_seq, ← AF.map_sum, x.total, AF.map_aid, Mor.aid_seq]
  rw [← e f, ← e g]
  exact sum P _ fun i => P.seq (P.map _) (row P y _ _ (h i))

end AF.Pairs

namespace LatticeModifications.Lens.Grade
open PIT

variable [Serre.Available.{0}] {I J : Type}
    {M : Machine I} {i : I} {N : Machine J} {U : UFrame J}
    {H : Heart} {H' : J → Heart} {e : (M.bench i).Eye H}
    {e' : ∀ j, (N.bench j).Eye (H' j)}
    {L : Lens e U e'} {C : L.Grade (M.R i) N.R}
    {P : AF.Pairs L.E L.E}
    {p q : L.Pkt PIT.Grade}
    {f g : ∀ j, Mat (N.R j) (N.bench j).A (p.right j) (q.right j)}

local notation "torch" z:max => Heart.Clasp.dawn (C.clasp p) (C.clasp q)
    (fun j => N.torch j (e' j) (z j))

private theorem component (k l) :
    (L.E.map ((M.flame i e p.left).incl k) ≫ₐ torch f) ≫ₐ
      L.E.map ((M.flame i e q.left).proj l) =
    L.dawn (C.value (p.term k)) (C.value (q.term l))
      (fun j => ((f j).at k l).eval) := by
  erw [← (C.clasp_into p k).dawn, ← (C.clasp_off q l).dawn]
  erw [Mor.seq_assoc, Heart.Clasp.dawn_seq, Heart.Clasp.dawn_seq]
  exact congrArg _ (funext (fun j => N.flame_fire j (e' j) (f j) k l))

theorem MatGleam.fire (h : C.MatGleam P p q f g) :
    P.rel ((C.clasp p).dawn (C.clasp q) (fun j => (e' j).map (N.fire j (f j))))
      ((C.clasp p).dawn (C.clasp q) (fun j => (e' j).map (N.fire j (g j)))) := by
  refine P.rect (M.flame i e p.left) (M.flame i e q.left)
    (torch f) (torch g) ?_
  intro k l
  erw [component, component]
  exact (h k l).eval

end LatticeModifications.Lens.Grade
end OAI.NumberTheory.Langlands
