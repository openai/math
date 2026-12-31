module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon

/-!
# Yarn from ribbons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage)
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

structure Safe (r : ℝ) : Prop where
  hom : (q.medium' r).ok a.live.hom
  inv : (q.medium' r).ok a.live.inv

lemma safe_straight (r : ℝ) (X) : (q.straight X).Safe r := by
  constructor <;> simp [straight, live] <;> exact (q.medium' r).id _

variable {a b} in
lemma Safe.forward {r} (s : Safe a r) (t : Safe b r) {f : q.D.B.Arr X Y}
    (h : (q.medium r).ok f) : (q.medium' r).ok (a.forward b f) :=
  (q.medium' r).seq s.inv ((q.medium' r).seq (q.send_ok h) t.hom)

variable {ι : Type*} [Fintype ι] {W : ι → q.N} {W' : ι → q.N'}
variable (A : BiproData W) (B : BiproData W') (d : ∀ i, q.Ribbon (W i) (W' i))

def yarn : q.Ribbon A.obj B.obj :=
  ⟨(q.F.mapBipro A).iso.trans ((bipro.iso (fun i => (d i).iso)).trans B.iso.symm)⟩

lemma lines_proj (i) : (yarn A B d).Lines (d i) (A.proj i) (B.proj i) := by
  change (q.F.mapBipro A).proj i ≫ₐ _ = _
  simp [yarn, bipro.iso]
  erw [Mor.seq_assoc,Mor.seq_assoc,B.iso_inv_proj,bipro.map_proj,← Mor.seq_assoc,
    BiproData.iso_hom_proj]
  rfl

lemma lines_incl (i) : (d i).Lines (yarn A B d) (A.incl i) (B.incl i) := by
  change (q.F.mapBipro A).incl i ≫ₐ _ = _
  simp [yarn, bipro.iso]
  rw [← Mor.seq_assoc,BiproData.incl_iso_hom,← Mor.seq_assoc,bipro.incl_map,
    Mor.seq_assoc,B.incl_iso_inv]



variable (r : ℝ)

private lemma out {f : q.D'.B.Arr X' B.obj}
    (incl : ∀ i, (q.medium' r).ok (q.through'.map (B.incl i)))
    (proj : ∀ i, (q.medium' r).ok (f ≫ₐ q.through'.map (B.proj i))) :
    (q.medium' r).ok f := by
  have e := (q.through'.mapBipro B).total
  change ∑ i, q.through'.map (B.proj i) ≫ₐ q.through'.map (B.incl i) = aid (q.through' B.obj) at e
  rw [← Mor.seq_aid f,← e,Mor.seq_sum]
  apply Finset.sum_induction
  · exact fun _ _ => (q.medium' r).add
  · exact (q.medium' r).zero
  · intro i _
    rw [← Mor.seq_assoc]
    exact (q.medium' r).seq (proj i) (incl i)

lemma safe_yarn
    (iA : ∀ i, (q.medium r).ok (q.through.map (A.incl i)))
    (pA : ∀ i, (q.medium r).ok (q.through.map (A.proj i)))
    (iB : ∀ i, (q.medium' r).ok (q.through'.map (B.incl i)))
    (pB : ∀ i, (q.medium' r).ok (q.through'.map (B.proj i)))
    (s : ∀ i, (d i).Safe r) :
    (yarn A B d).Safe r := by
  constructor
  · refine out B r iB fun i => ?_
    have e := (lines_proj A B d i).active
    unfold Sews at e
    rw [← e]
    exact (q.medium' r).seq (q.send_ok (pA i)) (s i).hom
  · apply out (q.F.mapBipro A) r
    · intro i
      have h := q.send_ok (iA i)
      rw [q.send_map] at h
      exact h
    · intro i
      change (q.medium' r).ok ((yarn A B d).live.inv ≫ₐ q.through'.map (q.F.map (A.proj i)))
      have e := (lines_proj A B d i).active
      unfold Sews at e
      rw [q.send_map] at e
      have g := (q.medium' r).seq (pB i) (s i).inv
      convert g using 1
      apply (d i).live.seq_hom_eq_iff.mp
      rw [Mor.seq_assoc,e,← Mor.seq_assoc,(yarn A B d).live.inv_hom]
      exact Mor.aid_seq _

end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
