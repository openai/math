module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Roof
import OAI.NumberTheory.Langlands.WeakPullback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFExact

/-! # Closure properties of rationality -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac

variable {R : Arith} (A B : R.Bundle)

theorem rat_map (f : Mor A.obj B.obj) : A.Rat B (A.map B f) :=
  (A.integral_map B f).rat

theorem rat_zero : A.Rat B 0 := (A.integral_zero B).rat
theorem rat_aid : A.Rat A (aid _) := (A.integral_aid).rat

namespace Rat

open CategoryTheory.Langlands

variable {A B} {C D : R.Bundle} {f : Mor A.gen B.gen}

theorem add {g : Mor A.gen B.gen} (hf : A.Rat B f) (hg : A.Rat B g) :
    A.Rat B (f + g) := by
  obtain ⟨_,u,w,r,hu⟩ := rat_iff_roof.mp hf
  obtain ⟨_,v,x,s,hv⟩ := rat_iff_roof.mp hg
  obtain ⟨_,i,j,hi,e⟩ := R.exact.exists_lift_epi u hv
  have h := s.pre j
  rw [← e] at h
  exact ((r.pre i).add h).rat (by rw [AF.map_seq]; exact hi.seq hu)

theorem seq {g : Mor B.gen C.gen} (hf : A.Rat B f) (hg : B.Rat C g) :
    A.Rat C (f ≫ₐ g) := by
  obtain ⟨_,u,w,r,hu⟩ := rat_iff_roof.mp hf
  obtain ⟨_,v,x,s,hv⟩ := rat_iff_roof.mp hg
  obtain ⟨_,i,j,hi,e⟩ := R.exact.exists_lift_epi w hv
  have h := s.pre j
  rw [← e] at h
  exact ((r.pre i).seq h).rat (by rw [AF.map_seq]; exact hi.seq hu)

theorem neg (hf : A.Rat B f) : A.Rat B (-f) := by
  simpa using hf.seq (B.rat_map B (-aid _))

theorem sub {g : Mor A.gen B.gen} (hf : A.Rat B f) (hg : A.Rat B g) :
    A.Rat B (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem tensor {g : Mor C.gen D.gen} (hf : A.Rat B f) (hg : C.Rat D g) :
    (A.tensor C).Rat (B.tensor D) (f ⊗ₐ g) := by
  obtain ⟨_,u,w,r,hu⟩ := rat_iff_roof.mp hf
  obtain ⟨_,v,x,s,hv⟩ := rat_iff_roof.mp hg
  apply (r.tensor s).rat
  apply Mor.Epic.of_seq (f := (R.ηT.mul _ _).hom)
  rw [← R.ηT.mul_nat, ← wr_seq_wl]
  exact (((tRight_exact _).map_epic hu).seq ((tLeft_exact _).map_epic hv)).seq
    (IsoA.hom_epic _)

theorem inv {e : IsoA A.gen B.gen} (h : A.Rat B e.hom) : B.Rat A e.inv := by
  obtain ⟨_,u,w,r,hu⟩ := rat_iff_roof.mp h
  apply r.inv.rat
  rw [← B.mapIn_epic]
  unfold Roof at r
  rw [← r]
  exact ((A.mapIn_epic _).mpr hu).seq e.hom_epic

end Rat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
