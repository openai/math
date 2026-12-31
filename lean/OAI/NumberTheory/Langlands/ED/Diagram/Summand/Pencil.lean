module

public import OAI.NumberTheory.Langlands.ED.Diagram.Summand
import OAI.NumberTheory.Langlands.ShortExactA.ExactRetract

/-!
# A direct summand of a pencil is a pencil
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


namespace Summand

variable {C : Ac} {T : Target C} {A : Diagram d C} (b : A.Summand)

omit [Division] in
private theorem short
    (ht : T.Effective) {X Y Z X' Y' Z' : C}
    {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (h : T.short f g)
    {i : Mor X' X} {j : Mor Y' Y} {k : Mor Z' Z}
    {p : Mor X X'} {q : Mor Y Y'} {r : Mor Z Z'}
    (hi : i ≫ₐ p = aid _) (hj : j ≫ₐ q = aid _) (hk : k ≫ₐ r = aid _)
    (a : f' ≫ₐ j = i ≫ₐ f) (b : g' ≫ₐ k = j ≫ₐ g)
    (c : f ≫ₐ q = p ≫ₐ f') (d : g ≫ₐ r = q ≫ₐ g') :
    T.short f' g' := by
  obtain ⟨s⟩ := ht.realization
  apply (s.short_iff _ _).mpr
  refine ((s.short_iff _ _).mp h).of_retract
    (i := s.j.map i) (j := s.j.map j) (k := s.j.map k)
    (p := s.j.map p) (q := s.j.map q) (r := s.j.map r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [← s.j.map_seq, hi, hj, hk, a, b, c, d, AF.map_aid]

theorem cancel {W X} {f g : Mor X (b.obj W)} (h : f ≫ₐ b.i W = g ≫ₐ b.i W) :
    f = g := by
  simpa only [Mor.seq_assoc, b.id, Mor.seq_aid] using
    congrArg (· ≫ₐ b.p W) h

theorem pencil (ha : IsPencil T Set.univ A) (ht : T.Effective) :
    IsPencil T Set.univ b.obj where
  domain := ha.domain
  id W hw := b.cancel (by rw [b.nat_i.univ, ha.id W hw, Mor.aid_seq, Mor.seq_aid])
  comp _ _ _ w v u f g := b.cancel (by rw [b.nat_i.univ, ha.comp w v u, Mor.seq_assoc,
    b.nat_i.univ, ← Mor.seq_assoc (b.obj.map f), b.nat_i.univ, Mor.seq_assoc])
  add _ _ w v f g := b.cancel (by rw [b.nat_i.univ, ha.add w v, Mor.seq_add,
    Mor.add_seq, b.nat_i.univ, b.nat_i.univ])
  scalar W hw x := b.cancel (by rw [b.nat_i.univ, ha.scalar W hw, ht.natural])
  pencil W hw x := by
    let V := W + axis x
    have k : bip.map (b.i V) (b.i V) ≫ₐ bip.map (b.p V) (b.p V) = aid _ := by
      rw [bip.map_seq_map, b.id]; simp
    apply short ht (ha.pencil W hw x) (b.id _) k (b.id _)
    · apply bip.ext_in <;> simp [V, b.nat_i.univ]
    · apply bip.ext_out <;> simp [V, b.nat_i.univ]
    · apply bip.ext_in <;> simp [V, b.nat_p.univ]
    · apply bip.ext_out <;> simp [V, b.nat_p.univ]

end Summand
end OAI.NumberTheory.Langlands.ED.Diagram
