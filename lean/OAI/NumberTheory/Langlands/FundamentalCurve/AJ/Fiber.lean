module

public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.ShortExactA.Three
import OAI.NumberTheory.Langlands.SbFactor

/-! # Exact kernel functor of an epic natural map -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open scoped Ac

variable {C D : Ac} [Abel D] {F G : AF C D}

theorem fiber [Abel C] (e : F.Exact) (d : G.Exact)
    (p : AT F G) (hp : ∀ X, (p.app X).Epic) :
    ∃ (K : AF C D) (i : AT K F), K.Exact ∧ ∀ X, ShortExactA (i.app X) (p.app X) := by
  let k (X) := (p.app X).ker
  have s (X) : ShortExactA (k X).incl (p.app X) :=
    ⟨(k X).incl_monic,(p.app X).exact_ker,hp X⟩
  let a {X Y} (f : Mor X Y) :=
    (s Y).exact.lift (s Y).monic ((k X).incl ≫ₐ F.map f) (by
      rw [Mor.seq_assoc,p.natural, ← Mor.seq_assoc,(s X).exact.seq_eq_zero,Mor.zero_seq])
  have nat {X Y} (f : Mor X Y) : a f ≫ₐ (k Y).incl = (k X).incl ≫ₐ F.map f :=
    (s Y).exact.lift_seq ..
  let K : AF C D := {
    obj X := (k X).obj
    map := a
    map_aid X := (s X).monic.cancel.mp (by rw [nat,F.map_aid,Mor.aid_seq,Mor.seq_aid])
    map_seq f g := (s _).monic.cancel.mp (by
      rw [nat,F.map_seq,Mor.seq_assoc,nat, ← Mor.seq_assoc (a f),nat,Mor.seq_assoc])
    map_add f g := (s _).monic.cancel.mp (by
      rw [nat,F.map_add,Mor.seq_add,Mor.add_seq,nat,nat]) }
  refine ⟨K, ⟨_,nat⟩,?_,s⟩
  intro _ _ _ f g h
  exact ShortExactA.three_by_three_top (s _) (s _) (s _) (e h) (d h)
    (nat f) (nat g) (p.natural f) (p.natural g)

theorem via_fiber {K H : AF C D} {i : AT K F} {p : AT F G}
    (s : ∀ X, ShortExactA (i.app X) (p.app X))
    (a : AT H F) (z : ∀ X, a.app X ≫ₐ p.app X = 0) :
    ∃ g : AT H K, ∀ X, a.app X = g.app X ≫ₐ i.app X := by
  let g (X) := (s X).exact.lift (s X).monic _ (z X)
  have e (X) : g X ≫ₐ i.app X = a.app X := (s X).exact.lift_seq ..
  refine ⟨⟨g,?_⟩,fun X => (e X).symm⟩
  intro X Y f
  exact (s Y).monic.cancel.mp (by
    rw [Mor.seq_assoc,e,Mor.seq_assoc,i.natural, ← Mor.seq_assoc (g X),e,a.natural])

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
