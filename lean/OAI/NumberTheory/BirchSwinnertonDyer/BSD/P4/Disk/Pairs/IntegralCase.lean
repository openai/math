module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Evaluated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Interpolate

/-!
# Framing a lattice, integral case
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge

namespace BSD.P4.Disk.Pairs

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Tests over a set S of legs. -/
structure Tests (M : MIso ι ι (BDR p)) (S : Set ℤ) (A : MIso ι ι (Mer p)) : Prop where
  inside : ∀ i ∈ S, (A.map (Mer.eval p i)).SameLattice (plus p) M
  outside : ∀ i ∉ S, (A.map (Mer.eval p i)).SameLattice (plus p) (1 : MIso ι ι _)

variable {M : MIso ι ι (BDR p)} {A B : MIso ι ι (Mer p)} {S T : Set ℤ}

lemma Tests.shift (h : Tests M S A) (j : ℤ) (e : ∀ i, i ∈ T ↔ i-j ∈ S) :
    Tests M T (A.map (Mer.phi p j)) := by
  constructor
  · intro i hi; rw [MIso.map_map,Mer.eval_comp_phi]
    exact h.inside _ ((e i).mp hi)
  · intro i hi; rw [MIso.map_map,Mer.eval_comp_phi]
    exact h.outside _ (mt (e i).mpr hi)

/-- The bound on a lattice after shifting. -/
abbrev Bound (M : MIso ι ι (BDR p)) (w : ℕ) : Prop :=
  Sandwich (plus p) (plus p (BDRPlus.t p ^ w)) 1 M

variable {w : ℕ} (hm : Bound M w)
include hm

lemma finite_tests (s : S.Finite) : ∃ A, Tests M S A := by
  induction S, s using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,fun _ h => h.elim,fun _ _ => by rw [MIso.map_one]; exact .refl ..⟩
  | @insert i S hi _ ih =>
    obtain ⟨A,a⟩ := ih
    obtain ⟨B,b,d⟩ := modify i w M A (hm.replace_left (a.outside i hi))
    refine ⟨B,?_,?_⟩
    · rintro j (rfl|hj)
      · exact b
      exact (d _ (by rintro rfl; contradiction)).trans (a.inside _ hj)
    · rintro j hj
      exact (d _ fun e => hj (.inl e)).trans (a.outside _ fun f => hj (.inr f))

lemma compare_tests (a : Tests M S A) (b : Tests M T B) (le : S ⊆ T)
    (s : AInf p) (hs : ∀ i ∈ T, i ∉ S → Associated (legPlus p i s) (BDRPlus.t p)) :
    Sandwich (Mer.of p) (Mer.of p (s ^ w)) A B := by
  refine (sandwich_legs ..).mpr fun i => ?_
  by_cases hi : i ∈ S
  · exact .any_of_same ((a.inside _ hi).trans (b.inside _ (le hi)).symm) _
  by_cases hj : i ∈ T
  · rw [map_pow]
    exact ((hm.increase (hs i hj hi).pow_pow.dvd').replace_left
      (a.outside _ hi)).replace_right (b.inside _ hj).symm
  exact .any_of_same ((a.outside _ hi).trans (b.outside _ hj).symm) _

lemma integralCase : ∃ B, Evaluated M B := by
  choose L h using fun n : ℕ => finite_tests hm (Set.finite_Ico (-n : ℤ) 0)
  obtain ⟨B,k,f⟩ := interpolate p w L
    (fun n m le => compare_tests hm (h n) (h m)
      (Set.Ico_subset_Ico (by omega) le_rfl) _ fun i hi hj => by
        rw [Set.mem_Ico] at hi hj; exact legPlus_d_assoc p (by omega))
    (fun n => compare_tests hm (h n) ((h (n+1)).shift (T := Set.Ico (-n : ℤ) 1) 1
      (by intro; simp only [Set.mem_Ico];omega)) (Set.Ico_subset_Ico le_rfl zero_le_one) _ fun i hi hj => by
        rw [Set.mem_Ico] at hi hj
        rw [show i = 0 by omega]; exact legPlus_xi_assoc p 0)
  refine ⟨B,?_,f.over,?_⟩
  · have s : (1 : MIso ι ι _).SameLattice (Mer.of p) (L 0) := by
      refine (Mer.sameLattice_iff ..).mpr fun i => ?_
      rw [MIso.map_one]; exact ((h 0).outside _ (by simp)).symm
    simpa using ((k 0).replace_left s).over
  · rw [MIso.map_map,Mer.eval_comp_phi]
    have r := ((sandwich_legs ..).mp (k 1) (0-1)).same (BDRPlus.inj p)
      (by rw [map_pow]; exact (legPlus_d_unit p (by decide)).pow _)
    exact r.symm.trans ((h 1).inside _ (by decide))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
