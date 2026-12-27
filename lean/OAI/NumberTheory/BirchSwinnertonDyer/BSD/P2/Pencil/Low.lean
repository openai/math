module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Stamp

/-!
# Stable low lists

Fibers over m-th roots of small integers: each such point has
height ≪ (log Q)/m and sticker degree ≪ m. Grow a stable list
until at least Q points, with bounded overshoot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil} {F : Level}

open Real Finset

variable (P)

private def mini (m j : ℕ) : Finset P.Point :=
  (Polynomial.nthRootsFinset m (j+1 : Qbar)).biUnion
    (fun z ↦ (P.finite_affineFiber z).toFinset)


variable {m : ℕ} (hm : 0 < m)
include hm

private lemma mem_mini (j) (x : P.Point) :
    x ∈ P.mini m j ↔ P.y0 x = 1 ∧ P.x0 x ^ m = (j : Qbar) + 1 := by
  simp [mini,Polynomial.mem_nthRootsFinset hm,mem_affineFiber]
  exact and_comm

omit hm in
private lemma mini_card (j) : (P.mini m j).card ≤ m * P.deg := by
  refine (card_biUnion_le_card_mul _ _ P.deg ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro z _
    exact (Set.ncard_eq_toFinset_card _ _).ge.trans (P.ncard_affineFiber_le _)

  · refine (Multiset.toFinset_card_le _).trans ?_
    exact Polynomial.card_nthRoots ..

private def lot (m k : ℕ) := (range k).biUnion (P.mini m)

private lemma lot_card (k) : k ≤ (P.lot m k).card := by
  have ex (j) : (P.mini m j).Nonempty := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (j+1:Qbar) hm
    obtain ⟨x,hx⟩ := P.affineFiber_nonempty z
    exact ⟨x,(P.mem_mini hm j x).mpr ⟨hx.1,by rw [hx.2,hz]⟩⟩
  choose f hf using ex
  refine (card_range k).ge.trans (card_le_card_of_injOn f
    (fun i hi ↦ mem_biUnion.mpr ⟨_,hi,hf i⟩) ?_)
  have val (i) := ((P.mem_mini hm ..).mp (hf i)).2
  intro i _ j _ e
  exact Nat.cast_injective (add_right_cancel ((val i).symm.trans (e ▸ val j)))


variable {P} (f : P.IsFull) (hf : P.AtLevel F)

omit hm

def LowSupply (P : Pencil) (F : Level) (K : ℕ) :=
  ∀ m Q : ℕ, 0 < m → K*m ≤ Q →
    ∃ T : Finset P.Point, Q ≤ T.card ∧ T.card ≤ 2*Q ∧
      ∀ x ∈ T, (P.stamp x).degree ≤ K*m ∧
        P.ht x ≤ log (2*Q) / m ∧
        ∀ g : GQ, F.res g = 1 → P.swing g x ∈ T

include f hf

lemma IsFull.low_supply : ∃ K, P.LowSupply F K := by
  let K := P.deg + F.degree * P.deg
  refine ⟨K,fun m Q hm hQ ↦ ?_⟩
  let T := P.lot m
  have last : Q ≤ (T (2*Q)).card := le_trans (by omega) (P.lot_card hm (2*Q))
  have ex : ∃ k, Q ≤ (T k).card := ⟨_, last⟩
  let k := Nat.find ex
  have cap : k ≤ 2*Q := Nat.find_min' ex last
  refine ⟨T k,Nat.find_spec ex,?_,?_⟩
  · cases e : k with
    | zero => simp [T,lot]
    | succ i =>
        have sub : T (i+1) ⊆ P.mini m i ∪ T i := by
          simp [T,lot,range_add_one]
        refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
        have mini : (P.mini m i).card ≤ Q :=
          (P.mini_card i).trans (le_trans (by rw [mul_comm]; gcongr; unfold K; omega) hQ)
        have prev : (T i).card < Q := not_le.mp (Nat.find_min ex (show i < k by omega))
        omega
  intro x hx
  obtain ⟨j,hj,small⟩ := mem_biUnion.mp hx
  obtain ⟨y0,val⟩ := (P.mem_mini hm ..).mp small
  have stay (g) (hg : F.res g = 1) : P.swing g x ∈ P.mini m j := by
    have r := f.moves hf hg x
    rw [P.mem_mini hm,r.y0,r.x0,y0, ← map_pow,val]
    simp
  refine ⟨?_,?_,?_⟩
  · refine (degree_stamp _ (fun g hg ↦ ⟨_,stay g hg,f.moves hf hg x⟩)).trans
      ((Nat.mul_le_mul_left _ (P.mini_card _)).trans ?_)
    rw [mul_comm m, ← mul_assoc]
    gcongr
    unfold K; omega
  · have deg : (1:ℝ) ≤ P.deg := by exact_mod_cast P.deg_pos
    rw [le_div_iff₀ (by positivity), mul_comm]
    have le : P.ht x ≤ hgt (P.x0 x) := by
      rw [← P.deg_mul_ht]
      exact le_mul_of_one_le_left (P.ht_nonneg' _) deg
    refine (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans ?_
    rw [← hgt_pow,val, ← Nat.cast_add_one,hgt_natCast]
    exact log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hj).trans_le cap)
  · intro g hg
    exact mem_biUnion.mpr ⟨j,hj,stay g hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
