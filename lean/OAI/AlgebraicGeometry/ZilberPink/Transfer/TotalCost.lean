module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Cut
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Weight
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Universal
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.ComputableArithmetic

/-!
# Cost of the pool of potential optima
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

namespace Family

variable {T : Tile} {r n m d : ℕ} {J : FI}

lemma cut_space (h : Cut T.M d) : Cut (T.space r J) d := by
  have hc : Cut (T.base r) d := by
    rw [T.base_eq]
    exact Cut.iInter fun i => h.pull (fun j => (i,j))
  exact hc.pull Sum.inl

open MvPolynomial in
lemma cut_zeros {I : Type} {P : Set (MvPolynomial I ℤ)} (hp : ∀ p ∈ P, Tile.Cheap n p) :
    Cut (Tile.zeros P) n := by
  refine ⟨map (algebraMap ℤ ℂ) '' P, ?_, ?_⟩
  · rintro _ ⟨p,h,rfl⟩
    exact le_trans (by exact Finset.sup_mono (support_map_subset ..)) (hp p h).1
  · ext x; simp [Tile.zeros,eval_map,aeval_def]

def poolCost (d m k : ℕ) : ℕ :=
  2 ^ ((2*m+1)^((m+1)^k)) * (d+m+1)^k

lemma c_poolCost {f g : ℕ → ℕ} (d : ℕ) (hf : Computable f) (hg : Computable g) :
    Computable (fun n => poolCost d (f n) (g n)) :=
  c_mul (c_pow (.const _) (c_pow (c_add (c_mul (.const _) hf) (.const _))
      (c_pow (c_add hf (.const _)) hg)))
    (c_pow (c_add (c_add (.const _) hf) (.const _)) hg)

variable [DegreeEstimates]

lemma pool_bound (h : Cut T.M d) (m k : ℕ) (hk : Fintype.card (T.iext r J) ≤ k) :
    WeightBound deg (T.IntOutput (r := r) (J := J) m) (poolCost d m k) := by
  classical
  obtain ⟨L,hl,hL⟩ := Tile.exists_cheap_list (T.iext r J) m
  have hl' : L.card ≤ (2*m+1)^((m+1)^k) :=
    hl.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hk))
  have hwb : WeightBound (fun _ => (d+m+1)^k) (· ∈ L.powerset) (poolCost d m k) := by
    apply WeightBound.finset
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hl')
  apply hwb.cover (fun P Z => Z ∈ components (T.space r J ∩ Tile.zeros (↑P)))
  · rintro Z ⟨_,⟨P,hp,rfl⟩,hz⟩
    have sub : P ⊆ L := fun _ h => (hL _).mpr (hp _ h)
    have hf := L.finite_toSet.subset sub
    exact ⟨hf.toFinset, Finset.mem_powerset.mpr (fun _ h => sub (hf.mem_toFinset.mp h)),
      by rw [hf.coe_toFinset,mem_components]; exact hz⟩
  · intro P hp
    have he := cut_zeros (P := (P : Set _)) (fun _ h =>
      (hL _).mp (Finset.mem_powerset.mp hp h))
    apply WeightBound.finset
    exact (DegreeEstimates.bezout (d := d+m+1) (by omega)
      (((cut_space h).mono (by omega)).inter (he.mono (by omega)))).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using hk))

lemma integer_bound (hs : T.Spec) (hb : T.Bounded) :
    ∃ F : ℕ → ℕ, Computable F ∧
      ∀ (n r : ℕ) (J : FI), 0 < r → r ≤ n → Fintype.card J ≤ n →
        ∀ X : Set (T.Ext r J), T.IntInput n X → WeightBound deg (T.Opt X) (F n) := by
  obtain ⟨d,hd⟩ := Cut.exists_of_zc hs.closedM
  obtain ⟨f,hf,h⟩ := hb
  refine ⟨fun n => poolCost d (f n) (n * Fintype.card T.I + n),
    c_poolCost _ hf (c_add (c_mul .id (.const _)) .id), ?_⟩
  intro n r J pos hr hJ X hX
  have size : Fintype.card (T.iext r J) ≤ n * Fintype.card T.I + n := by
    change Fintype.card ((Fin r × T.I) ⊕ J) ≤ _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hr) hJ
  exact (pool_bound hd _ _ size).subset fun Z hZ => h n r J pos hr hJ X Z hX hZ
