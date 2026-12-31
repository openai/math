module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.First

/-!
# Staircase criterion on projective space

The local calculation uses `Stair`: for the hypercohomology with values in
individual Ωⁱ (placed in degree i), cup by the Chern class gives successive
isomorphisms with degree shift 2. This implies the statement for all Hodge
tails by short exact sequences, since each power lifts by definition.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space HTheory

public lemma cut_step (i) : Cut (tail (i+1)) (tail i) (spot i) := cut_tail i _ (by omega)
public lemma spot_le (i) : spot i ≤ tail i := (cut_step i).right
public lemma spots {i j k} (e : i+j=k) : Sends (spot i) (spot j) (spot k) where
  lo := e.ge
  left {a b} := by change j ≤ b → a+b<k+1 → a < i+1; omega
  right {a b} := by change i ≤ a → a+b<k+1 → b < j+1; omega

namespace First

variable {K : Type} [Field K] (F : First K)

public structure Stair (F : First K) (X : Over (spec K)) (L : Pic X.left) (d : ℕ) :
    Prop where
  base : Function.Bijective (fun t : K => lower (spot_le 0) X 0 (t • unit X))
  empty (n : ℕ) : 0 < n → ∀ x : H (spot 0) X n, x = 0
  high (i n : ℕ) : d ≤ i → ∀ x : H (spot i) X n, x = 0
  step (i n : ℕ) : i+1 < d → Function.Bijective
    (cup (spots (Nat.add_comm 1 i)) X (Nat.add_comm 2 n)
      (lower (spot_le 1) X 2 (F.c X L)))
  low : 1 < d → ∀ x : H (spot 1) X 1, x = 0

variable {F} {X : Over (spec K)} {L : Pic X.left} {d : ℕ} (h : F.Stair X L d)
include h

lemma spot_top (i : ℕ) (hi : i < d) :
    Function.Bijective (fun t : K => t • lower (spot_le i) X _ (F.pow X L i)) := by
  induction i with
  | zero =>
    have eq (t : K) := (lower (spot_le 0) X 0).map_smul t (F.pow X L 0)
    rw [← funext eq]
    exact h.base
  | succ i ih =>
    have eq (t : K) :
        t • lower (spot_le (i+1)) X _ (F.pow X L (i+1)) =
        cup (spots (Nat.add_comm 1 i)) X (Nat.add_comm 2 (2*i))
          (lower (spot_le 1) X 2 (F.c X L)) (t • lower (spot_le i) X _ (F.pow X L i)) := by
      rw [map_smul,pow,cup_comm (tails le_rfl),mul_two (2*i),sgn_add,sgn_mul_self,one_smul,
        lower_cup _ _ (spot_le 1) (spot_le i)]
    rw [funext eq]
    exact (h.step i (2*i) hi).comp (ih (by omega))

lemma spot_other (i n : ℕ) (ne : ¬(i < d ∧ n = 2*i)) (x : H (spot i) X n) : x = 0 := by
  induction i generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact h.high _ _ le_rfl x
    · exact h.empty _ (by omega) x
  | succ i ih =>
    by_cases m : d ≤ i+1
    · exact h.high _ _ m x
    by_cases l : n < i+1
    · exact H_zero (I:=spot _) l x
    rcases n with _|_|n
    · omega
    · obtain rfl : i = 0 := by omega
      exact h.low (by omega) x
    obtain ⟨y,rfl⟩ := (h.step i n (by omega)).2 x
    rw [ih _ (by omega) y,map_zero]

lemma tail_inj (i n) : Function.Injective (lower (cut_step i).left X n) := by
  have surj (n : ℕ) : Function.Surjective (lower (spot_le i) X n) := by
    intro x
    by_cases a : i < d ∧ n = 2*i
    · obtain ⟨hi,rfl⟩ := a
      obtain ⟨t,rfl⟩ := (spot_top h i hi).2 x
      exact ⟨_,(lower _ X _).map_smul t _⟩
    exact ⟨0,(map_zero _).trans (spot_other h _ _ a x).symm⟩
  have s := zip_ses X.hom (cut_step i)
  cases n with
  | zero => exact s.injective
  | succ n =>
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (s.exact_left n x).mp hx
    exact (s.exact_right n y).mpr (surj n y)

lemma tail_other (p n : ℕ) (ne : ¬∃ i < d, p ≤ i ∧ n = 2*i)
    (x : H (tail p) X n) : x = 0 := by
  by_cases e : p ≤ n+1
  · induction e using Nat.decreasingInduction with
    | self => exact H_zero (I:=tail _) (Nat.lt_succ_self n) x
    | of_succ p _ ih =>
      obtain ⟨y,rfl⟩ := (lower_exact (cut_step p) X n x).mp
        (spot_other h p n (fun k => ne ⟨p,k.1,le_rfl,k.2⟩) _)
      rw [ih _ y, map_zero]
      rintro ⟨i,m,l,r⟩; exact ne ⟨i,m,by omega,r⟩
  exact H_zero (I:=tail _) (show n < p by omega) x

lemma tail_top (i) (hi : i < d) (p) (l : p ≤ i) :
    Function.Bijective (fun t : K => t • lower (tail_le l) X _ (F.pow X L i)) := by
  induction l using Nat.decreasingInduction with
  | self =>
    rw [lower_id]
    have inj : Function.Injective (lower (spot_le i) X (2*i)) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (lower_exact (cut_step i) X _ x).mp hx
      rw [tail_other h _ _ _ y,map_zero]
      rintro ⟨j,_,m,n⟩; omega
    constructor
    · intro a b e
      apply (spot_top h i hi).1
      change _ • _ = _ • _
      rw [← map_smul,← map_smul]
      exact congrArg _ e
    · intro x
      obtain ⟨a,e⟩ := (spot_top h i hi).2 (lower (spot_le i) X _ x)
      exact ⟨a,inj ((map_smul ..).trans e)⟩
  | of_succ p l ih =>
    have k : Function.Bijective (lower (cut_step p).left X (2*i)) :=
      ⟨tail_inj h p _,fun x => (lower_exact (cut_step p) X _ x).mp
        (spot_other h p _ (by omega) _)⟩
    have w (a : K) :
        lower (cut_step p).left X _ (a • lower (tail_le l) X _ (F.pow X L i)) =
          a • lower (tail_le (Nat.le_of_succ_le l)) X _ (F.pow X L i) := by
      rw [map_smul,lower_comp]
    rw [← funext w]
    exact k.comp ih

omit h

public lemma Stair.proj (k : ∀ d, 0 < d → F.Stair (HTheory.proj K d) (projO K d) d) : F.Proj :=
  ⟨fun d i hi => tail_top (k d (by omega)) i hi, fun d hd => tail_other (k d hd)⟩

public lemma Proj.line (k : F.Proj) (n) :
    Function.Bijective (lower (head_full 2) (proj K 2) n) := by
  have q (n) := k.off 2 (by decide) 2 n (by rintro ⟨i,a,b,_⟩; omega)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (lower_exact (cut_full 2) _ _ x).mp hx
    rw [q n y,map_zero]
  · intro x
    exact ((zip_ses (proj K 2).hom (cut_full 2)).exact_right _ x).mp (q (n+1) _)

end First
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
