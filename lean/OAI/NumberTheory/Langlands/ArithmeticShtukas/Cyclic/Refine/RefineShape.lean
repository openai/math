module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Minor
public import OAI.NumberTheory.Langlands.FlagShape.Level

/-!
# Shape of the flag refining a step

Take one flag of the residue at source. Downward shape:
1, ..., 1, n-r. Upward shape reverse, since the step enlarges
lattice by choosing an r-*subspace* of residue. Use a global
shift by -1 for upward. Last / first piece allowed to be zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

namespace Refine
open LatticeModifications Step

variable {n : ℕ} {E : Type} (s : Step n E)

def readout {m : ℕ} : Equiv.Perm (Fin m) :=
  if s.down then 1 else Fin.revPerm

def edge (i : Fin s.rank) : Fin (s.rank+1) := readout s i.castSucc

def rest : Fin (s.rank+1) := readout s (Fin.last _)

def vertex (i : Fin (s.rank+1)) : Fin (s.rank+2) := readout s i.castSucc

lemma edge_inj : Function.Injective (edge s) :=
  (readout s).injective.comp (Fin.castSucc_injective _)

lemma edge_ne (i : Fin s.rank) : edge s i ≠ rest s :=
  (readout s).injective.ne (Fin.castSucc_ne_last i)

lemma shape_cases {P : Fin (s.rank+1) → Prop} (a : P (rest s))
    (b : ∀ i, P (edge s i)) (j) : P j := by
  obtain ⟨j,rfl⟩ := (readout s).surjective j
  exact Fin.lastCases a b j

def shape (i : Fin (s.rank+1)) : ℕ := if i = rest s then n - s.rank else 1

lemma shape_edge (i : Fin s.rank) : shape s (edge s i) = 1 :=
  ite_eq_right (edge_ne s i)

lemma shape_rest : shape s (rest s) = n - s.rank :=
  ite_eq_left rfl

lemma sum_split (f : Fin (s.rank+1) → ℕ) :
    ∑ i, f i = (∑ i, f (edge s i)) + f (rest s) := by
  rw [← Equiv.sum_comp (readout s) f, Fin.sum_univ_castSucc]; rfl

lemma total : ∑ i, shape s i = n := by
  rw [sum_split]
  simp [shape_edge,shape_rest, Nat.add_sub_of_le s.rank_le]

lemma dim : FlagShape.dim (shape s) = s.dim + s.rank.choose 2 := by
  have h := FlagShape.dim_twice (shape s)
  rw [total,sum_split,shape_rest,Nat.sub_sub_self s.rank_le] at h
  simp [shape_edge] at h
  have h2 : 2 * s.rank.choose 2 = s.rank * (s.rank-1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one _)]
  have := s.rank_pos
  have := s.rank_le
  rw [show n - 1 = n - s.rank + (s.rank - 1) by omega, mul_add, ← h2,
    Nat.mul_comm (_ - s.rank)] at h
  unfold Step.dim
  omega

lemma starts : vertex s 0 = if s.down then 0 else Fin.last _ := by
  unfold vertex readout
  split
  · rfl
  · exact Fin.rev_zero _

lemma src (i : Fin s.rank) :
    vertex s i.castSucc = if s.down then (edge s i).castSucc else (edge s i).succ := by
  unfold vertex edge readout
  split
  · rfl
  · exact Fin.rev_castSucc _

lemma tgt (i : Fin s.rank) :
    vertex s i.succ = if s.down then (edge s i).succ else (edge s i).castSucc := by
  unfold vertex edge readout
  split
  · rfl
  · exact Fin.rev_succ i.castSucc

lemma pos (v : Fin (s.rank+1)) :
    Fin.partialSum (shape s) (vertex s v) = if s.down then v.val else n - v.val := by
  induction v using Fin.induction with
  | zero => rw [starts]; split <;> simp [FlagShape.sum_last,total]
  | succ i ih =>
    rw [src] at ih
    rw [tgt]
    split_ifs at ih ⊢
    · rw [Fin.partialSum_succ,shape_edge,ih]; rfl
    · rw [Fin.partialSum_succ,shape_edge] at ih
      simp only [Fin.val_succ]
      rw [Fin.val_castSucc] at ih
      omega

/-! ## Coordinate flags -/

abbrev Key := s.Idx × Equiv.Perm (Fin s.rank)

def row (u : Key s) : Fin s.rank → Fin n :=
  inc u.1 ∘ u.2

lemma row_inj (u : Key s) : Function.Injective (row s u) :=
  (inc_mono u.1).injective.comp u.2.injective

lemma range_row (u : Key s) : Set.range (row s u) = u.1.val :=
  (u.2.surjective.range_comp _).trans (range_inc _)

def read (u : Key s) : Fin n → Fin (s.rank+1) :=
  Function.extend (row s u) (edge s) (fun _ => rest s)

lemma read_row (u : Key s) (i) : read s u (row s u i) = edge s i :=
  (row_inj s u).extend_apply _ _ _

lemma read_rest (u : Key s) (j) : read s u j = rest s ↔ j ∉ u.1.val := by
  rw [← Finset.mem_coe, ←range_row]
  constructor
  · rintro h ⟨i,rfl⟩
    rw [read_row] at h
    exact edge_ne s i h
  · exact fun h => Function.extend_apply' _ _ j h

lemma read_edge (u : Key s) (j i) : read s u j = edge s i ↔ j = row s u i := by
  constructor
  · intro h
    have hh : j ∈ Set.range (row s u) := by
      rw [range_row,Finset.mem_coe]
      apply of_not_not
      rw [ ← read_rest,h]
      exact edge_ne s i
    obtain ⟨k,rfl⟩ := hh
    rw [read_row] at h
    rw [edge_inj s h]
  · rintro rfl; exact read_row ..

def levels (u : Key s) : FlagShape.Level (shape s) (Fin n) where
  level := read s u
  card := by
    refine shape_cases s ?_ ?_
    · simp only [read_rest,Fintype.card_subtype_compl,shape_rest,Fintype.card_fin]
      rw [Fintype.card_coe,u.1.property]
    · intro i
      simp [read_edge,shape_edge]

lemma levels_bijective : Function.Bijective (levels s) := by
  constructor
  · intro u v h
    suffices row s u = row s v from Prod.ext (inc_perm.mp this).1 (inc_perm.mp this).2
    exact funext fun i => (read_edge ..).mp
      ((congrArg (fun l => l.level (row s u i)) h).symm.trans (read_row s u i))
  · intro l
    have h (i) : ∃ j, ∀ k, l.level k = edge s i ↔ k = j := by
      obtain ⟨⟨j,r⟩,e⟩ := Fintype.card_eq_one_iff.mp
        ((l.card (edge s i)).trans (shape_edge ..))
      exact ⟨j,fun k => ⟨fun hk => congrArg Subtype.val (e ⟨k,hk⟩), (· ▸ r)⟩⟩
    choose x hx using h
    obtain ⟨I,σ,e⟩ := exists_inc_perm (x:=x) (fun i j e => edge_inj s
      (((hx i (x i)).mpr rfl).symm.trans ((hx j _).mpr e)))
    let u : Key s := (I,σ)
    change x = row s u at e
    refine ⟨u,FlagShape.Level.ext (funext fun k => ?_)⟩
    have f (i) : read s u k = edge s i ↔ l.level k = edge s i := by rw [read_edge,hx,e]
    suffices ∀ i, read s u k = i → l.level k = i from (this _ rfl).symm
    refine shape_cases s (fun hr => ?_) (fun i => (f i).mp)
    generalize hd : l.level k = d
    revert d
    refine shape_cases s (fun _ => rfl) (fun i h => ?_)
    exact (edge_ne s i (((f i).mpr h).symm.trans hr)).elim

def grades : Key s ≃ FlagShape.Level (shape s) (Fin n) :=
  Equiv.ofBijective (levels s) (levels_bijective s)

def shift : ℤ := if s.down then 0 else -1

def exponent (u : Key s) (v : Fin (s.rank+1)) (j : Fin n) : ℤ :=
  shift s + if (read s u j).val < (vertex s v).val then 1 else 0

lemma exponent_zero (u : Key s) (j) : exponent s u 0 j = 0 := by
  rw [exponent,starts,shift]
  cases s.down <;> simp [show (read s u j).val ≤ s.rank by omega]

lemma exponent_succ (u : Key s) (i : Fin s.rank) (j) :
    exponent s u i.succ j = exponent s u i.castSucc j +
      if j = row s u i then (if s.down then 1 else -1) else 0 := by
  rw [exponent, exponent,tgt,src]
  simp only [← read_edge s u j i]
  split
  · simp only [Fin.val_castSucc,Fin.val_succ]; split_ifs <;> omega
  · simp only [Fin.val_castSucc,Fin.val_succ]; split_ifs <;> omega

lemma exponent_last (u : Key s) (j) :
    exponent s u (Fin.last _) j =
      if j ∈ u.1.val then (if s.down then 1 else -1) else 0 := by
  rw [←ite_not (j ∈ u.1.val)]
  simp only [← read_rest s u j]
  unfold exponent vertex shift rest readout
  have h : (Fin.last s.rank).val = s.rank := rfl
  cases s.down <;> simp [Fin.val_rev] <;> split_ifs <;> omega

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refine
