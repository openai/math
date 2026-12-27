module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Design


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open Rect P3.Global P3.Stars Snake
variable {n : ℕ}

abbrev Lists (n : ℕ) := Fin (n+1) → Finset ℝ

@[instance_reducible]
def ridge (l : Lists n) : Ridge n where
  list
  | .base i => l i
  | .left i => l i.castSucc
  | .right i => l i.succ
  | .both i => l i.castSucc ∪ l i.succ
  le a := by
    cases a with
    | f | g => exact fun _ => id
    | back => exact Finset.subset_union_left
    | next => exact Finset.subset_union_right

abbrev merged (l : Lists n) := Finset.univ.biUnion l

/-- Common geometry. -/
structure Layout (C : Context) (p : Cfg) (n : ℕ) where
  s : PathShape C.Supply n
  pos : Lists n
  neg : Fin n → Finset ℝ
  pin i : (pos i : Set ℝ) ⊆ C.area (s.v i)
  nin i : (neg i : Set ℝ) ⊆ C.area (s.a i)
  T : Tempo
  small : T.τ ≤ p.span
  firm : T.Firm (merged pos) p.width
  link (i : Fin n) : T.For C.R.b (pos i.castSucc) (neg i) (pos i.succ)

variable {C : Context} {p : Cfg}

namespace Layout

variable (D : Layout C p n)

abbrev K := ridge D.pos
abbrev front := merged D.pos
abbrev land := D.front ∪ Finset.univ.biUnion D.neg
abbrev theme (i) := (D.link i).theme

lemma on_pos (i) : D.pos i ⊆ D.front :=
  fun _ h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩

lemma on_front : D.front ⊆ D.land := Finset.subset_union_left

lemma on_look (i) : D.K.list i ⊆ D.front := by
  cases i with
  | both _ => exact Finset.union_subset (D.on_pos _) (D.on_pos _)
  | _ => exact D.on_pos _

lemma on_theme (i) : (D.theme i).all ⊆ D.land :=
  Finset.union_subset
    (Finset.union_subset ((D.on_pos _).trans D.on_front)
      (fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)))
    ((D.on_pos _).trans D.on_front)

lemma on_district (i) : (D.K.list i : Set ℝ) ⊆ C.area (zone D.s i) := by
  cases i with
  | both i =>
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact C.piste_mono Set.subset_union_left (D.pin _ h)
    · exact C.piste_mono Set.subset_union_right (D.pin _ h)
  | _ => exact D.pin _

lemma lived : C.Zone D.land := by
  refine ⟨fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i, -, g⟩ := Finset.mem_biUnion.mp h
    exact C.area_axes _ (D.pin _ g)
  · obtain ⟨i, -, g⟩ := Finset.mem_biUnion.mp h
    exact C.area_axes _ (D.nin _ g)

@[instance_reducible]
def Q : Quilt D.K p where
  axes := D.front
  le := D.on_look
  mesh := ⟨D.firm.tuned.mesh, fun _ => D.T.starShort (Set.subset_univ _) D.small⟩
  firm := D.firm.large D.small (fun _ _ => le_rfl)

/-! ## Existence -/

theorem create (p : Cfg) (s : PathShape C.Supply n) (m : ℤ) :
    ∃ D : Layout C p n, D.s = s ∧ D.K.Long m := by
  let k := m.toNat + 11
  choose v places len using fun i (b : C.District) =>
    (b.infinite.image (C.stripAxis i).injective.injOn).exists_subset_card_eq
      (2 * k * 3 ^ (2 * n - i))
  have sub (i b) : (v i b : Set ℝ) ⊆ C.area b :=
    (places i b).trans (C.stripArea b i)
  have ahead (i) {b c} : Ahead (v i b) (v (i + 1) c) := by
    intro x y hx hy
    obtain ⟨_, _, rfl⟩ := places i b hx
    obtain ⟨_, _, rfl⟩ := places (i + 1) c hy
    exact C.stripAxis_lt (Nat.lt_succ_self _) _ _
  have long (i b) : max 1 m + 10 ≤ (v i b).card := by
    have le : 2 * k ≤ (v i b).card := (len i b).symm ▸ Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have lt (i) (h : i < 2 * n) {b c} : 3 * (v (i + 1) c).card ≤ (v i b).card := by
    rw [len, len, show 2 * n - i = 2 * n - (i + 1) + 1 by omega, pow_succ]
    exact le_of_eq (by ring)
  let V : Lists n := fun i => v (2 * i.val) (s.v i)
  let A : Fin n → Finset ℝ := fun i => v (2 * i.val + 1) (s.a i)
  have tr (i : Fin n) : Trio (V i.castSucc) (A i) (V i.succ) := by
    simp only [V, A, Fin.val_succ, Fin.val_castSucc]
    rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega]
    refine ⟨ahead _, ahead _, lt _ (by omega), lt _ (by omega), ?_, Finset.card_pos.mp ?_⟩
    · rw [len, mul_assoc]; exact even_two_mul _
    · have := long (2 * i.val + 1 + 1) (s.v i.succ); omega
  have span : 0 < p.span := mul_pos (by norm_num) p.T_pos
  obtain ⟨T, small, firm, link⟩ := exists_design V A tr C.R.b_pos span p.width
  refine ⟨⟨s, V, A, fun _ => sub _ _, fun _ => sub _ _, T, small, firm, link⟩,
    rfl, fun i => ?_⟩
  cases i with
  | both i =>
    exact (long (2 * i.val) (s.v i.castSucc)).trans
      (Int.ofNat_le.mpr (Finset.card_le_card Finset.subset_union_left))
  | _ => exact long _ _

end Layout
end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
