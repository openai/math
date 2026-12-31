module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Glue
public import Mathlib.Data.Prod.Lex

/-!
# Fan of real chains around integer epochs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] {S : Space}

namespace FanOrder

/-- Lexicographic order obtained by replacing the origin with ℤ. -/
abbrev Index := {p : ℝ ×ₗ ℤ // (ofLex p).1 ≠ 0 → (ofLex p).2 = 0}

def chain (k : ℤ) : ℝ ↪o Index :=
  OrderEmbedding.ofStrictMono
    (fun x => ⟨toLex (x, if x = 0 then k else 0), fun h => ite_eq_right h⟩)
    (fun _ _ h => Prod.Lex.left _ _ h)

def center : ℤ ↪o Index :=
  OrderEmbedding.ofStrictMono
    (fun k => ⟨toLex (0, k), fun h => (h rfl).elim⟩)
    (fun _ _ h => Prod.Lex.right _ h)

theorem cover (i : Index) : ∃ k x, chain k x = i := by
  obtain ⟨⟨x, k⟩, hx⟩ := i
  refine ⟨k, x, Subtype.ext ?_⟩
  change toLex (x, if x = 0 then k else 0) = toLex (x, k)
  split
  · rfl
  · rename_i h
    rw [show k = 0 from hx h]

instance : Nonempty Index := ⟨center 0⟩

instance : NoMinOrder Index where
  exists_lt i := by
    obtain ⟨k, x, rfl⟩ := cover i
    obtain ⟨_, hy⟩ := exists_lt x
    exact ⟨_, (chain k).strictMono hy⟩

instance : NoMaxOrder Index where
  exists_gt i := by
    obtain ⟨k, x, rfl⟩ := cover i
    obtain ⟨_, hy⟩ := exists_gt x
    exact ⟨_, (chain k).strictMono hy⟩

theorem glow [Stabilization] [WeakEnergy]
    (T : Forum G Index S) (hw : T.Weak) (hi : T.Indisc) : T.Glows := by
  apply Forum.glow_of_cover hi (chain 0 1)
  intro i
  obtain ⟨k, x, rfl⟩ := cover i
  have w := T.reindex_weak (chain k) hw
  have d : (T.reindex (chain k)).Indisc := T.reindex_indisc (chain k) hi
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, chain k, 1, x, ?_, rfl,
    WeakEnergy.strong _ w d, WeakEnergy.certify _ w d⟩
  apply Subtype.ext
  change toLex ((1 : ℝ), if (1 : ℝ) = 0 then k else 0) = toLex (1, if (1 : ℝ) = 0 then 0 else 0)
  simp

def put (n : ℕ) (i : Index) : ℤ :=
  ⌊(n : ℝ) * (ofLex i.val).1⌋ + (ofLex i.val).2

theorem put_center (n) : put n ∘ center = id := by
  funext k
  change ⌊(n : ℝ) * 0⌋ + k = k
  simp

private theorem eventual {x y : ℝ} (e : x < y) (a b : ℤ) :
    ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) * x⌋ + a < ⌊(n : ℝ) * y⌋ + b := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (((a : ℝ) - b + 1) / (y - x)))] with n hn
  have := (div_le_iff₀ (sub_pos.mpr e)).mp hn
  rify
  linarith [Int.floor_le ((n : ℝ) * x), Int.lt_floor_add_one ((n : ℝ) * y)]

theorem put_lt {i j : Index} (h : i < j) : ∀ᶠ n in atTop, put n i < put n j := by
  obtain ⟨⟨x, a⟩, _⟩ := i
  obtain ⟨⟨y, b⟩, _⟩ := j
  change toLex (x, a) < toLex (y, b) at h
  change ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) * x⌋ + a < ⌊(n : ℝ) * y⌋ + b
  cases h with
  | left _ _ h => exact eventual h ..
  | right _ h => exact Eventually.of_forall fun _ => by gcongr

variable {i j : ι}

omit [Nonempty ι] in
private theorem pairLT (e : i < j) :
    ∃ (σ : ℤ ↪o ι) (a b : ℤ), σ a = i ∧ σ b = j := by
  obtain ⟨f, hf, f0⟩ := Nat.exists_strictMono' j
  obtain ⟨g, hg, g0⟩ := Nat.exists_strictAnti' i
  let h (k : ℤ) : ι := Int.casesOn k f g
  have hh : StrictMono h := by
    apply strictMono_int_of_lt_succ
    rintro (n | _ | n)
    · exact hf n.lt_succ_self
    · exact g0.trans_lt (e.trans_eq f0.symm)
    · exact hg n.lt_succ_self
  exact ⟨OrderEmbedding.ofStrictMono h hh, Int.negSucc 0, 0, g0, f0⟩

omit [Nonempty ι] in
theorem pair (i j : ι) : ∃ (σ : ℤ ↪o ι) (a b : ℤ), σ a = i ∧ σ b = j := by
  rcases lt_trichotomy i j with e | rfl | e
  · exact pairLT e
  · obtain ⟨_, hx⟩ := exists_gt i
    obtain ⟨σ, a, _, ea, _⟩ := pairLT hx
    exact ⟨σ, a, a, ea, ea⟩
  · obtain ⟨σ, a, b, ea, eb⟩ := pairLT e
    exact ⟨σ, b, a, eb, ea⟩

end FanOrder
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
