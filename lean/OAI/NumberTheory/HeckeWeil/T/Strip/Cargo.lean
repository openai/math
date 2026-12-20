module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Teleport

/-!
# Strip carrier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K}
variable {r L J : ℝ} {s : Finset Plane} {k : ℕ}

/-- Cardinality (also written simply as the type name in the overview). -/
def μ (N : Type) := (Nat.card N : ℝ)

lemma μ_nn (N : Type) : 0 ≤ μ N := Nat.cast_nonneg _

lemma μ_pos (N : Type) [Finite N] [Nonempty N] : 0 < μ N :=
  Nat.cast_pos.mpr Nat.card_pos

/-- L-shaped union, as a disjoint sum of rectangles. -/
abbrev Rows (I O B D : Type) := ((I ⊕ O) × B) ⊕ (I × D)

/-- Generator pair and column-set chart on second. -/
structure Cargo (K I O B D N : Type) [Field K] [Fintype N] [DecidableEq N] where
  g : Gen K (I ⊕ O)
  h : Square K N
  chart : B ⊕ D ≃ N

variable {N : Type} [Fintype N] [DecidableEq N]

variable {I O B D : Type}

namespace Cargo

local notation "M" => (I ⊕ O)
local notation "R" => Rows I O B D

variable (t : Cargo K I O B D N)

/-- Required conditions. -/
structure Loaded (s : Finset Plane) (k : ℕ) : Prop where
  full : t.g.Full
  ig : t.g.In s
  ih : t.h.gen.In s
  tile : t.h.gen.Tiled k

/-- B inclusion. -/
def blue : B → N := t.chart ∘ Sum.inl

/-- D inclusion. -/
def dark : D → N := t.chart ∘ Sum.inr

/-- Blue bit. -/
def bit : N → Bool := Sum.isLeft ∘ t.chart.symm

lemma blue_inj : Function.Injective t.blue := t.chart.injective.comp Sum.inl_injective

lemma dark_inj : Function.Injective t.dark := t.chart.injective.comp Sum.inr_injective

@[simp] lemma bit_blue (b) : t.bit (t.blue b) = true := by simp [bit, blue]

@[simp] lemma bit_dark (d) : t.bit (t.dark d) = false := by simp [bit, dark]

lemma dark_bit (x) (hx : t.bit x = false) : ∃ d, t.dark d = x := by
  obtain ⟨b | d, rfl⟩ := t.chart.surjective x
  · simp [bit] at hx
  exact ⟨d, rfl⟩

/-- Joint row selection. -/
def row : R → M × N
  | .inl (i, b) => (i, t.blue b)
  | .inr (j, d) => (.inl j, t.dark d)

lemma row_inj : Function.Injective t.row := by
  rintro (_ | _) (_ | _) <;> simp [row, blue, dark, Prod.ext_iff]

lemma row_bit (j) : t.bit (t.row j).2 = j.isLeft := by
  cases j <;> simp [row]

/-- Strip generator. -/
def cargo := (t.g.prod t.h.gen).rows t.row

/-- First-generator strip. -/
def short : Gen K I := t.g.rows Sum.inl

/-- Dark part of dual. -/
def tail := t.h.dual.gen.rows t.dark

lemma tail_full : t.tail.Full := t.h.dual.full.rows t.dark_inj

variable {t}

lemma Loaded.cargo [Finite I] [Finite O] (w : t.Loaded s k) : t.cargo.Full :=
  (w.full.prod t.h.full).rows t.row_inj

lemma Loaded.short (w : t.Loaded s k) : t.short.Full :=
  w.full.rows Sum.inl_injective

lemma add_m [Finite I] [Finite O] : μ I + μ O = μ M := by simp [μ, Nat.card_sum]

variable (t)
include t

lemma add_n [Finite B] [Finite D] : μ B + μ D = μ N := by
  rw [μ, μ, μ, ← Nat.card_congr t.chart, Nat.card_sum, Nat.cast_add]

lemma add_mass [Finite I] [Finite O] [Finite B] [Finite D] : μ R + μ O * μ D = μ M * μ N := by
  rw [← t.add_n]
  simp [μ, Rows, Nat.card_sum, Nat.card_prod]
  ring

/-- Input parcel. -/
abbrev Z := Parcel R t.g

/-- Total input. -/
abbrev Y := t.Z × Option N

/-- Output. -/
abbrev X := N × t.Y

/-- Base view at negative shore and cloud. -/
def base (r : ℝ) (s : Finset Plane) (J : ℝ) : View Site t.Y :=
  (mail r s J R t.g).prod (t.h.pouch r s)

lemma base_sup : (t.base r s J).supp ⊆ market r s (hub (-J)) :=
  (View.supp_prod ..).trans (Set.union_subset mail_sup
    (fun _ h => Finset.mem_insert_of_mem (box_sup (g := t.h.gen) h)))

/-- Score on input. -/
def fee (α : ℝ) : t.Y → ℝ := pairScore (stamp R t.g α) t.h.face

/-- Updated score on output columns. -/
def offset (C : Tariff K) (α : ℝ) : t.Y → ℝ :=
  pairScore (stamp R t.g α) (t.h.back C)

/-- Cargo active plus singleton. -/
def input : t.Y → K
  | (some (j, x), some y) => t.g.T (t.row j).1 x * t.h.mat (t.row j).2 y
  | (none, none) => 1
  | _ => 0

/-- Blue/dark wire or dual. -/
def output : Matrix N t.Y K :=
  Matrix.of fun i p => match p with
    | (some (j, x), none) => if i = (t.row j).2 then t.g.T (t.row j).1 x else 0
    | (none, some y) => t.h.dual.mat i y
    | _ => 0

lemma conversion : t.h.dual.mat * Square.send t.input = t.output := by
  have eq (i) (j : R) (x) : ∑ a, t.h.dual.mat i a *
        (t.g.T (t.row j).1 x * t.h.mat (t.row j).2 a) =
      if i = (t.row j).2 then t.g.T (t.row j).1 x else 0 := by
    simp_rw [mul_left_comm _ (t.g.T _ _), ← Finset.mul_sum, t.h.pair]
    split <;> simp
  ext i ⟨_ | ⟨j, x⟩, _ | y⟩ <;> simp [Square.send, input, output, Matrix.mul_apply, eq]

/-- Whole output view. -/
def fleet (r : ℝ) (s : Finset Plane) (L J : ℝ) : View Site t.X :=
  (View.atom (hub L) N).prod (t.base r s J)

lemma fleet_sup : (t.fleet r s L J).supp ⊆ sea r s L J :=
  (View.supp_prod ..).trans (Set.union_subset
    ((View.supp_atom ..).trans (Set.singleton_subset_iff.mpr Strip.left))
    (fun _ h => Finset.mem_insert_of_mem (t.base_sup h)))

/-- Whole output score. -/
def tax (C : Tariff K) (α : ℝ) : t.X → ℝ :=
  pairScore 0 (t.offset C α)

namespace Loaded
variable {t} (w : t.Loaded s k)
include w

lemma fleet_sep : (t.fleet r s L J).Separates :=
  (View.separates_atom ..).prod ((mail_sep w.ig).prod (box_sep w.ih))

lemma fee_sc (α : ℝ) : (t.base r s J).Score (t.fee α) :=
  (mail_score w.ig α).prod (t.h.face_sc w.ih)

lemma offset_sc (α : ℝ) : (t.base r s J).Score (t.offset C α) :=
  (mail_score w.ig α).prod (t.h.back_sc w.ih)

lemma tax_sc (α : ℝ) : (t.fleet r s L J).Score (t.tax C α) :=
  View.Score.prod (.const _) (w.offset_sc α)

end Loaded
end Cargo
end Strip

end OAI.NumberTheory.HeckeWeil.T
