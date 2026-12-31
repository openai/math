module

public import OAI.Combinatorics.Langlands.StairAux.Atoms
public import OAI.ArithmeticGeometry.Langlands.WordFrame
public import OAI.ArithmeticGeometry.Langlands.Word.Red
import OAI.NumberTheory.Langlands.Stripe.StripeGroup
import OAI.ArithmeticGeometry.Langlands.ApproxBasis.FrameSolve

/-!
# Constructing a chain plan from a frame with possible jitters
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.StairAux

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands NumberTheory.Langlands

open Stripe Word

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
local notation "p" => (resChar K : ℕ)
variable {ι κ : Type} {n k : ℕ}
local notation "G" => κ → ι → Word K n

private def endo (k : ℕ) : (G) →+ (G) where
  toFun x := (p : Word K n)^k • x
  map_zero' := smul_zero _
  map_add' _ _ := smul_add ..

variable [Finite κ] [Fintype ι]

private theorem index_le (X : AddSubgroup (G)) (hX : (endo k).range ≤ X) :
    X.index ≤ Nat.card (κ → ι → Word K k) := by
  let F (y : κ → ι → Word K k) (b : κ) (i : ι) := mk n (out (y b i))
  refine Nat.card_le_card_of_surjective (fun y ↦ ((F y : G) : (G) ⧸ X)) ?_
  rintro ⟨x⟩
  let y b i := mk k (out (x b i))
  refine ⟨y, QuotientAddGroup.eq_iff_sub_mem.mpr (hX ?_)⟩
  have dvd (b : κ) (i : ι) : (p : integers K)^k ∣ out (y b i) - out (x b i) :=
    mk_eq_iff_dvd.mp (mk_out _)
  choose z hz using dvd
  refine ⟨fun b i ↦ mk n (z b i), ?_⟩
  ext b i
  have e := congrArg (mk n) (hz b i)
  rw [map_sub, mk_out, map_mul, map_pow, map_natCast] at e
  exact e.symm

private theorem index_pos {H : Type} [AddGroup H] [Finite H] (X : AddSubgroup H) :
    0 < X.index := Nat.card_pos

private theorem ker_card {H : Type} [AddCommGroup H] [Finite H] (g : H →+ H) :
    Nat.card g.ker = g.range.index := by
  apply mul_right_cancel₀ (index_pos g.ker).ne'
  rw [AddSubgroup.card_mul_index, AddSubgroup.index_ker, mul_comm, AddSubgroup.card_mul_index]

variable {f : ι → ι → K}

private theorem row_bound (hf : ApproxBasis f k) (X : AddSubgroup (G))
    (h : ∀ i, X ≤ rowKer κ (redVec n (f i))) :
    Nat.card X ≤ Nat.card (κ → ι → Word K k) := by
  have incl : X ≤ (endo k).ker := by
    intro v hv
    change (p : Word K n)^k • v = 0
    funext b
    apply ext_dot
    intro r
    obtain ⟨c, hc⟩ := hf.expand_word r
    rw [Pi.smul_apply, dotProduct_smul, ← smul_dotProduct, hc, sum_dotProduct,
      Pi.zero_apply, dotProduct_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_dotProduct, h i hv b, smul_zero]
  refine (Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective incl)).trans ?_
  rw [ker_card]
  exact index_le _ le_rfl

private theorem col_bound (hf : ApproxBasis f k) (X : AddSubgroup (G))
    (h : ∀ i, colSpan κ (redVec n (f i)) ≤ X) :
    X.index ≤ Nat.card (κ → ι → Word K k) := by
  apply index_le
  rintro _ ⟨v, rfl⟩
  choose c hc using fun b ↦ hf.expand_word (v b)
  have eq : endo k v = ∑ i, fun b ↦ c b i • redVec n (f i) :=
    funext fun b ↦ by rw [Finset.sum_apply]; exact hc b
  rw [eq]
  exact sum_mem fun i _ ↦ h i (fun b ↦ ⟨_, rfl⟩)

def group (κ : Type) : StairSide → (ι → Word K n) → AddSubgroup (κ → ι → Word K n)
  | .line => rowKer κ
  | .col => colSpan κ

def candidates (n k : ℕ) (f : ι → ι → K) (i : ι) : Set (ι → Word K n) :=
  redVec n '' {r | dist r (f i) ≤ ((p : ℝ) ^ (k + 1))⁻¹}

private theorem mass_eq (X : AddSubgroup (G)) :
    Real.log (Nat.card (G)) = Real.log (Nat.card X) + Real.log X.index := by
  rw [← X.card_mul_index, Nat.cast_mul, Real.log_mul]
  · exact_mod_cast Nat.card_pos.ne'
  · exact_mod_cast (index_pos X).ne'

private theorem log_le {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    Real.log a ≤ Real.log b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

variable [Nonempty ι]

set_option backward.isDefEq.respectTransparency.types false in
private theorem find_chain (hf : ApproxBasis f k) (dir : StairSide) :
    ∃ (X : ℕ → AddSubgroup (G)) (who : ℕ → ι), Ordered dir X (n * Fintype.card ι) ∧
      Real.log (Nat.card (G)) - mass dir (X (n * Fintype.card ι)) ≤
        Real.log (Nat.card (κ → ι → Word K k)) ∧
      ∀ j < n * Fintype.card ι, ∀ y ∈ candidates n k f (who j),
        Gain dir (X j) (X (j+1)) (group κ dir y) := by
  let r i := redVec n (f i)
  have jitter : ∀ i, ∀ y ∈ candidates n k f i, ∃ c : ι → Word K n,
      r i = y + ∑ j, c j • (p : Word K n) • r j := by
    rintro i _ ⟨y, hy, rfl⟩
    exact hf.expand_jitter n i y hy
  cases dir with
  | line =>
    obtain ⟨X, who, h1, h2, h3, gains, final⟩ :=
      chain (L := (AddSubgroup (G))ᵒᵈ) n (p : Word K n) pow_eq_zero
        (rowKer κ) (rowKer_zero κ) (fun a x ↦ rowKer_le_smul κ x a)
        (rowKer_inf_le_add κ) r _ jitter
    refine ⟨X, who, ⟨h1, h2, h3⟩, ?_, gains⟩
    rw [mass, mass_eq (X (n * Fintype.card ι)), add_sub_cancel_right]
    exact log_le Nat.card_pos (row_bound hf _ final)
  | col =>
    obtain ⟨X, who, h1, h2, h3, gains, final⟩ :=
      chain n (p : Word K n) pow_eq_zero
        (colSpan κ) (colSpan_zero κ) (fun a x ↦ colSpan_smul_le κ x a)
        (colSpan_add_le κ) r _ jitter
    refine ⟨X, who, ⟨h1, h2, h3⟩, ?_, gains⟩
    rw [mass, mass_eq (X (n * Fintype.card ι)), add_sub_cancel_left]
    exact log_le (index_pos _) (col_bound hf _ final)

theorem plan_word (κ : Type) [Finite κ] (n : ℕ) (hf : ApproxBasis f k) (dir : StairSide) :
    Nonempty (Plan dir (fun i ↦ group κ dir '' candidates n k f i) (n * Fintype.card ι)
      (Nat.card κ * Nat.card ι * Real.log (Nat.card (Word K k)))) := by
  obtain ⟨X, who, h1, h2, gains⟩ := find_chain (κ := κ) (n := n) hf dir
  refine ⟨⟨X, who, h1, ?_, ?_, Real.log (Nat.card (κ → Word K n)), ?_, ?_, ?_⟩⟩
  · refine h2.trans_eq ?_
    simp only [Nat.card_fun, Nat.cast_pow, Real.log_pow, mul_assoc]
  · rintro j hj _ ⟨y, hy, rfl⟩
    exact gains j hj y hy
  · rw [← Nat.card_eq_fintype_card]
    simp only [Nat.card_fun, Nat.cast_pow, Real.log_pow, mul_left_comm]
  · rintro i _ ⟨y, -, rfl⟩
    cases dir with
    | line => exact log_le (index_pos _) (index_rowKer_le ..)
    | col => exact log_le Nat.card_pos (card_colSpan_le ..)
  · intro i
    apply Set.Nonempty.image
    apply Set.Nonempty.image
    exact ⟨f i, by simp⟩

end OAI.Combinatorics.Langlands.StairAux
