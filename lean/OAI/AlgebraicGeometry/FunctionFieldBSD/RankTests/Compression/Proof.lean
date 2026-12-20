module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Bounds
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Correct
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Program
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Decoding.Tester

/-!
# The coding obstruction
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress
open Detection PiTensorProduct
open scoped TensorProduct

variable {C R I : Type} [CommRing C] [Algebra k C] [CommRing R] [Algebra k R] {q : ℕ}
variable (D : Test C q) (v : Vault k C R I)

open Decode

variable {Λ M : Type} [DecidableEq M]
variable {n : ℕ}
variable (G : ℤ → Matrix M M R) (L : ℤ → Λ → Matrix M M k)

local notation "W" => Fin (dim D v)
local notation "Row" => Len n → M
local notation "Reg" => Pos q → Row


variable {D v G L}
variable [Fintype M] [Nonempty M] [Fintype Λ] [Fintype I] [Nonempty I]
variable [FiniteDimensional k C]
variable {δ : ℝ} {K : ℕ} {s : Pos q → ℤ}

lemma dim_lower [FiniteDimensional k R] (hn : 0 < n)
    (h : Works D δ K n s v G L) (c : Cutter D v) :
    δ * volume q I ≤ dim D v := by
  let a : Len n := ⟨0,by positivity⟩
  have gap := h.gap 1 one_ne_zero
    (by rw [abs_one]; exact one_lt_pow₀ (by norm_num) hn.ne')
    (fun i j => if j = a then s i else 0) (by simp)
  have le := low D v _ h.good gap c
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans le) (by positivity))


lemma impossible [Prices.Existence] [Fact (ringChar k).Prime] [IsAlgClosed k]
    (pos : 0 < δ)
    (scale : Large (max 0 (1 - δ / bound k D)) (1 + K * (q+1)) K (Fintype.card (Pos q)) n)
    (prime : n.Prime) (big : bound k D ≤ n) (cost : bound k D / δ ≤ (n:ℝ)^10)
    (h : Works D δ K n s v G L) : False := by
  have : Module.Finite k R := Module.Finite.of_injective v.chart.toLinearMap v.chart.injective
  have bp : 0 < (bound k D : ℝ) := by unfold bound; positivity
  have vol : 0 < volume q I := by unfold volume; positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast prime.pos
  obtain ⟨c⟩ := cutter D v
  have lower := dim_lower prime.pos h c
  have dp := (mul_pos pos vol).trans_le lower
  have : Nonempty W := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp dp)
  have size : Fintype.card W ≤ n^(1+K*(q+1)) := by
    rw [Fintype.card_fin,pow_add,pow_one,pow_mul]
    exact (dim_le D v).trans (Nat.mul_le_mul big (Nat.pow_le_pow_left h.size _))
  obtain ⟨g,hg⟩ := program (n := n) D v G L h.reads c
  apply Tester.refute (g := g) (s := s) _ (le_max_left ..) scale prime size h.light
  constructor

  · intro w hw
    rw [hg,le_div_iff₀ (by positivity)]
    have le := high D v (words G w) h.good c
      (fun i => h.correct _ (hw i))
      (fun i => sound_word v G h.good.idem h.unit _)
    let a := action D v (words G w) c
    have eq : finrank k (LinearMap.range a) + finrank k (LinearMap.ker a) =
        Fintype.card (Reg) * dim D v := by
      rw [a.finrank_range_add_finrank_ker,Module.finrank_pi_fintype]
      simp
    have ker : (finrank k (LinearMap.ker a) : ℝ) ≤
        Fintype.card (Reg) * (1/(n:ℝ)^10 * dim D v) := by
      refine (Nat.cast_le.mpr le).trans ?_
      rw [Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (defect D v h.good).trans ?_
      apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity))
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ vol.le
      field_simp at cost ⊢
      linarith
    have := congrArg (Nat.cast : ℕ → ℝ) eq
    rw [Nat.cast_add,Nat.cast_mul] at this
    change _ ≤ (finrank k (LinearMap.range a) : ℝ)
    linarith

  · intro w d ne small hw
    apply le_max_of_le_right
    rw [hg,div_le_iff₀ (by positivity)]
    refine (low D v (words G w) h.good (h.gap d ne small _ hw) c).trans ?_
    rw [← mul_assoc (1 - _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sub_mul,one_mul]
    apply sub_le_sub_left
    have upper : (dim D v : ℝ) ≤ bound k D * volume q I := by
      unfold volume; exact_mod_cast dim_le D v
    apply (mul_le_mul_of_nonneg_left upper (by positivity)).trans
    rw [← mul_assoc, div_mul_cancel₀ _ bp.ne']


end Compress

open Compress Decode Filter

instance obstruction [Prices.Existence] : Theorem where
  scale {k C} _ _ _ _ _ _ {q} D δ pos K n₀ := by
    have bp : 0 < (bound k D : ℝ) := by unfold bound; positivity
    have lt : max 0 (1 - δ / bound k D) < 1 :=
      max_lt zero_lt_one (sub_lt_self _ (by positivity))
    have cost : ∀ᶠ n : ℕ in atTop, bound k D / δ ≤ (n:ℝ)^10 :=
      ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop _)
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (((often_large (le_max_left ..) lt (1+K*(q+1)) K
        (Fintype.card (Detection.Pos q))).and cost).and (eventually_ge_atTop (bound k D)))
    obtain ⟨n,hn,p⟩ := Nat.exists_infinite_primes (max n₀ N)
    obtain ⟨hn,le⟩ := max_le_iff.mp hn
    obtain ⟨⟨scale,cost⟩,big⟩ := hN n le
    refine ⟨n,hn,?_⟩
    intro s R I _ _ _ _ v M Λ _ _ _ _ G L
    exact impossible pos scale p big cost

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
