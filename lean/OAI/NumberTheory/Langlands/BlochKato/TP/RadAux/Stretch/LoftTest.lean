module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Stretch.Loft
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.PowerPair
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Loft at integer depths and as an intersection of integer tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Topology
namespace RadAux.Stretch

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable {A : Shape B ℕ} {D : Band → U → ℝ → ℝ} (h : A.Integral E D)
variable {I J : Band} {p q : U} {s t : ℝ} {x y : R}

include h in
theorem room_tidy [B.FiniteLength E] (hi : I.Pos) (p : U) (t : ℝ) :
    E.Tidy (room A I p t) :=
  (B.wire_tidy E hi p).of_le (room_le h hi p t) (h.compact hi p _)

theorem pos (hi : I.Pos) (p : U) (t : ℝ) : loft h hi p t⁺ = loft h hi p t := by
  rcases le_total 0 t with a|a
  · rw [posPart_of_nonneg a]
  · rw [posPart_of_nonpos a, nonpos h hi p le_rfl, nonpos h hi p a]

variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]

theorem integer (hi : I.Pos) (p : U) (k : ℕ) :
    loft h hi p k = A.level I p k := by
  have ht (n hn i) : E.Tidy ((rack h hi p k).entry n hn i) :=
    room_tidy h (hi.stretch ..) _ _
  rw [← room_nat, ← first h hi]
  refine (rack h hi p k).no_lag (B.smul_pow E) ht (fun i => ?_)
  have d : E.dime ((rack h hi p k).entry 1 one_pos 0) = D I p k := by
    rw [first, room_nat]
    simpa [Band.stretch_one] using h.dime hi p k 1 one_pos
  rw [(ht ..).size_ofReal, d]
  refine ge_of_tendsto (ENNReal.tendsto_ofReal (lim h hi p (Nat.cast_nonneg k) i)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine iInf₂_le_of_le n hn ?_
  rw [(ht ..).size_ofReal]
  exact le_of_eq (congrArg ENNReal.ofReal (h.dime hi p _ _ _))

theorem test (hi : I.Pos) :
    x ∈ loft h hi p t ↔ ∀ n hn (k : ℕ), (k : ℝ) ≤ n • t⁺ →
      x^n ∈ A.level (I.stretch n hn) (n • p) k := by
  rw [← pos h hi p t]
  constructor
  · intro hx n hn k hk
    rw [← integer h (hi.stretch ..)]
    exact lower h _ hk (pow h hi hx n hn)
  · intro f
    refine (mem h hi).mpr ⟨1,fun n hn => ?_⟩
    rw [Nat.cast_one]
    exact f n hn _ (ceil_minus (nsmul_nonneg (posPart_nonneg _) n))

theorem tidy (hi : I.Pos) (p : U) (t : ℝ) : E.Tidy (loft h hi p t) := by
  have s := B.stone E
  refine (B.wire_tidy E hi p).of_le (le_wire h hi p t) ?_
  rw [show (loft h hi p t : Set R) = ⋂ n, ⋂ hn, ⋂ k : ℕ, ⋂ (_ : (k:ℝ) ≤ n • t⁺),
      (· ^ n) ⁻¹' (A.level (I.stretch n hn) (n • p) k : Set R) from
    Set.ext fun x => (test h hi).trans (by simp)]
  refine s.iInter fun n => s.iInter fun hn => s.iInter fun k => s.iInter fun _ =>
    s.preimage s (fun m x => (B.smul_pow E m x n).symm) (h.compact (hi.stretch ..) _ _)

theorem reflect (hi : I.Pos) (hp : x ∈ B.wire I p) {n : ℕ} (hn : 0 < n)
    (hx : x^n ∈ loft h (hi.stretch n hn) (n • p) (n • t)) :
    x ∈ loft h hi p t := by
  rcases le_total t 0 with ht|ht
  · rwa [nonpos h hi p ht]
  rw [test] at hx ⊢
  intro m hm k hk
  rw [← integer h (hi.stretch ..)]
  refine of_pow h _ (B.power_in_wire hp m hm) hn ?_
  have hnk : ((n*k : ℕ) : ℝ) ≤ m • (n • t)⁺ := by
    rw [posPart_of_nonneg (nsmul_nonneg ht _), smul_comm m n, Nat.cast_mul, ← nsmul_eq_mul]
    rw [posPart_of_nonneg ht] at hk
    exact nsmul_le_nsmul_right hk n
  have eq : (I.stretch m hm).stretch n hn = (I.stretch n hn).stretch m hm := by
    ext <;> simp [mul_left_comm]
  rw [eq, smul_comm n m, nsmul_eq_mul _ (k : ℝ), ← Nat.cast_mul, room_nat, ← pow_mul, pow_mul']
  exact hx m hm _ hnk

theorem calibrated (hr : B.Radial E) (hi : I.Pos) (p : U) (t : ℝ) (n : ℕ) (hn : 0 < n) :
    E.size (loft h (hi.stretch n hn) (n • p) (n • t)) = E.size (loft h hi p t) :=
  hr.size_of_power hi hn (tidy ..).compact (tidy ..).compact (le_wire ..) (le_wire ..)
    fun hx => ⟨reflect h hi hx hn, fun hy => pow h hi hy n hn⟩

end RadAux.Stretch
end OAI.NumberTheory.Langlands.BlochKato.TP
