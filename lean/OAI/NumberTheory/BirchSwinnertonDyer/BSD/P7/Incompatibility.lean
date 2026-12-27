module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Diag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Flat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DeckDistance


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P7.Energy
open P2 H SharedCat Obs _root_.CategoryTheory CategoryTheory MonoidalCategory

variable {A : Arith} (D : BitDeck A)
variable {X : A.G} {n V : ℝ} {q : ℕ}
variable {α β : Type} [FinAlphabet α] [FinAlphabet β]

include D in
open Real in
private theorem session (hx : size (⊤ : Subobject X) = 1)
    (hn : 0 < n) (hq : 2 ≤ q) (hr : Obs.Radix (α × β))
    (hv : log (Nat.card (α × β)) / (log q * n) ≤ V) :
    Nonempty (Session (Subobject X) α β q n V) := by
  have : NeZero q := ⟨by omega⟩
  have hlog : 0 < log q := log_pos (by exact_mod_cast hq)
  let c := √((log q * n)⁻¹)
  have hc : 0 ≤ c := sqrt_nonneg _
  have P (z) : c ^ 2 * z = z / (log q * n) := by
    rw [sq_sqrt (by positivity : 0 ≤ (log q * n)⁻¹)]
    ring
  have Q (k) : c ^ 2 * (k * log q) = k / n := by rw [P]; field_simp
  have Q1 : c ^ 2 * log q = 1 / n := by simpa using Q 1
  have rt (z) : √(c ^ 2 * z) = c * √z := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hc]
  have var_le (o : Obs (α × β)) : c ^ 2 * o.entropy ≤ V := by
    rw [P]; exact (div_le_div_of_nonneg_right o.entropy_le (by positivity)).trans hv
  have hy := D.len_obj (α × β)
  let perm (e : Equiv.Perm (α × β)) := A.η.mapIso (D.move e.symm)
  refine ⟨{
    toPlane := tensorPlane hx hy
    mosaic := tensorMosaic hx hy
    q_min := hq
    n_pos := hn
    digit := fun o => (D.read o).scale c
    variance := fun o => c ^ 2 * o.entropy
    var_pos := fun o => mul_nonneg (sq_nonneg _) o.entropy_nonneg
    var_le := var_le
    var_digits := fun h => by rw [h.entropy, Q]
    law := fun o => by
      rw [Score.law_scale _ hc, D.read_law]
      exact Gaussian.scale _
    flat := fun e => (flat D hc Q1 e).choose
    flat_part := fun e => (flat D hc Q1 e).choose_spec
    permY := fun e => Subobject.pushOrderIso (perm e).hom
    permZ := fun e => Subobject.pushOrderIso (X ◁ (perm e).hom)
    perm_level := ?_
    perm_size := fun e z => size_push_of_mono (X ◁ (perm e).hom) z
    perm_block := fun e => perm_block hx hy (perm e)
    mutual_list := ?_
    list_pair := ?_
  }⟩
  · intro o p d h
    rw [Score.inner_scale _ _ hc, Score.inner_comm, Score.inner_scale _ _ hc, Score.inner_comm,
      ← mul_assoc, ← sq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (D.pairing_list hr h) (sq_nonneg c)).trans
    have hp : c ^ 2 * p.entropy ≤ V + charge q n d :=
      (var_le p).trans (le_add_of_nonneg_right (charge_nonneg hn))
    calc
      _ = charge q n d + √(charge q n d) * √(c ^ 2 * p.entropy) := by
        rw [charge, ← P, rt, rt]; ring
      _ ≤ _ := by unfold loss; gcongr
  · intro o p d h k
    rw [Score.d₂_scale (D.read_l2 _) (D.read_l2 _) hc, charge, ← P, rt, mul_left_comm 2 c]
    exact mul_le_mul_of_nonneg_left (D.mutual_list hr h k) hc
  · intro e o a
    change (Score.slideIso (D.move e.symm) ((D.read o).scale c)).level a = _
    rw [Score.slideIso_scale, D.move_read, Equiv.symm_symm]

private noncomputable def width (p : Plan) :=
  ((p.r : ℝ) + 2 * p.u + 1) * (p.σ + deg p.E * p.K)

private theorem width_nonneg (p : Plan) : 0 ≤ width p := by
  have hk : 0 ≤ p.K := by linarith [p.K_ge]
  have hs := p.σ_pos
  unfold width
  positivity

include D in
private theorem stage (hx : size (⊤ : Subobject X) = 1) (p : Plan) (m : ℕ) :
    Nonempty (Stage (Subobject X) p m (width p)) := by
  have := FinAlphabet.of (p.Active m)
  have := FinAlphabet.of (p.W (p.s m))
  refine session D hx (p.score_pos m) p.one_lt_q
    (Obs.Radix.of_prime_pow p.q_primePow (p.card_strings m)) ?_
  rw [p.card_strings, Nat.cast_pow, Real.log_pow, Nat.cast_add,
    div_le_iff₀ (mul_pos p.log_pos (p.score_pos m)), mul_comm (Real.log _), ← mul_assoc,
    mul_le_mul_iff_left₀ p.log_pos]
  unfold Plan.T width
  push_cast
  rw [mul_assoc (_ + 1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.M_bound m) (by positivity))
  rw [add_mul, add_mul, one_mul]
  gcongr
  · exact p.b_le_M m
  · exact p.s_le_M m

end BSD.P7.Energy

public section
namespace BSD.P7

open _root_.CategoryTheory CategoryTheory SharedCat Filter Plan

universe u

/-- At sufficiently large scales, one cannot realize compatible incidence diagrams for
both graphs in a category with a bit deck as specified. -/
theorem incompatibility (p : Plan) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {Y Z Z' : Type} [Fintype Y] [Fintype Z] [Fintype Z']
        {s : Source p n Y}
        {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
        {g' : Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)}
        (_ : Near s g) (_ : Far s g')
        {A : P2.H.Arith.{u}} (_ : Nonempty (P2.H.BitDeck A)) {V : A.G}
        (D : Diagram g (Subobject V)) (D' : Diagram g' (Subobject V)),
        ¬ D.S ≤ D'.S := by
  filter_upwards [Energy.exclusion.{u} p (Energy.width_nonneg p)] with n gap
  rintro Y Z Z' _ _ _ s g g' G G' A ⟨deck⟩ V D D'
  obtain ⟨R⟩ := Energy.stage deck D.size_top p n
  exact gap G G' D D' R

end BSD.P7

end
end OAI.NumberTheory.BirchSwinnertonDyer
