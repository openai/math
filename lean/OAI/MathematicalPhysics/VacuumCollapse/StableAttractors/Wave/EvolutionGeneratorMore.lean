module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.MultBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Gen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsMult -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Further generator estimates

Commutation with Fourier multipliers gains one derivative (A4, hence commutator
with the generator has the *same* order as the multiplier). This is available
at all levels for para (of particular use for energy estimates at any level
by conjugating down to level 1). For raw we give one useful choice of levels:
from top coefficient regularity to energy level.

We also record a smallness condition for the para-raw difference, and some
linear identities for accelerations.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

section
namespace LinearEq
open Torus

variable (ι : Type) [Fintype ι]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Y.op_mult {v : D 3} {q R s t : ℝ} (hv : MultBd q v R)
    (h : t + q ≤ s) : (Y ι).Op s (Y ι) t (State.map (v * ·)) R := /-impl-/
  Y.op_map (hv.op h) (hv.op (by linarith))

-- begin internal

open Gen

private theorem via_terms {a : LinearEq ι} {m : Mode} {r d M s t q R K : ℝ} {v : D 3}
    (ha : Bd d (slice a r) M) (hv : MultBd q v R)
    (ht : t + q ≤ s) (hs : m = .raw → 0 ≤ d + (s-2) ∧ 0 ≤ d + (t-2))
    (hc : ∀ {f u P}, (tor 3).Bd d f M → (tor 3).Bd (s-2) u P →
      (tor 3).Bd (t-1) (v * m.mul f u - m.mul f (v * u)) (K * P)) :
    let J : State ι → State ι := State.map (v * ·)
    let G := a.gen m r
    (Y ι).Op s (Y ι) t (fun y => J (G y) - G (J y)) (factor ι * K) := by
  intro J G
  have ho : (Y ι).Op s (Y ι) t J R := Y.op_mult ι hv ht
  have hg : Hom s G := hom_gen ha.has (fun e => (hs e).1)
  have hg' : Hom t G := hom_gen ha.has (fun e => (hs e).2)
  have h₁ : Hom s (fun y => J (G y)) := by
    constructor
    · intro x y hx hy
      rw [hg.add hx hy]
      exact Prod.ext (funext fun _ => mul_add ..) (funext fun _ => mul_add ..)
    · intro c x hx
      rw [hg.smul c x hx]
      exact Prod.ext (funext fun i => mul_smul_comm c v ((G x).1 i))
        (funext fun i => mul_smul_comm c v ((G x).2 i))
  have h₂ : Hom s (fun y => G (J y)) := by
    constructor
    · intro x y hx hy
      rw [ho.add hx hy, hg'.add (ho.has hx) (ho.has hy)]
    · intro c x hx
      rw [ho.smul c hx, hg'.smul c _ (ho.has hx)]
  refine (h₁.sub h₂).op ?_
  intro y P hy
  rw [mul_assoc]
  refine vel (sub_self _) (via ha hy ?_ (fun hf hu => hc hf hu))
  intro i
  change v * m.acc _ _ _ - m.acc _ (y.map (v * ·)) i = _
  rw [acc_sum, acc_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [diff_map _ (fun _ _ => dp_mul' ..)]

-- end internal

/-- Fourier multiplier commutator for para. Order q. -/
theorem op_comm_gen_para (q s : ℝ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {t M}, Torus.Bd 5 (slice a t) M →
      ∀ {v : D 3} {R}, MultBd q v R → ∀ c b,
      let J : State ι → State ι := State.map (v * ·)
      let G := a.gen (.para c b) t
      (Y ι).Op s (Y ι) (s-q) (fun y => J (G y) - G (J y))
        (C * (Mode.para c b).cost n ^ n * M * R) := /-impl-/ by
  obtain ⟨n, C, hC, h⟩ := bd_comm_para 3 q (s-2) (s-q-1) 5 (by linarith) (by norm_num)
  refine ⟨n, factor ι * C, mul_pos (factor_pos ι) hC, ?_⟩
  intro a t M ha v R hv c b _ _
  rw [mul_right_comm _ M R, mul_assoc (factor ι), mul_assoc (factor ι), mul_assoc (factor ι)]
  exact via_terms ι ha hv (by linarith) (by simp) (fun hf hu => h c b hv hf hu)

theorem op_comm_gen_raw (q : ℝ) (hq : 5 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {t M}, Torus.Bd q (slice a t) M →
      ∀ {v : D 3} {R}, MultBd q v R →
      let J : State ι → State ι := State.map (v * ·)
      let G := a.gen .raw t
      (Y ι).Op (q+1) (Y ι) 1 (fun y => J (G y) - G (J y)) (C * M * R) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := bd_comm_mulD 3 q (q+1-2) (1-1) q
    (by linarith) (by norm_num; linarith) (by linarith) (by simp) (by linarith) (by linarith)
  refine ⟨factor ι * C, mul_pos (factor_pos ι) hC, ?_⟩
  intro a t M ha v R hv _ _
  rw [mul_right_comm _ M R, mul_assoc (factor ι), mul_assoc (factor ι)]
  exact via_terms ι ha hv (by linarith) (fun _ => by constructor <;> linarith)
    (fun hf hu => h hv hf hu)

/-- Increasing coarse cutoff: comparison Y⁰ to Y¹. -/
theorem op_rem_small :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {t M}, Torus.Bd 5 (slice a t) M →
      ∀ c b, (Y ι).Op 0 (Y ι) 1
        (fun y => a.gen .raw t y - a.gen (.para c b) t y)
        (C * c.cost n ^ n * ((2 : ℝ) ^ b) ^ (-0.25 : ℝ) * M) := /-impl-/ by
  obtain ⟨n, C, hC, h⟩ := op_para_sub_mulD 3 3 (0-2) (1-1) 0.25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K, hK, k⟩ := cBdD_of_bd 3 3 (s := 5) (by norm_num)
  refine ⟨n, factor ι * (C*K), mul_pos (factor_pos ι) (mul_pos hC hK), ?_⟩
  intro a t M ha c b
  refine ((hom_gen ha.has (by norm_num)).sub (hom_gen ha.has (by norm_num))).op ?_
  intro y R hy
  apply vel (sub_self _)
  simp only [mul_assoc (factor ι)]
  refine via (g := fun u v => mulD u v - para c b u v) ha hy
    (acc_diff_sum .raw (.para c b) (slice a t) y) ?_
  intro u v hu hv
  have bd := ((h c b (k hu)).bd hv).neg
  rw [neg_sub] at bd
  exact bd.mono (le_of_eq (by ring))

end LinearEq
end

namespace Mode
open Torus

variable {ι : Type} [Fintype ι]

theorem zero_acc (m : Mode) (x : State ι) : m.acc 0 x = 0 := /-impl-/ by
  simpa only [zero_smul, Complex.ofReal_zero] using Gen.smul_acc 0 m 0 x

theorem acc_zero (m : Mode) (a : X 3 → Coeff ι) : m.acc a 0 = 0 := /-impl-/ by
  simpa only [zero_smul] using Gen.acc_smul 0 m a 0

theorem sub_acc {a b : X 3 → Coeff ι}
    {d s : ℝ} {x : State ι} {m : Mode}
    (ha : Has d a) (hb : Has d b) (hx : (Y ι).Has s x)
    (h : m = .raw → 0 ≤ d + (s-2)) :
    m.acc (a-b) x = m.acc a x - m.acc b x := /-impl-/
  Gen.sub_acc ha hb hx h

end Mode

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
