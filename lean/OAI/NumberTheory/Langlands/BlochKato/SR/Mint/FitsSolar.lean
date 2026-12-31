module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.ReissueGuard
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.NumberTheory.Langlands.BlochKato.SR.Pool.PoolLaws

/-!
# Solar accounting
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Mint

open Analysis.Langlands

open _root_.MeasureTheory Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}
  (B : Mint M μ lab) (f : Age G)

lemma fare_add_profile (g x) :
    B.fare (f+g) x = B.fare f x + B.fare g x := by
  unfold fare
  rw [map_add, map_add, map_add, inner_add_left]
  ring

lemma torque_paste (g m n u) (disj : ∀ z, f z = 0 ∨ g z = 0) :
    B.torque (f+g) u (B.paste f m n) 0 =
      B.torque f u m 0 + B.torque g u n 0 := by
  unfold torque
  rw [pay_add]
  refine congrArg₂ (·+·) (B.pay_congr f ?_) (B.pay_congr g ?_)
  · intro i h
    simp only [sep,paste,ite_eq_right h,Age.add_apply,(disj _).resolve_left h,add_zero]
  · intro i h
    have e := (disj _).resolve_right h
    simp only [sep,paste,↓reduceIte,Age.add_apply,e,zero_add]

variable {B f} {g : Age G} {m : B.Edit}

lemma torque_add_kernel (s : M.Sound) (hf : Paper M f) (hg : Paper M g)
    (u m n) :
    B.torque u (f+g) m n = B.torque u f m n + B.torque u g m n := by
  unfold torque
  rw [hf.test.r_add hg.test s,Gather.add]
  simp only [Pi.add_apply,add_mul]

namespace Keeps
variable (k : B.Keeps) (hf : Paper M f)
include k hf

lemma charge_limit {A : Type*} {l : Filter A} {u : A → B.X} {x}
    (t : Tendsto u l (𝓝 x)) (hm : B.Tight f m) (g) :
    Tendsto (fun j => B.charge f m (u j) g) l (𝓝 (B.charge f m x g)) := by
  obtain ⟨C,b⟩ := hm.guard_η k hf x
  have v : MeterLimit l (B.here f) (fun j => B.γ f m (u j)) (B.γ f m x) := by
    have tiny : Tendsto (fun j => halfDist (u j) x + C * dist (u j) x) l (𝓝 0) := by
      have d := t.dist tendsto_const_nhds (b := x)
      simpa [halfDist] using ((d.pow 2).div_const 2).add (d.const_mul C)
    intro ε hε
    filter_upwards [tiny.eventually (ge_mem_nhds hε)] with j small
    filter_upwards [B.pos f,b] with i hi bi
    have le := mul_le_mul_of_nonneg_right ((le_abs_self _).trans bi)
      (show 0 ≤ dist (u j) x from dist_nonneg)
    have u₁ := (k.pool i).change hi (m i) x (u j) x
    have u₂ := (k.pool i).change hi (m i) x x (u j)
    rw [halfDist_self, dist_comm] at u₂
    unfold γ
    unfold η at le
    rw [abs_le]
    constructor <;> linarith [halfDist_nonneg (u j) x]
  exact (v.left_mul (hf.guard (B.pos f) (M.continuous_r g))).tendsto (k.meter hf)

lemma torque_le_charge (hm : B.Tight f m)
    (pos : ∀ z, 0 < f z → 0 ≤ M.r g z) (x) :
    B.torque f g (B.solar f x) m ≤ B.charge f m x g := by
  rw [torque_comm]
  have w := hf.guard (B.pos f) (M.continuous_r g)
  refine (k.meter hf).mono_diff
    ((w.mul (hm.guard_γ k x)).sub (w.mul (hm.guard_sep (k.solar_backed hf x).tight))) ?_
  filter_upwards [B.pos f] with i hi
  apply mul_le_mul_of_nonneg_left _ (pos _ hi)
  unfold sep halfDist
  rw [div_right_comm, ← div_pow]
  exact (k.pool i).lower hi _ _

lemma charge_solar_zero (g z) :
    B.charge f (B.solar f z) z g = 0 := by
  unfold charge
  apply Eq.trans _ (map_zero (B.pay f))
  refine B.pay_congr f fun i hi => ?_
  unfold γ solar
  rw [(k.pool i).Γ_self ((hf.point _).lt_of_ne hi.symm), mul_zero]
  rfl

omit k hf in
lemma swing_solar_zero (a b z) :
    B.swing f (B.solar f z) a b z = 0 := by
  simp only [swing, η, Pool.η, solar, dist_self, zero_div, mul_zero]
  exact map_zero _

lemma tests_solar_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z p q) :
    B.tests f (B.solar f z) a b z p q ≤ 0 := by
  unfold tests
  apply nonpos_of_neg_nonneg
  rw [Gather.neg]
  apply k.pay_nonneg hf
  · have g := k.guard_γ (k.solar_backed hf z)
    exact (((((g p).sub (g z)).sub (.const _)).const_mul a).add
      (((hf.guard (B.pos f) Age.continuous_u).const_mul b).mul
        (((g q).sub (g z)).sub (.const _)))).neg
  filter_upwards [B.pos f] with i hi
  unfold γ solar
  rw [(k.pool i).Γ_self hi, sub_zero, sub_zero,
    halfDist_comm p z, halfDist_comm q z]
  exact neg_nonneg.mpr (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr ((k.pool i).upper hi z p)))
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hb (Age.u_pos _)).le
      (sub_nonpos.mpr ((k.pool i).upper hi z q))))

lemma solar_cap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x r)
    (fit : B.Fits f (B.solar f (HS.joint B.d a b x)) r) :
    r - B.fare f (HS.joint B.d a b x) ≤ B.d.surplus a b x / (a*b) := by
  have g := fit a b ha hb x
  dsimp only at g
  rw [k.charge_solar_zero hf, swing_solar_zero] at g
  refine (le_div_iff₀' (mul_pos ha hb)).mpr (g.trans ?_)
  simpa using k.tests_solar_nonpos hf ha hb _ _ _

end Keeps
end OAI.NumberTheory.Langlands.BlochKato.SR.Mint
