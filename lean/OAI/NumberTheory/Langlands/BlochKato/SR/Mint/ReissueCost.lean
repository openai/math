module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.Reissue
public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint.Tracks.MintLimit
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.NumberTheory.Langlands.BlochKato.SR.Pool.PoolLaws

/-!
# Accounting for the changes of readings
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

structure LocalEdit (m : B.Edit) : Prop extends B.Tight f m where
  off : ∀ᵐ i ∂μ, f (lab i) = 0 → m i = 0

variable {B f} {m n : B.Edit} {g : Age G}

lemma Backed.localEdit (hm : B.Backed f m) : B.LocalEdit f m :=
  ⟨hm.tight, .of_forall hm.off⟩

lemma LocalEdit.congr (hm : B.LocalEdit f m) (eq : ∀ᵐ i ∂μ, m i = n i) :
    B.LocalEdit f n := by
  refine ⟨hm.toTight.congr eq,?_⟩
  filter_upwards [hm.off,eq] with i o e hi
  exact e.symm.trans (o hi)

namespace Keeps

variable (k : B.Keeps)
include k

lemma update_zero (w x) : B.update w 0 x = 0 := by
  unfold update
  suffices (fun i => w (lab i) * (B.P i).J ((0 : B.Edit) i) x) = 0 by
    rw [this]; exact map_zero B.bill.toLinearMap
  ext i
  simp [(k.pool i).zero_left]

lemma update_pay (hm : B.LocalEdit f m) (w x) :
    B.update w m x = B.pay f (fun i => w (lab i) * ((B.P i).J (m i) x / f (lab i))) := by
  rw [update,pay_def]
  apply B.bill.congr
  filter_upwards [hm.off] with i hi
  by_cases e : f (lab i) = 0
  · simp [hi e, (k.pool i).zero_left]
  field_simp

lemma update_limit {A : Type*} {l : Filter A} {X : A → B.Edit}
    (tr : B.Tracks f l X m) (hf : Paper M f) (hm : B.LocalEdit f m)
    (hx : ∀ i, B.LocalEdit f (X i)) {w} (wcts : Continuous w) (x) :
    Tendsto (fun i => B.update w (X i) x) l (𝓝 (B.update w m x)) := by
  simp_rw [k.update_pay hm, fun i => k.update_pay (hx i)]
  exact ((tr.J_limit k x).left_mul (hf.guard (B.pos f) wcts)).tendsto (k.meter hf)

lemma pay_r (hf : Paper M f) (hg : Paper M g) :
    B.pay f (fun i => M.r g (lab i)) = M.I f g := by
  rw [hg.test.I, k.pay_integral (hf.integrable_mul (M.continuous_r g))]

lemma charge_eq (hf : Paper M f) (hg : Paper M g) (hm : B.LocalEdit f m) (x) :
    B.charge f m x g =
      B.torque f g m 0 + M.I f g * halfDist x 0 - B.update (M.r g) m x := by
  rw [← k.pay_r hf hg, k.update_pay hm, torque, charge]
  gather_meter
  refine B.pay_congr f fun i _ => ?_
  simp only [γ, Pool.Γ, sep, Pi.zero_apply]
  ring

lemma torque_solar (hf : Paper M f) (hg : Paper M g) (x) :
    B.torque f g (B.solar f x) 0 = M.I f g * halfDist x 0 := by
  rw [← k.pay_r hf hg, torque, Gather.mul']
  refine B.pay_congr f fun i hi => ?_
  simp only [sep, halfDist, solar, Pi.zero_apply]
  rw [(k.pool i).speed (hf.point _)]
  field_simp

lemma tests_eq (hm : B.LocalEdit f m) (a b z p q) :
    B.tests f m a b z p q =
      a * (B.update (fun _ => 1) m z - B.update (fun _ => 1) m p +
        Age.H f * (pairing z p - dist z 0 ^ 2)) +
      b * (B.update Age.u m z - B.update Age.u m q +
        Age.V f * (pairing z q - dist z 0 ^ 2)) := by
  simp_rw [tests, k.update_pay hm, ← k.pay_one, ← k.pay_u]
  gather_meter
  refine B.pay_congr f fun i _ => ?_
  unfold γ Pool.Γ halfDist pairing
  rw [dist_comm p z, dist_comm q z]
  ring

variable {a b : ℝ}

lemma swing_nonneg (hf : Paper M f) (hm : B.Tight f m)
    (ha : 0 < a) (hb : 0 < b) (z) : 0 ≤ B.swing f m a b z := by
  apply k.pay_nonneg hf
  · exact ((Guarded.const a).add ((hf.guard (B.pos f) Age.continuous_u).const_mul b)).mul
      (hm.guard_η k hf z)
  filter_upwards [B.pos f] with i hi
  exact mul_nonneg (add_nonneg ha.le (mul_nonneg hb.le (Age.u_pos _).le))
    ((B.P i).η_nonneg hi.le _ _)

lemma swing_bound (hf : Paper M f) (hm : B.LocalEdit f m)
    (ha : 0 < a) (hb : 0 < b) (z y) :
    a * (B.update (fun _ => 1) m y - B.update (fun _ => 1) m z) +
    b * (B.update Age.u m y - B.update Age.u m z) -
    (a * Age.H f + b * Age.V f) * (halfDist y 0 - halfDist z 0) ≤
      B.swing f m a b z * dist z y := by
  have e :
      B.pay f (fun i => (a+b*Age.u (lab i)) * (B.γ f m z i - B.γ f m y i)) ≤
        B.swing f m a b z * dist z y := by
    have wt := (Guarded.const a).add ((hf.guard (B.pos f) Age.continuous_u).const_mul b)
    have h := hm.toTight
    rw [swing, Gather.mul']
    refine (k.meter hf).mono_diff
      (((wt.mul (h.guard_η k hf z)).mul (.const _)).sub
        (wt.mul ((h.guard_γ k z).sub (h.guard_γ k y)))) ?_
    filter_upwards [B.pos f] with i hi
    have c := (k.pool i).change hi (m i) z z y
    rw [halfDist_self, zero_add] at c
    rw [mul_assoc (a + _)]
    exact mul_le_mul_of_nonneg_left c
      (add_nonneg ha.le (mul_nonneg hb.le (Age.u_pos _).le))
  apply le_of_eq_of_le _ e
  simp_rw [k.update_pay hm, ← k.pay_one, ← k.pay_u]
  gather_meter
  refine B.pay_congr f fun i _ => ?_
  unfold γ Pool.Γ
  ring

end Keeps
end OAI.NumberTheory.Langlands.BlochKato.SR.Mint
