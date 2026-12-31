module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Quadratic cost on pairs of edits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Mint

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]
  {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}
  (B : Mint M μ lab) (f : Age G)

/-- Normalized half-distance. -/
def sep (m n : B.Edit) (i) := halfDist (m i) (n i) / f (lab i) ^ 2

/-- Cost measured against another kernel. -/
def torque (g : Age G) (m n : B.Edit) :=
  B.pay f (fun i => M.r g (lab i) * B.sep f m n i)

lemma torque_zero (m : B.Edit) :
    B.torque f f m 0 = B.deduction f m := rfl

lemma torque_comm (g m n) :
    B.torque f g m n = B.torque f g n m := by simp [torque, sep, halfDist, dist_comm]

lemma torque_self (g m) : B.torque f g m m = 0 := by
  simp only [torque, sep, halfDist, dist_self, zero_pow (by decide : 2 ≠ 0),
    zero_div, mul_zero]
  exact map_zero _

lemma save_eq (m n) :
    B.save f m n =
      (B.deduction f m + B.deduction f n) / 2 - B.torque f f m n / 4 -
      B.deduction f (B.mid m n) := by
  unfold save deduction torque
  gather_meter
  refine B.pay_congr f fun i _ => ?_
  unfold Pool.defect sep mid
  ring

lemma pay_ae {X Y} (h : ∀ᵐ i ∂μ, f (lab i) ≠ 0 → X i = Y i) :
    B.pay f X = B.pay f Y := by
  rw [pay_def,pay_def]
  apply B.bill.congr
  filter_upwards [h] with i hi
  by_cases e : f (lab i) = 0
  · rw [e,zero_mul,zero_mul]
  rw [hi e]

lemma torque_ae {m n m' n' : B.Edit} (hm : ∀ᵐ i ∂μ, m i = m' i)
    (hn : ∀ᵐ i ∂μ, n i = n' i) (g) :
    B.torque f g m n = B.torque f g m' n' := by
  apply B.pay_ae f
  filter_upwards [hm, hn] with i h₁ h₂ _
  simp only [sep,h₁,h₂]

/-- Bounded here after dividing by profile. -/
structure Tight (m : B.Edit) : Prop where
  norm : Guarded (B.here f) (fun i => dist (m i) 0 / f (lab i))

variable {B f} {m n : B.Edit}

lemma Backed.tight (hm : B.Backed f m) : B.Tight f m := ⟨hm.norm⟩

lemma tight_zero : B.Tight f 0 :=
  Backed.tight ⟨0,by simp⟩

lemma Tight.guard_dist (hm : B.Tight f m) (hn : B.Tight f n) :
    Guarded (B.here f) (fun i => dist (m i) (n i) / f (lab i)) := by
  apply (hm.norm.add hn.norm).mono'
  filter_upwards [B.pos f] with i hi
  rw [abs_of_nonneg (div_nonneg dist_nonneg hi.le), ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle_right ..) hi.le

lemma Tight.guard_sep (hm : B.Tight f m) (hn : B.Tight f n) :
    Guarded (B.here f) (B.sep f m n) := by
  unfold sep halfDist
  simpa only [div_pow,div_right_comm _ _ (2:ℝ)] using (hm.guard_dist hn).sq.div_const 2

lemma Tight.congr (hm : B.Tight f m) (e : ∀ᵐ i ∂μ, m i = n i) :
    B.Tight f n :=
  ⟨hm.norm.congr ((B.here_iff f).mpr (e.mono fun _ hi _ => by dsimp; rw [hi]))⟩

lemma Keeps.J_diff (k : B.Keeps) (i) (m n : B.P i) (x) :
    |(B.P i).J m x - (B.P i).J n x| ≤ dist m n * dist x 0 := by
  have a := (k.pool i).mixed m n x 0
  have b := (k.pool i).mixed n m x 0
  rw [dist_comm n] at b
  simpa only [(k.pool i).zero_right, sub_zero, abs_le', neg_sub] using And.intro a b

lemma Tight.guard_J (hm : B.Tight f m) (k : B.Keeps) (x) :
    Guarded (B.here f) (fun i => (B.P i).J (m i) x / f (lab i)) := by
  apply (hm.norm.mul (.const (dist x 0))).mono'
  filter_upwards [B.pos f] with i hi
  rw [abs_div,abs_of_pos hi,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hi.le
  simpa only [(k.pool i).zero_left,sub_zero] using k.J_diff i (m i) 0 x

lemma Tight.guard_γ (hm : B.Tight f m) (k : B.Keeps) (x) :
    Guarded (B.here f) (B.γ f m x) :=
  ((hm.guard_sep tight_zero).add (.const _)).sub (hm.guard_J k x)

lemma Tight.guard_η (hm : B.Tight f m) (k : B.Keeps) (hf : Paper M f) (x) :
    Guarded (B.here f) (B.η f m x) :=
  hm.guard_dist (k.solar_backed hf x).tight

lemma Backed.mid (hm : B.Backed f m) (hn : B.Backed f n) :
    B.Backed f (B.mid m n) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  refine ⟨(a+b)/2,fun i => ?_⟩
  unfold Mint.mid
  calc
    _ ≤ (1-1/2) * dist (m i) 0 + 1/2 * dist (n i) 0 :=
      dist_interp_le _ _ _ (by norm_num) (by norm_num)
    _ ≤ _ := by linarith [ha i,hb i]

lemma Backed.paste {g} (hm : B.Backed f m) (hn : B.Backed g n)
    (hf : Paper M f) (hg : Paper M g) :
    B.Backed (f+g) (B.paste f m n) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  let c := |a|+|b|
  have ac : a ≤ c := le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _))
  have bc : b ≤ c := le_trans (le_abs_self _) (le_add_of_nonneg_left (abs_nonneg _))
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c,fun i => ?_⟩
  rw [Age.add_apply]
  unfold Mint.paste
  split
  · exact (hb _).trans (mul_le_mul bc (le_add_of_nonneg_left (hf.point _)) (hg.point _) hc)
  · exact (ha _).trans (mul_le_mul ac (le_add_of_nonneg_right (hg.point _)) (hf.point _) hc)

end OAI.NumberTheory.Langlands.BlochKato.SR.Mint
