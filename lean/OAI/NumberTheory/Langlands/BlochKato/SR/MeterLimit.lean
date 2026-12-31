module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Meter

/-!
# Meter limits for uniform convergence along a filter
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {A Ω : Type*} {l : Filter A} {u : Filter Ω}

variable {X Y : A → Ω → ℝ} {x y : Ω → ℝ}

def MeterLimit (l : Filter A) (u : Filter Ω) (X : A → Ω → ℝ) (x : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ᶠ i in u, |X a i - x i| ≤ ε

namespace MeterLimit

lemma const (x : Ω → ℝ) : MeterLimit l u (fun _ => x) x :=
  fun _ h => .of_forall fun _ => .of_forall fun _ => by simpa using h.le

lemma add (h : MeterLimit l u X x) (k : MeterLimit l u Y y) :
    MeterLimit l u (fun a i => X a i + Y a i) (fun i => x i + y i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with a ha hb
  filter_upwards [ha,hb] with i hi hj
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (by linarith)

lemma neg (h : MeterLimit l u X x) :
    MeterLimit l u (fun a i => -X a i) (fun i => -x i) := by
  intro ε hε
  filter_upwards [h ε hε] with a ha
  filter_upwards [ha] with i hi
  rwa [show -X a i - -x i = -(X a i - x i) by ring, abs_neg]

lemma sub (h : MeterLimit l u X x) (k : MeterLimit l u Y y) :
    MeterLimit l u (fun a i => X a i - Y a i) (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma left_mul (h : MeterLimit l u X x) (k : Guarded u y) :
    MeterLimit l u (fun a i => y i * X a i) (fun i => y i * x i) := by
  obtain ⟨C,g⟩ := k
  intro ε hε
  filter_upwards [h (ε/(|C|+1)) (by positivity)] with a ha
  filter_upwards [ha,g] with i hi hg
  rw [← mul_sub, abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_right
    (show |y i| ≤ |C|+1 by linarith [le_abs_self C]) (abs_nonneg _))
    ((le_div_iff₀' (by positivity)).mp hi)

lemma div_const (h : MeterLimit l u X x) (c : ℝ) :
    MeterLimit l u (fun a i => X a i / c) (fun i => x i / c) := by
  simpa only [inv_mul_eq_div] using h.left_mul (.const c⁻¹)

lemma sq (h : MeterLimit l u X x) (k : Guarded u x) :
    MeterLimit l u (fun a i => X a i ^ 2) (fun i => x i ^ 2) := by
  obtain ⟨C,g⟩ := k
  intro ε hε
  let d := 1 + 2*|C|
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [h (ε/d) (by positivity), h 1 one_pos] with a ha hb
  filter_upwards [ha,hb,g] with i hi hj hg
  rw [sq_sub_sq, abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) ((le_div_iff₀' hd).mp hi)
  unfold d
  rw [abs_le] at hj hg ⊢
  constructor <;> linarith [le_abs_self C]

lemma tendsto (h : MeterLimit l u X x) (m : BillMeter u) :
    Tendsto (fun a => m.e (X a)) l (𝓝 (m.e x)) := by
  let c := m.e (fun _ => 1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε / (|c|+1)
  have hd : 0 < d := by unfold d; positivity
  have tiny : d * c < ε :=
    lt_of_lt_of_eq (mul_lt_mul_of_pos_left
      (show c < |c|+1 by linarith [le_abs_self c]) hd)
      (div_mul_cancel₀ _ (by positivity))
  filter_upwards [h d hd] with a ha
  rw [Real.dist_eq, ← map_sub]
  let f := X a - x
  have g : Guarded u f := ⟨d,ha⟩
  have up (z : Ω → ℝ) (gz : Guarded u z) (hz : ∀ᶠ i in u, z i ≤ d) :
      m.e z ≤ d * c := by
    unfold c
    rw [← smul_eq_mul, ← map_smul]
    apply m.mono_diff ((Guarded.const (d*1)).sub gz)
    filter_upwards [hz] with i hi
    simpa using hi
  refine lt_of_le_of_lt (abs_le'.mpr ⟨up f g ?_,?_⟩) tiny
  · exact ha.mono fun i hi => (le_abs_self (f i)).trans hi
  rw [← map_neg]
  exact up (-f) g.neg (ha.mono fun i hi => (neg_le_abs (f i)).trans hi)

end MeterLimit
end OAI.NumberTheory.Langlands.BlochKato.SR
