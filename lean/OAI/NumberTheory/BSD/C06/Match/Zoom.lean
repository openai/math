module
public import OAI.NumberTheory.HeckeWeil.AR.Rank
import Mathlib.Topology.Sequences

@[expose] public section
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C06.Match

structure Zoom where
  scale : ℕ → ℝ
  pos : ∀ i, 0 < scale i

namespace Zoom
variable (Z : Zoom)

def Tiny (r : ℕ → ℝ) : Prop :=
  Tendsto (fun i => r i / Z.scale i) atTop (𝓝 0)

def Near {α : Type*} [MetricSpace α] (x y : ℕ → α) : Prop :=
  Z.Tiny fun i => dist (x i) (y i)

theorem tiny_zero : Z.Tiny fun _ => 0 := by
  simpa only [Tiny, zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

namespace Tiny
variable {Z} {r s : ℕ → ℝ}

theorem congr (h : Z.Tiny r) (e : ∀ i, s i = r i) : Z.Tiny s :=
  (funext e : s = r) ▸ h

theorem abs (h : Z.Tiny r) : Z.Tiny fun i => |r i| := by
  simpa only [Tiny, abs_zero, abs_div, abs_of_pos (Z.pos _)] using
    Filter.Tendsto.abs h

theorem add (h : Z.Tiny r) (k : Z.Tiny s) : Z.Tiny fun i => r i + s i := by
  simpa only [Tiny, add_div, add_zero] using Filter.Tendsto.add h k

theorem const_mul (h : Z.Tiny r) (c : ℝ) : Z.Tiny fun i => c * r i := by
  simpa only [Tiny, mul_div_assoc, mul_zero] using Filter.Tendsto.const_mul c h

theorem mono (h : Z.Tiny r) (h₀ : ∀ i, 0 ≤ s i) (h₁ : ∀ i, s i ≤ r i) :
    Z.Tiny s :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => div_nonneg (h₀ i) (Z.pos i).le)
    (fun i => div_le_div_of_nonneg_right (h₁ i) (Z.pos i).le)

theorem eventually_lt (h : Z.Tiny r) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, r i < Z.scale i * a := by
  filter_upwards [(show Tendsto _ _ _ from h).eventually (gt_mem_nhds ha)] with i hi
  rwa [mul_comm, ← div_lt_iff₀ (Z.pos i)]

theorem bound (h : Z.Tiny r) {a : ℝ} (h₁ : ∀ i, Z.scale i * a ≤ r i) : a ≤ 0 := by
  by_contra! hc
  obtain ⟨i, hi⟩ := (h.eventually_lt hc).exists
  exact hi.not_ge (h₁ i)

theorem eq (h : Z.Tiny r) {a b : ℝ}
    (h₁ : ∀ i, |Z.scale i * a - Z.scale i * b| ≤ r i) : a = b := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply h.bound
  intro i
  simpa only [← mul_sub, abs_mul, abs_of_pos (Z.pos i)] using h₁ i

end Tiny

theorem tiny_of_nonneg {r : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ r i)
    (h : ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop, r i < Z.scale i * a) : Z.Tiny r := by
  apply tendsto_order.2
  refine ⟨fun b hb => .of_forall fun i => hb.trans_le
    (div_nonneg (h₀ i) (Z.pos i).le), fun a ha => ?_⟩
  filter_upwards [h a ha] with i hi
  exact (div_lt_iff₀ (Z.pos i)).mpr (by rwa [mul_comm])

namespace Near

variable {Z}
section Metric
variable {α : Type*} [MetricSpace α] {x y z : ℕ → α}

theorem tiny (h : Z.Near x y) : Z.Tiny fun i => dist (x i) (y i) := h

theorem of_eq (e : ∀ i, x i = y i) : Z.Near x y :=
  Z.tiny_zero.congr fun i => by rw [e, dist_self]

theorem congr {x' y' : ℕ → α} (h : Z.Near x y)
    (hx : ∀ i, x' i = x i) (hy : ∀ i, y' i = y i) : Z.Near x' y' := by
  rwa [funext hx, funext hy]

theorem symm (h : Z.Near x y) : Z.Near y x :=
  h.tiny.congr fun _ => dist_comm ..

theorem trans (h : Z.Near x y) (k : Z.Near y z) : Z.Near x z :=
  (h.tiny.add k.tiny).mono (fun _ => dist_nonneg) fun _ => dist_triangle ..

theorem via {β : Type*} [MetricSpace β] {u v : ℕ → β}
    (h : Z.Near x y) (c : ℝ)
    (g : ∀ i, dist (u i) (v i) ≤ c * dist (x i) (y i)) :
    Z.Near u v :=
  (h.tiny.const_mul c).mono (fun _ => dist_nonneg) g

theorem dist_eq {x' y' : ℕ → α} (h : Z.Near x y) (k : Z.Near x' y')
    {s t : ℝ}
    (hx : ∀ i, dist (x i) (x' i) = Z.scale i * s)
    (hy : ∀ i, dist (y i) (y' i) = Z.scale i * t) :
    s = t := by
  apply (h.tiny.add k.tiny).eq
  intro i
  rw [← hx, ← hy]
  have e := dist_triangle4 (x i) (y i) (y' i) (x' i)
  have d := dist_triangle4 (y i) (x i) (x' i) (y' i)
  rw [dist_comm (y' i)] at e
  rw [dist_comm (y i) (x i)] at d
  rw [abs_le]
  constructor <;> linarith

end Metric

section RankLat
variable {L : Type*} [RankLat L] {x y x' y' : ℕ → L}

theorem inf (h : Z.Near x y) (k : Z.Near x' y') :
    Z.Near (fun i => x i ⊓ x' i) (fun i => y i ⊓ y' i) := by
  apply (h.tiny.add k.tiny).mono (fun _ => dist_nonneg)
  intro i
  exact dist_inf_le ..

theorem sup (h : Z.Near x y) (k : Z.Near x' y') :
    Z.Near (fun i => x i ⊔ x' i) (fun i => y i ⊔ y' i) := by
  apply (h.tiny.add k.tiny).mono (fun _ => dist_nonneg)
  intro i
  exact dist_sup_le ..

theorem len_eq (h : Z.Near x y) {s t : ℝ}
    (hx : ∀ i, len (x i) = Z.scale i * s)
    (hy : ∀ i, len (y i) = Z.scale i * t) :
    s = t := by
  apply h.tiny.eq
  intro i
  rw [← hx, ← hy, dist_eq_d1]
  exact abs_sub_le_d1 ..

end RankLat
end Near

section Closed
variable {α β γ : Type*} [MetricSpace α] [MetricSpace β] [MetricSpace γ]
variable {P : α → Prop} {Q : β → Prop} {f : α → ℕ → γ} {g : β → ℕ → γ}

theorem closed_domain [CompleteSpace β]
    (hp : IsClosed {x | P x}) (hq : IsClosed {y | Q y})
    (hf : ∀ {x x'}, P x → P x' → ∀ i, dist (f x i) (f x' i) = Z.scale i * dist x x')
    (hg : ∀ {y y'}, Q y → Q y' → ∀ i, dist (g y i) (g y' i) = Z.scale i * dist y y') :
    IsClosed {x | ∃ y, P x ∧ Q y ∧ Z.Near (f x) (g y)} := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨X, h, hX⟩ := mem_closure_iff_seq_limit.mp hx
  choose Y p q r using h
  have hc : CauchySeq Y := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hX.cauchySeq ε hε
    refine ⟨n, fun i hi j hj => ?_⟩
    rw [← (r i).dist_eq (r j) (hf (p i) (p j)) (hg (q i) (q j))]
    exact hn i hi j hj
  obtain ⟨y, hY⟩ := cauchySeq_tendsto_of_complete hc
  have px : P x := hp.mem_of_tendsto hX (.of_forall p)
  have qy : Q y := hq.mem_of_tendsto hY (.of_forall q)
  refine ⟨y, px, qy, Z.tiny_of_nonneg (fun _ => dist_nonneg) fun a ha => ?_⟩
  have ha' : 0 < a / 3 := by positivity
  obtain ⟨n, hx', hy'⟩ := ((Metric.tendsto_nhds.mp hX _ ha').and
    (Metric.tendsto_nhds.mp hY _ ha')).exists
  filter_upwards [(r n).tiny.eventually_lt ha'] with i hi
  apply (dist_triangle4 _ (f (X n) i) (g (Y n) i) _).trans_lt
  rw [hf px (p n), hg (q n) qy, dist_comm x]
  apply (add_lt_add (add_lt_add (mul_lt_mul_of_pos_left hx' (Z.pos i)) hi)
    (mul_lt_mul_of_pos_left hy' (Z.pos i))).trans_le
  exact le_of_eq (by ring)

end Closed

end Zoom
end OAI.NumberTheory.BSD.C06.Match
