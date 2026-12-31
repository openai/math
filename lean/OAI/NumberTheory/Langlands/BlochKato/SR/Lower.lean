module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer

/-! # Liminf inequalities -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Lower

open Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {f g : α → ℝ} {x y : ℝ}

theorem weak (h : Lower l f x) (hxy : y ≤ x) : Lower l f y :=
  fun _ ha => h _ (ha.trans_le hxy)

theorem mono (h : Lower l f x) (hle : f ≤ᶠ[l] g) : Lower l g x :=
  fun _ ha => ((h _ ha).and hle).mono fun _ p => p.1.trans p.2

theorem congr (h : Lower l f x) (he : f =ᶠ[l] g) : Lower l g x := h.mono he.le

theorem comp {β : Type*} {k : Filter β} {q : β → α} (h : Lower l f x)
    (hq : Tendsto q k l) : Lower k (fun i => f (q i)) x :=
  fun _ ha => hq.eventually (h _ ha)

theorem of_tendsto (h : Tendsto f l (𝓝 x)) : Lower l f x :=
  fun _ ha => h.eventually (le_mem_nhds ha)

theorem const (x : ℝ) : Lower l (fun _ => x) x := of_tendsto tendsto_const_nhds

theorem eventually_gt (h : Lower l f x) (hy : y < x) : ∀ᶠ i in l, y < f i := by
  obtain ⟨z, hz, hz'⟩ := exists_between hy
  exact (h z hz').mono fun _ => lt_of_lt_of_le hz

theorem support (h : Lower l f x) :
    ∃ g, Tendsto g l (𝓝 x) ∧ g ≤ f :=
  ⟨fun i => min x (f i), tendsto_order.2
    ⟨fun _ hy => (h.eventually_gt hy).mono fun _ hi => lt_min hy hi,
      fun _ hy => .of_forall fun _ => (min_le_left ..).trans_lt hy⟩,
    fun _ => min_le_right ..⟩

theorem le [l.NeBot] (h : Lower l f x) (k : Tendsto g l (𝓝 y))
    (hle : f ≤ᶠ[l] g) : x ≤ y := by
  obtain ⟨u,hu,hu'⟩ := h.support
  exact le_of_tendsto_of_tendsto hu k (hle.mono fun i => (hu' i).trans)

theorem le_const [l.NeBot] (h : Lower l f x) (hle : ∀ᶠ i in l, f i ≤ y) : x ≤ y :=
  h.le tendsto_const_nhds hle

theorem add (h : Lower l f x) (k : Lower l g y) :
    Lower l (fun i => f i + g i) (x+y) := by
  obtain ⟨u,hu,hu'⟩ := h.support
  obtain ⟨v,hv,hv'⟩ := k.support
  exact (of_tendsto (hu.add hv)).mono (.of_forall fun i => add_le_add (hu' i) (hv' i))

theorem sub (h : Lower l f x) (k : Tendsto g l (𝓝 y)) :
    Lower l (fun i => f i - g i) (x-y) := by simpa only [sub_eq_add_neg] using h.add (of_tendsto k.neg)

theorem const_mul (h : Lower l f x) {a : ℝ} (ha : 0 ≤ a) :
    Lower l (fun i => a * f i) (a*x) := by
  obtain ⟨u,hu,hu'⟩ := h.support
  exact (of_tendsto (hu.const_mul a)).mono
    (.of_forall fun i => mul_le_mul_of_nonneg_left (hu' i) ha)

theorem half (h : Lower l f x) : Lower l (fun i => f i / 2) (x/2) := by
  simpa only [div_eq_inv_mul] using h.const_mul (show (0:ℝ) ≤ 2⁻¹ by norm_num)

theorem sum {β : Type*} {s : Finset β} {f : β → α → ℝ} {x : β → ℝ}
    (h : ∀ b ∈ s, Lower l (f b) (x b)) :
    Lower l (fun i => ∑ b ∈ s, f b i) (∑ b ∈ s, x b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (l:=l) 0
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self ..)).add (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

end OAI.NumberTheory.Langlands.BlochKato.SR.Lower
