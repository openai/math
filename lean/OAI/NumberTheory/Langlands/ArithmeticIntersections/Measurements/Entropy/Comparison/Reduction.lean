module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Dance
import OAI.NumberTheory.Langlands.Mean.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Lever

/-!
# Reduction to packet comparison and seam estimates

Combines the comparison-ready link and extrapolation to show `Theorem`
assuming `PacketBound` and the motion and stripping estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

variable [VerticalSystem]

/-- Targets for the analytic one-slot calculations, after summing. -/
def Motion (S : Story.Schedule) : Prop :=
  ∀ (g : Show) (x : Story) (l : Filter ℕ) [l.NeBot], l ≤ atTop → x.Valid S g.E l g.e →
  ∃ (err : ℕ → ℝ) (K : ℝ), Tendsto (fun s => err s / scale s) l (𝓝 0) ∧
    ∀ᶠ s in l, ∀ {N : Type} [Nontrivial N] (B : Samples N) (a : Apt N),
      ∃ r, ∀ p ∈ g.E, ∀ j, Dance.Seam g x s B a p j r (err s) (K * scale s ^ 2)

variable {S : Story.Schedule} {g : Show} {x : Story} {l : Filter ℕ}

omit [VerticalSystem] in
private lemma slack (hl : l ≤ atTop) (h : x.Valid S g.E l g.e)
    {err : ℕ → ℝ} (he : Tendsto (fun s => err s / scale s) l (𝓝 0))
    (C K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, fee g x s +
        g.R * g.θ s * (extraCost g s C (2*K) (fun v => score g x s v / g.θ s) +
          (Line.coverFee g x s + Box.toll g x s + Box.toll g x s)) +
        g.R * (1 + g.θ s) * err s +
        scale s * (g.K / g.J * packetBill S x + ε / 2) <
      scale s * (1 + g.θ s) * (g.K / g.J * x.bill S + ε) := by

  have bt := Box.growth g x h
  obtain ⟨D,hD⟩ := ((Line.growth h).add bt).add bt
  have one := (g.θ_zero.mono_left hl).const_add 1
  have ht := ((premium_limit g x hl h).add
    ((((overhead_limit g C (2*K + D)).mono_left hl).add
      (one.mul he)).const_mul g.R)).add_const
        (g.K / g.J * packetBill S x + ε / 2)
  filter_upwards [hD, ht.eventually_lt (one.mul_const (g.K / g.J * x.bill S + ε))
    (by rw [Story.bill, packetBill]; linarith)] with s hd hs
  apply lt_of_le_of_lt (add_le_add_left (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hd _) (mul_pos g.R_pos (g.θ_pos s)).le)
    _) _) _)
  have := scale_pos s
  field_simp at hs
  unfold premium tip overhead at hs
  unfold extraCost
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs]

omit [VerticalSystem] in
private lemma mass_test {α : Type} (μ : Mean α) (f : α → EReal) (y c : ℝ) (hc : 0 < c)
    (h : ∀ τ : ℝ, 0 < μ.mass {i | τ ≤ f i} → c * τ < y) :
    μ.mass {i | ¬ (c : EReal) * f i ≤ y} = 0 := by
  refine le_antisymm ?_ (μ.mass_nonneg _)
  by_contra! hp
  have he : c * (y / c) = y := mul_div_cancel₀ y hc.ne'
  apply (not_lt_of_ge he.ge)
  apply h
  apply hp.trans_le (μ.mass_mono ?_)
  intro i hn
  change _ ≤ f i
  by_contra! hlt
  change (y : EReal) < _ at hn
  apply hn.not_ge
  apply (mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans
  rw [← EReal.coe_mul, he]

theorem reduction [ProfileAPI] (motion : Motion S) (packets : PacketBound S) :
    Theorem S := by
  intro g x l _ hl h C ε hε
  obtain ⟨err,K,hlim,hev⟩ := motion g x l hl h
  filter_upwards [hev, packets g x l hl h _ (half_pos hε),
    slack hl h hlim C K hε] with s hdance hpacket hslack
  intro N _ B a hN M _ w hw f hf hr p₀ hp₀
  obtain ⟨r,hr'⟩ := hdance B a
  apply mass_test _ _ _ _ (div_pos g.R_pos g.zpos)
  intro τ hp
  let f' := fun p i => f p i + (r + w.base + err s)
  have hf' : ∀ p ∈ g.E, HasBound (f' p) := fun p hp => (hf p hp).add (.const _)
  have take p hp i := take_bound (hr' p hp i) hw hp (hr p hp i)
  have hm : 0 < (B.mean p₀).mass {i |
      ((τ + g.z * (r + w.base) : ℝ) : EReal) ≤
        ((Line.line g x s a w.support g.z *
          requests g x s B a (Line.boxMap x s) g.z) p₀ i).price} :=
    hp.trans_le (Mean.mass_mono _ (fun i ht => keep_bound (hr' p₀ hp₀ i) ht))

  have boost : g.θ s • (fun v => score g x s v / g.θ s) = score g x s :=
    funext fun _ => mul_div_cancel₀ _ (g.θ_pos s).ne'
  have link := (Line.steer a h hw).pay (Line.shield a hw) boost hf'
    (fun p hp i => (take p hp i).2 _) hm
  have hb := hpacket B a hN M _ _ _ _ _
    (Box.margin g x s B a _) link f' hf' (fun p hp i => (take p hp i).1) p₀ hp₀ _ hm
  unfold f' at hb
  simp only [Mean.add, Mean.const, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul] at hb
  rw [← Show.R, mul_add, ← mul_assoc, div_mul_cancel₀ _ g.zpos.ne'] at hb
  apply lt_of_mul_lt_mul_left _ (add_pos zero_lt_one (g.θ_pos s)).le
  linarith only [hb, hslack]

/-! ## Aggregating motion -/

variable (g x l)

def Offers (s : ℕ) (i : x.Slot s) (err cost : ℝ) : Prop :=
  ∃ r, ∀ {N : Type} [Nontrivial N] (B : Samples N) (a : Apt N),
    ∀ p ∈ g.E, ∀ j, Dance.Slot g x s B a p j i r err cost

structure Solo : Prop where
  phys (i : x.P) : ∃ cost, ∀ s k, Offers g x s (.inl ⟨i, k⟩) 0 cost
  heat (i : x.H) : ∃ cost, Growth l cost ∧
    ∀ s, Offers g x s (.inr (.inr i)) 0 (cost s)
  box (i : x.O) (j : Fin (x.box i).J) : ∃ (cost : ℝ) (err : ℕ → ℝ),
    Tendsto (fun s => err s * scale s) atTop (𝓝 0) ∧
    ∀ s k, Offers g x s (.inr (.inl ⟨i, j, k⟩)) (err s) cost

variable {g x l}

omit [VerticalSystem] in
lemma tendsto_slot_err (hl : l ≤ atTop) (h : x.Valid S g.E l g.e)
    (err : ∀ i : x.O, Fin (x.box i).J → ℕ → ℝ)
    (he : ∀ i j, Tendsto (fun s => err i j s * scale s) atTop (𝓝 0)) :
    Tendsto (fun s =>
      (∑ᶠ i : x.Slot s, bySlot 0 (fun i j => err i j s) 0 i) / scale s) l (𝓝 0) := by
  have ht := tendsto_finsum_real fun i => tendsto_finsum_real fun j =>
    ((h.box i).rate j).mul ((he i j).mono_left hl)

  replace ht := ht.const_mul 2
  simp only [mul_zero, finsum_zero] at ht
  apply ht.congr
  intro s
  simp only [sum_bySlot, Pi.zero_def, mul_zero, finsum_zero, add_zero, zero_add,
    div_eq_mul_inv, mul_finsum, finsum_mul]
  refine finsum_congr fun i => finsum_congr fun j => ?_
  have := scale_pos s
  field_simp

lemma motion_of_solo (solo : ∀ g x l, x.Valid S g.E l g.e → Solo g x l) :
    Motion S := by
  intro g x l _ hl h
  have H := solo g x l h
  choose cp hp using H.phys
  choose ch hcost hh using H.heat
  choose cb err he hb using H.box
  let c (s) : x.Slot s → ℝ := bySlot cp cb (fun i => ch i s)
  let e (s) : x.Slot s → ℝ := bySlot 0 (fun i j => err i j s) 0
  obtain ⟨K,hK⟩ := slot_growth h cp cb ch hcost
  refine ⟨fun s => ∑ᶠ i, e s i, K, tendsto_slot_err hl h err he, ?_⟩
  filter_upwards [hK] with s hs
  have ho (i) : Offers g x s i (e s i) (c s i) := by
    rcases i with ⟨i,k⟩ | (⟨i,j,k⟩ | i)
    · exact hp i s k
    · exact hb i j s k
    · exact hh i s
  choose r hr using ho
  intro N _ B a
  refine ⟨∑ᶠ i, r i, fun p hp j => ?_⟩
  exact (Dance.collect_seam (fun i => hr i B a p hp j)).mono le_rfl hs


end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
