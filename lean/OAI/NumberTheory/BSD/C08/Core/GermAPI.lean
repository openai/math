module

public import OAI.NumberTheory.BSD.C08.Core.Defs
public import OAI.NumberTheory.BSD.C08.Core.Red
public import OAI.NumberTheory.BSD.C08.Core.UPDegree
import OAI.NumberTheory.BSD.C08.Core.Measure

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
variable {B : A.Bundle}

namespace Rot

theorem Germ.tendsto_red_dist {R : Rot V G} (g : R.Germ)
    (B : A.Bundle) (b : ℝ) (X Y : ℝ → B.Cut) :
    Tendsto (fun s : V.Sample => s.d1 B b (s.red B b (X s.n)) (s.red B b (Y s.n))) g.u
      (𝓝 (dist (g.red b (B.up X)) (g.red b (B.up Y)))) := by
  rw [g.red_up, g.red_up]; exact g.pack_d1 ..

theorem matches_iff {R : Rot V G} {f : Z G → B.Cut} :
    R.Matches B f ↔
    ∀ ε > 0, ∃ d > 0, ∀ (g : R.Germ) (z : Z G), ∀ b > 0, b ≤ d * z.freq →
      dist (g.red b (B.fix (f z))) (g.red b (B.up fun n => f (z * g.θ⁻¹ * τ n))) ≤ b * ε := by
  constructor
  · intro h ε hε
    obtain ⟨d, hd, h⟩ := h ε hε
    exact ⟨d, hd, fun g z b hb h' =>
      le_of_tendsto (g.tendsto_red_dist B b (fun _ => f z) _) (h g z b hb h')⟩
  · intro h ε hε
    obtain ⟨d, hd, h⟩ := h _ (half_pos hε)
    refine ⟨d, hd, fun g z b hb h' => ?_⟩
    exact (g.tendsto_red_dist B b (fun _ => f z) (fun n => f (z * g.θ⁻¹ * τ n))).eventually
      (ge_mem_nhds ((h g z b hb h').trans_lt
        (mul_lt_mul_of_pos_left (half_lt_self hε) hb)))

end Rot

namespace PlaceEnv

variable (V B)

/-- Excess observable attached to varying cuts. -/
def lossObs (b : ℝ) (X Y : ℝ → B.Cut) (s : V.Sample) : ℝ :=
  max b 0 * gap (X s.n) (Y s.n) - s.gap B b (s.red B b (X s.n)) (s.red B b (Y s.n))

theorem lossObs_nonneg (b) (X Y : ℝ → B.Cut) (s) : 0 ≤ V.lossObs B b X Y s :=
  sub_nonneg.mpr (s.gap_red_le ..)

theorem total_lossObs_nonneg (b) (X Y : ℝ → B.Cut) (n) :
    0 ≤ V.total (V.lossObs B b X Y) n :=
  tsum_nonneg fun _ => mul_nonneg (primeMass_pos _).le
    (integral_nonneg fun _ => V.lossObs_nonneg ..)

end PlaceEnv

class GermAPI : Prop where
  budget {A : AC} [A.Tensor] {pr} (V : PlaceEnv A pr) (B : A.Bundle) (b : ℝ)
      (X Y : ℝ → B.Cut) (n : ℝ) (hx : B.Good (X n)) (hy : B.Good (Y n)) :
    V.Tame (V.lossObs B b X Y) n ∧
      V.total (V.lossObs B b X Y) n ≤
        B.price (X n ⊓ Y n) + B.price (X n ⊔ Y n) - (B.price (X n) + B.price (Y n))

namespace Rot

namespace Germ

variable {R : Rot V G} (g : R.Germ)

theorem tends_lossObs (b) (X Y : ℝ → B.Cut) :
    Tendsto (V.lossObs B b X Y) g.u (𝓝 (g.excess b (B.up X) (B.up Y))) := by
  rw [excess, g.red_up, g.red_up]
  exact (((B.up_gap X Y).comp g.tendsto_n).const_mul _).sub (g.pack_gap ..)

variable [GermAPI]

theorem exact_good (b) {X Y : B.Cut} (hx : B.Good X) (hy : B.Good Y) :
    g.Exact b (B.fix X) (B.fix Y) := by
  apply tendsto_nhds_unique (g.tends_lossObs b (fun _ => X) (fun _ => Y))
  exact g.good_fixed
    (fun p e => V.lossObs B b (fun _ => X) (fun _ => Y) ⟨0,p,e⟩)
    (fun _ _ => V.lossObs_nonneg ..)
    (GermAPI.budget V B b (fun _ => X) (fun _ => Y) 0 hx hy).1

theorem exact_visible (b) {X Y : B.Cut} (hx : B.Visible X) (hy : B.Visible Y) :
    g.Exact b (B.fix X) (B.fix Y) := by
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_seq_limit.mp hy
  have hc (z) := B.isometry_fix.continuous.tendsto z
  exact (g.isClosed_exact b).mem_of_tendsto
    (((hc X).comp hx').prodMk_nhds ((hc Y).comp hy'))
    (.of_forall fun n => g.exact_good b (hx n) (hy n))

theorem exact_cheap [UPRelax] (b) (h : B.Neutral) {x y : B.UP}
    (hx : x.Cheap) (hy : y.Cheap) :
    g.Exact b x y := by
  obtain ⟨X, hX⟩ := hx.good.recover
  obtain ⟨Y, hY⟩ := hy.good.recover
  have hb (n) := GermAPI.budget V B b X Y n (hX.all_good n) (hY.all_good n)
  rw [← hX.up, ← hY.up]
  apply tendsto_nhds_unique (g.tends_lossObs b X Y)
  refine g.good _ (V.lossObs_nonneg B b X Y) (.of_forall fun n => (hb n).1) ?_
  have ht := (hX.tends.add hY.tends).neg
  rw [hx.price_eq, hy.price_eq, add_zero, neg_zero] at ht
  refine squeeze_zero (V.total_lossObs_nonneg B b X Y) (fun n => ?_) ht
  have hn {Z} (hz : B.Good Z) : B.price Z ≤ 0 := by
    simpa only [zero_mul] using h.slopesLE.price_le hz
  exact (hb n).2.trans ((sub_le_sub_right
    (add_nonpos (hn ((hX.all_good n).inf (hY.all_good n)))
      (hn ((hX.all_good n).sup (hY.all_good n)))) _).trans_eq (zero_sub _))

end Germ

variable [GermAPI] (R : Rot V G) [R.EqDist]
variable {ι : Type*}

theorem sum_raw_gain (s : Finset ι) {X Y : ι → ℝ → B.Cut}
    (hx : ∀ i ∈ s, ∀ᶠ n in Rot.up, B.Good (X i n))
    (hy : ∀ i ∈ s, ∀ᶠ n in Rot.up, B.Good (Y i n))
    {f : Z G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (b : ℝ)
    (h : ∀ g : R.Germ, f g.θ ≤ ∑ i ∈ s, g.excess b (B.up (X i)) (B.up (Y i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Rot.up, (∫ z, f z ∂κ G) ≤
      ∑ i ∈ s, (B.price (X i n ⊓ Y i n) + B.price (X i n ⊔ Y i n) -
        (B.price (X i n) + B.price (Y i n))) + ε := by
  let F (i) := V.lossObs B b (X i) (Y i)
  let H (i n) := B.price (X i n ⊓ Y i n) + B.price (X i n ⊔ Y i n) -
    (B.price (X i n) + B.price (Y i n))
  have ht : ∀ᶠ n in Rot.up, V.Tame (∑ i ∈ s, F i) n ∧
      V.total (∑ i ∈ s, F i) n ≤ ∑ i ∈ s, H i n := by
    filter_upwards [(eventually_all_finset s).mpr hx, (eventually_all_finset s).mpr hy]
      with n hx' hy'
    have hv (i) (hi : i ∈ s) := GermAPI.budget V B b (X i) (Y i) n (hx' i hi) (hy' i hi)
    obtain ⟨ht, he⟩ := PlaceEnv.tame_total_sum s F (fun i hi => (hv i hi).1)
    exact ⟨ht, he.trans_le (Finset.sum_le_sum fun i hi => (hv i hi).2)⟩
  have hi : ∀ᶠ n in Rot.up, (∫ z, f z ∂κ G) ≤ V.total (∑ i ∈ s, F i) n + ε := by
    refine R.integral_le_of_germ hf hc ?_ (ht.mono fun _ => And.left) ?_ hε
    · intro t; rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun _ _ => V.lossObs_nonneg ..
    intro g δ hδ
    simp only [Finset.sum_apply, ← sub_le_iff_le_add]
    exact (tendsto_finsetSum s fun i _ => g.tends_lossObs b (X i) (Y i)).eventually
      (le_mem_nhds ((sub_lt_self _ hδ).trans_le (h g)))
  filter_upwards [hi, ht] with n h1 h2 using h1.trans (add_le_add_left h2.2 _)

theorem raw_gain {X Y : ℝ → B.Cut}
    (hx : ∀ᶠ n in Rot.up, B.Good (X n)) (hy : ∀ᶠ n in Rot.up, B.Good (Y n))
    {f : Z G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (b : ℝ)
    (h : ∀ g : R.Germ, f g.θ ≤ g.excess b (B.up X) (B.up Y))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Rot.up, (∫ z, f z ∂κ G) ≤
      B.price (X n ⊓ Y n) + B.price (X n ⊔ Y n) -
      (B.price (X n) + B.price (Y n)) + ε := by
  simpa only [Finset.sum_singleton] using R.sum_raw_gain {()} (X := fun _ => X)
    (Y := fun _ => Y) (fun _ _ => hx) (fun _ _ => hy) hf hc b
    (by simpa only [Finset.sum_singleton] using h) hε

variable [UPRelax]

omit [A.Tensor] [GermAPI] in
private theorem envelope {X : ℝ → B.Cut} {x : B.UP} (hr : B.up X = x)
    (hX : ∀ n, B.Good (X n)) :
    Tendsto (fun n => max (B.price (X n)) x.price) Rot.up (𝓝 x.price) := by
  subst x
  refine tendsto_order.2
    ⟨fun _ h => .of_forall fun _ => h.trans_le (le_max_right ..), fun _ h => ?_⟩
  exact (B.price_upper (.of_forall hX) h).mono fun _ h' => max_lt h' h

theorem sum_gain (s : Finset ι) {x y : ι → B.UP}
    (hx : ∀ i ∈ s, (x i).Good) (hy : ∀ i ∈ s, (y i).Good)
    {f : Z G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (b : ℝ)
    (h : ∀ g : R.Germ, f g.θ ≤ ∑ i ∈ s, g.excess b (x i) (y i)) :
    (∫ z, f z ∂κ G) ≤ ∑ i ∈ s, ((x i ⊓ y i).price + (x i ⊔ y i).price -
      ((x i).price + (y i).price)) := by
  choose! X hX using fun i hi => (hx i hi).recover
  choose! Y hY using fun i hi => (hy i hi).recover
  let H (i n) := max (B.price (X i n ⊓ Y i n)) (x i ⊓ y i).price +
    max (B.price (X i n ⊔ Y i n)) (x i ⊔ y i).price - (B.price (X i n) + B.price (Y i n))
  have ht (i) (hi : i ∈ s) : Tendsto (H i) Rot.up (𝓝 ((x i ⊓ y i).price +
      (x i ⊔ y i).price - ((x i).price + (y i).price))) := by
    refine Tendsto.sub (Tendsto.add ?_ ?_) ((hX i hi).tends.add (hY i hi).tends)
    · apply envelope (by rw [B.up_inf, (hX i hi).up, (hY i hi).up])
      exact fun n => ((hX i hi).all_good n).inf ((hY i hi).all_good n)
    · apply envelope (by rw [B.up_sup, (hX i hi).up, (hY i hi).up])
      exact fun n => ((hX i hi).all_good n).sup ((hY i hi).all_good n)
  refine le_of_forall_pos_le_add fun ε hε =>
    ge_of_tendsto ((tendsto_finsetSum s ht).add_const ε) ?_
  have h' (g : R.Germ) : f g.θ ≤ ∑ i ∈ s, g.excess b (B.up (X i)) (B.up (Y i)) :=
    (h g).trans_eq <| Finset.sum_congr rfl fun i hi => by rw [(hX i hi).up, (hY i hi).up]
  filter_upwards [R.sum_raw_gain s
    (fun i hi => .of_forall (hX i hi).all_good) (fun i hi => .of_forall (hY i hi).all_good)
    hf hc b h' hε] with n hn
  exact hn.trans (add_le_add_left (Finset.sum_le_sum fun _ _ =>
    sub_le_sub_right (add_le_add (le_max_left ..) (le_max_left ..)) _) _)

theorem gain {x y : B.UP} (hx : x.Good) (hy : y.Good)
    {f : Z G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (b : ℝ)
    (h : ∀ g : R.Germ, f g.θ ≤ g.excess b x y) :
    (∫ z, f z ∂κ G) ≤ (x ⊓ y).price + (x ⊔ y).price - (x.price + y.price) := by
  simpa only [Finset.sum_singleton] using R.sum_gain {()} (x := fun _ => x)
    (y := fun _ => y) (fun _ _ => hx) (fun _ _ => hy) hf hc b
    (by simpa only [Finset.sum_singleton] using h)

end Rot
end OAI.NumberTheory.BSD
