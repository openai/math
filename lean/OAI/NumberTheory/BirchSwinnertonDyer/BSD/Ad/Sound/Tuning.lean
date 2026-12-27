module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Sector.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Beam

/-!
# Boundary tuning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open scoped Real
open intervalIntegral

def mean (f : ℝ → ℝ) := (2 * π)⁻¹ * ∫ x in (0:ℝ)..2*π, f x

structure Sings (f : ℝ → ℝ) (a : ℝ) : Prop where
  cont : Continuous f
  eq : mean f = a

lemma sings {f : ℝ → ℝ} (hc : Continuous f) : Sings f (mean f) :=
  ⟨hc,rfl⟩

namespace Sings

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma const (a : ℝ) : Sings (fun _ => a) a := by
  refine ⟨continuous_const, ?_⟩
  rw [mean, integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

lemma add (hf : Sings f a) (hg : Sings g b) : Sings (fun θ => f θ + g θ) (a+b) := by
  refine ⟨hf.cont.add hg.cont, ?_⟩
  rw [← hf.eq, ← hg.eq]
  unfold mean
  rw [integral_add (hf.cont.intervalIntegrable ..) (hg.cont.intervalIntegrable ..), mul_add]

lemma scale (hf : Sings f a) (c : ℝ) : Sings (fun θ => c * f θ) (c*a) := by
  refine ⟨hf.cont.const_mul c, ?_⟩
  rw [← hf.eq]
  unfold mean
  rw [integral_const_mul, mul_left_comm]


lemma sub (hf : Sings f a) (hg : Sings g b) : Sings (fun θ => f θ - g θ) (a-b) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma div (hf : Sings f a) (c : ℝ) : Sings (fun θ => f θ / c) (a/c) := by
  simpa only [div_eq_inv_mul] using hf.scale c⁻¹

lemma le (hf : Sings f a) (hg : Sings g b) (h : ∀ θ, f θ ≤ g θ) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mul_le_mul_of_nonneg_left (integral_mono_on (by positivity)
    (hf.cont.intervalIntegrable ..) (hg.cont.intervalIntegrable ..) (fun _ _ => h _))
    (by positivity)

lemma unique (hf : Sings f a) (hg : Sings g b) (h : ∀ θ, f θ = g θ) : a = b := by
  rw [← hf.eq, ← hg.eq, funext h]

lemma translate (hf : Sings f a) (hp : Function.Periodic f (2*π)) (d : ℝ) :
    Sings (fun θ => f (θ+d)) a := by
  refine ⟨hf.cont.comp (continuous_id.add continuous_const), ?_⟩
  rw [← hf.eq]
  unfold mean
  rw [integral_comp_add_right, zero_add, add_comm _ d, hp.intervalIntegral_add_eq d 0,zero_add]

lemma sum {ι : Type*} {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i, Sings (f i) (a i)) (s : Finset ι) :
    Sings (fun θ => ∑ i ∈ s, f i θ) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with

  | empty => simpa using const 0
  | insert i s h ih => simpa [h] using (hf i).add ih

end Sings

lemma continuous_mean {T : Type*} [TopologicalSpace T] {f : T → ℝ → ℝ}
    (h : Continuous (Function.uncurry f)) : Continuous (fun t => mean (f t)) := by
  exact continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous' h _ _)

open Cloud H2


lemma sings_majorant {f : ℝ → ℝ} {a b : ℝ} {x : ℕ → ℝ}
    (hf : Sings f a) (hp : Function.Periodic f (2*π))
    (hx : Tendsto x atTop (𝓝 b))
    (h : ∀ (n : ℕ) (θ : ℝ), 0 < n → n * x n ≤ ∑ j, f (θ + Sector.offset n j)) :
    b ≤ a := by
  have hl : Tendsto (fun n : ℕ => (1 + 1/(n:ℝ)) * a) atTop (𝓝 a) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_add 1).mul_const a
  refine le_of_tendsto_of_tendsto hx hl ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : 0 < (n:ℝ) := by positivity
  have hh := (Sings.const _).le (Sings.sum
    (fun j => hf.translate hp (Sector.offset n j)) _) (fun θ => h n θ hn)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hh
  rw [← mul_le_mul_iff_right₀ np]
  exact hh.trans_eq (by field_simp)

variable {e : Env} {A : Slot} [Live A]

/-- Single-ring potential. -/
def hum (s : ℝ) (x y : Cloud e A) (u : ℝ → Cloud e A) :=
  mean (fun θ => (dist y (u θ)^2 - dist x (u θ)^2)/(2*s))

lemma sings_hum {u : ℝ → Cloud e A} (hu : Continuous u)
    (s : ℝ) (x y : Cloud e A) :
    Sings (fun θ => (dist y (u θ)^2 - dist x (u θ)^2)/(2*s)) (hum s x y u) :=
  sings (by fun_prop)


variable {L M K : Run e} {η s : ℝ}

open Sector

/-- Single hole constraint cost. -/
lemma Sector.Wave.bill_bound {P : Slot} [Live P] [Span e P]
    {X : Cell e A P} {f : Op (L.slot + M.slot) P}
    {x y : Cloud e A} {u : ℝ → Cloud e A}
    (h : Wave K η s X f x u)
    (hu : Continuous u) (hp : Function.Periodic u (2*π)) (hy : y ≤ x) :
    bill X (air f) (batch _ y) ≤
      hum s x y u + (L.w + 2*K.w) * (vol x - vol y) := by
  have c : Continuous (fun t : ℝ => shift t y) := by fun_prop
  have ht : Tendsto (fun n => shift (penalty K n) y) atTop (𝓝 y) := by
    simpa [Function.comp_def] using (c.tendsto 0).comp (penalty_lim K)
  refine sings_majorant ((sings_hum hu s x y).add (.const _)) (fun θ => by rw [hp θ])
    (tendsto_bill (admits h.ok) tendsto_const_nhds
      ((isometry_batch.continuous.tendsto y).comp ht)) (fun n θ hn => ?_)
  refine (mul_le_mul_of_nonneg_left (packet_recover K θ hn h.ok X y)
    (Nat.cast_nonneg n)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => h.packet_bill _ n hy)


open RS Note

variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}
variable {r β δ : ℝ}

/-- Ring of states along a collar. -/
def belt (H : Config X ι) (u : X → Cloud e A) (s : ℝ) (i : ι) (θ : ℝ) :=
  u ((H.hole i).ring s θ)

lemma belt_periodic (u : X → Cloud e A) (i : ι) :
    Function.Periodic (belt H u s i) (2*π) :=
  fun θ => by rw [belt,belt,Hole.ring,Hole.ring,periodic_circleMap _ _ θ]

lemma belt_cont {u : X → Cloud e A} (hs : Depth H s) (hu : Continuous u) (i : ι) :
    Continuous (belt H u s i) :=
  hu.comp (hs.room.continuous_ring le_rfl i)

lemma Box.le_shift {x y : Cloud e A} (hx : Box r x) (hy : Box r y) :
    x ≤ shift (2*r) y := by
  have h := shift_mono (le_refl (2*r)) hy.1
  rw [shift_shift, show 2*r + -r = r by ring] at h
  exact hx.2.trans h

variable [Fintype ι] [Nonempty ι]

/-- Single shrinking inequality, metered at depth s with error rate β,
for all data in an order box. -/
def Tuning (H : Config X ι) (g : Note.Graph ι) (L M : Run e) (r β s : ℝ) : Prop :=
  ∀ {A : Slot} [Live A] {x y : ι → Cloud e A} {u : X → Cloud e A},

    (∀ i, Box r (x i)) → Track H x u → (∀ i, y i ≤ x i) →
    spend g L M y - spend g L M x ≤ ∑ i,
      (hum s (x i) (y i) (belt H u s i) + β * (vol (x i) - vol (y i)))

variable [CompactSpace X] [ConnectedSpace X]

lemma tuning {t} (hg : Mild g) (hd : Depth H δ) (hl : 2*r/δ ≤ L.w)
    (hs : 0 < s) (hsd : s ≤ δ) (hst : s ≤ t)
    (hη : 0 < η) (hm : Muted L M K η s)
    (hh : Samples H g L M r t K.w η) :
    Tuning H g L M r (2*K.w) s := by
  intro A _ x y u hx hu hy
  refine hg.spend_tighten.trans (Finset.sum_le_sum (fun i _ => ?_))
  have w : Wave K η s (desk g L M x) (ear g L M i) (x i) (belt H u s i) := by
    refine ⟨hη, hs, hm, (hg.cheap_ear i).tame, hg.gives i, fun θ => ?_, ?_⟩
    · rw [shift_le_iff, neg_neg, mul_comm]
      exact (hu.ring_order hd (fun i j => (hx i).le_shift (hx j)) i hs.le hsd θ).trans
        (shift_mono (mul_le_mul_of_nonneg_right hl hs.le) le_rfl)
    · intro θ Q _ _ σ hσ
      have h := hh hx hu i (ray s θ) (ann_circle hs.le hst θ) σ hσ
      rw [norm_ray, Real.log_exp] at h
      exact h
  linear_combination w.bill_bound (belt_cont (hd.mono hs hsd) hu.cont i)
    (belt_periodic u i) (hy i)


/-- Section tunable for any error rate. -/
structure Wide (H : Config X ι) (g : Note.Graph ι) (L M : Run e) (r : ℝ) : Prop where
  mild : Mild g
  fine (β : ℝ) : 0 < β → ∀ᶠ s in 𝓝[>] (0:ℝ), Tuning H g L M r β s

variable [GoodMetric X]

lemma Accuracy.wide {p : Pane H g} {α} (ha : Accuracy p α)
    (hs : Slides H) (hd : Depth H δ) (hl : 2*r/δ ≤ L.w) (hm : 2*r/α ≤ M.w) :
    Wide H g L M r := by
  refine ⟨mild p, fun β hβ => ?_⟩
  let K := atWidth e (half_pos hβ)
  let t := min δ α
  have tp := lt_min hd.pos ha.1
  obtain ⟨η,hη,h⟩ := ha.samples hs L M ((div_le_iff₀' ha.1).mp hm)
    (hd.mono tp (min_le_left ..)) (min_le_right ..) K.wp
  rw [show β = 2*K.w by simp [K]; ring]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds tp),
    eventually_nhdsWithin_of_eventually_nhds (muted L M K hη)]
    with s hs (hst : s ≤ t) hm'
  exact tuning (mild p) hd hl hs (hst.trans (min_le_left ..)) hst hη hm' h


lemma wider (score : Score) (hp : Portable H g) (L M : Run e) (r : ℝ) :
    ∃ N : Run e, L.w < N.w ∧ M.w < N.w ∧ Wide H g N N r := by
  obtain ⟨p⟩ := hp.pane
  obtain ⟨α,ha⟩ := accuracy p
  obtain ⟨δ,hd⟩ := exists_depth H
  obtain ⟨w,hw⟩ := exists_gt (max (max L.w M.w) (max (2*r/δ) (2*r/α)))
  simp only [max_lt_iff] at hw
  obtain ⟨⟨l,m⟩,l',m'⟩ := hw
  refine ⟨atWidth e (L.wp.trans l), by simpa, by simpa, ha.wide (score.slides H) hd
    (by simpa using l'.le) (by simpa using m'.le)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
