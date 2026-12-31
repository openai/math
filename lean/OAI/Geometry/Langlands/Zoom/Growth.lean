module

public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Growth lemma for zooming two chords

As two points approach their common origin along chords, we need an **upper**
bound on rank of their join. (The other direction is formal from residue.)

For level s write W for the join of two lattices below the origin,
the two endpoint contacts at that level. Its zero-atom rank controls the
increase of the zoomed join between levels s and s+δ. We telescope, comparing
with the call curve of the predicted velocity of that join, shifted by δ.
The truncation error vanishes at high levels by either chord.
-/

noncomputable section

namespace OAI.Geometry.Langlands.Zoom

open NumberTheory.Langlands

open _root_.Filter Set Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X]
variable [BTMetric X] [BT.Flat X]

public theorem interp_gap_le (o x y : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    gap (interp o x t) (interp o y t) ≤ t * gap x y := by
  unfold gap
  rw [BT.rk_interp _ _ ht ht']
  have e := rk_mono (le_inf (BT.interp_mono (le_refl o) (inf_le_left (a := x) (b := y)) t)
    (BT.interp_mono le_rfl inf_le_right t))
  rw [BT.rk_interp _ _ ht ht'] at e
  linarith

public theorem interp_shift_right (o y : X) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp o (shift y s) t = shift (interp o y t) (t * s) := by
  simpa using BT.interp_shift_shift o y ht ht' 0 s


/-- Lower prefix inclusion. -/
public theorem prefix_interp (o x : X) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shift (o ⊓ shift x (-s)) (t * s) ≤ interp o x t := by
  rw [shift_inf, shift_shift, show -s + t * s = t * s - s by ring]
  exact (BT.isLUB_interp o x ht ht').1 (mem_range_self s)

private def rung (o x : X) (s t : ℝ) :=
  interp o x t ⊓ shift o (t * s)

private theorem rung_le (o x : X) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    rung o x b t ≤ rung o x a t ⊔ shift (o ⊓ shift x (-a)) (t * b) := by
  have h := BT.monotone_apt o x (show
      ((0 : Ramp).mix .id t ⊓ .const (t * b)) ≤
      ((0 : Ramp).mix .id t ⊓ .const (t * a)) ⊔
        ((0 : Ramp) ⊓ (Ramp.id.add (-a))).add (t * b)
      from ?_)
  · simpa only [BT.apt_sup, BT.apt_add, BT.apt_inf, BT.apt_mix, BT.apt_zero, BT.apt_id,
      BT.apt_const, rung] using h
  intro p
  simp only [Ramp.inf_apply, Ramp.mix_apply _ _ ht ht', Ramp.id_apply, Ramp.const_apply,
    Ramp.zero_apply, Ramp.sup_apply, Ramp.add_apply, mul_zero, zero_add]
  rcases le_total p a with l|l
  · exact le_max_of_le_left (le_min (min_le_left ..)
      ((min_le_left ..).trans (mul_le_mul_of_nonneg_left l ht)))
  rw [min_eq_left (by linarith : 0 ≤ p + -a), zero_add]
  exact le_max_of_le_right (min_le_right ..)


private def stage (o x y : X) (f s t : ℝ) :=
  shift o (t * f) ⊔ (rung o x s t ⊔ rung o y s t)

omit [BT X] [MetricSpace X] [BTMetric X] [BT.Flat X] in
private theorem step_rank {F A B U V : X} (h : U ≤ V)
    (a : U ≤ A) (c : F ≤ A) (b : B ≤ A ⊔ V) :
    rk B - rk A ≤ gap V F - gap U F := by
  calc
    _ ≤ rk (V ⊔ A) - rk A := sub_le_sub_right
      (rk_mono (b.trans (sup_comm _ _).le)) _
    _ = gap V A := (gap_eq ..).symm
    _ ≤ gap V (U ⊔ F) := gap_anti_right (sup_le a c) _
    _ = _ := by rw [gap_eq, gap_eq V F, gap_eq U F, ← sup_assoc, sup_eq_left.mpr h]; ring

@[expose] public def clash (o x y : X) (s : ℝ) :=
  (o ⊓ shift x (-s)) ⊔ (o ⊓ shift y (-s))

private theorem step_stage (o x y : X) (f : ℝ) {a b t : ℝ} (h : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    rk (stage o x y f b t) - rk (stage o x y f a t) ≤
      gap (shift (clash o x y a) (t * (b-f))) o - gap (shift (clash o x y a) (t * (a-f))) o := by
  have e (u : ℝ) : gap (shift (clash o x y a) (t * (u-f))) o =
      gap (shift (clash o x y a) (t * u)) (shift o (t * f)) := by
    rw [← gap_shift_shift _ _ (t * f), shift_shift, mul_sub, sub_add_cancel]
  rw [e, e]
  unfold stage
  apply step_rank (shift_mono_right _ (mul_le_mul_of_nonneg_left h ht)) _ le_sup_left
  · rw [clash, shift_sup]
    refine sup_le (le_sup_of_le_left le_sup_left) (sup_le ?_ ?_)
    · exact (rung_le o x a b ht ht').trans (sup_le_sup (le_sup_of_le_right le_sup_left)
        le_sup_left)
    exact (rung_le o y a b ht ht').trans (sup_le_sup (le_sup_of_le_right le_sup_right)
      le_sup_right)
  rw [clash, shift_sup]
  exact le_sup_of_le_right (sup_le_sup
    (le_inf (prefix_interp o x a ht ht') (shift_mono_left _ inf_le_left))
    (le_inf (prefix_interp o y a ht ht') (shift_mono_left _ inf_le_left)))

private theorem stage_loss (o x y : X) (f s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    rk (interp o x t ⊔ interp o y t) - rk (stage o x y f s t) ≤
      t * (gap x (shift o s) + gap y (shift o s)) := by
  have := BT.cat X
  have e (z : X) : gap (interp o z t) (rung o z s t) ≤ t * gap z (shift o s) := by
    have e := interp_gap_le o z (shift o s) ht ht'
    rw [interp_shift_right _ _ _ ht ht', interp_self] at e
    simpa only [gap, rung, ← inf_assoc, inf_idem] using e
  calc
    _ ≤ gap (interp o x t ⊔ interp o y t) (stage o x y f s t) :=
      sub_le_sub_left (rk_mono inf_le_right) _
    _ ≤ gap (interp o x t ⊔ interp o y t) (rung o x s t ⊔ rung o y s t) :=
      gap_anti_right le_sup_right _
    _ ≤ gap (interp o x t) (rung o x s t) + gap (interp o y t) (rung o y s t) :=
      (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (e x) (e y)

variable {o x y : X} {A c : ℝ → ℝ}

private theorem telescope
    (ha : ∀ s, ∀ l : ℝ, 0 ≤ l → Tendsto (fun t =>
      gap (shift (clash o x y s) (t * l)) o / t) (𝓝[>] 0) (𝓝 (l * A s)))
    (hc : ∀ s δ, 0 < δ → δ * A s ≤ c (s - δ) - c s)
    {δ : ℝ} (hδ : 0 < δ) (f : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (rk (stage o x y f (f + n*δ) t) - rk o) / t ≤
        BT.mass X * f + c (f-δ) - c (f + n*δ-δ) + ε := by
  induction n generalizing ε with
  | zero =>
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Nat.cast_zero, zero_mul, add_zero, stage,
      sup_eq_left.mpr (sup_le inf_le_right inf_le_right), rk_shift, add_sub_cancel_left,
      show BT.mass X * (t * f) = t * (BT.mass X * f) by ring,
      mul_div_cancel_left₀ _ ht.ne']
    linarith
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    let s := f + n*δ
    change ∀ᶠ t in _, (rk (stage o x y f (s + δ) t) - rk o) / t ≤
      BT.mass X * f + c (f-δ) - c (s + δ - δ) + ε
    have h₁ : 0 ≤ s - f := by rw [show s - f = n*δ by dsimp [s]; ring]; positivity
    have h₂ := (ha s (s+δ-f) (by linarith)).sub (ha s (s-f) h₁)
    rw [show (s+δ-f) * A s - (s-f) * A s = δ * A s by ring] at h₂
    filter_upwards [ih (ε/2) (by positivity),
      h₂.eventually (gt_mem_nhds (show δ * A s < δ * A s + ε/2 by linarith)),
      Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
      with t hi (hu : _ - _ < δ * A s + ε/2) ht
    rw [add_sub_cancel_right]
    rw [← sub_div] at hu
    calc
      _ = (rk (stage o x y f s t) - rk o) / t +
        (rk (stage o x y f (s + δ) t) - rk (stage o x y f s t)) / t := by ring
      _ ≤ (BT.mass X * f + c (f-δ) - c (s-δ) + ε/2) + (δ * A s + ε/2) :=
        add_le_add hi ((div_le_div_of_nonneg_right
          (step_stage o x y f (by linarith) ht.1.le ht.2) ht.1.le).trans hu.le)
      _ ≤ _ := by linarith [hc s δ hδ]


public theorem upper
    (ha : ∀ s, ∀ l : ℝ, 0 ≤ l → Tendsto (fun t =>
      gap (shift (clash o x y s) (t * l)) o / t) (𝓝[>] 0) (𝓝 (l * A s)))
    (hc : ∀ s δ, 0 < δ → δ * A s ≤ c (s - δ) - c s)
    (hc' : ∀ s, 0 ≤ c s)
    {m : ℝ} (hm : Tendsto (fun s => BT.mass X * s + c s) atBot (𝓝 m))
    (hgap : ∀ z, Tendsto (fun s => gap z (shift o s)) atTop (𝓝 0))
    (M : ℝ) (hM : m < M) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (rk (interp o x t ⊔ interp o y t) - rk o) / t < M := by
  let ε := (M - m) / 4
  have hε : 0 < ε := div_pos (by linarith) (by norm_num)
  obtain ⟨u, hu⟩ := (hm.eventually (gt_mem_nhds (show m < m + ε by linarith))).exists
  have : Tendsto (fun δ => BT.mass X * δ) (𝓝[>] 0) (𝓝 0) := by
    rw [show 𝓝 (0 : ℝ) = 𝓝 (BT.mass X * 0) by simp]
    exact tendsto_const_nhds.mul nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hmass⟩ : ∃ δ : ℝ, 0 < δ ∧ BT.mass X * δ < ε :=
    ((eventually_mem_nhdsWithin).and (this.eventually (gt_mem_nhds hε))).exists
  let f := u + δ
  have hf : BT.mass X * f + c (f - δ) < m + 2*ε := by
    dsimp [f]
    rw [add_sub_cancel_right, mul_add]
    linarith
  have hv : Tendsto (fun n : ℕ => f + n*δ) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    exact ((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually
      (eventually_ge_atTop (a-f))).mono fun _ h => sub_le_iff_le_add'.mp h
  obtain ⟨n, hn⟩ := (((hgap x).add (hgap y)).comp hv |>.eventually
    (gt_mem_nhds (show 0 + 0 < ε by simpa))).exists
  filter_upwards [telescope ha hc hδ f n ε hε, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    with t hi ht
  let K := stage o x y f (f + n*δ) t
  calc
    _ = (rk K - rk o) / t + (rk (interp o x t ⊔ interp o y t) - rk K) / t := by ring
    _ < (BT.mass X * f + c (f-δ) - c (f+n*δ-δ) + ε) + ε :=
      add_lt_add_of_le_of_lt hi ((div_lt_iff₀' ht.1).mpr
        ((stage_loss o x y f _ ht.1.le ht.2).trans_lt
        (mul_lt_mul_of_pos_left hn ht.1)))
    _ ≤ M := by linarith only [hc' (f+n*δ-δ), hf, show ε = (M-m)/4 from rfl]

open MeasureTheory

public theorem dist_lim {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
    {f : X → Y} (hf : ∀ x a, f (shift x a) = shift (f x) a)
    (hl : ∀ x y, Tendsto (fun t => gap (interp o x t) (interp o y t) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (gap (f x) (f y)))) (x y : X) :
    Tendsto (fun t => dist (interp o x t) (interp o y t) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (d₂ (f x) (f y))) := by
  have h : Ioc (0:ℝ) 1 ∈ (𝓝[>] (0 : ℝ)) := Ioc_mem_nhdsGT zero_lt_one
  have hsq (x y : X) : Tendsto
      (fun t => sqGap (interp o x t) (interp o y t) / t ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (sqGap (f x) (f y))) := by
    suffices Tendsto (fun t => ∫ s in Ioi 0,
        gap (interp o x t) (shift (interp o y t) (t*s)) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioi 0, gap (f x) (shift (f y) s))) by
      apply (this.const_mul 2).congr'
      filter_upwards [h] with t ht
      rw [integral_div, ← mul_div_assoc, ← sqGap_div _ _ ht.1]
      ring
    refine tendsto_integral_filter_of_dominated_convergence (fun s => gap x (shift y s))
      (Eventually.of_forall fun t => ?_) ?_ (integrableOn_gap_shift ..)
      (Eventually.of_forall fun s => ?_)
    · exact (((continuous_gap_shift ..).comp (continuous_const.mul continuous_id')).div_const
        t).aestronglyMeasurable
    · filter_upwards [h] with t ht
      exact Eventually.of_forall fun s => by
        rw [Real.norm_of_nonneg (div_nonneg (gap_nonneg ..) ht.1.le), div_le_iff₀' ht.1,
          ← interp_shift_right _ _ _ ht.1.le ht.2]
        exact interp_gap_le _ _ _ ht.1.le ht.2
    · rw [← hf]
      apply (hl x (shift y s)).congr'
      filter_upwards [h] with t ht
      rw [interp_shift_right _ _ _ ht.1.le ht.2]
  rw [← Real.sqrt_sq (d₂_nonneg ..), d₂_sq]
  apply (((hsq x y).add (hsq y x)).sqrt).congr'
  filter_upwards [h] with t ht
  rw [← add_div, ← d₂_sq, ← dist_eq_d₂, ← div_pow, Real.sqrt_sq
    (div_nonneg dist_nonneg ht.1.le)]

end OAI.Geometry.Langlands.Zoom
