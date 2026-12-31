module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Strip engine

Finishes the proof of `StripAPI`. Estimates for label costs; then the
adiabatic application.

## Estimates for label costs

We use the label space estimates of `Transport` to derive

* the thin-set estimate for the zeroth moment (fixed strip width);
* weak comparison for the radial moments with arbitrarily small constant
  (for all small strip widths).

All small widths here, not necessarily from slowed trajectories.
The comparison works with arbitrary precision δ, through the ε-width
scale or much smaller.

We organize uniform estimates by big O in the ultrapower. Integrate
using nonnegative envelopes of controlled mass in label space; one
choice of envelope uses `β`, the other charges the first moment in a
narrow interval via the area formula. Thus, in particular, for thin
sets we needn't assert any bound at points for the zeroth moment;
we have only weak control across a strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll RealArith

section
open scoped Ultra.Grow

open Set Filter
open scoped Topology ContDiff FastInstances
open MeasureTheory Ultra

/-! ### Envelopes -/

structure Envelope (s : Hy (Set Plane)) (g : Hy (Plane → ℝ)) (Z : Hy ℝ) : Prop where
  meas : Ev (MeasurableSet s)
  int : Ev (IntegrableOn g s)
  pos : Ev (∀ w ∈ s, 0 ≤ g w)
  total : (∫ w in s, g w) ≲ Z

namespace Envelope

variable {s : Hy (Set Plane)} {f g : Hy (Plane → ℝ)} {Z Y : Hy ℝ}

lemma bigger (hf : Envelope s f Z) (h : Z ≲ Y) : Envelope s f Y :=
  ⟨hf.meas,hf.int,hf.pos,hf.total.trans h⟩

lemma add (hf : Envelope s f Z) (hg : Envelope s g Z) :
    Envelope s (fun w => f w + g w) Z :=
  ⟨hf.meas,filter_all _ => (¡hf.int).integrable.add ¡hg.int,
    filter_all _ => fun _ hw => add_nonneg ((¡hf.pos) _ hw) ((¡hg.pos) _ hw),
    .trans (.of_ev_eq (filter_all _ => integral_add ¡hf.int ¡hg.int)) (hf.total.add hg.total)⟩

lemma scale (hf : Envelope s f Z) (hy : Ev (0 ≤ Y)) :
    Envelope s (fun w => Y*f w) (Y*Z) :=
  ⟨hf.meas,filter_all _ => (¡hf.int).integrable.const_mul _,
    filter_all _ => fun _ hw => mul_nonneg ¡hy ((¡hf.pos) _ hw),
    .trans (.of_ev_eq (filter_all _ => integral_const_mul _ _)) ((Bound.refl _).mul hf.total)⟩

lemma estimate (hg : Envelope s g Z) (hf : Ev (IntegrableOn f s)) {r : ℝ} (hr : 0 < r)
    (h : Ev (∀ w ∈ s, |f w| ≤ r * |g w|)) :
    Ev (|∫ w in s, f w| ≤ r * |∫ w in s, g w|) := by
  filter_upwards [hg.meas,hg.int,hg.pos,hf,h] with _ hm hi hp hf h
  calc
    _ ≤ ∫ w in s, |f w| := abs_integral_le_integral_abs
    _ ≤ ∫ w in s, r*g w := setIntegral_mono_on hf.integrable.abs (hi.integrable.const_mul _)
      hm (fun w hw => by simpa only [abs_of_nonneg (hp w hw)] using h w hw)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hr.le

lemma bound (hg : Envelope s g Z) (hf : Ev (IntegrableOn f s))
    (h : ∀ w : Hy Plane, Ev (w ∈ s) → f w ≲ g w) : (∫ w in s, f w) ≲ Z := by
  obtain ⟨C,hC,hh⟩ := uniformizeBound (fun w => w ∈ s) f g h
  exact .trans ⟨C,hC,hg.estimate hf hC hh⟩ hg.total

lemma little (hg : Envelope s g Z) (hf : Ev (IntegrableOn f s))
    (h : ∀ w : Hy Plane, Ev (w ∈ s) → f w ≺₀ g w) : (∫ w in s, f w) ≺₀ Z :=
  .trans_bound (fun _ hr => hg.estimate hf hr
    (ev_forall.mpr fun w => ev_imp.mpr fun hw => h w hw hr)) hg.total

lemma triple {g₁ g₂ g₃ : Hy (Plane → ℝ)}
    (h₁ : Envelope s g₁ Z) (h₂ : Envelope s g₂ Z) (h₃ : Envelope s g₃ Z)
    (hf : Ev (IntegrableOn f s))
    (h : ∀ w : Hy Plane, Ev (w ∈ s) → ∀ W : Hy ℝ,
      g₁ w ≲ W → g₂ w ≲ W → g₃ w ≲ W → f w ≲ W) :
    (∫ w in s, f w) ≲ Z := by
  refine ((h₁.add h₂).add h₃).bound hf (fun w hw => ?_)
  have h₁ : Ev (0 ≤ g₁ w) := filter_all _ => (¡h₁.pos) _ ¡hw
  have h₂ : Ev (0 ≤ g₂ w) := filter_all _ => (¡h₂.pos) _ ¡hw
  have h₃ : Ev (0 ≤ g₃ w) := filter_all _ => (¡h₃.pos) _ ¡hw
  apply h w hw <;> ugrow [h₁,h₂,h₃]

end Envelope

lemma hit_apart {b B : ℝ} {ε : Hy ℝ} {C : Hy (ℝ → ℝ)} {v : Hy Pot} {a : Hy Side}
    {p : Hy Phase} {l : Hy Lane} {t : Hy ℝ}
    (h : Ev (Fine b ε C B v)) (he : 1 ≲ ε)
    (hp : Ev (Hit b ε C a v p l t)) (ht : t-p.1.1 ≲ 1) :
    1 ≲ p.2 := by
  obtain ⟨K,hk⟩ := bound_one_iff.mp ht
  have hu : Ev (|v.U p t| ≤ |p.2| * Real.exp (2*(B*K))) :=
    filter_all _ => (¡h).good.U_le ¡hk
  have hi : Ev (lo b ε l ^ 2 ≤ v.U p t) := filter_all _ => (¡hp).inj.1
  have hs : Ev (ε ≤ M b * lo b ε l) := by
    filter_upwards [h] with _ h
    apply le_trans _ (h.scale_lo l)
    cases l
    · rw [scale]; rarith [h.tiny]
    · exact le_rfl
  have hp : Ev (0 < ε) := filter_all _ => (¡h).pos
  ugrow [hu,hi,hs,hp,he]

def Flight (b A B : ℝ) (c : Hy Bench) (v : Hy Pot) (g : Hy Gas) :=
  Ev (Run b A B c v g)

variable {b A B : ℝ} {c : Hy Bench} {v : Hy Pot} {g : Hy Gas} {J : Hy (Set ℝ)}

namespace Flight

variable (h : Flight b A B c v g)
include h

lemma run : Ev (Run b A B c v g) := h

lemma eps_pos : Ev (0 < c.ε) := filter_all _ => (¡h.run).pos

lemma eps : c.ε ≲ 1 :=
  bound_one_iff.mpr ⟨_, filter_all _ => (abs_of_pos ¡h.eps_pos).trans_le (¡h.run).tiny⟩

lemma budget (l : Lane) :
    Envelope (labels b c.ε l) (β c.ε l) c.ε where
  meas := filter_all _ => meas_labels ..
  int := filter_all _ => int_β ..
  pos := filter_all _ => fun _ _ => ((¡h.run).β_pos ..).le
  total := Bound.of_at _
    (filter_all _ => ((¡h.run).β_total l).trans_eq (congrArg (_ * ·) (abs_of_pos ¡h.eps_pos).symm))

lemma charged (hj : Ev (IsCompact J)) (hs : Ev (J ⊆ c.seg)) (l : Lane) :
    Envelope (labels b c.ε l) (c.cost v 1 J (fun _ => 1) l) (volume.real J) where
  meas := filter_all _ => meas_labels ..
  int := filter_all _ => (¡h.run).int_cost _ ¡hj ¡hs continuous_const _
  pos := filter_all _ => fun _ hw => (¡h.run).cost_nonneg _ _ hw
  total := Bound.of_at (ceiling b A) (filter_all _ =>
    ((¡h.run).charge ¡hj ¡hs _).trans_eq (by rw [abs_of_nonneg measureReal_nonneg,mul_comm]))

lemma scale_pos (l : Lane) : Ev (0 < scale c.ε l) :=
  filter_all _ => ((¡h.run).scale_mem l).1

lemma scaled (l : Lane) : c.ε ≲ scale c.ε l :=
  .of_le (filter_all _ => (¡h.eps_pos).le) (filter_all _ => (¡h.run).ε_scale l)

variable {w : Hy Plane} {l : Lane} (hw : Ev (w ∈ labels b c.ε l))
include hw

lemma momentum_pos : Ev (0 < (c.land v l w).2) :=
  filter_all _ => (¡h.run).positive_land ¡hw

lemma momentum : (c.land v l w).2 ≲ 1 :=
  bound_one_iff.mpr ⟨_, filter_all _ =>
    (abs_of_pos ¡(h.momentum_pos hw)).trans_le ((¡h.run).momentum_le ((¡h.run).landed ¡hw))⟩

lemma sample : c.sample l w ≲ (scale c.ε l)⁻¹ := by
  have hs : scale c.ε l ^ 2 * c.sample l w ^ 2 ≲ 1 :=
    bound_one_iff.mpr ⟨_, filter_all _ =>
      (abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_le ((¡h.run).sample ¡hw)⟩
  ugrow [hs,h.scale_pos l]

lemma flux : c.flux v l w ≲ scale c.ε l := by
  have hf : Ev (0 ≤ c.flux v l w) := filter_all _ => abs_nonneg _
  have hs := show Ev (c.flux v l w ≤ _ * scale c.ε l) from
    filter_all _ => (¡h.run).flux ¡hw
  ugrow [hf,hs]

lemma loss : c.loss v l w * (1 + |w.1|) ≲ Real.exp ((-1/4)*w.1) := by
  have hf : Ev (0 ≤ c.loss v l w) := filter_all _ => (Real.exp_pos _).le
  have hs := show Ev (c.loss v l w * (1 + |w.1|) ≤ _ * Real.exp ((-1/4)*w.1)) from
    filter_all _ => (¡h.run).loss ¡hw
  ugrow [hf,hs]

lemma weighted : c.mass v l w * (1 + |w.1|) ≲ β c.ε l w := by
  unfold Bench.mass β
  ugrow [h.sample hw, h.flux hw, h.loss hw, h.scale_pos l]

lemma mass : c.mass v l w ≲ β c.ε l w := by ugrow [h.weighted hw]

/-! ### Thin sets -/

lemma appreciable (he : 1 ≲ c.ε) (ht : w.1 ≲ 1) : 1 ≲ (c.land v l w).2 :=
  hit_apart (filter_all _ => (¡h.run).toFine) he (filter_all _ => (¡h.run).landed ¡hw)
    (by simpa only [Bench.obs,add_sub_cancel_left])

lemma thin_point (he : 1 ≲ c.ε) {z : Hy ℝ} (hz : Ev (0 < z)) (hz' : z ≺ 1) :
    c.cost v 0 J (fun _ => 1) l w ≺₀
    β c.ε l w + z⁻¹ * c.cost v 1 J (fun _ => 1) l w := by
  have hp : Ev (0 < β c.ε l w) := filter_all _ => (¡h.run).β_pos ..
  have hm : Ev (0 ≤ c.mass v l w) := filter_all _ => c.mass_nonneg ..
  have hi : Ev (J.indicator (fun _ => (1:ℝ)) (c.land v l w).1 = 0 ∨
      J.indicator (fun _ => (1:ℝ)) (c.land v l w).1 = 1) := by
    filter_upwards; intro _; unfold indicator; split <;> simp
  unfold Bench.cost
  by_cases ht : w.1 ≲ 1
  · ugrow [hi,hp,hm,h.momentum_pos hw,h.appreciable hw he ht,hz,hz']
  · ugrow [hi,hp,hm,h.momentum_pos hw,h.weighted hw,ht,hz]

omit hw

lemma area (n) (hj : Ev (IsCompact J)) (hs : Ev (J ⊆ c.seg))
    {f : Hy (ℝ → ℝ)} (hf : Ev (Continuous f)) :
    Ev ((∫ y in J, f y * μ g n c.s y) =
      ∑ l, ∫ w in labels b c.ε l, c.cost v n J f l w) :=
  filter_all _ => (¡h.run).area n ¡hj ¡hs ¡hf

lemma int (n) (hj : Ev (IsCompact J)) (hs : Ev (J ⊆ c.seg))
    {f : Hy (ℝ → ℝ)} (hf : Ev (Continuous f)) (l) :
    Ev (IntegrableOn (c.cost v n J f l) (labels b c.ε l)) :=
  filter_all _ => (¡h.run).int_cost n ¡hj ¡hs ¡hf _

lemma thin_radial (he : 1 ≲ c.ε)
    (hj : Ev (IsCompact J)) (hs : Ev (J ⊆ c.seg))
    (hz : Ev (0 < volume.real J)) (hz' : volume.real J ≺ 1) :
    (∫ y in J, μ g 0 c.s y) ≺₀ 1 := by
  have hf : Ev (Continuous (fun _ : ℝ => (1:ℝ))) := filter_all _ => continuous_const
  have e := h.area 0 hj hs hf
  simp only [one_mul] at e
  refine (Bound.of_ev_eq e).trans_little (.sum fun l _ => ?_)
  have hq := (h.charged hj hs l).scale (filter_all _ => (inv_pos.mpr ¡hz).le)
  exact (((h.budget l).bigger h.eps).add (hq.bigger (by ugrow []))).little
    (h.int _ hj hs hf l) (fun _ hw => h.thin_point hw he hz hz')

end Flight

lemma abs_interval (x y : ℝ) (f : ℝ → ℝ) :
    |∫ t in x..y, f t| = |∫ t in uIcc x y, f t| := by
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,uIcc,integral_Icc_eq_integral_Ioc]
  rfl

lemma length (x y : ℝ) : volume.real (uIcc x y) = |x-y| := by
  rw [uIcc,Real.volume_real_Icc,max_sub_min_eq_abs,max_eq_left (abs_nonneg _),abs_sub_comm]

lemma seg_interval {c : Bench} {x y} (hx : x ∈ c.seg) (hy : y ∈ c.seg) :
    uIcc x y ⊆ c.seg :=
  fun _ hz => c.mem.mpr (abs_between hz (c.mem.mp hx) (c.mem.mp hy))

lemma Flight.thin (h : Flight b A B c v g) (he : 1 ≲ c.ε) {x y : Hy ℝ}
    (hx : Ev (x ∈ c.seg)) (hy : Ev (y ∈ c.seg)) (hn : Near (𝓝 0) (x-y)) :
    Near (𝓝 0) (∫ t in x..y, μ g 0 c.s t) := by
  rw [near_zero_iff, ← little_one_iff]
  by_cases e : Ev (x=y)
  · refine (Bound.of_ev_eq ?_).trans_little Little.zero
    filter_upwards [e] with _ e
    rw [e,intervalIntegral.integral_same]
  have ep : Ev (0 < volume.real (uIcc x y)) := by
    filter_upwards [ev_not.mpr e] with _ e
    rw [length]; exact abs_pos.mpr (sub_ne_zero.mpr e)
  refine (Bound.of_abs_le (filter_all _ => (abs_interval ..).le)).trans_little
    (h.thin_radial he (filter_all _ => isCompact_uIcc)
      (filter_all _ => seg_interval ¡hx ¡hy) ep ?_)
  simp only [length]
  ugrow [near_zero_iff.mp hn]

/-! ### Paired comparison -/

/-- Two label quantities at scale A, differing at scale δ*A. -/
structure Sync (δ x x' A : Hy ℝ) : Prop where
  left : x ≲ A
  right : x' ≲ A
  diff : x-x' ≲ δ*A

namespace Sync

variable {δ x x' y y' X Y : Hy ℝ}

lemma same (δ : Hy ℝ) (h : x ≲ X) : Sync δ x x X :=
  ⟨h,h,by simpa only [sub_self] using (Bound.zero (y:=δ*X))⟩

lemma mul (h : Sync δ x x' X) (g : Sync δ y y' Y) :
    Sync δ (x*y) (x'*y') (X*Y) := by
  refine ⟨h.left.mul g.left,h.right.mul g.right,?_⟩
  calc
    _ ≲ (x-x')*y + x'*(y-y') := .of_ev_eq (by filter_upwards; intro _; ring)
    _ ≲ _ := by ugrow [h.diff,g.diff,h.right,g.left]

lemma bigger (h : Sync δ x x' X) (hb : X ≲ Y) :
    Sync δ x x' Y :=
  ⟨h.left.trans hb,h.right.trans hb,h.diff.trans ((Bound.refl _).mul hb)⟩

lemma div_const (h : Sync δ x x' X) (z : ℝ) :
    Sync δ (x/z) (x'/z) X := by
  simp only [div_eq_mul_inv]
  exact (h.mul (same _ (Bound.const _))).bigger (by ugrow [])

lemma low_pow {n : ℕ} (hn : n ≤ 1) (h : Sync δ x x' 1) :
    Sync δ (x^n) (x'^n) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simp only [pow_zero]; exact .same δ .rfl
  · obtain rfl := le_antisymm hn hn'
    simpa only [pow_one]

end Sync

def test (n : ℕ) (y : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x * (y-x)^(1-n)

namespace Bench

variable (c : Bench)

/-- interval, and its clipped end -/
def path (y : ℝ) := uIcc c.anchor y

def clip (y r : ℝ) := c.path y ∩ Icc (y-r) (y+r)

def tested (v : Pot) (n : ℕ) (y : ℝ) (f : ℝ → ℝ) :=
  c.cost v n (c.path y) (test n y f)

def reserve (v : Pot) (y r : ℝ) :=
  c.cost v 1 (c.clip y r) (fun _ => 1)

end Bench

structure Duel (b A B L : ℝ) (c : Hy Bench) (v v' : Hy Pot) (g g' : Hy Gas)
    (δ : Hy ℝ) : Prop where
  left : Flight b A B c v g
  right : Flight b A B c v' g'
  paired : Ev (Paired c.D L δ v v')
  rate : 0 ≤ L
  narrow : c.ε ≺ 1

def radius (b L ε δ : ℝ) := gainK b * ε * (mark L * δ)

namespace Duel

variable {L : ℝ} {v' : Hy Pot} {g' : Hy Gas} {δ : Hy ℝ} (h : Duel b A B L c v v' g g' δ)
include h

lemma nonneg : Ev (0 ≤ δ) := filter_all _ => (¡h.paired).nonneg

lemma symm : Duel b A B L c v' v g' g δ :=
  ⟨h.right,h.left,filter_all _ => (¡h.paired).symm,h.rate,h.narrow⟩

variable {l : Lane} {w : Hy Plane} (hw : Ev (w ∈ labels b c.ε l))
include hw

lemma close : Ev (Close b c v v' l w (mark L * δ)) := by
  have he : B * gainK b * c.ε ≺ 1 := by ugrow [h.narrow]
  have hε : Ev (B * gainK b * c.ε ≤ 1/2) :=
    (near_zero_iff.mpr he).mem (ge_mem_nhds (by norm_num))
  exact filter_all _ => (¡h.left.run).close ¡h.right.run ¡h.paired h.rate ¡hε ¡hw

lemma lands :
    (c.land v l w).1 - (c.land v' l w).1 ≲ δ := by
  have hd : Ev (|(c.land v l w).1 - (c.land v' l w).1| ≤ _ * c.ε * (_ * δ)) :=
    filter_all _ => (¡(h.close hw)).y
  ugrow [hd,h.narrow]

lemma momentum : Sync δ (c.land v l w).2 (c.land v' l w).2 1 := by
  refine ⟨h.left.momentum hw,h.right.momentum hw,?_⟩
  have hd : Ev (|(c.land v l w).2 - (c.land v' l w).2| ≤ _ * c.ε * (_ * δ)) :=
    filter_all _ => (¡(h.close hw)).u
  ugrow [hd,h.narrow]

lemma flux : Sync δ (c.flux v l w) (c.flux v' l w) (scale c.ε l) := by
  refine ⟨h.left.flux hw,h.right.flux hw,?_⟩
  have hd : Ev (|c.flux v l w - c.flux v' l w| ≤ _ * c.ε * (_ * δ)) :=
    filter_all _ => (¡(h.close hw)).flux
  ugrow [hd,h.left.scaled l]

lemma loss : Sync δ (c.loss v l w) (c.loss v' l w) (Real.exp ((-1/4)*w.1)) := by
  have hv := h.left.loss hw
  have hv' := h.right.loss hw
  refine ⟨by ugrow [hv],by ugrow [hv'],?_⟩
  have hd : Ev (|c.logU v l w - c.logU v' l w| ≤ _ * δ * |w.1|) :=
    filter_all _ => (¡(h.close hw)).logs
  have he : Ev (|c.loss v l w - c.loss v' l w| ≤
      (c.loss v l w + c.loss v' l w) * |c.logU v l w - c.logU v' l w|) := by
    filter_upwards; intro _
    unfold Bench.loss
    apply (exp_sub_le ..).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  ugrow [he,hd,hv,hv']

lemma mass : Sync δ (c.mass v l w) (c.mass v' l w) (β c.ε l w) := by
  unfold Bench.mass β
  exact ((((Sync.same δ ((h.left.sample hw).pow 2)).mul (h.flux hw)).mul
    (h.loss hw)).div_const 2).bigger (by ugrow [h.left.scale_pos l])

end Duel

/-! ### Clipping

A label can cross the end of the test interval in going from one
geometry to the other; it cannot cross the anchor. In the crossing
case we pay

* directly by δ β at n=0 (test vanishes at end);
* by charging μ₁ on a clipped end interval at n=1.

Thus the envelope for the difference has small *total* mass.
-/

lemma end_between {x x' a y : ℝ} (hx : x ∈ uIcc a y) (hx' : x' ∉ uIcc a y)
    (ha : a ∉ uIcc x x') : |y-x| ≤ |x-x'| := by
  have hb : y ∈ uIcc x x' := by
    simp only [mem_uIcc] at *
    grind
  rw [abs_sub_comm x x']
  rarith [between hb, abs_nonneg (x'-y)]

namespace Bench

variable (c : Bench)

lemma clip_compact (y r) : IsCompact (c.clip y r) :=
  isCompact_uIcc.inter_right isClosed_Icc

lemma clip_length (y r) : volume.real (c.clip y r) ≤ 2*|r| := by
  refine (measureReal_mono inter_subset_right isCompact_Icc.measure_ne_top).trans ?_
  rw [Real.volume_real_Icc]
  exact max_le (by rarith [le_abs_self r]) (by positivity)

end Bench

lemma shift_anchor {c : Bench} {x x' : ℝ} (ha : c.anchor ∈ uIcc x x') :
    sign c.a * c.ε ∈ uIcc (x-c.C c.s) (x'-c.C c.s) := by
  rw [mem_uIcc] at *
  change _ ∧ _ ∨ _ ∧ _ at ha
  dsimp [Bench.anchor,Bench.D,box,onEdge] at ha
  exact ha.imp (fun ⟨h,h'⟩ => ⟨by rarith [h],by rarith [h']⟩)
    (fun ⟨h,h'⟩ => ⟨by rarith [h],by rarith [h']⟩)

lemma Run.cover_end {c : Bench} {v v' g g' y l w}
    (h : Run b A B c v g) (h' : Run b A B c v' g') (hw : w ∈ labels b c.ε l)
    (hx : (c.land v l w).1 ∈ c.path y)
    (hx' : (c.land v' l w).1 ∉ c.path y) :
    |y-(c.land v l w).1| ≤ |(c.land v l w).1-(c.land v' l w).1| := by
  refine end_between hx hx' fun ha => ?_
  have he : (c.land v l w).1 = (c.land v' l w).1 :=
    sub_left_inj.mp (h.no_cross h'.toFine (h.landed hw) (h'.landed hw) rfl (shift_anchor ha))
  exact hx' (he ▸ hx)

namespace Bench
variable {c : Bench} {v : Pot} {l : Lane} {w : Plane} {y r : ℝ}

lemma out (hx : (c.land v l w).1 ∉ c.path y) (n f) : c.tested v n y f l w = 0 := by
  rw [tested,cost,indicator_of_notMem hx,zero_mul,zero_mul]

lemma inside (hx : (c.land v l w).1 ∈ c.path y) (n f) :
    c.tested v n y f l w =
      f (c.land v l w).1 * (y-(c.land v l w).1)^(1-n) * (c.land v l w).2 ^ n * c.mass v l w := by
  rw [tested,cost,indicator_of_mem hx,test]

lemma use_reserve (hx : (c.land v l w).1 ∈ c.path y) (hd : |y-(c.land v l w).1| ≤ r) (f) :
    c.tested v 1 y f l w = f (c.land v l w).1 * c.reserve v y r l w := by
  have hc : (c.land v l w).1 ∈ c.clip y r :=
    ⟨hx,by rarith [abs_le.mp hd], by rarith [abs_le.mp hd]⟩
  rw [inside hx,reserve,cost,indicator_of_mem hc]
  simp only [one_mul,Nat.sub_self,pow_zero,mul_one,mul_assoc]

end Bench

lemma Flight.path (h : Flight b A B c v g) {y : Hy ℝ} (hy : Ev (y ∈ c.seg)) :
    Ev (c.path y ⊆ c.seg) :=
  filter_all _ => seg_interval (c.mem.mpr (¡h.run).anchor_le) ¡hy

lemma Flight.bounded (h : Flight b A B c v g) {x y : Hy ℝ} (hy : Ev (y ∈ c.seg))
    (hx : Ev (x ∈ c.path y)) : y-x ≲ 1 := by
  refine bound_one_iff.mpr ⟨1, ?_⟩
  filter_upwards [h.run,hy,hx,h.path hy] with _ h hy hx hp
  rarith [abs_sub_le y (c.C c.s) x,c.mem.mp hy,c.mem.mp (hp hx),abs_sub_comm x (c.C c.s),h.tiny]

lemma point {f : Hy (ℝ → ℝ)} (hf : Ev (Test f)) (x : Hy ℝ) : f x ≲ 1 :=
  bound_one_iff.mpr ⟨1,filter_all _ => (¡hf).small x⟩

namespace Duel

variable {L : ℝ} {v' : Hy Pot} {g' : Hy Gas} {δ y : Hy ℝ} {f : Hy (ℝ → ℝ)} {n : ℕ}
variable (h : Duel b A B L c v v' g g' δ) {l : Lane} {w : Hy Plane}
include h

lemma reserve (hy : Ev (y ∈ c.seg)) (l) :
    Envelope (labels b c.ε l) (c.reserve v y (radius b L c.ε δ) l) (δ*c.ε) := by
  refine (h.left.charged (filter_all _ => c.clip_compact y (radius b L c.ε δ))
    (filter_all _ => fun _ hx => (¡(h.left.path hy)) hx.1) l).bigger ?_
  refine (Bound.of_le (filter_all _ => measureReal_nonneg)
    (filter_all _ => c.clip_length ..)).trans ?_
  unfold radius; ugrow []

lemma both (hy : Ev (y ∈ c.seg)) (hf : Ev (Test f)) (hn : n ≤ 1)
    (hw : Ev (w ∈ labels b c.ε l))
    (hx : Ev ((c.land v l w).1 ∈ c.path y)) (hx' : Ev ((c.land v' l w).1 ∈ c.path y)) :
    c.tested v n y f l w - c.tested v' n y f l w ≲ δ * β c.ε l w := by
  have hy' : Sync δ (y-(c.land v l w).1) (y-(c.land v' l w).1) 1 :=
    ⟨h.left.bounded hy hx,h.right.bounded hy hx',by
      simpa only [mul_one,sub_sub_sub_cancel_left] using h.symm.lands hw⟩
  have hf' : Sync δ (f (c.land v l w).1) (f (c.land v' l w).1) 1 :=
    ⟨point hf _,point hf _,by
      simp only [mul_one]
      exact .trans (.of_abs_le (filter_all _ => (¡hf).lip ..)) (h.lands hw)⟩
  refine (Bound.of_ev_eq (filter_all _ => congrArg₂ (· - ·)
    (Bench.inside ¡hx ..) (Bench.inside ¡hx' ..))).trans ?_
  simpa only [one_mul] using
    (((hf'.mul (hy'.low_pow (Nat.sub_le 1 n))).mul
      ((h.momentum hw).low_pow hn)).mul (h.mass hw)).diff

lemma one_arm {W : Hy ℝ} (hf : Ev (Test f)) (hn : n ≤ 1)
    (hw : Ev (w ∈ labels b c.ε l))
    (hb : δ*β c.ε l w ≲ W) (hr : c.reserve v y (radius b L c.ε δ) l w ≲ W)
    (hm : ¬ (Ev ((c.land v l w).1 ∈ c.path y) ∧ Ev ((c.land v' l w).1 ∈ c.path y))) :
    c.tested v n y f l w ≲ W := by
  by_cases hx : Ev ((c.land v l w).1 ∈ c.path y)
  · have hx' := ev_not.mpr (fun h' => hm ⟨hx,h'⟩)
    have hd : Ev (|y-(c.land v l w).1| ≤ radius b L c.ε δ) :=
      filter_all _ => ((¡h.left.run).cover_end ¡h.right.run ¡hw ¡hx ¡hx').trans (¡(h.close hw)).y
    have hz := point hf (c.land v l w).1
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · refine (Bound.of_ev_eq (filter_all _ => Bench.inside ¡hx _ _)).trans ?_
      simp only [Nat.sub_zero,pow_one,pow_zero,mul_one]
      unfold radius at hd
      ugrow [hb,hd,hz,h.mass hw |>.left,h.left.eps]
    · obtain rfl := le_antisymm hn hp
      refine (Bound.of_ev_eq (filter_all _ => Bench.use_reserve ¡hx ¡hd _)).trans ?_
      ugrow [hz,hr]
  · exact .trans (.of_ev_eq (filter_all _ => Bench.out ¡(ev_not.mpr hx) ..)) .zero

end Duel

lemma test_cont {f : ℝ → ℝ} (hf : Test f) (n y) : Continuous (test n y f) := by
  have h : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using hf.lip x y
  exact h.continuous.mul ((continuous_const.sub continuous_id).pow _)

lemma Run.split {c : Bench} {v v' g g' y f} (h : Run b A B c v g)
    (h' : Run b A B c v' g') (hy : y ∈ c.seg) (hf : Test f) (n) :
    |∫ x in c.anchor..y, test n y f x * (μ g n c.s x - μ g' n c.s x)| =
    |∑ l, ∫ w in labels b c.ε l, (c.tested v n y f l w - c.tested v' n y f l w)| := by
  rw [abs_interval]
  have hs := seg_interval (c.mem.mpr h.anchor_le) hy
  have hc := test_cont hf n y
  simp only [mul_sub]
  rw [integral_sub (h.int_μ n isCompact_uIcc hs hc) (h'.int_μ n isCompact_uIcc hs hc),
    h.area n isCompact_uIcc hs hc,h'.area n isCompact_uIcc hs hc,
    ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl (fun l _ =>
    (integral_sub (h.int_cost n isCompact_uIcc hs hc l) (h'.int_cost n isCompact_uIcc hs hc l)).symm))

namespace Duel
variable {L : ℝ} {v' : Hy Pot} {g' : Hy Gas} {δ y : Hy ℝ} {f : Hy (ℝ → ℝ)} {n : ℕ}
variable (h : Duel b A B L c v v' g g' δ)
include h

lemma paid (hy : Ev (y ∈ c.seg)) (hf : Ev (Test f)) (hn : n ≤ 1) :
    (∫ x in c.anchor..y, test n y f x * (μ g n c.s x - μ g' n c.s x)) ≲ δ*c.ε := by
  refine (Bound.of_abs_le (filter_all _ =>
    ((¡h.left.run).split ¡h.right.run ¡hy ¡hf n).le)).trans (.sum fun l _ => ?_)
  refine ((h.left.budget l).scale h.nonneg).triple (h.reserve hy l)
    (h.symm.reserve hy l) ?_ (fun w hw W hb hr hr' => ?_)
  · have hs := h.left.path hy
    have hj : Ev (IsCompact (c.path y)) := filter_all _ => isCompact_uIcc
    have hc := show Ev (Continuous (test n y f)) from filter_all _ => test_cont ¡hf n y
    exact filter_all _ => Integrable.sub ¡(h.left.int n hj hs hc l) ¡(h.right.int n hj hs hc l)
  · by_cases hm : Ev ((c.land v l w).1 ∈ c.path y) ∧ Ev ((c.land v' l w).1 ∈ c.path y)
    · exact (h.both hy hf hn hw hm.1 hm.2).trans hb
    · exact (h.one_arm hf hn hw hb hr hm).sub
        (h.symm.one_arm hf hn hw hb hr' (fun h' => hm h'.symm))

lemma weak {η : ℝ} (hη : 0 < η) (hy : Ev (y ∈ c.seg)) (hf : Ev (Test f)) :
    Ev (∀ n : ℕ, n ≤ 1 →
      |∫ x in c.anchor..y, test n y f x * (μ g n c.s x - μ g' n c.s x)| ≤
      η * δ * c.D.weight L c.s y) := by
  have small : δ*c.ε ≺₀ δ := by ugrow [h.narrow]
  have aux (n) (hn : n ≤ 1) := (h.paid hy hf hn).trans_little small hη
  filter_upwards [aux 0 (by decide),aux 1 le_rfl,h.nonneg] with _ h0 h1 hd n hn
  apply le_trans (b:=η*|δ|)
  · rcases Nat.eq_zero_or_pos n with rfl|hp
    · exact h0
    · obtain rfl := le_antisymm hn hp
      exact h1
  rw [abs_of_nonneg hd]
  exact le_mul_of_one_le_right (mul_nonneg hη.le hd)
    (Real.one_le_exp (mul_nonneg h.rate (abs_nonneg _)))

end Duel

def Weak (b A B η L ε : ℝ) : Prop :=
  ∀ C a d v v' g g' δ,
    (∀ s, Run b A B ⟨ε,C,a,d,s⟩ v g) → (∀ s, Run b A B ⟨ε,C,a,d,s⟩ v' g') →
    Paired (box ε C a) L δ v v' →
    Comparison (box ε C a) L η δ g g'

/-- The weak comparison is plain (standard), uniform in potential, feed and geometry. -/
theorem eventually_weak (b A B : ℝ) {η L : ℝ} (he : 0 < η) (hl : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Weak b A B η L ε := by
  refine eventually_iff_near.mpr fun ε hε => ?_
  unfold Weak Comparison
  iterate 8
    apply ev_forall.mpr; intro
  rename_i C a d v v' g g' δ
  refine ev_imp.mpr fun hr => ev_imp.mpr fun hr' => ev_imp.mpr fun hp =>
    ev_forall.mpr fun s => ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
  have h : Duel b A B L ⟨ε,C,a,d,s⟩ v v' g g' δ :=
    ⟨filter_all _ => (¡hr) s,filter_all _ => (¡hr') s,hp,hl,
      near_zero_iff.mp (hε.mono nhdsWithin_le_nhds)⟩
  exact h.weak he hy hf

/-! ## Infinite flights

To pass to the frozen limit, we also need the support and decay
information for old tails. A flight observed at infinite age must
have infinitesimal momentum and, when the radial drift at center
is infinitesimal, infinitesimal distance to the center.

Here and below we give these estimates only for fixed (standard) ε.
-/

lemma Fine.center_hit {ε C v a p l t d} (h : Fine b ε C B v) (hp : Hit b ε C a v p l t)
    (hd : 0 < d) (hc : ∀ s, |v.q (s,C s)-deriv C s| ≤ b*d/8)
    (ht : 8*K b*ε ≤ b*d*(t-p.1.1)) :
    |here C p| < d := by
  by_contra! hx
  obtain ⟨i,hi⟩ := sign_exists (here C p)
  rw [← hi, ← X_self (v:=v)] at hx
  have hb := mul_pos h.bnd.1 hd
  have hs : 0 < t-p.1.1 := by
    by_contra! he; rarith [hb * he,ht,h.kbig,h.pos]
  let r := p.1.1 + (t-p.1.1)/2
  have hr : r ∈ Icc p.1.1 t := by unfold r; constructor <;> rarith [hs]
  have he : sign i * X C v p r ≤ K b*ε :=
    (sign_le ..).trans (h.stays hp _ (Icc_subset_uIcc hr))
  apply not_lt_of_ge he
  refine lt_of_lt_of_le ?_ (grow hr.1 (c:=b*d/2) (by rarith [hb])
    ((h.contX p).const_mul (sign i)) ?_)
  · unfold r; rarith [hx,hd,ht,h.kbig,h.pos]
  intro s hsr hg
  have hm := Icc_subset_Icc_right hr.2 hsr
  have hi := h.along hp (Icc_subset_uIcc hm)
  have hu : 0 < v.U p s := h.momentum hi
  have hu' : v.U p s ≤ b*d/4 := by
    have hk : v.U p s * |t-s| ≤ K b*ε := h.impulse hi
    rw [abs_of_nonneg (sub_nonneg.mpr hm.2)] at hk
    apply le_of_mul_le_mul_right _ hs
    rarith [hu * (show s ≤ p.1.1 + (t-p.1.1)/2 from hsr.2),hk,ht]
  obtain ⟨k,hk,eq⟩ := h.q_split (h.stays hp _ (Icc_subset_uIcc hm))
  have hb' := mul_le_mul hk.1 (hx.trans hg) hd.le (h.bnd.1.le.trans hk.1)
  refine ⟨_,?_,(h.deriv_X p s).const_mul (sign i)⟩
  cases i <;> dsimp [X,sign] at hb' <;> dsimp [sign,speed,Pot.fly] <;>
    rarith [hb',eq,hb,abs_le.mp (hc s),hu,hu']

variable {ε : ℝ} {C : Hy (ℝ → ℝ)} {a : Side} {d : Hy (Side → Data)}

section
variable {p : Hy Phase} {l : Hy Lane} {t : Hy ℝ}
variable (h : Ev (Law b ε C a d A B v g)) (hp : Ev (Hit b ε C a v p l t))
include h hp

lemma hit_far (ht : ¬ t-p.1.1 ≲ 1) : Near atTop (t-p.1.1) := by
  rw [Near,tendsto_atTop]
  intro x
  by_contra he
  apply ht
  refine bound_one_iff.mpr ⟨max (T b) x, ?_⟩
  filter_upwards [ev_not.mpr he,h,hp] with _ he h hp
  exact abs_le'.mpr ⟨le_max_of_le_right (not_le.mp he).le,
    le_max_of_le_left (neg_le.mp (h.age_lower hp.age))⟩

lemma hit_rest (ht : ¬ t-p.1.1 ≲ 1) : Near (𝓝 0) p.2 := by
  rw [near_zero_iff]
  have hm : Ev (p.2 * |t-p.1.1| ≤ K b*ε) := filter_all _ => (¡h).impulse ¡hp
  have hp : Ev (0 < p.2) := filter_all _ => (¡h).momentum ¡hp
  ugrow [hm,ht,hp]

lemma hit_center (ht : ¬ t-p.1.1 ≲ 1)
    (hc : ∀ s : Hy ℝ, Near (𝓝 0) (v.q (s,C s)-deriv C s)) :
    Near (𝓝 0) (here C p) := by
  refine Metric.tendsto_nhds.mpr fun z hz => ?_
  have hb : 0 < b := ev_const.mp (filter_all _ => (¡h).bnd.1)
  have he := mul_pos hb hz
  have hd : Ev (∀ s, |v.q (s,C s)-deriv C s| ≤ b*z/8) := by
    apply ev_forall.mpr
    intro s
    filter_upwards [Metric.tendsto_nhds.mp (hc s) (b*z/8) (by rarith [he])] with _ hh
    exact le_of_lt (by simpa [Real.dist_eq] using hh)
  filter_upwards [h,hp,hd,tendsto_atTop.mp (hit_far h hp ht) (8*K b*ε/(b*z))] with _ h hp hd he'
  rw [Real.dist_eq,sub_zero]
  exact h.center_hit hp hz hd ((div_le_iff₀' he).mp he')

lemma hit_decay (ht : ¬ t-p.1.1 ≲ 1) :
    Near (𝓝 0) (√p.2 * (p.2 * g p ^ 2)) := by
  have hh : Near atBot (2*T b-(t-p.1.1+T b)/2) := by
    refine tendsto_atBot.mpr fun x => ?_
    filter_upwards [tendsto_atTop.mp (hit_far h hp ht) (3*T b - 2*x)] with _ h
    rarith [h]
  have he : Near (𝓝 0) (M b*A*Real.exp (2*T b-(t-p.1.1+T b)/2)) := by
    rw [← mul_zero (M b*A)]
    exact (Real.tendsto_exp_atBot.comp hh).const_mul (M b*A)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (filter_all _ => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg ((¡h).momentum ¡hp).le (sq_nonneg _)))
    (filter_all _ => (¡h).light ¡hp)

end

/-! ### Edge derivative estimate -/

lemma Feed.value {d : Side → Data} (hf : Feed b ε d A) (h : Small b ε) (i t u) :
    |d i (t,u)| ≤ √(M b ^2*A/ε^2) := by
  by_cases hd : d i (t,u) = 0
  · rw [hd,abs_zero]; exact Real.sqrt_nonneg _
  obtain ⟨hu,l,hc⟩ := hf.support _ _ _ hd
  have hz : ε ≤ M b * √u :=
    (show ε ≤ scale ε l by cases l; rw [scale]; rarith [h.tiny]; exact le_rfl).trans
      ((h.scale_lo l).trans (mul_le_mul_of_nonneg_left (h.base_momentum hc).1.le h.Mpos.le))
  have hh := pow_le_pow_left₀ h.pos.le hz 2
  rw [mul_pow,Real.sq_sqrt hu.le] at hh
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ (sq_pos_of_pos h.pos)]
  rarith [hh * sq_nonneg (d i (t,u)),sq_nonneg (M b) * hf.cap i t u]

lemma edge_limited {p : Hy Phase} {m : ℕ} {H : Hy ℝ} {r : Radial}
    (hf : Ev (Final b ε C d m H r)) (h : Ev (Law b ε C a d A B v g))
    (hd : ∀ i : Side, LimitedDiff (d i))
    (hp : Ev (|here C p| = ε)) : ‖fderiv ℝ g p‖ ≲ 1 := by
  have hs : Small b ε := ev_const.mp (filter_all _ => (¡h).toSmall)
  have hd' : ∀ᶠ P in atTop, ∀ i : Side, Ev (∀ t u, tight P (d i) (t,u)) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨R,-,hr⟩ := uniformizeBound (fun _ => True)
      (fun w : ℝ × ℝ => ‖fderiv ℝ (d i) w‖) (fun _ => 1) (fun w _ => hd i w.1 w.2)
    filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (√(M b ^2*A/ε^2))] with P hR hP
    filter_upwards [hr,h] with _ hr h t u
    refine ⟨(h.feed.value hs i t u).trans hP, le_trans ?_ hR⟩
    exact (le_abs_self _).trans (by simpa only [abs_one,mul_one] using hr (t,u) trivial)
  obtain ⟨P,hP⟩ := hd'.exists
  obtain ⟨Q,hQ⟩ := hs.edge_uniform B P
  refine bound_one_iff.mpr ⟨Q, ?_⟩
  filter_upwards [hf,h,hp,eventually_all.mpr hP] with _ hf h hp hP
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hQ hf h (fun i t u _ => hP i t u) hp).2

end

/-!
# The adiabatic engine

Application of strip transport at small standard width to an infinitely
slow parameter path. Proves all of `StripAPI`.

For `Tracks`, positive momenta with short (limited) flights see frozen
transport in standard part by `Flow`. The issue of getting *all* the
frozen population is resolved by the corridor argument of `Lanes`
again (as in the exact wedge proof of `Transport`): we have to be sure
a lane hit exists even when the gas might be zero.
-/

section
open Ultra.Extensions

open Set Filter
open scoped Topology ContDiff FastInstances
open Ultra

/-! ## Configuration at small fixed width -/

def Shield (R : Route) (a : Side) (b : ℝ) :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y, |y-R.root a x| ≤ b →
    -(R.profile a x).k y ∈ Ioo (2*b) (5/4) ∧
    ∀ z, 0 < z → b*|(R.profile a x).f y z| ≤ z

lemma shield (R : Route) (a : Side) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), Shield R a b := by
  refine eventually_iff_near.mpr fun b hb => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x₀,-,hx₀⟩ := isCompact_Icc.exists_near hx
  have ht := hx₀.prodMk ((R.near_root a hx₀).transR (hb.of_within.squeezeR hy))
  have low := (R.root_zone a x₀).low
  have hk := (ht.map_nhds low.k).neg
  have kl := ((Near.const 2).mul hb.of_within).ev_lt hk (by simpa using (R.rate a x₀).1)
  have ku := hk.ev_lt (.const (5/4)) (by rarith [(R.rate a x₀).2])
  obtain ⟨D,hD⟩ := low.f_bound
  have cheap := (hb.of_within.mul (.const D)).ev_lt (.const 1) (by simp)
  filter_upwards [kl,ku,ht.ev hD,hb.mem_of_within,cheap] with _ kl ku hf hb hc
  exact ⟨⟨kl,ku⟩,fun z hz => by rarith [(show 0 < b from hb) * hf z hz,hc * hz]⟩

/-- Standard choices kept fixed in taking the adiabatic limit. -/
structure Config where
  R : Route
  a : Side
  B : ℝ
  b : ℝ
  ε : ℝ
  small : Small b ε
  safeR : R.Safe ε
  guardF : Shield R a b
  pos : 0 < B
  margin : 2*ε ≤ b
  tiny : B*(K b * ε) ≤ min b (1/4)

def cap (b : ℝ) := 1 / b^2 + 1

namespace Config

variable (c : Config)

abbrev A := cap c.b

abbrev P : Patch := ⟨c.R, .strip c.a,c.ε⟩

lemma safe : c.P.Safe := c.safeR

lemma strip : c.P.region.IsStrip := ⟨c.a,rfl⟩

abbrev root := c.P.center
abbrev r := c.P.model
abbrev edge := onEdge c.ε c.root

lemma seg {x y} : y ∈ c.P.box.seg x ↔ |y-c.root x| ≤ 2*c.ε := Patch.seg_strip c.strip

lemma inside {x y} : y ∈ c.P.box.inside x ↔ |y-c.root x| < 2*c.ε :=
  mem_inside (a:=c.a)

lemma anchor (x) : c.P.box.a x = c.edge c.a x := by
  simp only [P,edge,onEdge,root,Patch.box]; cases c.a <;> simp [sign,sub_eq_add_neg]

lemma edge_X (i x) : c.edge i x - c.root x = sign i*c.ε := add_sub_cancel_left ..

lemma abs_edge (x) : |c.P.edge x-c.root x| = c.ε := by
  simp only [P,Patch.edge,root]
  cases c.a <;> simpa [sub_eq_add_neg] using abs_of_pos c.small.pos

lemma along (p : ℝ → ℝ) :
    c.P.box.along p = box c.ε (c.root ∘ p) c.a := by
  unfold Box.along box
  congr 1
  exact funext fun _ => c.anchor _

lemma cd_edge (i) : ContDiff ℝ c.R.m (c.edge i) :=
  c.P.cd_center.add contDiff_const

lemma near_edge (i) {t : Hy ℝ} {x} (ht : Near (𝓝 x) t) :
    Near (𝓝 (c.edge i x)) (c.edge i t) :=
  ht.map_nhds (c.cd_edge i).continuous.continuousAt

lemma root_seg (x) : c.root x ∈ c.P.box.seg x := by
  rw [c.seg, sub_self, abs_zero]; rarith [c.small.pos]

lemma edge_seg (i x) : c.edge i x ∈ c.P.box.seg x := by
  rw [c.seg, c.edge_X, c.small.abs_edge]; rarith [c.small.pos]

lemma edge_ne (i x) : c.edge i x ≠ c.root x := by
  rw [← sub_ne_zero, ← abs_pos, c.edge_X, c.small.abs_edge]; exact c.small.pos

lemma zone (i x) : c.R.Zone c.a x (c.edge i x) :=
  c.safe.zone (c.edge_seg i x)

lemma q_ne (i x) : (c.r x).q (c.edge i x) ≠ 0 :=
  (c.zone i x).q_ne (c.edge_ne i x)

lemma zero (x) : (c.r x).q (c.root x) = 0 := c.R.root_zero c.a x

lemma rate {x y} (hx : x ∈ Icc 0 1) (hy : y ∈ c.P.box.seg x) :
    -(c.r x).k y ∈ Ioo (2*c.b) (5/4) :=
  (c.guardF x hx y ((c.seg.mp hy).trans c.margin)).1

lemma shape {x y} (hx : x ∈ Icc 0 1) (hy : y ∈ c.P.box.seg x) :
    slope c.b (y-c.root x) ((c.r x).q y) := by
  have sub : uIcc (c.root x) y ⊆ c.P.box.seg x :=
    ordConnected_Icc.uIcc_subset (c.root_seg x) hy
  obtain ⟨t,ht,eq⟩ := mvt (c.r x).q (fun t => -(c.r x).k t) _ _
    (fun t ht => (c.safe.frozen (sub ht)).dq)
  rw [c.zero, sub_zero] at eq
  obtain ⟨hk,hk'⟩ := c.rate hx (sub ht)
  have lo : c.b ≤ -(c.r x).k t := by rarith [hk, c.small.bnd.1]
  rw [slope, eq, abs_mul, abs_of_pos (c.small.bnd.1.trans_le lo)]
  constructor
  · gcongr
  · gcongr; rarith [hk']

lemma price {x y z} (hx : x ∈ Icc 0 1) (hy : y ∈ c.P.box.seg x) (hz : 0 < z) :
    z^2 * (c.r x).pulse.gas ((0,y),z^2) ^ 2 < c.A := by
  have e : c.b * |(c.r x).f ((0:ℝ),y).2 z| ≤ z :=
    (c.guardF x hx y ((c.seg.mp hy).trans c.margin)).2 z hz
  have e2 := pow_le_pow_left₀ (mul_nonneg c.small.bnd.1.le (abs_nonneg _)) e 2
  rw [mul_pow,sq_abs,(c.r x).f_eq_pulse_gas (0,y) hz] at e2
  apply lt_of_le_of_lt _ (lt_add_one (1/c.b^2))
  rw [le_div_iff₀ (sq_pos_of_pos c.small.bnd.1)]
  exact le_of_mul_le_mul_left (by rarith [e2]) (sq_pos_of_pos hz)

lemma m_order : (c.R.m : ℕ∞ω) ≤ c.R.n := by exact_mod_cast c.R.m_le_n

/-- Data for the tail in the non-anchor lane. -/
def seed (i : Side) : Data :=
  fun w => (c.r w.1).pulse.gas ((w.1,c.edge i w.1),w.2)

lemma cd_seed (i) : ContDiff ℝ c.R.m (c.seed i) := by
  refine contDiff_iff_contDiffAt.mpr fun w => ?_
  exact (((c.zone i w.1).cd_gas (c.edge_ne i w.1) w.2).of_le c.m_order).comp
    (f := fun t => ((t.1,c.edge i t.1),t.2)) w
    (((contDiff_fst.prodMk ((c.cd_edge i).comp contDiff_fst)).prodMk contDiff_snd).contDiffAt)

def data (p : ℝ → ℝ) (g : Data) (i : Side) : Data :=
  if i = c.a then g else fun w => c.seed i (p w.1,w.2)

lemma cd_data {p : ℝ → ℝ} {g : Data} (hp : ContDiff ℝ c.R.m p) (hg : ContDiff ℝ c.R.m g)
    (i : Side) : ContDiff ℝ c.R.m (c.data p g i) := by
  unfold data; split
  · exact hg
  · exact (c.cd_seed i).comp ((hp.comp contDiff_fst).prodMk contDiff_snd)

lemma deriv_data {p : ℝ → ℝ} {i : Side} (hp : ContDiff ℝ c.R.m p) (hi : i ≠ c.a) (g s u) :
    ‖fderiv ℝ (c.data p g i) (s,u)‖ ≤
      ‖fderiv ℝ (c.seed i) (p s,u)‖ * max (|deriv p s| * 1) 1 := by
  rw [data,ite_eq_right hi]
  have hd := Grad.real (hp.differentiable c.R.m_ne s).hasDerivAt
  have hg : Grad (c.seed i) (p s,u) ‖fderiv ℝ (c.seed i) (p s,u)‖ :=
    ⟨(c.cd_seed i).differentiable c.R.m_ne _,le_rfl⟩
  have hj := Grad.id (s,u)
  exact (((hj.fst.andThen hd rfl).prodMax hj.snd).andThen hg rfl).le

end Config

/-! ## Adiabatic data -/

structure Motion (c : Config) where
  p : Hy (ℝ → ℝ)
  anchor : Hy Data
  H : Hy ℝ
  ok : c.P.Input p anchor H

variable {c : Config}

namespace Motion

variable (m : Motion c)

def C : Hy (ℝ → ℝ) := c.root ∘ m.p
def d : Hy (Side → Data) := c.data m.p m.anchor

lemma slow : Slow c.R.m m.p := m.ok.slow

lemma cd : Ev (ContDiff ℝ c.R.m m.C) :=
  filter_all _ => c.P.cd_center.comp ¡m.slow.cd

lemma near {s : Hy ℝ} {x} (hx : Near (𝓝 x) (m.p s)) :
    Near (𝓝 (c.root x)) (m.C s) := c.R.near_root c.a hx

lemma anchor_d : Ev (m.d c.a = m.anchor) :=
  filter_all _ => by simp [d,Config.data]

lemma tracks (i) {s : Hy ℝ} {x} (hx : Near (𝓝 x) (m.p s)) :
    Tracks (c.r x) (c.edge i x) (fun u => m.d i (s,u)) := by
  by_cases hi : i = c.a
  · subst i
    rw [← c.anchor]
    exact (m.ok.tracks hx).congr (filter_all _ => by rw [¡m.anchor_d])
  · refine ((c.zone i x).tracks hx (c.near_edge i hx)).congr ?_
    exact filter_all _ => by rw [d,Config.data, ite_eq_right hi]; rfl

lemma nonneg : Ev (∀ i w, 0 ≤ m.d i w) :=
  eventually_all.mpr fun i => ev_forall.mpr fun w =>
    let ⟨_,hx⟩ := m.slow.near w.1
    filter_all _ => (¡(m.tracks i hx).nonneg) w.2

lemma pop (i) {s u : Hy ℝ} (hu : Ev (m.d i (s,u) ≠ 0)) :
    Ev ((0 < u ∧ ∃ l, (sign i*c.ε,√u) ∈ corridor c.b l) ∧
      u * m.d i (s,u)^2 ≤ c.A) := by
  obtain ⟨x,hx⟩ := m.slow.near s
  have unit : x ∈ Icc 0 1 := hx.closed isClosed_Icc (m.slow.range_at s)
  have tr := m.tracks i hx
  obtain ⟨z,hb,hz⟩ := tr.population hu
  have hp := hb.pos (c.q_ne i x)
  have hg := tr.gas_pos (sq_pos_of_pos hp) hz
  have hh := c.edge_seg i x
  obtain ⟨l,hl⟩ := c.small.on_corridor (c.seg.mp hh) (c.shape unit hh) hp hb
  rw [c.edge_X] at hl
  have hz' := hz.sqrtR
  rw [Real.sqrt_sq hp.le] at hz'
  have co := ((Near.const _).prodMk hz').ev (mem_interior_iff_mem_nhds.mp hl)
  have paid := (hz.mul (hg.pow 2)).ev_lt (.const _) (c.price unit hh hp)
  exact filter_all _ => ⟨⟨¡(tr.pos hu), _,¡co⟩,(¡paid).le⟩

lemma feed : Ev (Feed c.b c.ε m.d c.A) := by
  have he : Ev (∀ i s u, m.d i (s,u) ≠ 0 →
      (0 < u ∧ ∃ l, (sign i*c.ε,√u) ∈ corridor c.b l) ∧
      u * m.d i (s,u)^2 ≤ c.A) :=
    eventually_all.mpr fun i => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr (m.pop i)
  filter_upwards [he,m.nonneg] with _ he hn
  refine ⟨hn, fun i t u hu => (he i t u hu).1,fun i t u => ?_⟩
  by_cases hu : m.d i (t,u) = 0
  · rw [hu,zero_pow (by decide),mul_zero]; unfold Config.A cap; positivity
  · exact (he i t u hu).2

lemma limited (h : c.a = .I) (i : Side) : LimitedDiff (m.d i) := by
  intro s u
  by_cases hi : i = c.a
  · subst i
    have he : Ev (‖fderiv ℝ (m.d c.a) (s,u)‖ = ‖fderiv ℝ m.anchor (s,u)‖) :=
      filter_all _ => by rw [¡m.anchor_d]
    exact .trans (.of_abs_le (filter_all _ => by rw [¡he])) (m.ok.limited h s u)
  by_cases hu : Ev (m.d i (s,u) ≠ 0)
  · obtain ⟨x,hx⟩ := m.slow.near s
    obtain ⟨z,-,hz⟩ := (m.tracks i hx).population hu
    have hd := (hx.prodMk hz).map_nhds (((c.cd_seed i).continuous_fderiv c.R.m_ne).norm.continuousAt)
    exact .trans (.of_le (filter_all _ => norm_nonneg _)
      (filter_all _ => c.deriv_data ¡m.slow.cd hi m.anchor s u))
      ((hd.mul (((m.slow.deriv_near s).absR.mul (.const 1)).max (.const 1))).limitedR)
  refine bound_one_iff.mpr ⟨0, ?_⟩
  filter_upwards [ev_not.mpr hu,m.nonneg] with _ hu hn
  have hm : IsLocalMin (m.d i) (s,u) :=
    Eventually.of_forall fun w => (not_not.mp hu).le.trans (hn i w)
  rw [hm.fderiv_eq_zero,norm_zero,abs_zero]

lemma early : Ev (∀ᶠ s in atBot, ∀ i u, m.d i (s,u) = 0) := by
  filter_upwards [m.ok.start,m.slow.start] with _ he hp
  filter_upwards [he,hp] with s he hp i u
  unfold d Config.data
  split
  · exact he u
  · dsimp; rw [hp]; exact (c.zone i 0).start_gas 0 u

lemma final : Ev (Final c.b c.ε m.C m.d c.R.m m.H (c.r 1)) := by
  filter_upwards [m.cd,m.slow.cd,m.ok.cd,m.ok.late] with _ hc hp hg hl
  have eq (s) (hs : m.H ≤ s) : m.C s = c.root 1 := congrArg c.root (hl s hs).1
  have seg {s y} (hs : m.H ≤ s) (hy : |y-m.C s| ≤ 2*c.ε) : y ∈ c.P.box.seg 1 := by
    rwa [c.seg, ← eq s hs]
  refine ⟨(by decide : 1 ≤ 2).trans c.R.two_le,hc,c.cd_data hp hg,?_,?_,
    fun s hs y hy => c.safe.frozen (seg hs hy),fun p hs hy =>
      (((c.safe.zone (seg hs hy)).final p.1.1).1.cd_gas _).of_le c.m_order,?_⟩
  · intro i s hs u
    rw [onEdge,eq s hs,d,Config.data]
    split
    · next hi => subst i; rw [(hl s hs).2 u,c.anchor]; rfl
    · dsimp; rw [(hl s hs).1]; rfl
  · intro s hs y hy
    rw [eq s hs]; exact c.shape ⟨zero_le_one,le_rfl⟩ (seg hs hy)
  · intro p hs hy h
    have hu : 0 < p.2 := lt_of_not_ge fun hn => h ((c.r 1).pulse_vacuum _ hn)
    refine ⟨hu, (c.safe.zone (seg hs hy)).band ?_⟩
    change (c.r 1).f p.1.2 _ ≠ 0
    rw [(c.r 1).f_eq_pulse_gas p.1 (Real.sqrt_pos.mpr hu),Real.sq_sqrt hu.le]
    exact mul_ne_zero hu.ne' h

def W : Hy (Set (ℝ × ℝ)) := wedge c.b c.ε m.C c.a m.H

def shoot : Hy (Pot → Gas) := run c.b c.ε m.C c.a m.d

lemma deriv (s : Hy ℝ) : Near (𝓝 0) (deriv m.C s) :=
  c.P.deriv_center m.slow s

lemma center (s : Hy ℝ) : ∃ x, c.P.Frame m.p s (m.C s) x (c.root x) :=
  let ⟨_,hx⟩ := m.slow.near s
  ⟨_,.of_forall (c.root_seg _),hx,m.near hx⟩

end Motion

/-! ## Sending a trial -/

structure Wave (m : Motion c) (v : Hy Pot) : Prop where
  trial : c.P.Trial m.p m.W c.B v

variable {m : Motion c} {v : Hy Pot}

namespace Wave

variable (h : Wave m v)
include h

lemma drift (s : Hy ℝ) : Near (𝓝 0) (v.q (s,m.C s) - deriv m.C s) := by
  obtain ⟨x,hx⟩ := m.center s
  have hq : Near (𝓝 ((c.r x).q (c.root x))) _ := h.trial.near_q hx
  rw [c.zero] at hq
  exact hq.sub0R (m.deriv s)

lemma rate (s : Hy ℝ) :
    Ev (∀ y, |y-m.C s| ≤ K c.b * c.ε → -v.k (s,y) ∈ Icc c.b (3/2)) := by
  obtain ⟨x,hx⟩ := m.center s
  have hk := (h.trial.near_k hx).neg.open isOpen_Ioo
    (c.rate (hx.unit m.slow) (c.root_seg x))
  filter_upwards [h.trial.good,hk] with _ hv hk y hy
  have he := (hv.k_lip s (m.C s) y).trans
    ((mul_le_mul_of_nonneg_left hy c.pos.le).trans c.tiny)
  constructor <;> rarith [hk.1, hk.2,
    abs_le.mp (le_min_iff.mp he).1, abs_le.mp (le_min_iff.mp he).2]

lemma fine : Ev (Fine c.b c.ε m.C c.B v) := by
  have hd : Ev (∀ s, |deriv m.C s| ≤ c.ε) :=
    ev_forall.mpr fun s => (m.deriv s).absR.ev
      (ge_mem_nhds (by simpa only [abs_zero] using c.small.pos))
  have hc : Ev (∀ s, |v.q (s,m.C s)-deriv m.C s| ≤ c.b*c.ε/100) :=
    ev_forall.mpr fun s => (h.drift s).absR.ev
      (ge_mem_nhds (by rw [abs_zero]; rarith [c.small.bε]))
  exact filter_all _ => ⟨c.small,(¡m.cd).differentiable c.R.m_ne,¡hd,¡h.trial.good,
    ¡(ev_forall.mpr h.rate),¡hc⟩

lemma law : Ev (Law c.b c.ε m.C c.a m.d c.A c.B v (m.shoot v)) :=
  filter_all _ => run_spec _ ¡h.fine ¡m.feed

lemma exact : Ev (Exact c.b c.ε m.C c.a m.H (c.r 1) v) := h.trial.exact_wedge

/-! ### The standard-part energy window -/

variable {x y₀ z₀ : ℝ} {s y z : Hy ℝ}

lemma witness {p : Hy Phase} (hg : Ev (m.shoot v p ≠ 0)) :
    ∃ l : Lane, ∃ t : Hy ℝ, Ev (Hit c.b c.ε m.C c.a v p l t) := by
  by_contra hn
  have nh : Ev (∀ l, ¬ ∃ t, Hit c.b c.ε m.C c.a v p l t) :=
    eventually_all.mpr fun l => ev_not.mpr fun he => hn ⟨l,ev_exists.mp he⟩
  exact ev_const.mp (filter_all _ => by
    obtain ⟨l,hl⟩ := (¡h.law).witness ¡hg
    exact (¡nh) l hl)

omit h in
lemma width (c : Config) : 1 ≲ c.ε :=
  .of_big (Asymptotics.isBigO_const_const _ c.small.pos.ne' _)

section
variable {p : Hy Phase} {l : Lane} {t : Hy ℝ}
variable (hp : Ev (Hit c.b c.ε m.C c.a v p l t))
include hp

lemma slow (hu : Near (𝓝 0) p.2) : ¬ t-p.1.1 ≲ 1 :=
  fun ht => (near_zero_iff.mp hu).not_bound (hit_apart h.fine (width c) hp ht)

variable (fr : c.P.Frame m.p p.1.1 p.1.2 x y₀)
    (hz : 0 < z₀) (hu : Near (𝓝 (z₀^2)) p.2)
include fr hz hu

lemma shadow :
    ∃ D Z, Near (𝓝 D) (t-p.1.1) ∧ Near (𝓝 x) (m.p t) ∧
      Near (𝓝 (Z^2)) (v.U p t) ∧ Link (c.r x) D y₀ z₀ (c.edge (side c.a l) x) Z := by
  have ht : t-p.1.1 ≲ 1 := by
    by_contra he
    exact (sq_pos_of_pos hz).ne' (hu.unique (hit_rest h.law hp he))
  obtain ⟨D,hD⟩ := ht.nearR
  obtain ⟨Y,Z,hf,hZ,hl⟩ := h.trial.link c.safe m.slow fr hz hu hD
    (filter_all _ => fun _ hr => c.seg.mpr
      ((¡h.fine).path_le ¡hp (c.seg.mp ¡fr.mem) hr))
  have he : Y = c.edge (side c.a l) x := hf.near_y.unique
    ((c.near_edge _ hf.near_p).congr (filter_all _ => (¡hp).edge.symm))
  subst Y
  exact ⟨_,_,hD,hf.near_p,hZ,hl⟩

lemma band_hit (hg : Ev (m.shoot v p ≠ 0)) : Band ((c.r x).q y₀) z₀ := by
  obtain ⟨D,Z,-,hx,hZ,hl⟩ := h.shadow hp fr hz hu
  obtain ⟨z,hb,hz'⟩ := (m.tracks (side c.a l) hx).population
    (filter_all _ => (¡h.law).populated ¡hp ¡hg)
  have : z = Z := (sq_eq_sq₀ hb.nonneg hl.finish.le).mp (hz'.unique hZ)
  subst z; exact hl.band.mpr hb

lemma amplitude_hit :
    Near (𝓝 ((c.r x).f y₀ z₀)) (p.2 * m.shoot v p) := by
  obtain ⟨D,Z,hD,hx,hZ,hl⟩ := h.shadow hp fr hz hu
  have hg := (m.tracks (side c.a l) hx).gas_pos (sq_pos_of_pos hl.finish) hZ
  have ne := hl.transfer h.trial.good hu hD hZ hg
  rw [show (c.r x).f y₀ z₀ = _ from (c.r x).f_eq_pulse_gas (0,y₀) hz]
  exact hu.mul (ne.congr (filter_all _ => ((¡h.law).action ¡hp).symm))

lemma interior_hit (hc : (y₀-c.root x,z₀) ∈ corridor c.b l) :
    Ev (v.U p t ∈ interior (rangeU c.b c.ε l)) := by
  obtain ⟨D,Z,-,-,hZ,hl⟩ := h.shadow hp fr hz hu
  have unit := fr.unit m.slow
  have he := c.shape unit (c.edge_seg (side c.a l) x)
  rw [c.edge_X] at he
  have en := c.small.energy_corridor (c.seg.mp fr.seg) (c.shape unit fr.seg) hz hc
  rw [← hl.energy] at en
  have mem := c.small.sqrt_range (hZ.closed isClosed_Icc (filter_all _ => (¡hp).inj))
  rw [Real.sqrt_sq hl.finish.le] at mem
  exact hZ.open isOpen_interior (c.small.range_interior (c.small.energy_gap he mem en))

end

/-! ### Reverse coverage -/

lemma gap {d : ℝ} (hd : 0 < d) (l : Lane) (s : Hy ℝ) :
    Ev (∀ q z, |q| ≤ 2*c.ε → d ≤ z → (q,z) ∈ corridor c.b l →
      ∀ t, Hit c.b c.ε m.C c.a v ((s,m.C s+q),z^2) l t →
        v.U ((s,m.C s+q),z^2) t ∈ interior (rangeU c.b c.ε l)) := by
  refine ev_forall.mpr fun q => ev_forall.mpr fun z => ev_imp.mpr fun hq =>
    ev_imp.mpr fun hz => ev_imp.mpr fun hc => ev_forall.mpr fun t => ev_imp.mpr fun hp => ?_
  obtain ⟨z₀,mz,hz₀⟩ := isCompact_Icc.exists_near (x:=z)
    (filter_all _ => ⟨¡hz,(c.small.corridor_z ¡hc ¡hq).2⟩)
  have mem : Ev (m.C s+q ∈ c.P.box.seg (m.p s)) := filter_all _ =>
    c.seg.mpr (by change |m.C s+q-m.C s| ≤ _; rw [add_sub_cancel_left]; exact ¡hq)
  obtain ⟨x,y₀,fr⟩ := c.P.frame m.slow mem
  refine h.interior_hit hp fr (hd.trans_le mz.1) (hz₀.pow 2) ?_
  have hq' : Near (𝓝 (y₀-c.root x)) q :=
    (fr.near_y.sub (m.near fr.near_p)).congr (filter_all _ => add_sub_cancel_left ..)
  exact (hq'.prodMk hz₀).closed (closed_corridor ..) hc

lemma backfill (fr : c.P.Frame m.p s y x y₀) (hz : 0 < z₀) (hn : Near (𝓝 z₀) z)
    (hg : (c.r x).f y₀ z₀ ≠ 0) :
    ∃ l : Lane, ∃ t : Hy ℝ, Ev (Hit c.b c.ε m.C c.a v ((s,y),z^2) l t) := by
  obtain ⟨l,hl⟩ := c.small.on_corridor (c.seg.mp fr.seg) (c.shape (fr.unit m.slow) fr.seg) hz
    ((fr.zone c.safe).band hg)
  have co := ((fr.near_y.sub (m.near fr.near_p)).prodMk hn).ev (mem_interior_iff_mem_nhds.mp hl)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min c.small.pos hz)
  refine ⟨l,ev_exists.mp ?_⟩
  filter_upwards [h.fine,m.cd,h.gap hd l s,co,fr.mem,
    (Near.const d).ev_lt hn (lt_min_iff.mp hd').2] with _ hf cd gap co hy hz
  have := hf.cover (cd.of_le c.R.one_le) c.a (τ:=fun _ => s) continuous_const
    ⟨hd,(lt_min_iff.mp hd').1.le⟩ gap (x:=y-m.C s) (c.seg.mp hy) hz.le co
  rwa [add_sub_cancel ..] at this

/-! ### Tracking -/

lemma band (fr : c.P.Frame m.p s y x y₀) (hz : Ev (0 < z))
    (hg : Ev (m.shoot v ((s,y),z^2) ≠ 0)) :
    ∃ z₀, Near (𝓝 z₀) z ∧ Band ((c.r x).q y₀) z₀ := by
  obtain ⟨l,t,hp⟩ := h.witness hg
  obtain ⟨z₀,mz,hn⟩ := isCompact_Icc.exists_near (x:=z) (filter_all _ =>
    ⟨(¡hz).le,Real.le_sqrt_of_sq_le ((¡h.fine).momentum_le ¡hp)⟩)
  refine ⟨_,hn,?_⟩
  rcases mz.1.lt_or_eq with hpos | he
  · exact h.band_hit hp fr hpos (hn.pow 2) hg
  · subst z₀
    have hc := hit_center h.law hp (h.slow hp (by simpa using hn.pow 2)) h.drift
    have he := (fr.near_y.sub (m.near fr.near_p)).unique hc
    rw [sub_eq_zero.mp he,c.zero]
    simp [Band]

lemma amplitude (fr : c.P.Frame m.p s y x y₀) (hz : 0 < z₀) (hn : Near (𝓝 z₀) z) :
    Near (𝓝 ((c.r x).f y₀ z₀)) (z^2 * m.shoot v ((s,y),z^2)) := by
  by_cases hh : ∃ l : Lane, ∃ t : Hy ℝ, Ev (Hit c.b c.ε m.C c.a v ((s,y),z^2) l t)
  · obtain ⟨l,t,hp⟩ := hh
    exact h.amplitude_hit hp fr hz (hn.pow 2)
  have he := not_ne_iff.mp (mt (h.backfill fr hz hn) hh)
  rw [he]
  exact (Near.const _).congr (filter_all _ => by
    rw [not_ne_iff.mp ¡(ev_not.mpr (mt h.witness hh)),mul_zero])

lemma decay (s y : Hy ℝ) (hz : Ev (0 < z)) (hn : Near (𝓝 0) z) :
    Near (𝓝 0) ((z^2 * m.shoot v ((s,y),z^2))^2 / z) := by
  by_cases hg : Ev (m.shoot v ((s,y),z^2) = 0)
  · exact (Near.const _).congr (filter_all _ => by rw [¡hg]; simp)
  obtain ⟨l,t,hp⟩ := h.witness (ev_not.mpr hg)
  refine (hit_decay h.law hp (h.slow hp (by simpa using hn.pow 2))).congr ?_
  filter_upwards [hz] with _ hz
  rw [Real.sqrt_sq hz.le,eq_div_iff hz.ne']; rarith

lemma tracks (fr : c.P.Frame m.p s y x y₀) :
    Tracks (c.r x) y₀ (fun u => m.shoot v ((s,y),u)) where
  nonneg := filter_all _ => fun _ => (¡h.law).nonneg _
  vacuum := filter_all _ => fun _ hu => (¡h.law).vacuum hu
  band _ := h.band fr
  amplitude hz _ := h.amplitude fr hz
  decay := h.decay s y

/-! ### Single-run specification -/

lemma cd :
    Ev (∀ s, ∀ y ∈ c.P.box.seg (m.p s), ∀ u, ContDiffAt ℝ 1 (m.shoot v) ((s,y),u)) :=
  filter_all _ => fun _ _ hy _ => (¡h.law).cd ¡m.final ¡h.exact (c.seg.mp hy)

lemma run : Ev (∀ s, Run c.b c.A c.B ⟨c.ε,m.C,c.a,m.d,s⟩ v (m.shoot v)) :=
  filter_all _ => fun _ => ⟨¡h.law,
    fun _ hp => ((¡h.law).cd ¡m.final ¡h.exact hp).continuousAt⟩

lemma emission : c.P.Emission m.p m.W m.anchor v (m.shoot v) where
  cd := h.cd
  gain := filter_all _ => fun _ hj hs _ _ hy _ => (¡h.law).gain ¡m.final ¡h.exact hj
    (fun _ _ hx => hs _ _ (c.inside.mpr hx)) (c.inside.mp hy)
  transport := filter_all _ => fun _ _ hy =>
    (¡h.law).transport ¡m.final ¡h.exact (c.inside.mp hy).le
  anchor := filter_all _ => fun s u => by
    rw [← ¡m.anchor_d]
    exact (¡h.law).anchor_at (c.anchor _)
  exact_wedge := filter_all _ => fun _ _ hw _ => (¡h.law).wedge_eq ¡m.final ¡h.exact hw
  core hr := by cases hr
  early := filter_all _ => ((¡h.law).early ¡m.early).mono fun _ hh _ _ _ hg =>
    ⟨c.strip,hh _ _ hg⟩
  tracks := h.tracks
  thin _ s _ _ hx hy hn :=
    Flight.thin (filter_all _ => (¡h.run) s) (width c) hx hy hn
  limited hp := by
    have hi : c.a = .I := by simpa [Region.Feeds,Config.P] using hp
    exact Patch.limited_edge m.slow
      (filter_all _ => fun s u =>
        ((¡h.cd) s _ (c.safe.edge_mem _) u).differentiableAt one_ne_zero)
      (fun _ _ => edge_limited m.final h.law (m.limited hi) (.of_forall (c.abs_edge _)))

end Wave

/-! ## Engine assembly -/

lemma Motion.engine (m : Motion c) {η L} (hw : Weak c.b c.A c.B η L c.ε) :
    c.P.Engine m.p m.anchor m.H c.B L η m.W m.shoot where
  wedge := filter_all _ => by rw [c.along]; exact c.small.isWedge ..
  emission hv := Wave.emission ⟨hv⟩
  bound S := by
    obtain ⟨Q,hQ⟩ := ev_exists.mp (filter_all _ =>
      (¡m.final).uniform c.small c.a c.A c.B S)
    refine ⟨Q, fun v hv => ?_⟩
    have h : Wave m v := ⟨hv⟩
    exact filter_all _ => fun s hs _ hy _ =>
      (¡hQ) _ _ ¡h.law ¡h.exact _ hs (c.seg.mp hy)
  compare {v w} hv hw' δ hp := by
    have h₁ : Wave m v := ⟨hv⟩
    have h₂ : Wave m w := ⟨hw'⟩
    filter_upwards [hp,h₁.run,h₂.run] with _ hp hv hw'
    rw [c.along] at hp ⊢
    exact hw _ _ _ _ _ _ _ _ hv hw' hp

theorem makeStrip : StripAPI where
  strip R a B η L hB hη hL := by
    obtain ⟨b,hb,hg⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Ioc 0 1 from
      Ioc_mem_nhdsGT zero_lt_one).and (shield R a)).exists
    have hm : ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*ε ≤ b :=
      (continuousWithinAt_const.mul continuousWithinAt_id).eventually
        (ge_mem_nhds (by simpa using hb.1))
    have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), B*(K b * ε) ≤ min b (1/4) :=
      (continuousWithinAt_const.mul (continuousWithinAt_const.mul continuousWithinAt_id)).eventually
        (ge_mem_nhds (by simpa using lt_min hb.1 (show (0:ℝ)<1/4 by norm_num)))
    filter_upwards [R.eventually_safe,eventually_small hb,hm,ht,
      eventually_weak b (cap b) B hη hL.le] with ε hs h hm ht hw
    intro P p d H hi
    let c : Config := ⟨R,a,B,b,ε,h,hs,hg,hB,hm,ht⟩
    let m : Motion c := ⟨p,d,H,hi⟩
    exact ⟨m.W,m.shoot,m.engine hw⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Adia.Strip.makeStrip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Strip
