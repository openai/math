module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Veil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Trine

/-!
# Vacuum defect estimates

We pay for two derivatives to apply the compact linearized Ricci
operator. Near the background, its dependence on the metric has a
similar two-derivative cost. If the vacuum equation holds formally
through quadratic order in the amplitude, one gets a cubic estimate
(with losses).

Here and below we mean the equation with cosmological term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open ADS.Cal WAction Ext

local notation "I4" => Fin 4
local notation "Ten" => Mat 4 4

namespace Mistake
open SmoothBranching.Extensions

abbrev ZJ := ℝ × V 4 × Ten
abbrev GJ := Raw.MJ I4 ℝ
abbrev Box := ZJ × GJ × GJ

def imprint (x : V 4) : ZJ := (defZ x, dz ℝ defZ x, ddz ℝ defZ x)

def weigh (z : ZJ) : GJ → GJ := Raw.weight z.1 z.2.1 z.2.2

def roll (u : Box) : Ten :=
  Raw.dT .ric (weigh u.1 u.2.1, u.2.1.1⁻¹, 0) (weigh u.1 u.2.2)

lemma roll_scale (z g h) (c : ℝ) :
    roll (z,g,c • h) = c • roll (z,g,h) := by
  simp only [roll, weigh]
  rw [(Raw.weight_linear ..).map_smul, (Raw.dT_linear ..).map_smul]

lemma roll_dN (g h x) : roll (imprint x, jet g x, jet h x) = dN defZ g h x := rfl

/-! ### Smoothness as a function of jets -/

private def rel (u : Box) : EE.Rel (Box → ℝ) (Box → ℝ) where
  r _ f _ := ContDiffAt ℝ ∞ f u
  mono h _ := h
  add := ContDiffAt.add
  mul := ContDiffAt.mul
  neg h := h.neg
  zero := contDiffAt_const
  one := contDiffAt_const
  half := contDiffAt_const

private lemma weighted {u : Box} {h : Box → GJ} (hh : ContDiffAt ℝ ∞ h u) :
    let j := Raw.stackJet fun x => weigh x.1 (h x)
    (rel u).jet 0 0 j j := by
  simp only [weigh, Raw.stack_weight]
  have h : ContDiffAt ℝ ∞ Prod.fst u := contDiffAt_fst
  refine (rel u).weight (d := 0) (p := 0) (q := 0)
    h.fst (contDiffAt_pi.mp h.snd.fst)
    (contDiffAt_matrix.mp h.snd.snd) ?_
  exact ⟨contDiffAt_matrix.mp hh.fst,
    fun i => contDiffAt_matrix.mp (contDiffAt_pi.mp hh.snd.fst i),
    fun i j => contDiffAt_matrix.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hh.snd.snd i) j)⟩

lemma roll_cd {u : Box} (hu : u.2.1.1.det ≠ 0) : ContDiffAt ℝ ∞ roll u := by
  suffices (rel u).mat 0 (Raw.stackM roll) (Raw.stackM roll) from contDiffAt_matrix.mpr this
  unfold roll
  rw [Raw.stack_dT]
  have h : ContDiffAt ℝ ∞ Prod.snd u := contDiffAt_snd
  refine (rel u).dT (p := 0) .ric ?_ (weighted h.snd)
  exact ⟨weighted h.fst, contDiffAt_matrix.mp (h.fst.fst.matrix_inv hu),
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : ℝ)) u)⟩

lemma roll_smooth {u : Box} (hu : u.2.1.1.det ≠ 0) :
    ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ roll v :=
  ((continuous_snd.fst.fst.matrix_det).continuousAt.eventually (eventually_ne_nhds hu)).mono
    fun _ hv => roll_cd hv

end Mistake

/-! ### Stationary jets -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {r p q : ℝ} {s : Hy ℝ} {x : Hy (V 4)}

structure Still (f : V 4 → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  eq {x y} : sp x = sp y → f x = f y

namespace Still

lemma pair {f : V 4 → E} {g : V 4 → F} (hf : Still f) (hg : Still g) :
    Still (fun x => (f x, g x)) :=
  ⟨hf.smooth.prodMk hg.smooth, fun he => Prod.ext (hf.eq he) (hg.eq he)⟩

lemma pi {f : V 4 → I4 → E} (hf : ∀ i, Still (fun x => f x i)) : Still f :=
  ⟨contDiff_pi.mpr (fun i => (hf i).smooth), fun h => funext fun i => (hf i).eq h⟩

lemma pd {f : V 4 → ℝ} (hf : Still f) (i) : Still (D i f) where
  smooth := (hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  eq {x y} he := by
    rw [D_real, D_real, show x = y + (x-y) by rw [add_sub_cancel], ← fderiv_comp_add_right]
    have : (fun z => f (z + (x-y))) = f :=
      funext fun _ => hf.eq (by rw [sp_add, sp_sub, he, sub_self, add_zero])
    rw [this]

lemma shade [Zoom] {f : V 4 → E} {z} (hf : Still f)
    (he : Near (𝓝 z) (sp x)) (hr : 0 ≤ r) : Shade r f x (f (tx 0 z)) := by
  have h : ContDiff ℝ ∞ (fun y => f (tx 0 y)) :=
    hf.smooth.comp ((txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hv (y) : f (tx 0 (sp y)) = f y := hf.eq (sp_tx ..)
  simpa only [hv] using (Shade.space he hr).comp (.of_forall fun _ => h.contDiffAt)

lemma mist [Zoom] {f : V 4 → E} (hf : Still f) (hr : 0 ≤ r) : Mist s r 0 f := by
  intro x hx
  obtain ⟨_, hz⟩ := Veil.near_sp hx.wall
  exact (hf.shade hz hr).faint

variable [Collar.Theory]

lemma Z : Still defZ where
  smooth := contDiff_iff_contDiffAt.mpr fun x => (Collar.nice_z x).smoothNear.contDiffAt
  eq h := by rw [defZ, defZ, h]

lemma background : Still bg where
  smooth := contDiff_iff_contDiffAt.mpr fun _ => (niceM_real.mp Quill.bg_metric.nice).contDiffAt
  eq h := by rw [bg, bg, h]

lemma zjet : Still Mistake.imprint :=
  Z.pair ((pi (fun i => Z.pd i)).pair (pi (fun i => pi (fun j => (Z.pd j).pd i))))

lemma gjet : Still (jet bg) := by
  have h i j : Still (fun x => bg x i j) :=
    ⟨contDiff_matrix.mp background.smooth i j, fun e => by rw [background.eq e]⟩
  exact background.pair ((pi fun i => pi fun j => pi fun k => (h j k).pd i).pair
    (pi fun i => pi fun j => pi fun k => pi fun l => ((h k l).pd j).pd i))

end Still

/-! ### Prices of jets -/

variable [Zoom]

namespace Mist

lemma pi {f : Hy (V 4 → I4 → E)} (hf : ∀ i, Mist s r p (fun y => f y i)) :
    Mist s r p f := by
  have h (S : Finset I4) : Mist s r p (fun y => ∑ i ∈ S, Pi.single i (f y i)) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact zero
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hf i).map (ContinuousLinearMap.single ℝ (fun _ => E) i)).add ih
  exact (h Finset.univ).eq (.of_forall (funext fun y => Finset.univ_sum_single _))

lemma pd {f : Hy (V 4 → ℝ)} (hf : Mist s r p f) (i) :
    Mist s r (p-r) (D i f) :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))

variable {f : Hy Rep}

lemma jet_price (hf : Mist s r p f) (hr : 0 ≤ r) :
    Mist s r (p-r-r) (jet f) := by
  have h i j : Mist s r p (fun y => f y i j) :=
    hf.map (LinearMap.toContinuousLinearMap {
      toFun := (fun a : Ten => a i j),
      map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl })
  exact (hf.mono (sub_le_self _ hr |>.trans (sub_le_self _ hr))).pair
    ((pi fun i => pi fun j => pi fun k => ((h j k).pd i).mono (sub_le_self _ hr)).pair
      (pi fun i => pi fun j => pi fun k => pi fun l => ((h k l).pd j).pd i))

lemma nice (hf : Mist s r p f) (hx : Veil s x) : Ev (niceM f x) :=
  (hf.smooth hx).mono fun h => niceM_real.mpr h

lemma jet_gap {g : Hy Rep} (h : Mist s r p (f - g)) (hg : Mist s r q g) (hr : 0 ≤ r) :
    Mist s r (p-r-r) (jet f - jet g) := by
  refine (h.jet_price hr).congr fun x hx => ?_
  filter_upwards [h.nice hx, hg.nice hx] with _ h hg
  filter_upwards [h.eventually, hg.eventually] with y h hg
  have := (jet_slot y).add h hg
  change jet ((f-g)+g) y = _ at this
  rw [sub_add_cancel] at this
  exact sub_eq_iff_eq_add.mpr this

end Mist

/-! ### Linearized operator -/

/-- Near-background field with small difference through two derivatives. -/
structure Subtle (s : Hy ℝ) (r : ℝ) (g : Hy Rep) : Prop where
  width : 0 ≤ r
  gap : ∃ p : ℝ, 0 < p-r-r ∧ Mist s r p (g - bg)

variable [Collar.Theory]

namespace Subtle

open Mistake

variable {g h : Hy Rep}

lemma mist (hg : Subtle s r g) : Mist s r 0 g := by
  obtain ⟨p, hp, he⟩ := hg.gap
  exact ((he.mono (by linarith only [hp, hg.width])).add (Still.background.mist hg.width)).eq
    (.of_forall (sub_add_cancel ..))

lemma shade (hg : Subtle s r g) (hx : Veil s x) {z} (hz : Near (𝓝 z) (sp x)) :
    Shade r (jet g) x (jet bg (tx 0 z)) := by
  obtain ⟨p, hp, he⟩ := hg.gap
  exact (Still.gjet.shade hz hg.width).of_sub
    (he.jet_gap (Still.background.mist hg.width) hg.width _ hx) hp

lemma det (hg : Subtle s r g) (hx : Veil s x) : Ev ((g x).det ≠ 0) := by
  obtain ⟨z, hz⟩ := Veil.near_sp hx.wall
  exact (hg.shade hx hz).near
    (continuous_fst.matrix_det.continuousAt.eventually
      (eventually_ne_nhds (show (jet bg (tx 0 z)).1.det ≠ 0 from Quill.bg_metric.det_ne)))

omit [Collar.Theory] in
lemma denormalize [UIdx] (t : ℝ) (z g h) :
    stepR (-t) • roll (z,g,stepR t • h) = roll (z,g,h) := by
  rw [roll_scale, smul_smul, ← stepR_add, neg_add_cancel, stepR_zero, one_smul]

omit [Collar.Theory] in
lemma normalized {z : Hy (E → ZJ)} {g h : Hy (E → GJ)}
    {x : Hy E} {a b}
    (hz : Shade r z x a) (hg : Shade r g x b) (hh : Faint q r h x)
    (hd : b.1.det ≠ 0) {t : ℝ} (ht : 0 < t + q) :
    Faint (-t) r (fun y => roll (z y,g y,h y)) x := by
  have hi := hz.pair (hg.pair (.small ((Faint.const (.step t)).smul hh) ht))
  have he := hi.comp (roll_smooth hd)
  simpa only [add_zero, denormalize] using
    (Faint.const (.step (-t))).smul he.faint

lemma dN_price (hg : Subtle s r g) (hh : Mist s r q h)
    {t : ℝ} (ht : 0 < t + (q-r-r)) :
    Mist s r (-t) (dN defZ g h) := by
  intro x hx
  obtain ⟨z, hz⟩ := Veil.near_sp hx.wall
  exact normalized (Still.zjet.shade hz hg.width) (hg.shade hx hz) (hh.jet_price hg.width _ hx)
    Quill.bg_metric.det_ne ht

lemma dN_gap {f : Hy Rep} (hf : Subtle s r f) (hg : Subtle s r g)
    (he : Mist s r p (f-g)) (hp : 0 < p-r-r) (hh : Mist s r q h)
    {t : ℝ} (ht : 0 < t + (q-r-r)) :
    Mist s r (-t + (p-r-r)) (dN defZ f h - dN defZ g h) := by
  refine ((hf.dN_price hh ht).sub (hg.dN_price hh ht)).interp hg.width fun x hx => ?_
  obtain ⟨z, hz⟩ := Veil.near_sp hx.wall
  have hi := (Still.zjet.shade hz hg.width).pair ((hg.shade hx hz).pair (.small
    ((Faint.const (.step t)).smul (hh.jet_price hg.width _ hx)) ht))
  have hv := (he.jet_gap hg.mist hg.width).val hx
  have hu : RPrice (p-r-r) ((imprint x, jet f x, stepR t • jet h x) -
      (imprint x, jet g x, stepR t • jet h x)) := by
    simp only [Prod.mk_sub_mk, sub_self]
    exact RPrice.zero.pair (hv.pair .zero)
  have hb := (RPrice.step (-t)).smul (hu.smooth hi.near hp (roll_smooth Quill.bg_metric.det_ne))
  simpa only [smul_sub, denormalize] using! hb

end Subtle

/-! ### Taylor estimate on the polynomial -/

namespace Mistake

variable {a : Hy ℝ} {f g h : Hy Rep}

omit [Collar.Theory]

lemma sq_half (ha : RPrice q a) : RPrice (q+q) (a^2/2) := by
  simpa only [sq, div_eq_mul_inv, add_zero] using (ha.mul ha).mul (RPrice.const (2:ℝ)⁻¹)

lemma append_price (ha : RPrice q a) (hq : 0 ≤ q) (hg : Mist s r p g) (hh : Mist s r p h) :
    Mist s r (q+p) (Trine.jet f g h a - f) :=
  ((hg.scale ha).add ((hh.scale (sq_half ha)).mono (by linarith only [hq]))).eq
    (.of_forall (fun [UIdx] => by rw [Trine.jet, add_assoc f, add_sub_cancel_left]))

lemma path (hr : 0 < r) (ha : RPrice (4*r) a) (hx : Veil s x)
    (hf : Ev (niceM f x)) (hg : Mist s r (-r) g) (hh : Mist s r (-r) h) :
    Faint r (4*r) (fun t => jet (Trine.jet f g h t) x - jet f x) a := by
  have hj : Faint (4*r) (4*r) (fun t => t) a := .of_shift ha .shift
  have hd : Faint (4*r + 4*r) (4*r) (fun t => t^2/2) a := by
    simpa only [sq, div_eq_mul_inv, smul_eq_mul, add_zero] using
      (hj.smul hj).smul (.const (RPrice.const (2:ℝ)⁻¹))
  have h₁ := hj.smul (.const ((hg.jet_price hr.le).val hx))
  have h₂ := hd.smul (.const ((hh.jet_price hr.le).val hx))
  refine ((h₁.mono (by linarith only)).add (h₂.mono (by linarith only [hr]))).congr ?_
  filter_upwards [hf, hg.nice hx, hh.nice hx] with _ hf hg hh
  refine .of_forall fun t => ?_
  dsimp only
  have hg' : niceM (t • g) x := hg.smul (nice_const _)
  have hf' : niceM (f + t • g) x := hf.add hg'
  have hh' : niceM ((t^2/2) • h) x := hh.smul (nice_const _)
  rw [Trine.jet, (jet_slot x).add hf' hh', (jet_slot x).add hf hg',
    (jet_slot x).smul t hg, (jet_slot x).smul _ hh, add_assoc, add_sub_cancel_left]

lemma poly_price (ha : RPrice q a) (hq : 0 ≤ q)
    (hf : Mist s r p f) (hg : Mist s r p g) (hh : Mist s r p h) :
    Mist s r p (Trine.jet f g h a) :=
  ((append_price ha hq hg hh).mono (le_add_of_nonneg_left hq) |>.add hf).eq
    (.of_forall (sub_add_cancel ..))

lemma poly_subtle (hr : 0 < r) (ha : RPrice q a) (hq : 4*r ≤ q)
    (hg : Mist s r (-r) g) (hh : Mist s r (-r) h) :
    Subtle s r (Trine.jet bg g h a) :=
  ⟨hr.le, _, by linarith only [hr, hq], append_price ha (by linarith only [hr, hq]) hg hh⟩

end Mistake

namespace Mistake

/-- Formal vacuum through order 2 gives an estimate order 3, with
width losses. Use with `Trine.vacuum`. -/
lemma cubic {a : Hy ℝ} {B C D G H : Hy Rep} (hr : 0 < r)
    (ha : RPrice q a) (hq : 4*r ≤ q)
    (hb : Mist s r (-r) B) (hc : Mist s r (-r) C)
    (hd : Mist s r (-r) D) (hg : Mist s r (-r) G) (hh : Mist s r (-r) H)
    (hv : ∀ x : Hy (V 4), Veil s x → ∀ k : ℕ, k < 3 → Ev (iteratedDeriv k
      (fun t => dN defZ (Trine.jet bg B C t) (Trine.jet D G H t) x) 0 = 0)) :
    Mist s r (3*q - 16*r) (dN defZ (Trine.jet bg B C a) (Trine.jet D G H a)) := by
  have ht : 0 < 4*r + (-r-r-r) := by linarith only [hr]
  refine ((poly_subtle hr ha hq hb hc).dN_price
    (poly_price ha (by linarith only [hq,hr]) hd hg hh) ht).interp hr.le fun x hx => ?_
  rw [show 3*q - 16*r = -(4*r) + ((3:ℕ):ℝ) * (q - 4*r) by ring]
  refine Faint.taylor 3 ?_ (hv x hx) a ha
  intro t h
  obtain ⟨z, hz⟩ := Veil.near_sp hx.wall
  have gb := path hr (h.mono hq) hx (.of_forall Quill.bg_metric.nice) hb hc
  have ib := (Shade.const (Still.gjet.shade hz hr.le).near).of_sub gb hr
  have ih : Faint (-r-r-r) (4*r) (fun u => jet (Trine.jet D G H u) x) t := by
    have gh := path hr (h.mono hq) hx (hd.nice hx) hg hh
    simpa only [sub_add_cancel] using
      (gh.mono (by linarith only [hr])).add (.const ((hd.jet_price hr.le).val hx))
  exact Subtle.normalized (.const (Still.zjet.shade hz hr.le).near) ib ih Quill.bg_metric.det_ne ht

end Mistake

/-! ### Pullback and change of background -/

open Quill FG

/-- Approximate Jacobi field on a subtle field, prepared at the wall. -/
structure Mark (s : Hy ℝ) (r p : ℝ) (g h : Hy Rep) : Prop where
  subtle : Subtle s r g
  metric {x : Hy (V 4)} : Veil s x → Ev (MetricSide g x)
  ink {x : Hy (V 4)} : Veil s x → Ev (Ink g h x)
  budget : Mist s r (-r) h
  vacuum : Mist s r p (dN defZ g h)

omit [Collar.Theory] in
lemma Veil.nearby {P : Hy (V 4 → Prop)}
    (h : ∀ x : Hy (V 4), Veil s x → Ev (P x))
    (hx : Veil s x) : Ev (∀ᶠ y in 𝓝 x, 0 ≤ defZ y → P y) := by
  have hu : Ev (∀ y : V 4, y ∈ Metric.ball x 1 → 0 ≤ defZ y → P y) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hz =>
      h y (hx.drift hz ?_)
    exact ((RPrice.const (1:ℝ)).of_le_real (hy.mono fun h =>
      (mem_ball_iff_norm.mp h).le)).mono (by norm_num)
  exact hu.mono fun h => (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy => h y hy⟩)

variable {f g h : Hy Rep}

omit [Collar.Theory] in
lemma Mark.mono (m : Mark s r p g h) (le : q ≤ p) : Mark s r q g h :=
  { m with vacuum := m.vacuum.mono le }

omit [Collar.Theory] in
lemma Subtle.adjust (hg : Subtle s r g) (hf : Mist s r p (f-g)) (hp : 0 < p-r-r) :
    Subtle s r f := by
  obtain ⟨q,hq,he⟩ := hg.gap
  rcases le_total p q with le|le
  · exact ⟨hg.width,p,hp,hf.sub_trans (he.mono le)⟩
  · exact ⟨hg.width,q,hq,(hf.mono le).sub_trans he⟩

lemma Mark.adjust (m : Mark s r p g h)
    (hr : 0 < r) (hf : Mist s r q (f-g)) (hq : 0 < q-r-r) (hp : p ≤ -(4*r) + (q-r-r))
    (hm : ∀ x : Hy (V 4), Veil s x → Ev (MetricSide f x))
    (hw : ∀ x : Hy (V 4), Veil s x → Ev (defZ x = 0 → f x = g x)) :
    Mark s r p f h := by
  have hs := m.subtle.adjust hf hq
  refine ⟨hs, hm _, fun hx => ?_, m.budget, ?_⟩
  · filter_upwards [m.ink hx, hx.nearby (P := fun y => defZ y = 0 → f y = g y) hw] with _ hh hw
    exact hh.rebase (hw.mono fun _ h hz => h hz.ge hz)
  · exact (((hs.dN_gap m.subtle hf hq m.budget
      (by linarith only [hr])).mono hp).add m.vacuum).eq (.of_forall (sub_add_cancel ..))

variable {φ : Hy (V 4 → V 4)} {a : Hy (V 4 → ℝ)}

lemma Subtle.pull (hg : Subtle s r g) (h : Fleck s r p φ a) (hp : 3*r < p) :
    Subtle s r (tug φ a g) :=
  hg.adjust (h.pull_err hg.mist) (by linarith only [hp])

namespace Mark

variable [WAction.Theory] [FG.Theory]

private lemma transfer (m : Mark s r p g h)
    {t : Hy ℝ} {f : Hy (Rep → Rep)}
    (hm : ∀ x : Hy (V 4), Veil t x → Veil s (φ x) ∧ Ev (Fold φ a x))
    (he : Ev (∀ v, WAction.pull φ a v = f v))
    (hs : Subtle t r (f g))
    (hb : ∀ (v : Hy Rep) (u : ℝ), Mist s r u v → Mist t r u (f v)) :
    Mark t r p (f g) (f h) := by
  have met {x : Hy (V 4)} (hx : Veil t x) : Ev (MetricSide (f g) x) := by
    filter_upwards [he, m.metric (hm _ hx).1, (hm _ hx).2] with _ he g k
    rw [← he]
    exact k.metric g
  have ink {x : Hy (V 4)} (hx : Veil t x) : Ev (Ink (f g) (f h) x) := by
    filter_upwards [he, m.metric (hm _ hx).1, m.ink (hm _ hx).1, (hm _ hx).2] with _ he g h k
    rw [← he, ← he]
    exact k.ink g h
  refine ⟨hs, met, ink, hb _ _ m.budget, (hb _ _ m.vacuum).via hs.width ?_ ?_⟩
  · intro x hx
    filter_upwards [met hx, ink hx] with _ g h
    exact niceM_real.mp (nice_dN (Collar.nice_z _) g.nice g.det_ne h.side.nice)
  · intro x hx
    filter_upwards [he, m.metric (hm _ hx).1, m.ink (hm _ hx).1, (hm _ hx).2, hx.wall]
      with _ he g h k hz
    rw [← he, ← he, ← he]
    exact (k.vac hz g h.side).symm

lemma pull (m : Mark s r p g h) (k : Fleck s r q φ a) (hq : 3*r < q)
    (hf : Ev (ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ a ∧ (∀ y, 0 < a y) ∧
      ∀ y, defZ (φ y) = a y * defZ y)) :
    Mark s r p (tug φ a g) (tug φ a h) := by
  refine transfer (φ := φ) (a := a⁻¹) m ?_ ?_ (m.subtle.pull k hq) (fun _ _ => k.pull)
  · intro x hx
    have hd : Ev ((jacmat φ x).det ≠ 0) := (k.shade hx).near
      (continuous_fst.matrix_det.continuousAt.eventually (eventually_ne_nhds
        (show (1 : Ten).det ≠ 0 by rw [Matrix.det_one]; exact one_ne_zero)))
    refine ⟨k.veil hx, ?_⟩
    filter_upwards [hf, hd] with _ hf hd
    have hφ : niceV φ x := niceV_real.mpr (.of_contDiff hf.1)
    refine ⟨hφ, (EE.Spot.Jac_real hφ).symm ▸ hd,
      nice_real.mpr (.of_contDiff (hf.2.1.inv (fun y => (hf.2.2.1 y).ne'))),
      inv_pos.mpr (hf.2.2.1 _), .of_forall (fun y => ?_)⟩
    change defZ y = (a y)⁻¹ * defZ (φ y)
    rw [hf.2.2.2, inv_mul_cancel_left₀ (hf.2.2.1 y).ne']
  · refine hf.mono fun hf v => funext fun y => ?_
    rw [pull_apply (niceV_real.mpr (.of_contDiff hf.1)), Pi.inv_apply, inv_pow]
    rfl

end Mark

/-! ### Time reversal -/

open Canvas (timeFlip)

def aurora : Rep →ₗ[ℝ] Rep where
  toFun := Canvas.rev
  map_add' _ _ := by funext; simp [Canvas.rev, SmoothBranching.pull, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by funext; simp [Canvas.rev, SmoothBranching.pull]

section
omit [Collar.Theory]

omit [Zoom] in
lemma aurora_val (v) (x) : aurora v x = SmoothBranching.pull (v (timeFlip x)) (eta 4) := rfl

omit [Zoom] in
lemma aurora_bg : aurora bg = bg := rev_bg

lemma Veil.flip (hx : Veil s x) : Veil (-s) (timeFlip x) := by
  refine ⟨hx.wall.mono (fun hx => show 0 ≤ Collar.z _ by rw [z_timeFlip]; exact hx), ?_⟩
  exact hx.time.neg.congr (.of_forall (fun [UIdx] => by simp; abel))

lemma Mist.dawn (hg : Mist (-s) r p g) : Mist s r p (aurora g) := by
  intro x hx
  have hb : Faint r r (fun y => timeFlip y - timeFlip x) x :=
    .linear (eta 4).mulVecLin.toContinuousLinearMap
  have hi := ((hg _ hx.flip).comp_sub (f := fun y => timeFlip y) hb).map (lever (eta 4,1))
  simp only [lever_app, one_pow, inv_one, one_smul] at hi
  exact hi

lemma Subtle.dawn (hg : Subtle (-s) r g) : Subtle s r (aurora g) := by
  obtain ⟨p,hp,he⟩ := hg.gap
  exact ⟨hg.width, p, hp, he.dawn.eq (.of_forall (fun [UIdx] => by rw [map_sub, aurora_bg]))⟩

end

lemma Mark.dawn [WAction.Theory] [FG.Theory] (m : Mark (-s) r p g h) :
    Mark s r p (aurora g) (aurora h) :=
  Mark.transfer m (fun _ hx => ⟨hx.flip, .of_forall fold_rev⟩)
    (.of_forall (fun [UIdx] _ => pull_rev)) m.subtle.dawn (fun _ _ => Mist.dawn)

/-! ### Writing the residual -/

omit [Zoom] [Collar.Theory] in
lemma Quill.delta_scale (g h) (c : ℝ) :
    delta (nib g (c • h)) = c • delta (nib g h) := by
  have e (t) : nib g (c • h) t = nib g h (c*t) := by rw [nib, smul_smul, mul_comm t, nib]
  funext x
  simp only [delta, e, Pi.smul_apply]
  simpa only [mul_zero] using deriv_comp_mul_left c (fun t => nib g h t x) 0

variable [FG.Theory]

lemma Mark.drops (m : Mark s r p g h) (hb : ∀ x : Hy (V 4), Veil s x → Ev (Paper g x)) :
    Mist s r (p-4*r) (delta (nib g h)) := by
  have ho {x : Hy (V 4)} (hx : Veil s x) : Ev (OrderM 4 (dN defZ g h) x) := by
    filter_upwards [hb _ hx, m.ink hx] with _ b i
    by_cases hz : Collar.z x = 0
    · exact (FG.Theory.lead_order hz b.metric b.unit i.side i.lead .ric (nice_const 0)).1
    · exact .of_ne hz (nice_dN (Collar.nice_z _) b.metric.nice b.metric.det_ne i.side.nice) _
  have hs : Mist s r (p-4*r) (stripM 4 (dN defZ g h)) := by
    rw [show (4 : ℝ) = ((4:ℕ):ℝ) by norm_num]
    exact m.vacuum.strip m.subtle.width
      (fun _ hx => (ho hx).mono fun h => niceM_real.mp h.strip) 4
      (fun _ hx => (ho hx).mono fun h => (hood_self h.eqn).symm)
  refine hs.congr fun x hx => ?_
  filter_upwards [hb _ hx, m.ink hx] with _ b i
  filter_upwards [b.eventually, i.eventually] with y b i using delta_nib b i

theorem Mark.write [WAction.Theory] (m : Mark s r p g h)
    (hb : ∀ x : Hy (V 4), Veil s x → Ev (Paper g x))
    (k : ℕ) (hq : q < p-4*r-k*r) (hx : Veil s x) :
    Ev (∀ c : ℝ, Writes g (c • h) (nib g (c • h)) x ∧
      jnorm k (delta (nib g (c • h))) x ≤ stepR q * ‖c‖) := by
  have hd := m.drops hb x hx
  filter_upwards [hb _ hx, m.ink hx, hd.cd, (hd.jnorm m.subtle.width k).le hq]
    with _ b i hd hj c
  refine ⟨writes b (i.scale c), ?_⟩
  rw [Quill.delta_scale, jnorm_const_smul _ (hd.of_le (WithTop.coe_le_coe.mpr le_top)), mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hj) (norm_nonneg _)

/-! ### Application to the polarized polynomial -/

namespace Trine

omit [FG.Theory]

variable [Request] [Design] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI]

omit [Zoom] in
lemma stage_wall [Moment] (v a) {x} (hx : defZ x = 0) :
    stage v a x = bg x := by
  simp only [stage, Trine.jet, Pi.add_apply, Pi.smul_apply,
    (solo_ink x v).lead.order.eq_zero hx (by decide),
    (duet_ink x v v).lead.order.eq_zero hx (by decide), smul_zero, add_zero]

theorem mark [∀ [UIdx], Moment] {v u : Family Tune} {a t : Hy ℝ}
    (hr : 0 < r) (ha : RPrice q a) (hq : 4*r ≤ q)
    (hb : Mist s r (-r) (solo v)) (hc : Mist s r (-r) (duet v v))
    (hd : Mist s r (-r) (solo u)) (hg : Mist s r (-r) (duet u v))
    (hh : Mist s r (-r) (crest t u v v)) :
    Mark s r (3*q-16*r) (stage v a) (field t v u a) := by
  have hs := Mistake.poly_subtle hr ha hq hb hc
  refine ⟨hs, fun hx => (hs.det hx).mono fun h => ⟨stage_sym ..,h⟩,
    fun _ => .of_forall ((field_ink ..).rebase (.of_forall fun _ => stage_wall _ _)),
    Mistake.poly_price ha (by linarith only [hr,hq]) hd hg hh,
    Mistake.cubic hr ha hq hb hc hd hg hh fun x hx k hk =>
      hx.wall.mono fun hx => vacuum _ _ _ hx k (Nat.le_of_lt_succ hk)⟩

end Trine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
