module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Journey
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.WingPorts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Legendrian leaves

The contact planes coming from a wing; counting caustics and finding
a nonzero Poisson bracket.

Also decay along these leaves at a pin: a general smooth
iteration lemma, then application to the center variable,
transverse variable and clock. See `ShrinkAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
open scoped Snappy

section

open Bichar hiding Phase

variable {c : Cell} {p : ℝ} {g : Met} {s : End}

namespace Cell

lemma dir_ne (c : Cell) (u) : (c.dir u).2 ≠ 0 :=
  rad_pos_iff.mp ((c.unit u).symm ▸ one_pos)

/-- Wing derivative at x restricted to the transverse coordinate. -/
def tangent (c : Cell) (s : End) (x : Wing) : Side →L[ℝ] Bichar.Phase :=
  ((fderiv ℝ c.dir (s.embed x)).comp s.embed).comp (ContinuousLinearMap.inr ..)

namespace Valid

variable (h : c.Valid p g)
include h

lemma coords_radial {u} (hu : ‖u‖ < c.win.r) :
    fderiv ℝ c.coords (c.dir u) (radial (c.dir u)) = 0 := by
  have hd : DifferentiableAt ℝ c.coords (normed (c.dir u)) := by
    rw [normed_eq (c.unit u)]
    exact (h.cd_coords (h.inside_dir hu)).differentiableAt (by decide)
  have q := fderiv_comp _ hd (diff_normed (c.dir_ne u))
  rw [show c.coords ∘ normed = c.coords from funext c.coords_normed] at q
  rw [q, ContinuousLinearMap.comp_apply, fderiv_normed_radial (c.dir_ne u), map_zero]

lemma dt {x : Wing} (hx : ‖x‖ < c.win.r) (v) :
    fderiv ℝ c.coords (c.dir (s.embed x)) (c.tangent s x v) = s.embed (0, v) := by
  have hu := (s.norm_embed x).trans_lt hx
  have hd := ((h.cd_coords (h.inside_dir hu)).differentiableAt (by decide)).hasFDerivAt.comp _
    ((h.cd_dir (h.outer hu.le)).differentiableAt (by decide)).hasFDerivAt
  have q := hd.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
    (((continuous_norm.tendsto _).eventually (gt_mem_nhds hu)).mono
      fun _ hy => h.coords_dir (h.outer hy.le)))
  exact DFunLike.congr_fun q (s.embed (0, v))

lemma plane {x : Wing} (hx : ‖x‖ < c.win.r) :
    Plane (c.dir (s.embed x)) (c.tangent s x) := by
  let e y : Wing := (x.1, y)
  let f := c.dir ∘ s.embed ∘ e
  have d {y} (hy : ‖e y‖ < c.win.r) :
      ContDiffAt ℝ 1 f y ∧ fderiv ℝ f y = c.tangent s (e y) := by
    have hd := (h.cd_dir (h.outer ((s.norm_embed _).trans_lt hy).le)).of_le
      (show (1:ℕ∞ω) ≤ 5 by decide)
    refine ⟨hd.comp y (s.embed.contDiff.contDiffAt.comp y
      (contDiffAt_const.prodMk contDiffAt_id)), ?_⟩
    exact (hd.differentiableAt_one.hasFDerivAt.comp y (s.embed.hasFDerivAt.comp y
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))).fderiv
  change Plane (f x.2) (c.tangent s (e x.2))
  obtain ⟨df, eq⟩ := d (y := x.2) hx
  rw [← eq]
  apply Plane.of_legendrian df
  · have t : Continuous e := continuous_const.prodMk continuous_id
    filter_upwards [(t.norm.tendsto x.2).eventually (gt_mem_nhds hx)] with y hy v
    rw [(d hy).2]
    exact (h.pull_wing (s := s) hy.le (0, v)).trans (mul_zero _)
  · rw [eq]
    intro v r ev
    have hu := (s.norm_embed x).trans_lt hx
    change c.tangent s x v = r • radial (c.dir (s.embed x)) at ev
    have hv := h.dt (s := s) hx v
    rw [ev, map_smul, h.coords_radial hu, smul_zero] at hv
    have he := s.project_embed (0, v)
    rw [← hv, map_zero] at he
    exact congrArg Prod.snd he.symm
  · simp [Side]

lemma nonzero_bracket (i : Fin 2) (X : Bichar.Phase)
    (hx : ∀ v, dtaut X v = fderiv ℝ (fun y => (c.coords y).1.2 i) (c.dir 0) v) :
    ∃ j : Fin 2, fderiv ℝ (fun y => (c.coords y).2 j) (c.dir 0) X ≠ 0 := by
  let D := fderiv ℝ c.coords (c.dir 0)
  let T s := c.tangent s 0
  have d := ((h.cd_coords (h.inside_dir h.zero_lt)).differentiableAt (by decide)).hasFDerivAt
  let L (j : Fin 2) : Side →L[ℝ] ℝ := EuclideanSpace.proj j
  have eq (v) : dtaut X v = (D v).1.2 i := (hx v).trans (DFunLike.congr_fun
    ((L i).hasFDerivAt.comp _ d.fst.snd).fderiv v)
  have hz : ‖(0 : Wing)‖ < c.win.r := by simpa using h.chart.pos
  have plane (s) : Plane (c.dir 0) (T s) := by
    simpa only [map_zero] using h.plane (s := s) hz
  have e (s v) : D (T s v) = s.embed (0, v) := by
    simpa only [map_zero] using h.dt (s := s) hz v
  have r : D (radial (c.dir 0)) = 0 := h.coords_radial h.zero_lt
  have t : taut (c.dir 0) X = 0 := by
    rw [← dtaut_radial, dtaut_skew, eq, r]
    exact neg_zero
  have n (v) : dtaut X (T .unstable v) = 0 := by rw [eq, e]; rfl
  obtain ⟨u, m, he⟩ := (plane .unstable).complete (c.dir_ne _) t n
  by_contra! hb
  have z : (D X).2 = 0 := by
    ext j
    exact (DFunLike.congr_fun ((L j).hasFDerivAt.comp _ d.snd).fderiv X).symm.trans (hb j)
  rw [he, map_add, e, map_smul, r, smul_zero, add_zero] at z
  change u = 0 at z
  rw [z, map_zero, zero_add] at he
  let v : Side := EuclideanSpace.single i 1
  have hv := eq (T .stable v)
  rw [e, he, dtaut_eq, map_smul, smul_apply,
    ← dtaut_eq, dtaut_radial, (plane .stable).contact, smul_zero] at hv
  change 0 = v i at hv
  simp [v] at hv

end Valid
end Cell

namespace Address

variable {a : Address}

def footprint (c : Cell) (p : ℝ) (g : Met) (s : End) (i : ℤ) (t : ℝ) (x : Wing) :=
  ((mk i (t, x)).direction c p g s).1

namespace Good

variable (ha : a.Good c p g s) (hc : c.Valid p g)
include ha hc

lemma regular (h : Function.Injective (footJac g (a.i*p) (a.start c s)
    (c.tangent s a.x.2) a.x.1)) : a.regularOver c p g s := by
  have hd := ((hc.cd_dir (hc.outer ha.bound_u.le)).differentiableAt (by decide))
    |>.hasFDerivAt.comp a.x.2 s.embed.hasFDerivAt
  have ht := (phaseD_deriv ha.lives.cd1).fst.comp a.x.2 hd
  let F := fderiv ℝ (footprint c p g s a.i a.x.1) a.x.2
  suffices hi : Function.Injective F from ⟨hi, (inj_iff_surj F finrank_wing).mp hi⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ hv
  have hz : footD g (a.i*p) (a.start c s) a.x.1
      (fderiv ℝ c.dir (s.embed a.x.2) (s.embed (u, v))) = 0 :=
    (DFunLike.congr_fun ht.fderiv.symm (u, v)).trans hv
  have he : (ray g (a.i*p) (a.start c s) a.x.1).2 ⬝ᵥ 0 = c.pitch (a.u s) * u := by
    rw [← hz, ha.lives.footD_dot]
    exact hc.pull_wing ha.bound.le (u, v)
  rw [dotProduct_zero] at he
  obtain rfl : u = 0 := (mul_eq_zero.mp he.symm).resolve_left (hc.pitch_pos ha.bound_u.le).ne'
  have hv' : footJac g _ _ (c.tangent s a.x.2) _ v = 0 := hz
  exact Prod.ext rfl (h (hv'.trans (map_zero _).symm))

lemma tracking :
    ∃ X : Side →L[ℝ] Bichar.Phase, Plane (a.direction c p g s) X ∧
      ∀ t, Lives g a.x.1 (a.direction c p g s) t →
        Function.Injective (footJac g a.x.1 (a.direction c p g s) X t) →
        (a.atTime t).regularOver c p g s := by
  refine ⟨_, (hc.plane ha.bound).propagate_p ha.lives, fun t hl hi => ?_⟩
  have ht := ha.lives.p_iff.mp hl
  refine Good.regular ⟨ha.bound, ht⟩ hc ?_
  rw [direction, show c.dir (s.embed a.x.2) = a.start c s from rfl,
    ha.lives.footJac_comp_p ht] at hi
  exact hi

lemma regular_nearby :
    ∀ᶠ t in 𝓝[≠] a.x.1, (a.atTime t).Good c p g s ∧
      (a.atTime t).regularOver c p g s := by
  filter_upwards [(hc.plane ha.bound).toPencil.isolated ha.lives] with t ht
  have h : (a.atTime t).Good c p g s := ⟨ha.bound, ht.1⟩
  exact ⟨h, h.regular hc ht.2⟩

end Good

namespace Reads

def momentumPoint (U : V 4 → ℝ) (t : ℝ) (y : V 3) : Bichar.Phase :=
  (y, sp (grad U (tx t y)))

variable {D : ℝ} {U : V 4 → ℝ} (ha : a.Reads c p g s D U)
  (hc : c.Valid p g) (hD : D ∈ Icc 0 c.win.bound)

include ha hc hD

lemma hit : normed (momentumPoint U a.x.1 (a.direction c p g s).1) =
    a.direction c p g s := by
  unfold momentumPoint
  rw [show tx _ _ = a.event c p g s from rfl, ha.grad_eq hc hD, cov, sp_wav]
  exact ha.visible.valid.good.normed_loaded hc (ha.visible.valid.onClock hD)

lemma visible_later {t} (hl : Lives g a.x.1 (a.direction c p g s) t) :
    (a.atTime t).Visible c p g s ↔
      Function.Bijective (fderiv ℝ
        (fun y => (ray g a.x.1 (momentumPoint U a.x.1 y) t).1)
        (a.direction c p g s).1) := by
  let k y := (ray g a.x.1 (momentumPoint U a.x.1 y) t).1
  let x := footprint c p g s a.i
  let v := x a.x.1 a.x.2
  have hv : Lives g a.x.1 (momentumPoint U a.x.1 v) t :=
    lives_normed.mp ((ha.hit hc hD).symm ▸ hl)
  have dg : DifferentiableAt ℝ (grad U) (tx a.x.1 v) :=
    differentiableAt_pi.mpr fun _ =>
      ((ha.cd hc hD).fderiv_right le_rfl).differentiableAt_one.clm_apply (differentiableAt_const _)
  have de : DifferentiableAt ℝ (tx a.x.1) v :=
    (differentiableAt_const _).tx differentiableAt_id
  have dm : DifferentiableAt ℝ (momentumPoint U a.x.1) v :=
    differentiableAt_id.prodMk (dg.comp v de).sp
  have dk : DifferentiableAt ℝ k v :=
    ((phaseD_deriv hv.cd1).differentiableAt.comp v dm).fst
  have h := ha.visible.valid
  have ht : (a.atTime t).Valid c p g s := ⟨⟨h.good.bound, h.good.lives.p_iff.mp hl⟩, h.sign⟩
  have di : DifferentiableAt ℝ (fun y : Wing => (a.x.1, y)) a.x.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have dx : DifferentiableAt ℝ (x a.x.1) a.x.2 :=
    ((h.good.cd_direction hc).differentiableAt_one.comp _ (f := fun y => (a.x.1, y)) di).fst
  have jx : Function.Bijective (fderiv ℝ (x a.x.1) a.x.2) :=
    (h.visible_iff hc).mp ha.visible
  have eq : x t =ᶠ[𝓝 a.x.2] k ∘ x a.x.1 := by
    have dn : Tendsto (fun y : Wing => (t, y)) (𝓝 a.x.2) (𝓝 (a.atTime t).x) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [di.continuousAt.eventually (eventually_iff.mp (ha.nearby hc)),
      dn.eventually (eventually_iff.mp (ht.good.nearby hc))] with y hy hy'
    let b := Address.mk a.i (a.x.1, y)
    have hh : normed (momentumPoint U a.x.1 (x a.x.1 y)) = b.direction c p g s :=
      hy.hit hc hD
    change x t y = (pRay _ _ _ _).1
    rw [← pRay_normed, hh, direction, hy.visible.valid.good.lives.p_comp hy'.lives]
    rfl
  rw [ht.visible_iff hc]
  change Function.Bijective (fderiv ℝ (x t) a.x.2) ↔ _
  rw [eq.fderiv_eq, fderiv_comp _ dk dx]
  exact jx.of_comp_iff _

end Reads
end Address

theorem wingProvider : WingAPI where
  transport_plane hc ha := ha.tracking hc
  regular_near hc ha := ha.regular_nearby hc
  visible_time_iff hc ha hd hl := ha.visible_later hc hd hl
  bracket hc := hc.nonzero_bracket

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.wingProvider

end

namespace Shrink

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {e : E} {z : ℕ → E → Y}

/-! ## A smooth iteration lemma

Convergence to zero of z_n(y) given by a two-point recurrence near y=e:
`z₊ = (1-w) z + w U_n(y,z,z₊)`
with w allowed to be as small as 1/(n+2).
Require an order-zero estimate on `U_n` at the actual arguments;
after that we only need estimates in the limit.
-/

def pair (z : ℕ → E → Y) (n : ℕ) (y : E) := (z n y, z (n+1) y)

def Tame (e : E) (z : ℕ → E → Y) (U : ℕ → E × Y × Y → Y) :=
  ∃ q ∈ Ico (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ p in atTop ×ˢ 𝓝 e,
      ‖U p.1 (p.2, pair z p.1 p.2)‖ ≤ q * ‖pair z p.1 p.2‖ + δ

variable {U : ℕ → E × Y × Y → Y} {w : ℕ → ℝ}

def Recurrence (w : ℕ → ℝ) (e : E) (z : ℕ → E → Y) (U : ℕ → E × Y × Y → Y) :=
  ∀ᶠ p in atTop ×ˢ 𝓝 e, z (p.1+1) p.2 =
    (1-w p.1) • z p.1 p.2 + w p.1 • U p.1 (p.2, pair z p.1 p.2)

omit [NormedSpace ℝ E] in
lemma tends_zero (hw : ∀ n : ℕ, w n ∈ Icc (1/((n:ℝ)+2)) 1)
    (hc : ∀ᶠ p in atTop ×ˢ 𝓝 e, ContinuousAt (z p.1) p.2)
    (ht : Tame e z U) (hr : Recurrence w e z U) :
    Tendsto (Function.uncurry z) (atTop ×ˢ 𝓝 e) (𝓝 0) := by
  obtain ⟨q, ⟨_, hq⟩, ht⟩ := ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := (1-q)*ε/2
  have hd : 0 < δ := div_pos (mul_pos (sub_pos.mpr hq) he) (by norm_num)
  obtain ⟨_, hN, _, hs, h⟩ := eventually_prod_iff.mp (hc.and ((ht δ hd).and hr))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hN
  let L (n : ℕ) := Real.log (n+2)
  let B := ‖z N e‖ + δ * L N + 1
  have ht : Tendsto (fun n => δ * L n) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _
      _ tendsto_natCast_atTop_atTop)).const_mul_atTop hd
  have hB : ∀ᶠ y in 𝓝 e, ‖z N y‖ + δ * L N < B :=
    ((h (hN N le_rfl) hs.self_of_nhds).1.norm.add continuousAt_const).eventually
      (gt_mem_nhds (lt_add_one _))
  refine eventually_prod_iff.mpr ⟨_, (eventually_ge_atTop N).and (ht.eventually (eventually_ge_atTop B)),
    _, hs.and hB, ?_⟩
  rintro m ⟨hm, hb⟩ y ⟨hy, hy'⟩
  rw [dist_zero_right]
  by_contra! hm'
  suffices ∀ n, N ≤ n → ε ≤ ‖z n y‖ → ‖z n y‖ + δ * L n < B from
    (this m hm hm').not_ge (le_add_of_nonneg_of_le (norm_nonneg _) hb)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => hy'
  | succ n hn ih =>
    intro hz
    obtain ⟨_, hu, eq⟩ := h (hN n hn) hy
    let a := ‖z n y‖
    let b := ‖z (n+1) y‖
    let c := ‖U n (y, pair z n y)‖
    change c ≤ q * max a b + δ at hu
    have he' : ε ≤ max a b := hz.trans (le_max_right _ _)
    have hc : c ≤ max a b - δ := by
      linarith only [hu, show 2*δ = (1-q)*ε by unfold δ; ring,
        mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hq.le)]
    obtain ⟨hw, hw'⟩ := hw n
    have hp : 0 < w n := lt_of_lt_of_le (by positivity) hw
    have bound : b ≤ max a b - w n * δ := calc
      b ≤ (1-w n) * a + w n * c := by
        change ‖z (n+1) y‖ ≤ _
        rw [eq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hw'),
          Real.norm_of_nonneg hp.le]
      _ ≤ (1-w n) * max a b + w n * (max a b - δ) := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hw'))
        (mul_le_mul_of_nonneg_left hc hp.le)
      _ = _ := by ring
    have ha : b < a := (lt_max_iff.mp
      (bound.trans_lt (sub_lt_self _ (mul_pos hp hd)))).resolve_right (lt_irrefl _)
    rw [max_eq_left ha.le] at bound
    apply lt_of_le_of_lt _ (ih (hz.trans ha.le))
    have hL : L (n+1) - L n ≤ w n := by
      refine le_trans ?_ hw
      unfold L
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      push_cast
      exact le_of_eq (by field_simp; ring)
    change b + _ ≤ a + _
    linarith only [bound, mul_le_mul_of_nonneg_left hL hd.le]

def insert (P : (E →L[ℝ] Y) × (E →L[ℝ] Y)) : E →L[ℝ] E × Y × Y :=
  (ContinuousLinearMap.id ..).prod (P.1.prod P.2)

lemma insert_right (P : (E →L[ℝ] Y) × (E →L[ℝ] Y)) (v) :
    ‖(insert P v).2‖ ≤ ‖P‖ * ‖v‖ :=
  max_le (P.1.le_of_opNorm_le (le_max_left _ _) v)
    (P.2.le_of_opNorm_le (le_max_right _ _) v)

variable {V : E × Y × Y → Y} {q : ℝ}

lemma derivative_bound
    (hd : DifferentiableAt ℝ V (e,0))
    (hv : ∀ᶠ p in 𝓝 (e,0), ‖V p‖ ≤ q * ‖p.2‖) (u : E × Y × Y) :
    ‖fderiv ℝ V (e,0) u‖ ≤ q * ‖u.2‖ := by
  have hz : V (e,0) = 0 := by simpa using hv.self_of_nhds
  let l (t : ℝ) := (e,0) + t • u
  have hl : l 0 = (e,0) := by simp [l]
  have dl : HasDerivAt l u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (e,0)
  rw [← hl] at hd hv hz ⊢
  apply le_of_tendsto (hd.hasFDerivAt.comp_hasDerivAt _ dl).tendsto_slope_zero.norm
  filter_upwards [dl.continuousAt.continuousWithinAt.eventually hv, self_mem_nhdsWithin]
    with t ht (ht' : t ≠ 0)
  rw [zero_add, Function.comp_apply, Function.comp_apply, hz, sub_zero, norm_smul, norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr ht')]
  apply ht.trans
  rw [show (l t).2 = t • u.2 from zero_add _, norm_smul, mul_left_comm]

lemma insert_bound (hq : 0 ≤ q)
    {D F : E × Y × Y →L[ℝ] Y} (h : ∀ u, ‖F u‖ ≤ q * ‖u.2‖)
    {r : ℝ} (hd : ‖D-F‖ ≤ r) (P : (E →L[ℝ] Y) × (E →L[ℝ] Y)) :
    ‖D.comp (insert P)‖ ≤ (q+r) * ‖P‖ + r := by
  have hr := (norm_nonneg _).trans hd
  refine (D.comp _).opNorm_le_bound (by positivity) fun v => ?_
  let u := insert P v
  calc
    _ = ‖F u + (D-F) u‖ := by rw [sub_apply, add_sub_cancel]; rfl
    _ ≤ q * ‖u.2‖ + r * ‖u‖ :=
      (norm_add_le ..).trans (add_le_add (h u) ((D-F).le_of_opNorm_le hd _))
    _ ≤ q * (‖P‖*‖v‖) + r * (‖v‖ + ‖P‖*‖v‖) := by
      have hs := insert_right P v
      refine add_le_add (mul_le_mul_of_nonneg_left hs hq)
        (mul_le_mul_of_nonneg_left ?_ hr)
      change max ‖v‖ ‖u.2‖ ≤ _
      exact max_le (le_add_of_nonneg_right (by positivity))
        (hs.trans (le_add_of_nonneg_left (by positivity)))
    _ = _ := by ring

/- We now have the ingredient estimates to differentiate the recurrence.
For Dz, the new U is DU along the orbit, applied to (identity, pair).
* It converges smoothly at the next lower order: by induction for z itself.
* Order-zero bound on the new limit: derivative_bound for the previous limit.
* Tameness along the orbit: similar; estimate via DU's proximity to its limit.
-/

lemma insert_cd {m : ℕ∞ω} :
    ContDiff ℝ m (insert (E := E) (Y := Y)) := by
  have h : ContDiff ℝ m (fun p : (E →L[ℝ] Y) × (E →L[ℝ] Y) =>
      (ContinuousLinearMap.id ℝ E, ContinuousLinearMap.prodL ℝ p)) :=
    contDiff_const.prodMk (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E)
      (F := Y) (G := Y) ℝ).contDiff
  have t := (ContinuousLinearMap.prodL ℝ).contDiff.comp h
  exact t
lemma smooth_limit {m : ℕ} (hw : ∀ n : ℕ, w n ∈ Icc (1/((n:ℝ)+2)) 1)
    (hc : ∀ᶠ p in atTop ×ˢ 𝓝 e, ContDiffAt ℝ m (z p.1) p.2)
    (ht : Tame e z U) (hr : Recurrence w e z U)
    (hu : TendsCAt m atTop U V (e,0))
    (hq : q ∈ Ico (0:ℝ) 1) (hv : ∀ᶠ p in 𝓝 (e,0), ‖V p‖ ≤ q * ‖p.2‖) :
    TendsCAt m atTop z 0 e := by
  induction m generalizing Y with
  | zero =>
    have hc' := hc.mono fun _ h => h.continuousAt
    exact .zero (tends_zero hw hc' ht hr) hc' (.of_forall fun _ => continuousAt_const)
  | succ m ih =>
    rw [Nat.cast_succ] at hc hu ⊢
    have hm : (m:ℕ∞ω) ≤ m+1 := le_self_add
    have h1 : (1:ℕ∞ω) ≤ m+1 := le_add_self
    have hz := ih (hc.mono fun _ h => h.of_le hm) ht hr (hu.of_le hm) hv
    let Z n := fderiv ℝ (z n)
    let D n y := fderiv ℝ (U n) (y, pair z n y)
    let F y := fderiv ℝ V (y, 0)
    let W n (p : E × _) := (D n p.1).comp (insert p.2)
    let L (p : E × _) := (F p.1).comp (insert p.2)
    have hs := tendsto_add_atTop_nat 1
    have a := tendsCAt_id.prodMk (hz.prodMk (hz.reindex hs))
    have d : TendsCAt m atTop D F e := a.andThen (hu.fderiv_right le_rfl)
    have b : ∀ᶠ y in 𝓝 e, ∀ u, ‖F y u‖ ≤ q * ‖u.2‖ := by
      have t : Tendsto (fun y => (y, (0 : Y × Y))) (𝓝 e) (𝓝 (e,0)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [t.eventually (hu.eventually_differentiableAt₀ h1),
        t.eventually hv.eventually_nhds] with y hd hy using derivative_bound hd hy
    have gz := hc.mono fun _ h => ((h.of_le h1).differentiableAt_one).hasFDerivAt
    refine .succ_of_hasFDerivAt hz.tendsto gz (.of_forall fun _ => hasFDerivAt_const ..)
      (ih (z := Z) (U := W) (V := L) (hc.mono fun _ h => h.fderiv_right le_rfl) ?_ ?_ ?_ ?_)
    · obtain ⟨t, hqt, ht⟩ := exists_between hq.2
      refine ⟨t, ⟨hq.1.trans hqt.le, ht⟩, fun δ hd => ?_⟩
      let r := min (t-q) δ
      have rr : 0 < r := lt_min (sub_pos.mpr hqt) hd
      filter_upwards [Metric.tendsto_nhds.mp d.tendsto r rr] with p hp
      rw [dist_eq_norm] at hp
      refine (insert_bound hq.1 b.self_of_nhds hp.le _).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mp (min_le_left _ _))
        (norm_nonneg _)) (min_le_right _ _)
    · unfold Recurrence at *
      filter_upwards [hr.eventually_snd, gz, (hs.prodMap tendsto_id).eventually gz,
        (tendsto_fst.prodMk a.tendsto).eventually (hu.eventually_differentiableAt h1)]
        with p he h₀ h₁ hu
      have u := hu.hasFDerivAt.comp p.2 ((hasFDerivAt_id _).prodMk (h₀.prodMk h₁))
      exact (((h₀.const_smul _).add (u.const_smul _)).congr_of_eventuallyEq he).fderiv
    · exact d.fst'.clm_comp (tendsCAt_snd.post insert_cd.contDiffAt)
    · filter_upwards [continuousAt_fst.eventually b] with p hp
      simpa using insert_bound hq.1 hp (D := F p.1) (r := 0) (by simp) p.2

/-! ## Charts along the orbit -/

open Bichar hiding Phase

def pick (s : End) {Z : Type} (a b : Z) : Z :=
  match s with
  | .stable => a
  | .unstable => b

def i (s : End) (n : ℕ) := pick s n (n+1)
def j (s : End) (n : ℕ) := pick s (n+1) n

lemma tends_i (s) : Tendsto (i s) atTop atTop := by
  cases s
  · exact tendsto_id
  · exact tendsto_add_atTop_nat 1

structure Trail (c : Cell) (p : ℝ) (g : Met) (s : End) (x : ℕ → Wing) : Prop where
  pin : c.Pinned p g
  bound (n) : ‖x n‖ < c.win.r
  sign (n) : 0 < signed s (x n).1
  step (n) : c.chart.flap s (x (i s n)) = x (j s n)
  mono : Antitone (fun n => ‖x n‖)
  zero : Tendsto x atTop (𝓝 0)

variable {p : ℝ} {s : End}

lemma trail {c : Cell} {g : Met} {a : Address}
    (hc : c.Pinned p g) (ha : a.Valid c p g s) :
    Trail c p g s (a.onWing c p g s) := by
  let r := a.trip c p g s
  have t : r.Cruise s a.i := ha.stays.cruise hc
  change Trail _ _ _ _ (fun n => r.part s (s.reach a.i n))
  refine ⟨hc, fun n => t.bound (s.later_reach ..) s,
    fun n => (ha.travels hc (s.later_reach _ n)).right.1.sign, fun n => ?_, ?_, ?_⟩
  · have hs : c.chart.step (r.x (s.reach a.i (i s n))) = r.x (s.reach a.i (j s n)) := by
      have h := t.step (s.later_reach _ n)
      rw [← s.reach_add] at h
      cases s <;> exact h
    unfold Chart.flap
    simp only [Function.comp_apply]
    rw [t.wing (s.later_reach ..), hs]; rfl
  · refine antitone_nat_of_succ_le fun n => ?_
    rw [s.reach_add]
    exact (t.later (s.later_reach ..)).norm (s.later_reach ..)
  · have h := t.zero_part
    rw [← s.map_reach a.i, tendsto_map'_iff] at h
    exact h

variable {C : E → Cell} {G : E → Met} {m : ℕ} {x : ℕ → E → Wing}

def flap (C : E → Cell) (s : End) (v : E × Wing) := (C v.1).chart.flap s v.2

def f (C : E → Cell) (v : E × ℝ) := (C v.1).chart.f v.2

def speed (p : ℝ) (C : E → Cell) (s : End) (x : ℕ → E → Wing) (n : ℕ) (y : E) :=
  p * deriv ((C y).chart.clock s 0) (x n y).1

structure Plot (m : ℕ) (p : ℝ) (C : E → Cell) (G : E → Met)
    (s : End) (x : ℕ → E → Wing) (e : E) : Prop where
  ok : ∀ᶠ y in 𝓝 e, Trail (C y) p (G y) s (fun n => x n y)
  fixed : ∀ᶠ y in 𝓝 e, (C y).win = (C e).win
  cdFlap : ∀ᶠ y in 𝓝 e, ∀ u, ‖u‖ ≤ (C y).win.r →
    ContDiffAt ℝ (m+1+1) (flap C s) (y,u)
  cdf : ∀ᶠ y in 𝓝 e, ∀ u, |u| ≤ (C y).win.r →
    ContDiffAt ℝ (m+1+1) (f C) (y,u)
  start : ContDiffAt ℝ m (x 0) e
  startSpeed : ContDiffAt ℝ m (speed p C s x 0) e

lemma inj {c : Cell} {g : Met} (hc : c.Pinned p g) {u v : Wing}
    (hu : ‖u‖ < c.win.r) (hv : ‖v‖ < c.win.r)
    (he : c.chart.flap s u = c.chart.flap s v) : u = v := by
  let k x := s.project (c.coords (pRay g p (c.dir (s.embed x)) 0))
  have hk {x} (hx : ‖x‖ < c.win.r) : k (c.chart.flap s x) = x := by
    have hb := ((s.norm_embed _).trans_lt hx).le
    have ho := hc.valid.outer hb
    unfold k
    rw [← hc.valid.chart.step_embed s hx.le, ← hc.valid.seam hb,
      (hc.valid.lives_dir ho).p_back, c.coords_normed, hc.valid.coords_dir ho,
      s.project_embed]
  rw [← hk hu, he, hk hv]

lemma le_m : (m:ℕ∞ω) ≤ m+1+1 := le_self_add.trans le_self_add

variable [CompleteSpace E]

namespace Plot

variable (h : Plot m p C G s x e)
include h

/-- Jointly around e the iterates are smooth. On the unstable side we use
the inverse function theorem for the flap (the step restricted to a wing);
the local inverse gives the actual orbit thanks to flap injectivity there. -/
lemma cd : ∀ᶠ y in 𝓝 e, ∀ n, ContDiffAt ℝ m (x n) y := by
  filter_upwards [h.start.eventually (by simp), h.fixed.eventually_nhds,
    h.ok.eventually_nhds, h.cdFlap] with y h₀ hf ok cd n
  have t := ok.self_of_nhds
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have hb := t.bound (i s n)
    have d := cd _ hb.le
    cases s <;> simp only [i,pick] at hb d
    · have dv := (d.of_le le_m).comp y (contDiffAt_id.prodMk ih)
      exact dv.congr_of_eventuallyEq (ok.mono fun _ hk => (hk.step n).symm)
    · let a := (y, x (n+1) y)
      let F (v : E × Wing) := (v.1, flap C .unstable v)
      have hm : (m:ℕ∞ω)+1+1 ≠ 0 := by simp
      have jac : (fderiv ℝ F a).IsInvertible := by
        rw [differentiableAt_fst.fderiv_prodMk (d.differentiableAt hm), fderiv_fst]
        apply invertible_triangular
        rw [← fderiv_slice2 (d.differentiableAt hm)]
        exact inv_of_bij (t.pin.valid.chart.jac_flap _ hb)
      have cdF : ContDiffAt ℝ (m+1+1) F a := contDiffAt_fst.prodMk d
      obtain ⟨_, H, th, _, left, _, right⟩ :=
        (cdF.tendsCAt (l := pure ())).exists_inverse le_add_self jac
      have center := left.self_of_nhds
      let b z := (z, x n z)
      have be : b y = F a := Prod.ext rfl (t.step n).symm
      have db : ContDiffAt ℝ m b y := contDiffAt_id.prodMk ih
      rw [← be] at th center right
      have dv := ((th.contDiffAt.of_le le_m).comp y db).snd
      have hb' : ‖(H (b y)).2‖ < (C y).win.r := center.symm ▸ hb
      refine dv.congr_of_eventuallyEq ?_
      filter_upwards [ok, hf, db.continuousAt.eventually right,
        dv.continuousAt.norm.eventually (gt_mem_nhds hb')] with z t fw he bz
      refine inj t.pin (t.bound _) (by rw [fw, ← hf.self_of_nhds]; exact bz)
        ((t.step n).trans ?_)
      have ef : (H (b z)).1 = z := congrArg Prod.fst he
      have es : flap C .unstable (H (b z)) = x n z := congrArg Prod.snd he
      unfold flap at es
      rw [ef] at es
      exact es.symm

lemma zero : Tendsto (Function.uncurry x) (atTop ×ˢ 𝓝 e) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp h.ok.self_of_nhds.zero ε he).exists
  rw [dist_zero_right] at hN
  have b := (h.cd.self_of_nhds N).continuousAt.norm.eventually (gt_mem_nhds hN)
  filter_upwards [tendsto_snd.eventually (h.ok.and b),
    tendsto_fst.eventually (eventually_ge_atTop N)] with v hv hn
  rw [dist_zero_right]; exact (hv.1.mono hn).trans_lt hv.2

end Plot

/-! ## Center: use reciprocal coordinate divided by n+1 -/

omit [CompleteSpace E] in
lemma factor [CompleteSpace Y] {n : ℕ∞ω} (hn : n ≠ ω) {F : E × Y → Y}
    (hc : ContDiffAt ℝ (n+1) F (e,0))
    (hz : ∀ᶠ y in 𝓝 e, F (y,0) = 0) :
    ∃ B : E × Y → Y →L[ℝ] Y, ContDiffAt ℝ n B (e,0) ∧
      (∀ᶠ y in 𝓝 e, B (y,0) = fderiv ℝ (fun t => F (y,t)) 0) ∧
      ∀ᶠ v in 𝓝 (e,0), F v = B v v.2 := by
  let L := ContinuousLinearMap.inr ℝ E Y
  let l : Filter Unit := pure ()
  have t := hc.tendsCAt (l := l)
  have ts : TendsCOn (n+1) l (fun _ => F) F (segment ℝ (e,0) (e,0)) := by
    rw [segment_same]
    rintro _ rfl
    exact t
  have a : TendsCAt n l (fun _ v => (v.1, (0 : Y))) (fun v => (v.1, 0)) ((e,0) : E × Y) :=
    tendsCAt_fst.prodMk tendsCAt_fixed
  have b := (a.segDeriv tendsCAt_id ts le_rfl hn).clm_comp (tendsCAt_fixed (c := L))
  refine ⟨_, b.contDiffAt, ?_, ?_⟩
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (t.eventually_differentiableAt₀ le_add_self)] with y d
    rw [segDeriv_self]; exact (fderiv_slice2 d).symm
  · have s := a.contDiffAt.continuousAt.tendsto.prodMk_nhds tendsto_id
    filter_upwards [((tendsto_pure.2 (.of_forall fun _ => rfl)).prodMk s).eventually
        ((t.of_le le_add_self).eventually_segDeriv), continuousAt_fst.eventually hz]
      with v hv hv'
    rw [hv', sub_zero] at hv
    rw [ContinuousLinearMap.comp_apply, show L v.2 = v - (v.1,0) by
      exact Prod.ext (sub_self _).symm (sub_zero _).symm]
    exact hv.symm

omit [CompleteSpace E] in
lemma factor_real {n : ℕ∞ω} (hn : n ≠ ω) {F : E × ℝ → ℝ}
    (hc : ContDiffAt ℝ (n+1) F (e,0))
    (hz : ∀ᶠ y in 𝓝 e, F (y,0) = 0) :
    ∃ b : E × ℝ → ℝ, ContDiffAt ℝ n b (e,0) ∧
      (∀ᶠ y in 𝓝 e, b (y,0) = deriv (fun t => F (y,t)) 0) ∧
      ∀ᶠ v in 𝓝 (e,0), F v = v.2 * b v := by
  obtain ⟨B, h, h₀, he⟩ := factor hn hc hz
  refine ⟨fun v => B v 1, h.clm_apply contDiffAt_const,
    h₀.mono fun _ e => DFunLike.congr_fun e 1, he.mono fun v e => ?_⟩
  rw [e, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

lemma second {a b : ℝ → ℝ} (hb : ContDiffAt ℝ 1 b 0)
    (he : ∀ᶠ t in 𝓝 0, a t = t * b t) :
    deriv (deriv a) 0 = deriv b 0 + deriv b 0 := by
  have d : HasDerivAt (fun t => t * deriv b t) (deriv b 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have c : ContinuousAt (deriv b) 0 :=
      (hb.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    apply c.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [zero_add, zero_mul, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht]
  refine ((hb.differentiableAt_one.hasDerivAt.add d).congr_of_eventuallyEq ?_).deriv
  filter_upwards [he.eventually_nhds, hb.eventually (by simp)] with t ht hb
  have e := (((hasDerivAt_id' t).mul hb.differentiableAt_one.hasDerivAt).congr_of_eventuallyEq ht).deriv
  simpa only [Pi.add_apply, one_mul] using e

namespace Plot

variable (h : Plot m p C G s x e)
include h

omit [CompleteSpace E] in
lemma reciprocal : ∃ A : E × ℝ → ℝ,
    ContDiffAt ℝ m A (e,0) ∧ (∀ᶠ y in 𝓝 e, A (y,0) = 1) ∧
    ∀ᶠ v in 𝓝 (e,0), v.2 ≠ 0 → (f C v)⁻¹ - v.2⁻¹ = A v := by
  have d := h.cdf.self_of_nhds 0
    (abs_zero.le.trans h.ok.self_of_nhds.pin.valid.chart.pos.le)
  obtain ⟨b, db, b₀, be⟩ := factor_real (by simp) d (h.ok.mono fun _ t => t.pin.zero)
  have o : ∀ᶠ y in 𝓝 e, b (y,0) = 1 := (b₀.and h.ok).mono
    fun _ ⟨h₀,t⟩ => h₀.trans t.pin.valid.chart.dynamics.linear
  obtain ⟨a, da, a₀, ae⟩ := factor_real (by simp) (contDiffAt_const.sub db)
    (o.mono fun _ hy => sub_eq_zero.mpr hy.symm)
  have n : b (e,0) ≠ 0 := o.self_of_nhds.symm ▸ one_ne_zero
  refine ⟨_, da.div (db.of_le le_self_add) n, ?_, ?_⟩
  · rw [nhds_prod_eq] at be
    have dd := (db.of_le le_add_self).eventually (by simp)
    filter_upwards [o, a₀, h.ok, be.curry,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually dd] with y ob ha t he hd
    have eq := second (hd.comp (0:ℝ) (contDiffAt_const.prodMk contDiffAt_id))
      (a := (C y).chart.f) he
    rw [t.pin.valid.chart.dynamics.quadratic] at eq
    rw [Pi.div_apply, ob, div_one, ha, deriv_const_sub]
    simp only [Function.comp_def, id_eq] at eq
    linarith only [eq]
  · filter_upwards [ae, be, db.continuousAt.eventually_ne n] with v ha hb ne hv
    rw [Pi.div_apply,hb]
    field_simp
    exact ha

end Plot

variable {c : Cell} {g : Met} {v : ℕ → Wing}

lemma Trail.ne (t : Trail c p g s v) (n) : (v n).1 ≠ 0 :=
  fun e => (t.sign n).ne' (by rw [e, signed_zero])

lemma Trail.iter (t : Trail c p g s v) (n) :
    c.chart.f (v (i s n)).1 = (v (j s n)).1 := by
  rw [← t.pin.valid.chart.flap_fst s (t.bound _).le, t.step]

omit [CompleteSpace E] in
lemma pick_tends {n : ℕ∞ω} :
    TendsCAt n (atTop : Filter ℕ)
      (fun _ v => pick s v.2.1 v.2.2) (fun v => pick s v.2.1 v.2.2)
      ((e, (0,0)) : E × Y × Y) := by
  cases s
  · exact tendsCAt_snd.fst
  · exact tendsCAt_snd.snd

lemma select {S Z : Type} (s) (z : ℕ → S → Z) (n y) :
    pick s (pair z n y).1 (pair z n y).2 = z (i s n) y := by cases s <;> rfl

lemma weight_le (n : ℕ) : 1 / ((n:ℝ)+2) ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The center tends to zero smoothly.

First we get smooth convergence of the reciprocal times ±1/(n+1),
to one. Its recurrence has weight 1/(n+2); the forcing is the
increment in reciprocal coordinate (a regular function A by
the preceding factorization, tending to one). To apply the
iteration lemma we need to see this forcing also as a function
of unspecialized iteration variable near its limiting value. -/
lemma Plot.center (h : Plot m p C G s x e) :
    TendsCAt m atTop (fun n y => (x n y).1) 0 e := by
  obtain ⟨A, d, o, ha⟩ := h.reciprocal
  let k (n : ℕ) := pick s (1:ℝ) (-1) / (n+1)
  let z n y := k n * (x n y).1⁻¹ - 1
  have tk : Tendsto k atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have recover (n y) : k n / (z n y + 1) = (x n y).1 := by
    have kn : k n ≠ 0 := div_ne_zero (by cases s <;> simp [pick]) (by positivity)
    rw [show z _ _ + 1 = _ from sub_add_cancel .., div_mul_eq_div_div, div_self kn,
      one_div, inv_inv]
  suffices t : TendsCAt m atTop z 0 e from
    ((tendsCAt_const tk).div (t.add (tendsCAt_fixed (c := 1))) (by simp)).congr
      (.of_forall fun _ => recover ..) (.of_forall fun _ => zero_div _)
  let U n (v : E × ℝ × ℝ) := A (v.1, k (i s n) / (pick s v.2.1 v.2.2 + 1)) - 1
  have hu : TendsCAt m atTop U 0 (e,0) := by
    have b := (tendsCAt_const (tk.comp (tends_i s))).div
      ((pick_tends (e := e) (n := m) (s := s)).add (tendsCAt_fixed (c := 1)))
      (by cases s <;> simp [pick])
    simp only [zero_div] at b
    refine (((tendsCAt_fst.prodMk b).post d).sub (tendsCAt_fixed (c := 1))).congr
      (.of_forall fun _ => rfl) ?_
    filter_upwards [continuousAt_fst.eventually o] with v hv using sub_eq_zero.mpr hv
  have eq (n y) : U n (y, pair z n y) = A (y, (x (i s n) y).1) - 1 := by
    unfold U
    rw [select, recover]
  have t : Tendsto (fun v => (v.2, (x (i s v.1) v.2).1)) (atTop ×ˢ 𝓝 e) (𝓝 (e,0)) :=
    tendsto_snd.prodMk_nhds (h.zero.fst_nhds.comp ((tends_i s).prodMap tendsto_id))
  refine smooth_limit (w := fun n => 1 / ((n:ℝ)+2))
    (fun n => ⟨le_rfl,weight_le n⟩) ?_ ?_ ?_ hu (q := 0) ⟨le_rfl, one_pos⟩ (by simp)
  · filter_upwards [tendsto_snd.eventually (h.ok.and h.cd)] with v hv
    exact (contDiffAt_const.mul ((hv.2 v.1).fst.inv (hv.1.ne v.1))).sub contDiffAt_const
  · refine ⟨0, ⟨le_rfl, one_pos⟩, fun δ hd => ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (d.continuousAt.tendsto.comp t) δ hd] with v hv
    rw [dist_eq_norm, o.self_of_nhds] at hv
    rw [eq, zero_mul, zero_add]; exact hv.le
  · filter_upwards [t.eventually ha, tendsto_snd.eventually h.ok] with ⟨n, y⟩ he ht
    rw [eq, ← he (ht.ne _), smul_eq_mul, smul_eq_mul]
    unfold f
    rw [ht.iter]
    cases s <;> simp only [z,k,i,j,pick,Nat.cast_add,Nat.cast_one] <;> field_simp <;> ring

/-! ## Transverse contraction -/

/- Linear-looking clamps: allow the coefficient to depend
on the pair too. For the transverse variable times growing
exponential, we get such a recurrence by factoring the
transverse-flap function at zero transverse coordinate.
Smooth dependence of the center variable was paid for separately. -/

omit [CompleteSpace E] in
lemma clamp {M : ℕ → E × Y × Y → Y →L[ℝ] Y} {N : E × Y × Y → Y →L[ℝ] Y}
    (hc : ∀ᶠ p in atTop ×ˢ 𝓝 e, ContDiffAt ℝ m (z p.1) p.2)
    (t : TendsCAt m atTop M N (e,0))
    (small : ‖N (e,0)‖ < 1)
    (ht : Tendsto (fun p => M p.1 (p.2, pair z p.1 p.2)) (atTop ×ˢ 𝓝 e) (𝓝 (N (e,0))))
    (step : ∀ᶠ p in atTop ×ˢ 𝓝 e,
      z (p.1+1) p.2 = M p.1 (p.2, pair z p.1 p.2) (z p.1 p.2)) :
    TendsCAt m atTop z 0 e := by
  obtain ⟨q,hq,hq'⟩ := exists_between small
  have h : q ∈ Ico 0 1 := ⟨(norm_nonneg _).trans hq.le, hq'⟩
  have bound {L : Y →L[ℝ] Y} (hL : ‖L‖ < q) (v : Y × Y) :
      ‖L v.1‖ ≤ q * ‖v‖ :=
    (L.le_of_opNorm_le hL.le _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) h.1)
  refine smooth_limit (w := fun _ => 1) (fun n => ⟨weight_le n,le_rfl⟩) hc ?_ ?_
    (t.clm_apply tendsCAt_snd.fst) h ?_
  · exact ⟨q,h, fun _ hd => (ht.norm.eventually (gt_mem_nhds hq)).mono fun _ hy =>
      (bound hy _).trans (le_add_of_nonneg_right hd.le)⟩
  · exact step.mono fun _ he => he.trans (by rw [sub_self,zero_smul,one_smul,zero_add]; rfl)
  · exact (t.contDiffAt.continuousAt.norm.eventually (gt_mem_nhds hq)).mono
      fun _ hy => bound hy _

lemma strict [ProperSpace Y] {L : Y →L[ℝ] Y} (h : ∀ v, v ≠ 0 → ‖L v‖ < ‖v‖) : ‖L‖ < 1 := by
  obtain ⟨v, hv, hm⟩ := (Make.compact_disk 1).exists_isMaxOn
    ⟨0, (norm_zero.trans_le zero_le_one)⟩ L.continuous.norm.continuousOn
  have b : ‖L‖ ≤ ‖L v‖ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun _ hx => hm hx.le
  refine b.trans_lt ?_
  rcases eq_or_ne v 0 with rfl|ne
  · simp
  · exact (h v ne).trans_le hv

lemma exp_down {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => Real.exp (-(r * n))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)

namespace Plot

variable (h : Plot m p C G s x e)
  {r : ℝ} (hr : 0 < r)
  (hs : ∀ v, v ≠ 0 → ‖(C e).chart.blocks.1 v‖ < Real.exp (-r) * ‖v‖)
  (hu : ∀ v, v ≠ 0 → Real.exp r * ‖v‖ < ‖(C e).chart.blocks.2 v‖)
include h hs hu

lemma matrix : ∃ M : E × Wing → Block, ContDiffAt ℝ m M (e,0) ∧
    ‖Real.exp r • M (e,0)‖ < 1 ∧ ∀ᶠ v in atTop ×ˢ 𝓝 e,
      (x (v.1+1) v.2).2 = M (v.2, x (i s v.1) v.2) (x v.1 v.2).2 := by
  have val := h.ok.self_of_nhds.pin.valid.chart
  let F (v : (E × ℝ) × Side) := (flap C s (v.1.1, (v.1.2,v.2))).2
  have d : ContDiffAt ℝ (m+1) F ((e,0),0) :=
    (((h.cdFlap.self_of_nhds 0 (by simpa using val.pos.le)).of_le le_self_add).comp
      ((e,0),0) (f := fun v : (E × ℝ) × Side => (v.1.1, v.1.2, v.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).snd
  have z : ∀ᶠ y in 𝓝 (e,0), F (y,0) = 0 := by
    filter_upwards [continuousAt_fst.eventually (h.ok.and h.fixed),
      continuousAt_snd.abs.eventually (ge_mem_nhds (abs_zero.trans_lt val.pos))]
      with y hy hb
    exact congrArg Prod.snd (hy.1.pin.valid.chart.flap_axis s (by rw [hy.2]; exact hb))
  obtain ⟨B', d', b', e'⟩ := factor (by simp) d z
  let B (v : E × Wing) := B' ((v.1,v.2.1),v.2.2)
  have cd : ContDiffAt ℝ m B (e,0) :=
    d'.comp (e,0) (f := fun v : E × Wing => ((v.1,v.2.1), v.2.2))
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  have blk : B (e,0) = pick s (C e).chart.blocks.1 (C e).chart.blocks.2 := by
    cases s <;> exact b'.self_of_nhds
  have t := h.zero.comp ((tends_i s).prodMap tendsto_id)
  have vv := tendsto_snd.prodMk_nhds t
  have eq : ∀ᶠ v in atTop ×ˢ 𝓝 e,
      (x (j s v.1) v.2).2 = B (v.2,x (i s v.1) v.2) (x (i s v.1) v.2).2 := by
    filter_upwards [tendsto_snd.eventually h.ok,
      ((tendsto_snd.prodMk_nhds t.fst_nhds).prodMk_nhds t.snd_nhds).eventually e'] with v tr he
    exact (congrArg Prod.snd (tr.step v.1)).symm.trans he
  cases s
  · refine ⟨B,cd, strict fun v ne => ?_, eq⟩
    rw [blk, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have t := hs v ne
    rw [Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _)] at t
    exact t
  · have hi : (B (e,0)).IsInvertible := by
      rw [blk]
      exact inv_of_bij ((LA.det_ne_iff _).mp val.dynamics.hyper.unstable_det)
    refine ⟨_, hi.contDiffAt_map_inverse.comp _ cd, strict ?_, ?_⟩
    · intro v ne
      obtain ⟨w,rfl⟩ := hi.bijective.2 v
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Function.comp_apply,
        hi.inverse_apply_eq.mpr (Eq.refl _), blk]
      exact hu w (by rintro rfl; exact ne (map_zero _))
    · filter_upwards [eq, (cd.continuousAt.tendsto.comp vv).eventually
        (ContinuousLinearEquiv.isOpen.eventually_mem hi)] with v he hv
      exact ((ContinuousLinearMap.IsInvertible.inverse_apply_eq hv).mpr he).symm

include hr in
lemma transverse :
    TendsCAt m atTop (fun (n : ℕ) y => Real.exp (r*n) • (x n y).2) 0 e := by
  obtain ⟨B, d, small, eq⟩ := h.matrix hs hu
  let k (n : ℕ) := Real.exp (-(r*i s n))
  let z (n : ℕ) y := Real.exp (r*n) • (x n y).2
  let M n (v : E × Side × Side) :=
    Real.exp r • B (v.1, (x (i s n) v.1).1, k n • pick s v.2.1 v.2.2)
  have t : TendsCAt m atTop M (fun v => Real.exp r • B (v.1,0)) (e,0) := by
    have b := (tendsCAt_const ((exp_down hr).comp (tends_i s))).smul
      (pick_tends (e := e) (n := m) (s := s) (Y := Side))
    simp only [zero_smul] at b
    exact tendsCAt_fixed.smul ((tendsCAt_fst.prodMk
      ((h.center.reindex (tends_i s)).fst'.prodMk b)).post d)
  have me (n y) : M n (y,pair z n y) = Real.exp r • B (y, x (i s n) y) := by
    unfold M
    rw [select]
    unfold z k
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  refine clamp (z := z) ?_ t small ?_ ?_
  · filter_upwards [tendsto_snd.eventually h.cd] with v hv using
      (contDiffAt_const (c := Real.exp (r*v.1))).smul (hv v.1).snd
  · simp only [me]
    exact tendsto_const_nhds.smul (d.continuousAt.tendsto.comp
      (tendsto_snd.prodMk_nhds (h.zero.comp ((tends_i s).prodMap tendsto_id))))
  · filter_upwards [eq] with v hv
    rw [me, smul_apply]
    unfold z
    rw [hv, map_smul, smul_smul, ← Real.exp_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm]

end Plot

/-! ## Clock speed -/

namespace Trail

variable (t : Trail c p g s v)
include t

lemma axisBound (n) : |(v n).1| < c.win.r :=
  (norm_fst_le (v n)).trans_lt (t.bound n)

lemma onClock (n) : ∀ᶠ a in 𝓝 (v n).1, c.win.onClock s 0 a := by
  filter_upwards [continuous_abs.continuousAt.eventually (ge_mem_nhds (t.axisBound n)),
    (continuous_signed s).continuousAt.eventually (lt_mem_nhds (t.sign n))] with a ha hb
  exact ⟨t.pin.range, ha, Or.inr hb⟩

lemma ratio (n) :
    deriv (c.chart.clock s 0) (v (i s n)).1 =
      deriv (c.chart.clock s 0) (v (j s n)).1 * deriv c.chart.f (v (i s n)).1 := by
  let a := (v (i s n)).1
  have h := t.pin.valid.chart
  have ha := t.onClock (i s n)
  have hb := t.onClock (j s n)
  rw [← t.iter] at hb ⊢
  have d := (h.cd_f (t.axisBound (i s n)).le).differentiableAt (by decide)
  have db := (h.reg.cd_clock hb.self_of_nhds).differentiableAt (by decide)
  have e := db.hasDerivAt.comp a d.hasDerivAt
  rw [← deriv_sub_const (1:ℝ)]
  refine (e.congr_of_eventuallyEq ?_).deriv
  have eq : c.chart.stepD 0 = c.chart.f := by
    ext; simp [Chart.stepD,t.pin.zero]
  filter_upwards [ha, d.continuousAt.eventually hb] with x hx hy
  exact ((congrArg _ (congrFun eq x)).symm.trans (h.clock.abel hx (by rwa [eq]))).symm

end Trail

def factorSpeed (C : E → Cell) (s : End) (v : E × ℝ) :=
  let u := deriv (C v.1).chart.f v.2
  pick s u⁻¹ u

namespace Plot

variable (h : Plot m p C G s x e)
include h

omit [CompleteSpace E] in
lemma ratio : ∀ᶠ y in 𝓝 e, ∀ n,
    speed p C s x (n+1) y =
      factorSpeed C s (y,(x (i s n) y).1) * speed p C s x n y := by
  filter_upwards [h.ok] with y t n
  have eq := t.ratio n
  cases s
  · have hp := t.pin.valid.chart.deriv_f_pos (t.axisBound n).le
    simp only [factorSpeed,speed,i,j,pick] at eq ⊢
    rw [eq]
    field_simp
  · simp only [factorSpeed,speed,i,j,pick] at eq ⊢
    rw [eq]; ring

omit [CompleteSpace E] in
lemma cdFactor : ∀ᶠ y in 𝓝 e, ∀ a, |a| ≤ (C y).win.r →
    ContDiffAt ℝ m (factorSpeed C s) (y,a) := by
  filter_upwards [h.ok, h.cdf] with y t d a ha
  have k := ((d a ha).tendsCAt (l := pure ())).fderiv2 le_self_add
  have d' : ContDiffAt ℝ m (fun v : E × ℝ => deriv (C v.1).chart.f v.2) (y,a) :=
    k.contDiffAt.clm_apply (contDiffAt_const (c := (1:ℝ)))
  cases s
  · exact d'.inv (t.pin.valid.chart.deriv_f_pos ha).ne'
  · exact d'

lemma cdSpeed : ∀ᶠ y in 𝓝 e, ∀ n, ContDiffAt ℝ m (speed p C s x n) y := by
  filter_upwards [h.ok, h.cdFactor, h.cd, h.ratio.eventually_nhds,
    h.startSpeed.eventually (by simp)] with y t d dx he st n
  induction n with
  | zero => exact st
  | succ n ih =>
    have fd := d _ (t.axisBound (i s n)).le
    have z : ContDiffAt ℝ m (fun z => factorSpeed C s (z,(x (i s n) z).1)) y :=
      fd.comp y (f := fun z => (z,(x (i s n) z).1)) (contDiffAt_id.prodMk (dx (i s n)).fst)
    exact (z.mul ih).congr_of_eventuallyEq (he.mono fun _ e => e n)

lemma subexp {ε : ℝ} (he : 0 < ε) :
    TendsCAt m atTop (fun (n : ℕ) y => Real.exp (-ε * n) * speed p C s x n y) 0 e := by
  have val := h.ok.self_of_nhds.pin.valid.chart
  have d := h.cdFactor.self_of_nhds 0 (by simpa using val.pos.le)
  have eq : factorSpeed C s (e,0) = 1 := by
    unfold factorSpeed
    rw [val.dynamics.linear]; cases s <;> simp [pick]
  have t := (tendsCAt_id.prodMk (h.center.reindex (tends_i s))).post d
  have b := t.smul (tendsCAt_fixed (c := Real.exp (-ε) • ContinuousLinearMap.id ℝ ℝ))
  refine clamp ?_ b.fst' ?_ b.tendsto ?_
  · filter_upwards [tendsto_snd.eventually h.cdSpeed] with v hv
    exact contDiffAt_const.mul (hv _)
  · rw [Pi.zero_apply, eq, one_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ContinuousLinearMap.norm_id, mul_one, Real.exp_lt_one_iff, neg_lt_zero]
    exact he
  · filter_upwards [tendsto_snd.eventually h.ratio] with v hv
    rw [hv, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add,
      smul_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul]
    ring

lemma done {r : ℝ} (hr : 0 < r)
    (hs : ∀ v, v ≠ 0 → ‖(C e).chart.blocks.1 v‖ < Real.exp (-r) * ‖v‖)
    (hu : ∀ v, v ≠ 0 → Real.exp r * ‖v‖ < ‖(C e).chart.blocks.2 v‖) :
    WingDecay m e r x (speed p C s x) := by
  have t := h.transverse hr hs hu
  have b := (tendsCAt_const (exp_down hr)).smul t
  simp only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul, zero_smul] at b
  exact ⟨fun n => ⟨h.cd.self_of_nhds n, h.cdSpeed.self_of_nhds n⟩,
    h.center.prodMk b, t, h.subexp⟩

end Plot

omit [CompleteSpace E] in
lemma plot {ι : Type} {l : Filter ι} {F : ι → E → Cell} {A : E → Address}
    (hc : TendsCellAt (m+2) l F C e)
    (ha : ∀ᶠ y in 𝓝 e, (C y).Pinned p (G y) ∧ (A y).Valid (C y) p (G y) s)
    (hx : ContDiffAt ℝ m (fun y => (A y).x.2) e) :
    Plot m p C G s (fun n y => (A y).onWing (C y) p (G y) s n) e := by
  let x n y := (A y).onWing (C y) p (G y) s n
  have st : ContDiffAt ℝ m (x 0) e := hx.congr_of_eventuallyEq (ha.mono fun y hy => by
    unfold x Address.onWing
    rw [s.reach_zero, hy.2.good.shift_self hy.1.valid])
  let S (v : E × BP) := (C v.1).chart.step v.2
  have d : ∀ᶠ y in 𝓝 e, ∀ u, ‖u‖ ≤ (C y).win.r →
      ContDiffAt ℝ (m+1+1) S (y,u) := by
    have d : ∀ᶠ y in 𝓝 e, ∀ u, ‖u‖ ≤ (C e).win.r →
        ContDiffAt ℝ (m+1+1) S (y,u) := by
      refine (Make.compact_disk _).eventually_all fun u hu => ?_
      rw [← nhds_prod_eq]
      have k := (hc.chart.step u hu).contDiffAt
      rw [Nat.cast_succ,Nat.cast_succ] at k
      exact k.eventually (by simp)
    filter_upwards [d, hc.fixed] with y dy fy u hu
    exact dy u (fy.1 ▸ hu)
  have t := ha.mono fun _ h => trail h.1 h.2
  refine ⟨t, hc.fixed.mono fun _ h => h.1, ?_, ?_, st, ?_⟩
  · filter_upwards [d] with y dy u hu
    have k := (dy _ ((s.norm_embed _).trans_le hu)).comp (y,u)
      (f := fun v => (v.1,s.embed v.2)) (contDiffAt_fst.prodMk
        (s.embed.contDiff.contDiffAt.comp _ contDiffAt_snd))
    exact s.project.contDiff.contDiffAt.comp (y,u) k
  · filter_upwards [d] with y dy u hu
    exact ((dy _ ((norm_axis _).trans_le hu)).comp (y,u)
      (f := fun v => (v.1,axisL v.2)) (contDiffAt_fst.prodMk
        (axisL.contDiff.contDiffAt.comp _ contDiffAt_snd))).fst.fst
  · have o : (C e).win.onClock s (0*1) (x 0 e).1 := by
      rw [zero_mul]
      exact (t.self_of_nhds.onClock 0).self_of_nhds
    have k := (hc.chart.clock tendsto_const_nhds (.of_forall fun _ => le_rfl) one_pos o).contDiffAt
    simp only [zero_mul] at k
    rw [Nat.cast_succ,Nat.cast_succ] at k
    have k' := k.comp (e,(x 0 e).1) (f := fun v => (v.1,1,v.2))
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    have b := ((k'.tendsCAt (l := pure ())).fderiv2 le_self_add).contDiffAt.clm_apply
      (contDiffAt_const (c := (1:ℝ)))
    exact contDiffAt_const.mul
      (b.comp e (f := fun y => (y,(x 0 y).1)) (contDiffAt_id.prodMk st.fst))

theorem provider : ShrinkAPI where
  wingDecay hc ha hx _ hr hs hu := (plot hc ha hx).done hr hs hu

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Shrink.provider

end Shrink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
