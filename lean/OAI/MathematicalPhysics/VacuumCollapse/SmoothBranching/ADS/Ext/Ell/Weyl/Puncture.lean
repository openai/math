module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Holo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Maximum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A removable puncture

We bootstrap the estimates `Patch`. The main idea is a Lipschitz
estimate from the maximum principle applied to **differences** (two
punctures, but the growth at either is too small to affect the estimate).

Once Lipschitz, we may differentiate the equation. Interpolation
restores enough control to repeat the argument.

More detail on the barrier:
write b(x)=|x|^(1/5). The input bounds, schematically,
are u ≲ 1/b and Δu ≲ 1/b³, also with conormal derivatives,
for infinitesimal x≠0. We want to show u is Lipschitz on this
region. Suppose h is an increment contradicting this. Use
a functional L with norm × ‖h‖ infinitesimal, so that

    L (u(x+h) − u(x)) = 1

at a witness point. Coverage by the maximum principle:
the Laplacian of this scalar function where x and x+h are
in the punctured halo is ≺ m^(-8) with m = min(b(x), b(x+h)).
Thus adding

    b(z) − ε / |z|

at both arguments makes it subharmonic (ε chosen very small
positive so this costs little at the witness).
Use a compact region where m runs from very small to barely
infinitesimal. On the inner boundary the pole term wins;
on the outer boundary everything is bounded above by an
infinitesimal from the initial estimates on u.

The Lipschitz estimate plays two roles:
* It allows a continuous extension.
* It implies high conormal control of a better weight
  for the derivative. Indeed zoom by radius r; subtracting
  a constant, u after zoom is O(r) in values and
  O(1/r^(.2)) in jets; thus O(r^(.8)) in jets by interpolation.

We repeat the estimates, bundling u with Du. We need to retain
growth control of both the field and its Laplacian. The
latter is where the form of the equation matters; after
differentiating, it still supplies such an estimate, and the
system has the same form again.

These estimates also cover the secants. Thus after extending
we have jet control on fields and secants, at every fixed order.
Finally we apply analytic elliptic regularity to the fields,
giving us also (untruncated) smoothness and analyticity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

open Cal Lac

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Bowl

open Inlay

variable {x : X}

lemma nice_pow (p : ℝ) (hx : x ≠ 0) : nice (fun y => rad y ^ p) x :=
  (eventually_ne_nhds hx).mono fun _ hy =>
    (contDiffAt_rad hy).rpow_const_of_ne (rad_pos hy).ne'

lemma D_pow (p : ℝ) (hx : x ≠ 0) (i) :
    D i (fun y => rad y ^ p) x = p * rad x ^ (p-1) * D i rad x := by
  rw [D_real, ((nice_rad hx).smoothNear.differentiableAt.hasFDerivAt.rpow_const
    (.inl (rad_pos hx).ne')).fderiv]
  rfl

lemma lap_pow (p : ℝ) (hx : x ≠ 0) :
    lap (fun y => rad y ^ p) x = p * (p+1) * rad x ^ (p-2) := by
  calc
    _ = (p*(p-1)*rad x^(p-1-1)) * hit rad rad x + (p*rad x^(p-1)) * lap rad x := by
      rw [hit, lap, lap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : D i (fun y => rad y ^ p) =ᶠ[𝓝 x] (fun y => p*rad y^(p-1) * D i rad y) :=
        (eventually_ne_nhds hx).mono fun _ hy => D_pow _ hy i
      rw [(D_germ e i).self_of_nhds,
        D_mul ((nice_const _).mul (nice_pow _ hx)) (nice_D (nice_rad hx) i),
        D_mul (nice_const _) (nice_pow _ hx), D_const, D_pow _ hx]
      ring
    _ = _ := by
      rw [hit_rad hx, lap_rad hx, show p-2=p-1-1 by ring,
        Real.rpow_sub_one (rad_pos hx).ne']
      push_cast
      ring

def cup (e : ℝ) (x : X) := bud x - e • pole x

lemma nice_cup (e) (hx : x ≠ 0) : nice (cup e) x :=
  (nice_pow _ hx).sub ((nice_const _).mul (pole_nice hx))

lemma lap_cup (e) (hx : x ≠ 0) : lap (cup e) x = 0.24 / bud x ^ 9 := by
  change lap (fun y => rad y ^ (0.2:ℝ) - e • pole y) x = _
  have hn : nice (fun y => e • pole y) x := (nice_const _).mul (pole_nice hx)
  rw [lap_sub (nice_pow _ hx) hn, lap_smul _ (pole_nice hx), lap_pole hx, smul_zero, sub_zero,
    lap_pow _ hx, bud, div_eq_mul_inv, ← Real.rpow_mul_natCast (rad_pos hx).le,
    ← Real.rpow_neg (rad_pos hx).le]
  norm_num

def low (h x : X) := min (bud x) (bud (x+h))

lemma cont_low (h) : Continuous (low h) :=
  bud_cont.min (bud_cont.comp (continuous_id.add continuous_const))

lemma low_mem (h x) : low h x = bud x ∨ low h x = bud (x+h) := min_choice ..

lemma low_pos {h} (hh : 0 < low h x) : x ≠ 0 ∧ x+h ≠ 0 := by
  rw [low,lt_min_iff] at hh
  exact ⟨fun e => hh.1.ne (e ▸ bud_zero.symm), fun e => hh.2.ne (by rw [e,bud_zero])⟩

lemma compact_ring (h : X) (l t : ℝ) :
    IsCompact {z | low h z ∈ Set.Icc l t} := by
  have hc := isCompact_rad_le (n := 3) (t^5)
  refine (hc.union (hc.image (continuous_id.sub (continuous_const (y := h))))).of_isClosed_subset
    (isClosed_Icc.preimage (cont_low h)) ?_
  have aux {x} (hx : bud x ≤ t) : rad x ≤ t^5 :=
    (bud_pow x).symm.le.trans (pow_le_pow_left₀ (bud_nonneg _) hx _)
  intro z hz
  rcases min_le_iff.mp hz.2 with hz|hz
  · exact .inl (aux hz)
  · exact .inr ⟨_,aux hz,add_sub_cancel_right ..⟩

lemma maximum (h : X) (l t : ℝ) (f : X → ℝ)
    (hf : ∀ z, low h z ∈ Set.Icc l t →
      nice f z ∧ 0 ≤ lap f z ∧
      (low h z = l ∨ low h z = t → f z ≤ 0.5))
    (hx : low h x ∈ Set.Icc l t) :
    f x ≤ 0.5 := by
  refine Reg.maximum_compact (by decide) (compact_ring h l t) .empty
    (fun z hz => (hf z hz).1.smoothNear.continuousAt.continuousWithinAt) ?_ hx
  intro z hz
  obtain ⟨hn,hs,hb⟩ := hf z hz
  by_cases he : low h z = l ∨ low h z = t
  · exact .inl (hb he)
  rw [not_or] at he
  refine .inr ⟨(cont_low h).continuousAt (Icc_mem_nhds
      (hz.1.lt_of_ne (Ne.symm he.1)) (hz.2.lt_of_ne he.2)),
    hn.smoothNear.differentiableAt, fun _ =>
      ⟨hn.smoothNear.contDiffAt.of_le (by decide), _, Reg.spd_one _, ?_⟩⟩
  rw [Reg.trLap_one]; exact hs

lemma nice_shift {u : X → E} {h} (hu : nice u (x+h)) : nice (fun z => u (z+h)) x :=
  hu.smoothNear.comp (g := fun z => z+h) (.of_contDiff (contDiff_id.add contDiff_const))

lemma lap_shift (u : X → E) (h) : lap (fun z => u (z+h)) x = lap u (x+h) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have aux (u : X → E) : D i (fun z => u (z+h)) = fun z => D i u (z+h) := by
    funext z
    rw [D_real,fderiv_comp_add_right,D_real]
  rw [aux,aux]

/-- A difference and two barriers. -/
def score (u : X → E) (L : E →L[ℝ] ℝ) (h : X) (e : ℝ) (x : X) :=
  (L (u (x+h)) - L (u x)) + (cup e x + cup e (x+h))

lemma lap_score {u : X → E} {L : E →L[ℝ] ℝ} {h}
    (hx : 0 < low h x) (hu : nice u x) (hv : nice u (x+h))
    (hl : |L (lap u (x+h) - lap u x)| ≤ 0.24 / low h x ^ 9) (e : ℝ) :
    nice (score u L h e) x ∧ 0 ≤ lap (score u L h e) x := by
  obtain ⟨hn,hn'⟩ := low_pos hx
  have ha := nice_clm L hu
  have hb := nice_clm L (nice_shift (h := h) hv)
  have hc := nice_cup e hn
  have hd := nice_shift (h := h) (nice_cup e hn')
  change nice (fun z => (L (u (z+h)) - L (u z)) + (cup e z + cup e (z+h))) x ∧
    0 ≤ lap (fun z => (L (u (z+h)) - L (u z)) + (cup e z + cup e (z+h))) x
  refine ⟨(hb.sub ha).add (hc.add hd), ?_⟩
  rw [lap_add (hb.sub ha) (hc.add hd), lap_sub hb ha, lap_add hc hd, lap_shift,
    lap_clm L hu, lap_clm L (nice_shift (h := h) hv), lap_shift, lap_cup e hn, lap_cup e hn',
    ← map_sub]
  have hl' := (neg_le_abs _).trans hl
  have aux (z) : 0 ≤ 0.24 / bud z ^ 9 := by have := bud_nonneg z; positivity
  rw [← neg_le_iff_add_nonneg']
  apply hl'.trans
  rcases low_mem h x with e|e <;> rw [e]
  · exact le_add_of_nonneg_right (aux _)
  · exact le_add_of_nonneg_left (aux _)

end Bowl

/-! ### Conormal input for a Lipschitz estimate -/

open Bowl

namespace Worn

variable {n : ℕ} {u : Hy (X → E)} {x y : Hy X}

lemma near_bound (hu : Worn n u) (hx : Hole x) (hn : ‖y-x‖ ≺ bud x ^ 5) :
    bud x ^ n * ‖u y - u x‖ ≲ (bud x ^ 5)⁻¹ * ‖y-x‖ := by
  let s := hx.seed
  have hr : Ev (0 < s.r) := s.r_pos
  change ‖y-x‖ ≺ s.r at hn
  obtain ⟨a,ha,b⟩ := hx.aim
  change s.r⁻¹ • x ≈ₛ a at b
  have by' : s.r⁻¹ • y ≈ₛ a := by
    refine b.of_gap ?_
    simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
    ugrow [hn,hr]
  have h := (hu s _ ha).lip by' b
  refine Bound.trans (.of_ev_eq ?_) (h.trans (.of_ev_eq ?_))
  · filter_upwards [hr,s.pos] with i hr hp
    rw [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne', ← smul_sub, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hp.le _)]
    rfl
  · filter_upwards [hr] with i hr
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rfl

variable {h : Hy X}

lemma coarse (hu : Worn n u) (hx : Hole x) (hy : Hole (x+h)) :
    (low h x)^n * ‖u (x+h) - u x‖ ≲ 1 := by
  have hp : Ev (0 ≤ low h x) :=
    .of_forall (le_min (bud_nonneg _) (bud_nonneg _))
  have a : low h x ≲ bud x := .of_le hp (.of_forall (min_le_left ..))
  have b : low h x ≲ bud (x+h) := .of_le hp (.of_forall (min_le_right ..))
  refine Bound.trans (.of_le
    (hp.mono fun p => mul_nonneg (pow_nonneg p _) (norm_nonneg _)) ?_)
    ((((b.pow n).mul .rfl).trans (hu.size hy)).add
      (((a.pow n).mul .rfl).trans (hu.size hx)))
  filter_upwards [hp] with _ p
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (pow_nonneg p _)

lemma sharp (hu : Worn n u) (hx : Hole x) (hy : Hole (x+h)) :
    (low h x)^(5+n) * ‖u (x+h)-u x‖ ≲ ‖h‖ := by
  have a : low h x ≲ bud x := .of_le
    (.of_forall (le_min (bud_nonneg _) (bud_nonneg _))) (.of_forall (min_le_left ..))
  simp only [pow_add,mul_assoc]
  by_cases hn : bud x ^ 5 ≲ ‖h‖
  · simpa only [mul_one] using ((a.pow 5).trans hn).mul (hu.coarse hx hy)
  · have hn' : ‖x+h-x‖ ≺ bud x ^ 5 := by simp only [add_sub_cancel_left]; exact hn
    refine ((a.pow 5).mul (((a.pow n).mul .rfl).trans (hu.near_bound hx hn'))).trans ?_
    simp only [add_sub_cancel_left]
    ugrow []

end Worn

omit [NormedSpace ℝ E] in
lemma Blur.add {x y : Hy E} {a b} (hx : x ≈ₛ a) (hy : y ≈ₛ b) :
    x+y ≈ₛ a+b := hx.tendsto.add hy.tendsto

omit [NormedSpace ℝ E] in
lemma Blur.sub {x y : Hy E} {a b} (hx : x ≈ₛ a) (hy : y ≈ₛ b) :
    x-y ≈ₛ a-b := hx.tendsto.sub hy.tendsto

namespace Bowl
open Inlay

structure Pair (h z : Hy X) : Prop where
  left : Hole z
  right : Hole (z+h)

lemma tiny_of_bud {x : Hy X} (h : bud x ≺ 1) : x ≈ₛ 0 := by
  have e : Ev (‖x‖ ≤ bud x ^ 5) := .of_forall (by intro; rw [bud_pow]; exact norm_le_rad _)
  exact blur_zero'.mpr (by ugrow [h,e])

variable {h z : Hy X}

lemma pair (hh : h ≈ₛ 0) (hz : low h z ≺ 1) (hp : Ev (0 < low h z)) : Pair h z := by
  have hn := hp.mono fun h => low_pos h
  have a : z ≈ₛ 0 := by
    rcases ev_or.mp (.of_forall (low_mem h z)) with e|e
    · exact tiny_of_bud (by ugrow [hz,e])
    · simpa using ((tiny_of_bud (x := z+h) (by ugrow [hz,e])).sub hh)
  have b : z+h ≈ₛ 0 := by simpa using a.add hh
  exact ⟨⟨a,hn.left⟩,⟨b,hn.right⟩⟩

namespace Pair
variable (hp : Pair h z)
include hp

lemma small : h ≈ₛ 0 := by simpa using hp.right.1.sub hp.left.1

lemma pos : Ev (0 < low h z) := by
  filter_upwards [hp.left.pos,hp.right.pos] with _ a b using lt_min a b

lemma tiny : low h z ≺ 1 :=
  (Bound.of_le (hp.pos.mono le_of_lt) (.of_forall (min_le_left ..))).trans_strict hp.left.tiny

lemma dust : bud z + bud (z+h) ≺ 1 := by ugrow [hp.left.tiny,hp.right.tiny]

lemma pole_price : pole z + pole (z+h) ≐ 1 / (low h z)^5 := by
  unfold pole
  simp only [← bud_pow]
  rcases ev_or.mp (.of_forall (low_mem h z)) with e|e
  · have a : Ev (low h z ≤ bud (z+h)) := .of_forall (min_le_right ..)
    ugrow [hp.pos,a,e]
  · have a : Ev (low h z ≤ bud z) := .of_forall (min_le_left ..)
    ugrow [hp.pos,a,e]

variable {u : Hy (X → E)} {L : Hy (E →L[ℝ] ℝ)} {e : Hy ℝ}
variable (hu : Worn 1 u)
include hu

lemma bulk (hr : Worn 3 (lap u)) (hm : ‖L‖ * ‖h‖ ≺ 1) (e : Hy ℝ) :
    Ev (nice (score u L h e) z ∧ 0 ≤ lap (score u L h e) z) := by
  have hs := hr.sharp hp.left hp.right
  norm_num at hs
  have hb : Ev (|L (lap u (z+h) - lap u z)| ≤ 0.24 / (low h z)^9) := by
    vgrow [hs,hp.tiny,hp.pos,hm]
  filter_upwards [hp.pos, hu.smooth hp.left, hu.smooth hp.right, hb]
    with i p a b hl using lap_score p a b hl _

omit hp hu in
lemma decomp (u : X → E) (L : E →L[ℝ] ℝ) (h e z) :
    score u L h e z =
      L (u (z+h) - u z) - e * (pole z + pole (z+h)) + (bud z + bud (z+h)) := by
  rw [score,cup,cup,smul_eq_mul,smul_eq_mul,map_sub]
  ring

omit hp hu in
lemma pole_nonneg (x : X) : 0 ≤ pole x := inv_nonneg.mpr (rad_nonneg _)

lemma outer (he : Ev (0 < e)) (hm : ‖L‖ * ‖h‖ ≺ (low h z)^6) :
    Ev (score u L h e z ≤ 0.5) := by
  have hs := hu.sharp hp.left hp.right
  norm_num at hs
  have ha : L (u (z+h) - u z) ≺ 1 := by vgrow [hm,hs]
  have hb : Ev (L (u (z+h) - u z) + (bud z + bud (z+h)) ≤ 0.5) := by ugrow [ha,hp.dust]
  filter_upwards [hb,he] with _ hb he
  rw [decomp]
  exact le_trans (add_le_add_left (sub_le_self _
    (mul_nonneg he.le (add_nonneg (pole_nonneg _) (pole_nonneg _)))) _) hb

lemma inner (he : Ev (0 < e)) (hm : ‖L‖ * (low h z)^4 ≺ e) :
    Ev (score u L h e z ≤ 0.5) := by
  have hs := hu.coarse hp.left hp.right
  simp only [pow_one] at hs
  have a : L (u (z+h) - u z) ≲ ‖L‖ / low h z := by vgrow [hp.pos,hs]
  have b : Ev (0 ≤ pole z + pole (z+h)) :=
    .of_forall (add_nonneg (pole_nonneg _) (pole_nonneg _))
  have h₀ : Ev (L (u (z+h) - u z) ≤ e * (pole z + pole (z+h))) := by
    ugrow [a,b,hm,hp.pos,he,hp.pole_price]
  have hd : Ev (bud z + bud (z+h) ≤ 0.5) := by ugrow [hp.dust]
  filter_upwards [h₀,hd] with _ ha hb
  rw [decomp]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr ha)).trans hb

omit hp hu in
private lemma scales {a b c : Hy ℝ} (pa : Ev (0 < a)) (ha : a ≺ 1) (hb : b ≺ 1) :
    ∃ l t : Hy ℝ, Ev (0 < l) ∧ Ev (a ∈ Set.Icc l t) ∧
      t ≺ 1 ∧ c * l ^ 4 ≺ a ^ 6 ∧ b ≺ t ^ 6 := by
  refine ⟨a^2/(1+|c|), (a+|b|)^(0.1:ℝ), ?_,?_,?_,?_,?_⟩
  · ugrow [pa]
  · exact ev_and.mpr ⟨by ugrow [pa,ha], by ugrow [pa,ha,hb]⟩
  · ugrow [pa,ha,hb]
  · ugrow [pa,ha]
  · ugrow [pa,ha,hb]

lemma test (hr : Worn 3 (lap u)) (hm : ‖L‖ * ‖h‖ ≺ 1) :
    Ev (L (u (z+h) - u z) < 1) := by
  let e : Hy ℝ := (low h z)^6
  have he : Ev (0 < e) := hp.pos.mono fun p => pow_pos p _
  obtain ⟨l,t,pl,hz,ht,hi,ho⟩ := scales (c := ‖L‖) hp.pos hp.tiny hm
  have hall : Ev (∀ x, low h x ∈ Set.Icc l t →
      nice (score u L h e) x ∧ 0 ≤ lap (score u L h e) x ∧
      (low h x = l ∨ low h x = t → score u L h e x ≤ 0.5)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have px : Ev (0 < low h x) := by
      filter_upwards [pl,hx] with _ p hx using p.trans_le hx.1
    have hp' := pair hp.small ((Bound.of_le (px.mono le_of_lt)
      (hx.mono fun hx => hx.2)).trans_strict ht) px
    have hb := hp'.bulk hu hr hm e
    refine hb.left.and (hb.right.and (ev_imp.mpr fun heq => ?_))
    rcases ev_or.mp heq with eq|eq
    · exact hp'.inner hu he ((Bound.of_ev_eq (eq.mono fun e => by rw [e])).trans_strict hi)
    · exact hp'.outer hu he (fun ht => ho ((Bound.of_ev_eq
        (eq.mono fun e => by rw [e])).trans ht))
  have ha : Ev (e * (pole z + pole (z+h)) < 0.5) := by
    unfold e
    ugrow [hp.tiny,hp.pole_price]
  filter_upwards [hall,hz,ha] with _ hall hz ha
  have hb := maximum _ _ _ _ hall hz
  rw [decomp] at hb
  linarith [bud_nonneg z,bud_nonneg (z+h)]

omit hp hu in
private lemma separating {w : E} (h : ‖w‖ ≠ 0) :
    ∃ L : E →L[ℝ] ℝ, ‖L‖ = ‖w‖⁻¹ ∧ L w = 1 := by
  obtain ⟨g,hg,hg'⟩ := exists_dual_vector ℝ w h
  refine ⟨‖w‖⁻¹ • g, ?_, ?_⟩
  · simp [norm_smul,hg]
  · rw [smul_apply,hg']
    exact inv_mul_cancel₀ h

lemma lip (hr : Worn 3 (lap u)) : ‖u (z+h) - u z‖ ≲ ‖h‖ := by
  by_contra hh
  have hn : Ev (‖u (z+h) - u z‖ ≠ 0) := by ugrow [hh]
  obtain ⟨L,hL⟩ := ev_exists.mp (hn.mono fun h => separating h)
  have hm : ‖L‖ * ‖h‖ ≺ 1 := by ugrow [hh,hL.left]
  obtain ⟨_,lt,eq⟩ := ((hp.test hu hr hm).and hL.right).exists
  exact lt.ne eq

end Pair

end Bowl

namespace Worn

variable {u : Hy (X → E)} (hu : Worn 1 u) (hr : Worn 3 (lap u)) {x y : Hy X}
include hu hr

lemma lip (hx : Hole x) (hy : Hole y) : ‖u y - u x‖ ≲ ‖y-x‖ := by
  have hp : Pair (y-x) x := ⟨hx,by simpa using hy⟩
  simpa using hp.lip hu hr

lemma bound (hx : Hole x) : ‖u x‖ ≲ 1 := by
  have hall (s : Seed) : s.t * ‖u x‖ ≲ 1 := by
    obtain ⟨a,ha⟩ := exists_ne (0:X)
    have hy := s.hole Blur.self ha
    have hb := (hu s _ ha).bound .self
    simp only [pow_one, norm_smul] at hb
    have he : ‖u (s.r • a) - u x‖ ≲ 1 :=
      (hu.lip hr hx hy).trans ((hy.1.sub hx.1).bounded)
    vgrow! [he,hb,s.tiny.bound]
  by_contra hh
  have ht : (√‖u x‖)⁻¹ ≺ 1 := by ugrow [hh]
  have hb : (√‖u x‖)⁻¹ * ‖u x‖ ≲ 1 :=
    hall ⟨_,by ugrow [hh],blur_zero.mpr ht⟩
  apply hh
  ugrow [hb]

omit hu hr in
private lemma gain {a} (s : Seed) {f : Hy (X → E)} (hf : Silk False f a)
    (hb : ∀ y : Hy X, y ≈ₛ a → ‖f y‖ ≲ s.t ^ 6) :
    Silk False (fun y => s.r⁻¹ • f y) a where
  cd hx := (hf.cd hx).mono fun h => contDiffAt_const.smul h
  jet {x} hx := by
    have hc : InterpCone .base (fun y : Hy X => y ≈ₛ a) x 1 :=
      InterpCone.halo.mono fun _ h => hx.of_gap (Budget.strict_base.mp h)
    have hj := hc.all_gain (δ := s.t ^ 6) (σ := 5/6)
      (fun y hy => by rw [Budget.bound_base]; simpa using hb y hy)
      (fun _ => hf.jet)
      (.of_forall (by intro; positivity)) (by norm_num) (by norm_num)
    refine (hj.const_smul .rfl).mono (.of_ev_eq ?_)
    filter_upwards [s.pos] with i hp
    rw [Seed.r, one_mul, ← Real.rpow_natCast_mul hp.le,
      show (↑(6:ℕ):ℝ) * (5/6) = ↑(5:ℕ) by norm_num, Real.rpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]

lemma error (s : Seed) {a} (ha : a ≠ 0) :
    Silk False (fun y => (s.t/s.r) • (u (s.r • y) - u (s.r • a))) a := by
  let f : Hy (X → E) := fun y => s.t • u (s.r • y)
  have hf : Silk False f a := by simpa [f] using hu s _ ha
  have hg : Silk False (fun y => f y - f a) a :=
    ⟨fun hx => (hf.cd hx).mono fun h => h.sub contDiffAt_const,
      fun hx => (hf.jet hx).sub (.const (Budget.bound_base.mpr (hf.bound .self)))⟩
  refine (gain s hg ?_).congr (fun _ _ =>
    .of_forall (by intro; unfold f; rw [← smul_sub, smul_smul, div_eq_inv_mul]))
  intro y hy
  have hl := hu.lip hr (s.hole .self ha) (s.hole hy ha)
  simp only [← smul_sub, norm_smul] at hl
  unfold f
  simp only [← smul_sub, norm_smul]
  have hb : ‖y-a‖ ≲ 1 := (hy.sub .self).bounded
  rw [show (6:ℕ) = 5+1 by rfl]
  simp only [pow_succ' _ 5]
  change _ ≲ s.t * s.r
  ugrow [hl,hb]

end Worn

/-! ### Differentiating -/

variable {c : Warp}

def rows (u : X → E) (x : X) : Rows E := fun j => D j u x

abbrev Stack (E : Type) := E × Rows E

def stack (u : X → E) (x : X) : Stack E := (u x, rows u x)

lemma Weave.per_rows [FiniteDimensional ℝ E] {u : Hy (Run → X → E)} {a}
    (hu : Weave False c u a) :
    Weave False c (fun i => rows (u i)) a := .pi hu.D_row

def pack (u : X → E) (x : X) : Bundle E := (x,u x,fray u x)

lemma norm_fray (u : X → E) (x) : ‖fray u x‖ ≤ rad x * ‖rows u x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (rad_nonneg x) (norm_nonneg _))).mpr fun i => ?_
  change ‖x i • rows u x‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm x i).trans (norm_le_rad x)) (norm_nonneg _)

namespace Patch

variable {u : Hy (Run → X → E)} {H : Bundle E → E} (h : Patch c u H)
include h

lemma center {x : Hy X} (hx : Hole x) (a) :
    Weave False c (fun i (_ : X) => u i x) a :=
  Cut.consts (fun p => (h.size.worn p).bound (h.worn_lap p) hx)

lemma error (s : Seed) {a} (ha : a ≠ 0) :
    Weave False c (fun i y => (s.t/s.r) • (u i (s.r • y) - u i (s.r • a))) a := by
  refine Cut.weave_iff.mpr fun p => ((h.size.worn p).error (h.worn_lap p) s ha).congr ?_
  refine fun y _ => .of_forall ?_
  intro
  have e := map_smul (cut (E := E) c p) (s.t/s.r)
    ((fun i => u i (s.r • y)) - fun i => u i (s.r • a))
  rw [map_sub] at e
  exact e.symm

variable [FiniteDimensional ℝ E]

lemma zoom (s : Seed) {a} (ha : a ≠ 0) :
    Weave False c (fun i y => u i (s.r • y)) a := by
  refine (((Weave.const s.fourth.bounded).smul (h.error s ha)).add
    (h.center (s.hole .self ha) a)).congr ?_
  intro i y _
  filter_upwards [s.pos] with _ hp
  rw [smul_smul, show s.t^4 * (s.t/s.r) = 1 by unfold Seed.r; field_simp,
    one_smul, sub_add_cancel]

lemma size_rows : Ruffle c 1 (fun i => rows (u i)) := by
  intro s a ha
  refine (h.error s ha).per_rows.congr ?_
  intro i y _
  filter_upwards [s.r_pos] with _ hp
  funext j
  change D j (fun z => _ • (_ - _)) y = s.t^1 • D j (u i) (s.r • y)
  simp_rw [smul_sub]
  rw [D_real, fderiv_sub_const, fderiv_zoom, div_mul_cancel₀ _ hp.ne', pow_one]
  rfl

lemma size_step : Ruffle c 1 (fun i => stack (u i)) :=
  fun s _ ha => (h.size s _ ha).pair (h.size_rows s _ ha)

lemma blur_fray (i) {x : Hy X} (hx : Hole x) : fray (u i) x ≈ₛ 0 := by
  have h1 := (h.size_rows.worn (.leg i)).size hx
  change bud x ^ 1 * ‖rows (u i) x‖ ≲ 1 at h1
  have h2 : Ev (‖fray (u i) x‖ ≤ bud x ^ 5 * ‖rows (u i) x‖) :=
    .of_forall (by intro; rw [bud_pow]; exact norm_fray _ _)
  exact blur_zero'.mpr (by ugrow [h1,h2,hx.tiny])

lemma pack_blur (i) {x : Hy X} (hx : Hole x) : ∃ b, pack (u i) x ≈ₛ (0,b,0) :=
  let ⟨b,hb⟩ := Blur.exists_of_bounded (((h.center hx 0).leg i).bound .self)
  ⟨b,hx.1.pair (hb.pair (h.blur_fray i hx))⟩

lemma applicable (i) {x : Hy X} (hx : Hole x) :
    Ev (ContDiffAt ℝ ω H (pack (u i) x)) :=
  let ⟨b,hb⟩ := h.pack_blur i hx
  hb.ev ((h.cd b).eventually (by simp))

lemma zoom_pack (s : Seed) {a} (ha : a ≠ 0) :
    Weave False c (fun i y => pack (u i) (s.r • y)) a := by
  refine ((Weave.const s.fifth.bounded).smul Weave.id).pair ((h.zoom s ha).pair ?_)
  refine (h.zoom s ha).frays.congr fun i y _ => .of_forall ?_
  intro
  simpa using fray_scale (u i) s.r 1 y

end Patch

namespace Rise

def base (p : Bundle (Stack E)) : Bundle E :=
  (p.1,p.2.1.1,fun i j => (p.2.2 i j).1)

def tick (j : Fin 3) (s : ℝ) (p : Stack E) (t : Rows (Rows (Stack E))) : Bundle E :=
  (s • Pi.single j 1, p.2 j, fun i => (if j = i then p.2 else 0) + (t i j).2)

def rule (H : Bundle E → E) (p : Bundle (Stack E)) : Stack E :=
  (H (base p), fun j => fderiv ℝ H (base p) (tick j 1 p.2.1 p.2.2))

lemma cd_base : ContDiff ℝ ω (base (E := E)) := by
  unfold base
  fun_prop

lemma cd_tick (j) : ContDiff ℝ ω (fun p : ℝ × Stack E × Rows (Rows (Stack E)) =>
    tick j p.1 p.2.1 p.2.2) := by
  unfold tick
  refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) ?_)
  refine contDiff_pi.mpr fun i => ?_
  by_cases h : j = i <;> simp only [h, ↓reduceIte] <;> fun_prop

lemma cd_rule {H : Bundle E → E} (p : Bundle (Stack E))
    (h : ContDiffAt ℝ ω H (base p)) :
    ContDiffAt ℝ ω (rule H) p :=
  (h.comp p cd_base.contDiffAt).prodMk (contDiffAt_pi.mpr fun j =>
    ((h.fderiv_right le_top).comp p cd_base.contDiffAt).clm_apply
      ((cd_tick j).contDiffAt.comp p (contDiffAt_const.prodMk contDiffAt_snd)))

lemma scale_tick (j) (s : ℝ) (p : Stack E) (t) :
    tick j s (s • p) (s • t) = s • tick j 1 p t := by
  refine Prod.ext (show s • _ = s • (1:ℝ) • _ by rw [one_smul]) (Prod.ext rfl ?_)
  funext i
  change (if j = i then s • p.2 else 0) + s • (t i j).2 =
    s • ((if j = i then p.2 else 0) + (t i j).2)
  rw [smul_add]
  split <;> simp

variable {u : X → E} {x : X} (hu : nice u x)
include hu

lemma nice_rows : nice (rows u) x :=
  nice_pi (nice_D hu)

lemma dstack (j) : D j (stack u) x = (D j u x,D j (rows u) x) :=
  D_pair hu (nice_rows hu) j

lemma base_pack : base (pack (stack u) x) = pack u x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i j
  change (x i • D j (stack u) x).1 = _
  rw [dstack hu]
  rfl

lemma nice_fray_row (i) : nice (fun y => y i • rows u y) x :=
  ((nice_rows hu).smoothNear).mono fun _ h => (contDiff_apply _ _ i).contDiffAt.smul h

lemma nice_fray : nice (fray u) x := nice_pi (nice_fray_row hu)

lemma D_fray_row (i j) :
    D j (fun y => y i • rows u y) x = (if j = i then rows u x else 0) +
      (fray (stack u) x i j).2 := by
  rw [D_real, fderiv_fun_smul (nice_proj i).smoothNear.differentiableAt
    (nice_rows hu).smoothNear.differentiableAt]
  change x i • D j (rows u) x + D j (fun y => y i) x • rows u x = _ + (x i • D j (stack u) x).2
  rw [D_proj,dstack hu,add_comm]
  refine congrArg₂ _ ?_ rfl
  split <;> simp

omit hu in
private lemma nice_id : nice id x := SmoothNear.of_contDiff contDiff_id

lemma nice_pack : nice (pack u) x :=
  nice_pair nice_id (nice_pair hu (nice_fray hu))

lemma D_pack (j) : D j (pack u) x = tick j 1 (stack u x) (fray (stack u) x) := by
  change D j (fun y => (id y, u y, fray u y)) x = _
  rw [D_pair nice_id (nice_pair hu (nice_fray hu)), D_pair hu (nice_fray hu), tick, one_smul]
  refine Prod.ext (by change D j id x = _; rw [D_real,fderiv_id]; rfl) (Prod.ext rfl ?_)
  exact (D_pi (nice_fray_row hu) j).trans (funext fun i => D_fray_row hu i j)

lemma commute {H : Bundle E → E}
    (hd : ContDiffAt ℝ ω H (pack u x))
    (he : lap u =ᶠ[𝓝 x] H ∘ pack u) :
    lap (stack u) x = rule H (pack (stack u) x) := by
  rw [rule,base_pack hu]
  refine (lap_pair hu (nice_rows hu)).trans (Prod.ext he.self_of_nhds ?_)
  refine (lap_pi (nice_D hu)).trans (funext fun j => ?_)
  change lap (D j u) x = fderiv ℝ H _ (tick j 1 (stack u x) (fray (stack u) x))
  rw [← D_lap hu, (D_germ he j).self_of_nhds, D_real, fderiv_comp x
    (hd.differentiableAt (by simp)) (nice_pack hu).smoothNear.differentiableAt, ← D_pack hu]
  rfl

end Rise

namespace Patch

open Rise

variable [FiniteDimensional ℝ E]
variable {u : Hy (Run → X → E)} {H : Bundle E → E} (h : Patch c u H)
include h

lemma lap_stack (i) {x : Hy X} (hx : Hole x) :
    Ev (lap (stack (u i)) x = rule H (pack (stack (u i)) x)) := by
  filter_upwards [h.size.smooth hx,h.applicable i hx,
    hx.germ (fun y => lap (u i) y = H (pack (u i) y)) (fun _ => h.pde i)]
    with _ hn hd he using commute (hn i) hd he

lemma first_stack : Ruffle c 1 (fun i => lap (stack (u i))) := by
  intro s a ha
  obtain ⟨b,hb⟩ := h.pack_blur 0 (s.hole .self ha)
  have w := h.zoom_pack s ha
  have wt : Weave False c (fun _ _ => s.t) a := Weave.const s.tiny.bounded
  have wh := wt.smul (w.mapAt hb (h.cd b))
  have wd := w.mapAt hb ((h.cd b).fderiv_right le_top)
  have wk := wt.pair ((h.size_step.first s ha).pair (h.size_step.frays.first s ha))
  have we (j : Fin 3) := wd.app (wk.map _ ((cd_tick j).of_le le_top))
  refine (wh.pair (.pi we)).congr ?_
  intro i y hy
  filter_upwards [h.lap_stack i (s.hole hy ha), h.size.smooth (s.hole hy ha)] with _ he hn
  rw [pow_one,he,rule,base_pack (hn i)]
  refine Prod.ext rfl ?_
  funext j
  change fderiv ℝ H _ (tick j s.t (s.t • _) (s.t • _)) = _
  rw [scale_tick,map_smul]
  rfl

lemma step : Patch c (fun i => stack (u i)) (rule H) where
  size := h.size_step
  rhs s _ ha :=
    ((Weave.const (s.pow_blur 2).bounded).smul (h.first_stack.first s ha)).congr
      fun _ _ _ => .of_forall (by intro; rw [smul_smul, ← pow_succ])
  cd p := cd_rule _ (h.cd p.1)
  pde i := h.lap_stack i

end Patch

/-! ### Extension -/

open Set

omit [NormedSpace ℝ E] in
def mend (f : X → E) (x : X) : E :=
  if x = 0 then limUnder (𝓝[≠] 0) f else f x

def ClosedHole (f : X → E) := Tendsto f (𝓝[≠] 0) (𝓝 (mend f 0))

namespace ClosedHole

variable {f : X → E}

omit [NormedSpace ℝ E]

lemma cont (hf : ClosedHole f) : ContinuousAt (mend f) 0 :=
  continuousWithinAt_compl_self.mp ((show Tendsto .. from hf).congr'
    ((show ∀ᶠ x : X in 𝓝[≠] 0, x ≠ 0 from self_mem_nhdsWithin).mono fun _ h => (ite_eq_right h).symm))

lemma of_lip [CompleteSpace E] {A r : ℝ} (hr : 0 < r)
    (h : ∀ p : X × X, p.1 ∈ Metric.ball 0 r \ {0} ∧ p.2 ∈ Metric.ball 0 r \ {0} →
      dist (f p.1) (f p.2) ≤ A * dist p.1 p.2) :
    ClosedHole f := by
  have hc : Cauchy (map f (𝓝[≠] 0)) := by
    rw [cauchy_map_iff', Metric.uniformity_eq_comap_nhds_zero,tendsto_comap_iff]
    have e : Metric.ball (0:X) r \ {0} ∈ 𝓝[≠] 0 :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((tendsto_fst.eventually e).and (tendsto_snd.eventually e) |>.mono h) ?_
    rw [show (0:ℝ) = A * dist (0:X) 0 by simp]
    exact ((tendsto_fst.mono_right nhdsWithin_le_nhds).dist
      (tendsto_snd.mono_right nhdsWithin_le_nhds)).const_mul _
  obtain ⟨a,ha⟩ := cauchy_map_iff_exists_tendsto.mp hc
  rw [ClosedHole,mend,ite_eq_left rfl,ha.limUnder_eq]
  exact ha

end ClosedHole

omit [NormedSpace ℝ E] in
lemma mend_ne (f : X → E) {x} (hx : x ≠ 0) : mend f x = f x := ite_eq_right hx

omit [NormedSpace ℝ E] in
lemma germ_mend (f : X → E) {x} (hx : x ≠ 0) : mend f =ᶠ[𝓝 x] f :=
  (eventually_ne_nhds hx).mono fun _ => mend_ne f

private lemma small_hole {r : Hy ℝ} (hr : r ≺ 1) {x : Hy X}
    (hx : Ev (x ∈ Metric.ball 0 r \ {0})) : Hole x :=
  ⟨blur_zero'.mpr ((Bound.of_le (.of_forall (norm_nonneg _)) (hx.mono fun h =>
    (mem_ball_zero_iff.mp h.1).le)).trans_strict hr), hx.mono fun h => h.2⟩

namespace Worn

variable [CompleteSpace E] {u : Hy (X → E)} (hu : Worn 1 u) (hr : Worn 3 (lap u))
include hu hr

lemma closed : Ev (ClosedHole u) := by
  obtain ⟨r,h,p⟩ := Budget.base.exists_eps
  rw [Budget.strict_base] at h
  obtain ⟨_,_,_,he⟩ := Budget.base.uniform
    (fun p : X × X => p.1 ∈ Metric.ball 0 r \ {0} ∧ p.2 ∈ Metric.ball 0 r \ {0})
    (fun p => dist (u p.1) (u p.2)) (fun p => dist p.1 p.2) (fun y hy => by
      simp only [dist_eq_norm_sub,Budget.bound_base]
      exact hu.lip hr (small_hole h hy.right) (small_hole h hy.left))
  filter_upwards [he,p] with _ he p
  exact .of_lip p (by simpa only [abs_of_nonneg dist_nonneg] using he)

lemma mend_bound {x : Hy X} (hx : x ≈ₛ 0) : ‖mend u x‖ ≲ 1 := by
  by_cases hz : Ev (x = 0)
  · obtain ⟨r,h,p⟩ := Budget.base.exists_eps
    have he : Ev (∃ y ∈ Metric.ball 0 r \ {0}, ‖mend u x‖ ≤ ‖u y‖ + 1) := by
      filter_upwards [hu.closed hr,p,hz] with _ hc p hz
      rw [hz]
      have ht : Tendsto (fun y => ‖u y‖ + 1) (𝓝[≠] 0) (𝓝 (‖mend u 0‖ + 1)) :=
        (show Tendsto .. from hc).norm.add_const _
      refine Eventually.exists (eventually_and.mpr ⟨?_, ht.eventually
        (le_mem_nhds (lt_add_one _))⟩)
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ p)) self_mem_nhdsWithin
    obtain ⟨y,hy⟩ := ev_exists.mp he
    exact (Bound.of_le (.of_forall (norm_nonneg _)) hy.right).trans
      ((hu.bound hr (small_hole (Budget.strict_base.mp h) hy.left)).add .rfl)
  · exact (Bound.of_ev_eq ((ev_not.mpr hz).mono fun hn => congrArg norm (mend_ne _ hn))).trans
      (hu.bound hr ⟨hx,ev_not.mpr hz⟩)

end Worn

private lemma extend_one {f : X → E} {g : X → X →L[ℝ] E} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0)
    (hd : ∀ᶠ x in 𝓝 0, x ≠ 0 → HasFDerivAt f (g x) x) :
    HasFDerivAt f (g 0) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (hg.eventually (Metric.ball_mem_nhds _ hc)))
  filter_upwards [Metric.ball_mem_nhds (0:X) hr] with x hx
  by_cases hz : x = 0
  · simp [hz]
  let a (t : ℝ) := (1-t) • x
  have ha (t) : HasDerivAt a (-x) t := by
    simpa using (((hasDerivAt_id' t).const_sub 1).smul_const x)
  have hb (t) (ht : t ∈ Icc (0:ℝ) 1) : dist (a t) 0 < r := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1))
      (mem_ball_zero_iff.mp hx)
  let q := f - (g 0 : X → E)
  have hq : ContinuousOn (q ∘ a) (Icc (0:ℝ) 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ((ContinuousAt.sub ?_ (g 0).continuous.continuousAt).comp
      (ha t).continuousAt)
    by_cases he : a t = 0
    · rwa [he]
    · exact ((h (hb t ht)).1 he).continuousAt
  have hd' (t) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (q ∘ a) ((g (a t) - g 0) (-x)) (Ici t) t :=
    let h' := (h (hb t ⟨ht.1, ht.2.le⟩)).1 (smul_ne_zero (sub_pos.mpr ht.2).ne' hz)
    ((h'.sub (g 0).hasFDerivAt).comp_hasDerivAt t (ha t)).hasDerivWithinAt
  have hm := norm_image_sub_le_of_norm_deriv_right_le_segment hq hd'
    (C := c * ‖x‖) (fun t ht => by
      refine ((g (a t) - g 0).le_opNorm _).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right
        (mem_ball_iff_norm.mp (h (hb t ⟨ht.1, ht.2.le⟩)).2).le (norm_nonneg _))
    1 ⟨zero_le_one,le_rfl⟩
  rw [norm_sub_rev] at hm
  rw [zero_add,sub_right_comm]
  simpa [q,a] using hm

open ContinuousLinearMap in
def edgeRow (j : Fin 3) : Stack E →L[ℝ] E :=
  (proj j).comp (snd ..)

open ContinuousLinearMap in
def edgeStack : Stack E →L[ℝ] X →L[ℝ] E :=
  ∑ j, (smulRightL ℝ X E (proj j)).comp (edgeRow j)

lemma edge_apply (p : Stack E) (w : X) :
    edgeStack p w = ∑ j, w j • edgeRow j p := by
  rw [edgeStack,sum_apply,sum_apply]; rfl

lemma cut_edge (p : Stride) [UIdx] {u : Run → X → E} {x}
    (hu : ∀ i, nice (u i) x) :
    HasFDerivAt (fun y => cut c p (fun i => u i y))
      (edgeStack (cut c p (fun i => stack (u i) x))) x := by
  have hd := (nice_clm (cut c p) (nice_pi hu)).smoothNear.differentiableAt
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext w
  rw [edge_apply, fderiv_eq_sum_D]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_clm _ (nice_pi hu), D_pi hu, ← Cut.map]
  rfl

namespace Patch

variable [FiniteDimensional ℝ E]
variable {u : Hy (Run → X → E)} {H : Bundle E → E} (h : Patch c u H)
include h

lemma close (p) : Ev (ClosedHole (stride c p u)) :=
  (h.size.worn p).closed (h.worn_lap p)

lemma der (p) {x : Hy X} (hx : x ≈ₛ 0) :
    Ev (∀ᶠ y in 𝓝 x, HasFDerivAt (mend (stride c p u))
      (edgeStack (mend (stride c p (fun i => stack (u i))) y)) y) := by
  let P : Hy (X → Prop) := fun y => HasFDerivAt (mend (stride c p u))
    (edgeStack (mend (stride c p (fun i => stack (u i))) y)) y
  have off (z : Hy X) (hz : z ≈ₛ 0) : Ev (z ≠ 0 → P z) := by
    refine ev_imp.mpr fun hn => ?_
    filter_upwards [h.size.smooth ⟨hz,hn⟩,hn] with i h hn
    dsimp only [P]
    rw [mend_ne _ hn]
    exact (cut_edge p h).congr_of_eventuallyEq (germ_mend _ hn)
  have center : Ev (P 0) := by
    filter_upwards [Blur.self.thicken (fun y => y ≠ 0 → P y) off,h.close p,h.step.close p]
      with _ hd hf hg
    exact extend_one hf.cont (edgeStack.continuous.continuousAt.comp hg.cont) hd
  refine hx.thicken P fun z hz => ?_
  filter_upwards [off z hz,center] with _ ho hc
  by_cases h : z = 0
  · rwa [h]
  · exact ho h

lemma value (p) {x : Hy X} (hx : x ≈ₛ 0) :
    ‖mend (stride c p u) x‖ ≲[Budget.base] 1 :=
  Budget.bound_base.mpr ((h.size.worn p).mend_bound (h.worn_lap p) hx)

/-- All standard jets of each stride after the extension. -/
lemma jet (p) {x : Hy X} (hx : x ≈ₛ 0) :
    AllJetAt .base 1 (mend (stride c p u)) x := by
  intro k
  induction k generalizing E with
  | zero =>
    refine .of_order_zero ?_ (h.value p hx)
    filter_upwards [h.der p hx] with i hd
    exact contDiffAt_zero.mpr ⟨_,hd,fun _ hy =>
      (show HasFDerivAt .. from hy).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    refine .of_hasFDerivAt ?_ (h.value p hx) (h.der p hx)
    exact ((ih h.step).clm_comp (L := edgeStack) (.const _)).mono
      (.of_ev_eq (.of_forall (one_mul _)))

lemma stride_mend (p) :
    Ev (stride c p (fun i => mend (u i)) = mend (stride c p u)) := by
  filter_upwards [h.close p,ev_finite (p := fun i => ClosedHole (u i))
    (fun i => h.close (.leg i))] with w hp hi
  funext z
  change cut c p (fun i => mend (u i) z) = mend (stride c p u) z
  by_cases hz : z = 0
  · subst z
    exact tendsto_nhds_unique
      ((cut c p).continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hi)) hp
  · simp_rw [mend_ne _ hz]
    rfl

lemma mend_weave {Q : Prop}
    (ha : ∀ i, ∀ x : Hy X, x ≈ₛ 0 → Ev (ContDiffAt ℝ (sheen Q) (mend (u i)) x)) :
    Weave Q c (fun i => mend (u i)) 0 where
  leg i := ⟨fun hx => ha i _ hx,fun hx => h.jet (.leg i) hx⟩
  gap := Cut.weave_gap (u := fun i => mend (u i)) fun p _ hx =>
    (h.jet p hx).congr ((h.stride_mend p).mono fun e => Eventually.of_forall (congrFun e))

end Patch

/-! ### Analytic regularity

The forcing has a local holomorphic extension, using two slots to
handle conjugation. We can thus apply analytic elliptic regularity
after the removable extension.
-/

namespace Twin

open Ell.Reg Inlay
open scoped ComplexConjugate

abbrev Y := ℂ × ℂ
abbrev W := CV 3

def double : ℂ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap

def disc (w : W) (p : Y) := 1 - (∑ i, (w i)^2) * p.1 * p.2

def num (w : W) (z a : ℂ) (d : Rows ℂ) : ℂ :=
  -2 * a * quad z (fun i j => w i * d j)

def poly (w : W) (p : Y) (d : Rows Y) : Y :=
  (num w p.1 p.2 (fun j => (d j).1) / disc w p,
   num w p.2 p.1 (fun j => (d j).2) / disc w p)

def op (p : W × State 3 Y) : Y :=
  (∑ i, p.2.2.2 i i) - poly p.1 p.2.1 p.2.2.1

lemma cd_complexify : ContDiff ℝ ω (complexify (n := 3)) :=
  contDiff_pi.mpr fun i => Complex.ofRealCLM.contDiff.comp (contDiff_apply _ _ i)

lemma op_cd {p} (h : disc p.1 p.2.1 ≠ 0) : ContDiffAt ℂ ω op p := by
  unfold op poly num quad disc
  fun_prop (disch := exact h)

lemma disc_double (x z) : disc (complexify x) (double z) = den x z := by
  rw [den, square]; rfl

lemma conj_den (x z) : conj (den x z) = den x z := by
  simp [den]; ring

lemma poly_double (x z) (d : Rows ℂ) :
    poly (complexify x) (double z) (fun j => double (d j)) =
      double (force x z (fun i j => x i • d j)) := by
  rw [poly, disc_double]
  refine Prod.ext rfl ?_
  change num (complexify x) (conj z) z (fun j => conj (d j)) / den x z =
    conj (force x z (fun i j => x i • d j))
  simp [num, force, quad, complexify, Complex.real_smul, conj_den, map_ofNat]

lemma zero {f : X → ℂ} {x} (hn : nice f x) (he : lap f x = force x (f x) (fray f x)) :
    op (complexify x,state (double ∘ f) x) = 0 := by
  change lap (fun y => double (f y)) x -
    poly (complexify x) (double (f x)) (fun j => D j (fun y => double (f y)) x) = 0
  simp_rw [lap_clm double hn, D_clm double hn]
  rw [he, poly_double]
  exact sub_self _

lemma op_shift (p) (t : ℝ) (K : Hess 3 Y) :
    op (p + (0,0,0,t • K)) = op p + t • ∑ i, K i i := by
  simp [op, Finset.sum_add_distrib, Finset.smul_sum]
  abel

lemma symbol {p} (h : DifferentiableAt ℂ op p) (K : Hess 3 Y) :
    linPrincipal op p K = ∑ i, K i i :=
  linPrincipal_of_affine (h.restrictScalars ℝ) _ _ (.of_forall fun t => op_shift _ t _)

lemma test {p} (h : DifferentiableAt ℂ op p) :
    BulkTest 1 (linPrincipal op p) := by
  intro K _ hk
  rw [symbol h] at hk
  simpa [Matrix.one_apply] using hk

lemma near_hol {p₀} (hd : ContDiffAt ℂ ω op p₀)
    {p : Hy (W × State 3 Y)} (hp : p ≈ₛ p₀) :
    HolBound p op := by
  intro q hq
  have b : q ≈ₛ p₀ := (halo_std _ _).mp (((halo_std _ _).mpr hp).trans hq)
  exact ⟨b.ev ((hd.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)),
    (b.map hd.continuousAt).bounded⟩

lemma near_symbol {p₀} (hd : ContDiffAt ℂ ω op p₀)
    {p : Hy (W × State 3 Y)} (hp : p ≈ₛ p₀) :
    Halo (linPrincipal op p₀) (linPrincipal op p) := by
  refine (halo_std _ _).mpr (Blur.self.congr ?_)
  filter_upwards [(near_hol hd hp _ (.refl _)).1] with _ h
  exact ContinuousLinearMap.ext fun _ =>
    (symbol (hd.differentiableAt (by simp)) _).trans (symbol h _).symm

lemma hol_cd {a} {v : Hy (W → Y)} (hv : HolBound a v) {x : Hy W} (hx : x ≈ₛ a) :
    Ev (ContDiffAt ℝ ω v x) := by
  obtain ⟨r,hr,_,h⟩ := holBound_iff.mp hv
  filter_upwards [h,hx.ev (Metric.ball_mem_nhds _ hr)] with _ h hx
  exact (Ana.Holo.analyticOnNhd Metric.isOpen_ball
    (fun y hy => (h y hy).1.differentiableWithinAt) _ hx).contDiffAt.restrict_scalars ℝ

variable {f : Hy (X → Y)} {a : X} {b : State 3 Y}
variable (hf : HAt 0.5 2 a f)
variable (hb : state f a ≈ₛ b) (hd : ContDiffAt ℂ ω op (complexify a,b))
variable (he : ∀ x : Hy X, x ≈ₛ a → Ev (x ≠ 0 → op (complexify x,state f x) = 0))
include hf hb hd he

lemma through (x : Hy X) (hx : Halo a x) : Ev (op (complexify x,state f x) = 0) := by
  have hs := hf.state (k := 0)
  have bx : x ≈ₛ a := (halo_std _ _).mp hx
  have bs : state f x ≈ₛ b := (halo_std _ _).mp (((halo_std _ _).mpr hb).trans
    (hs.halo (by norm_num) (.refl _) hx hx))
  have bp := (bx.map cd_complexify.continuous.continuousAt).pair bs
  filter_upwards [bx.thicken (fun z => z ≠ 0 → op (complexify z,state f z) = 0) he,
    hs.cd _ hx, (near_hol hd bp _ (.refl _)).1] with _ h h' hc
  exact Post.pin.through (hc.continuousAt.comp (f := fun z => (complexify z,state f z))
    (cd_complexify.continuous.continuousAt.prodMk h'.continuousAt)) continuousAt_const
    (h.mono fun z hz hn => hz (by rintro rfl; exact hn (map_zero _)))

lemma analytic [RegTheory] (x : Hy X) (hx : x ≈ₛ a) : Ev (ContDiffAt ℝ ω f x) := by
  have ha : (0.5:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have bp := (Blur.self (a := complexify a)).pair hb
  obtain ⟨v,hv,e⟩ := holomorphic_extension ha
    ((test (hd.differentiableAt (by simp))).stable (spd_one _) ha)
    (near_symbol hd bp) (near_hol hd bp) hf (through hf hb hd he)
  filter_upwards [hol_cd hv (hx.map cd_complexify.continuous.continuousAt),
    hx.thicken (fun z => v (complexify z) = f z)
      (fun _ hz => e _ ((halo_std _ _).mpr hz))] with _ h e
  exact (h.comp _ cd_complexify.contDiffAt).congr_of_eventuallyEq (EventuallyEq.symm e)

end Twin

open Inlay

def gem (v : Dye) := mend (raw v)

lemma gem_of_ne (v : Dye) {x : X} (hx : x ≠ 0) : gem v x = raw v x := mend_ne _ hx

namespace Prism

variable [EE.Theory] {v : Hy (Run → Dye)} (h : Prism c v)
include h

lemma weave_off {a} (ha : Sky a) (hn : a ≠ 0) :
    Weave False c (fun i => gem (v i)) a :=
  (h.raw_weave ha hn).congr fun _ _ hx => (hx.ne hn).mono fun h => (gem_of_ne _ h).symm

lemma gem_jet (i) {a} (ha : Sky a) {x : Hy X} (hx : x ≈ₛ a) :
    AllJetAt .base 1 (gem (v i)) x := by
  by_cases hn : a = 0
  · subst a; exact h.patch.jet (.leg i) hx
  · exact ((h.weave_off ha hn).leg i).jet hx

lemma gem_disk (i) {a} (ha : Sky a) {x : Hy X} (hx : x ≈ₛ a) :
    ∃ z, ‖z‖ < 1 ∧ rad x • gem (v i) x ≈ₛ z := by
  by_cases hz : Ev (x = 0)
  · exact ⟨0,by simp,Blur.self.congr (hz.mono fun e => by simp [e])⟩
  obtain ⟨z,hz',b⟩ := h.raw_blur ha i hx (ev_not.mpr hz)
  exact ⟨z,hz',b.congr ((ev_not.mpr hz).mono fun hn => by rw [gem_of_ne _ hn])⟩

open Twin Ell.Reg

lemma twin_zero (i) {a} (ha : Sky a) (x : Hy X) (hx : x ≈ₛ a) :
    Ev (x ≠ 0 → op (complexify x, state (double ∘ gem (v i)) x) = 0) := by
  refine ev_imp.mpr fun hn => ?_
  filter_upwards [hn,h.raw_equation ha i hx hn,
    h.ernst i (ha.mirror_far hx hn)] with _ hn he hr
  have e : gem (v i) =ᶠ[𝓝 x] raw (v i) := germ_mend _ hn
  have hs : nice (raw (v i)) x := nice_kel hn hr.smooth
  refine Twin.zero (hs.congr e.symm) ?_
  rw [lap_germ e, e.self_of_nhds,he]
  congr 1
  funext j k
  rw [fray,fray,(D_germ e k).self_of_nhds]

lemma twin_hat (i) {a} (ha : Sky a) :
    HAt 0.5 2 a (double ∘ gem (v i)) :=
  HC.of_jet (by constructor <;> norm_num) (.halo _) fun _ hx =>
    (((h.gem_jet i ha ((halo_std _ _).mp hx)) _).clm_comp (L := double)
      (.const _)).mono (.of_ev_eq (.of_forall (one_mul _)))

variable [RegTheory]

lemma gem_cd {a} (ha : Sky a) (i) (x : Hy X) (hx : x ≈ₛ a) :
    Ev (ContDiffAt ℝ (sheen True) (gem (v i)) x) := by
  have hf := h.twin_hat i ha
  obtain ⟨b,hb⟩ := Blur.exists_of_bounded ((hf.state (k := 0)).val _ (.refl _))
  have hu : gem (v i) a ≈ₛ b.1.1 := hb.fst.fst
  have db : b.1 = double b.1.1 := hb.fst.unique (hu.map double.continuous.continuousAt)
  obtain ⟨z,hz,bz⟩ := h.gem_disk i ha .self
  have he := (Blur.self.smul hu).unique bz
  have hn : disc (complexify a) b.1 ≠ 0 := by
    rw [db,disc_double]
    exact den_ne (by rwa [he])
  rw [sheen_of trivial]
  exact (analytic hf hb (op_cd hn) (h.twin_zero i ha) x hx).mono fun h => h.fst

/-- The Ernst field after Kelvin inversion, analytic through the origin,
with smooth secant estimates as well. -/
lemma gem_weave {a} (ha : Sky a) : Weave True c (fun i => gem (v i)) a := by
  by_cases hn : a = 0
  · subst a
    exact h.patch.mend_weave (h.gem_cd ha)
  · exact (h.weave_off ha hn).upgrade (h.gem_cd ha)

end Prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
