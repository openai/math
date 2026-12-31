module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Seam
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Planar
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Euler Triple Filter
open scoped Topology ComplexConjugate

variable {P : Type*} [TopologicalSpace P]

def Hit (a : Wedge) (s : Side) (j ε : ℝ) (ψ : RPt 2) (t ρ : ℝ) : Prop :=
  ∃ z θ, a.frame.On ρ 0 j z ∧ ‖z‖ < ε ∧
    Hop a 0 ψ (a.frame.slice s ρ 0 (j, z)) (s.time t, θ)

def Escapes (a : Wedge) (s : Side) (j : ℝ) (ψ : P → RPt 2) (p : P) : Prop :=
  ∀ ε > 0, ∃ T > 0,
    (∀ᶠ u in 𝓝 p, ∀ t ≥ T, ∃ ρ, Hit a s j ε (ψ u) t ρ) ∧
    ∀ᶠ ρ in atTop, ∃ t > T, Hit a s j ε (ψ p) t ρ

/-! ### Normalization

Working first in shape units, project in the Euler frame. `R` is the
factor from scale b to cut radius. `align` is a unit complex number
rotating the first projection to the positive real axis.
-/

variable (a : Wedge) (q : Model ℝ)

def qLoc (x : State ℝ) := a.frame.pull (send a q 1 (Z q x) (w x))

def vLoc (x : State ℝ) := a.frame.pull (send a q 1 (W x) (Vin x))

def R (x : State ℝ) := √‖(qLoc a q x).1‖

def align (x : State ℝ) := (↑(R a q x ^ 2) : ℂ) / (qLoc a q x).1

def coord (x : State ℝ) : Euler.W :=
  Euler.W.pack
    ((R a q x ^ 2)⁻¹ • (align a q x * (qLoc a q x).2))
    ((R a q x * speed a q) • (align a q x * (vLoc a q x).2))

def radialSign (x : State ℝ) := (align a q x * (vLoc a q x).1).re

structure Near (ε : ℝ) (x : State ℝ) : Prop where
  pos : 0 < R a q x
  sign_pos : 0 < radialSign a q x
  small : ‖coord a q x‖ < ε

lemma cproject {x} {v w : State ℝ → ℂ} (hv : ContinuousAt v x) (hw : ContinuousAt w x) :
    ContinuousAt (fun y => a.frame.pull (send a q 1 (v y) (w y))) x :=
  a.frame.pull.continuous.continuousAt.comp
    (((paint 1).continuous.continuousAt.comp hv |>.const_smul (ax a)).prodMk
      ((paint 1).continuous.continuousAt.comp hw |>.const_smul (ay a q)))

lemma cQ (x) : ContinuousAt (qLoc a q) x :=
  cproject a q (cd_Z x).continuousAt (cd_w x).continuousAt

lemma cV {x : State ℝ} (hx : 0 < x 0) : ContinuousAt (vLoc a q) x :=
  cproject a q W.continuous.continuousAt (cd_Vin x hx).continuousAt

lemma cR (x) : ContinuousAt (R a q) x := (cQ a q x).fst.norm.sqrt

lemma rsq (x) : R a q x ^ 2 = ‖(qLoc a q x).1‖ := Real.sq_sqrt (norm_nonneg _)

variable {a q} {x : State ℝ}

lemma q_ne (hp : 0 < R a q x) : (qLoc a q x).1 ≠ 0 :=
  norm_pos_iff.mp (rsq a q x ▸ sq_pos_of_pos hp)

lemma cA (hp : 0 < R a q x) : ContinuousAt (align a q) x :=
  ((cR _ _ _).pow _ |>.ofReal).div (cQ _ _ _).fst (q_ne hp)

lemma ccoord (hx : 0 < x 0) (hp : 0 < R a q x) : ContinuousAt (coord a q) x := by
  have r := cR a q x
  have cw := ((r.pow 2).inv₀ (pow_ne_zero _ hp.ne')).smul
    ((cA hp).mul (cQ a q x).snd)
  have cp := (r.mul_const (speed a q)).smul ((cA hp).mul (cV a q hx).snd)
  exact Euler.W.equiv.symm.continuous.continuousAt.comp (cw.prodMk cp)

lemma norm_align (hp : 0 < R a q x) : ‖align a q x‖ = 1 := by
  rw [align, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← rsq,
      div_self (pow_ne_zero _ hp.ne')]

namespace Fit
variable (h : Fit a q) (g : a.frame.Good)
include h g

lemma at_eq :
    ∃ k : ℝ, 0 < k ∧ qLoc a q (equilibrium q) = (↑k, 0) ∧
      vLoc a q (equilibrium q) = (↑k, 0) := by
  obtain ⟨k, hk, axk, ayk⟩ := h.euler_dir
  refine ⟨k, hk, ?_⟩
  rw [qLoc, vLoc, Z_eq, w_eq, W_eq, Vin_eq, and_self]
  suffices send a q 1 (↑(1 + q.s)) 1 = a.frame.push (↑k, 0) by
    rw [this, g.central.unitary.pull_push]
  rw [send, paint_apply, paint_apply, PFrame.push_apply, cartQ_apply]
  simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Wedge.frame]
  simp only [show ∀ z, cart z = plane z from fun _ => rfl]
  vector [axk, ayk]

lemma eventually_near {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 (equilibrium q), Near a q ε x := by
  obtain ⟨k, hk, pk, vk⟩ := h.at_eq g
  have hp : 0 < R a q (equilibrium q) := by
    rw [R, pk, Complex.norm_real, Real.norm_of_nonneg hk.le]
    exact Real.sqrt_pos_of_pos hk
  have sign : 0 < radialSign a q (equilibrium q) := by
    rw [radialSign, vk, ← pk, align, div_mul_cancel₀ _ (q_ne hp), Complex.ofReal_re]
    exact sq_pos_of_pos hp
  have small : ‖coord a q (equilibrium q)‖ < ε := by
    simp [coord, pk, vk, he]
  have cs : ContinuousAt (radialSign a q) (equilibrium q) :=
    Complex.continuous_re.continuousAt.comp ((cA hp).mul (cV a q (equilibrium_pos q)).fst)
  filter_upwards [(cR _ _ _).eventually (lt_mem_nhds hp),
    cs.eventually (lt_mem_nhds sign),
    (ccoord (equilibrium_pos q) hp).norm.eventually (gt_mem_nhds small)]
    with x hx hx₁ hx₂ using ⟨hx, hx₁, hx₂⟩

end Fit

lemma mapQ_pair (f : V 2 →L[ℝ] V 2) (v w) : mapQ f (v, w) = (f v, f w) := rfl

lemma mapPt_pair (f : V 2 →L[ℝ] V 2) (v w) :
    mapPt f (v, w) = (mapQ f v, mapQ f w) := rfl

lemma rot_send (r e z v : ℂ) :
    mapQ (cmul r) (send a q e z v) = send a q (r * e) z v := by
  rw [send, mapQ_pair, map_smul, map_smul, send]
  simp only [paint_apply, show ∀ z, plane z = cart z from fun _ => rfl, cmul_cart, mul_assoc]

lemma pull_send (r z v : ℂ) :
    a.frame.pull (send a q r z v) = r • a.frame.pull (send a q 1 z v) := by
  rw [← PFrame.pull_cmul, rot_send, mul_one]

variable {j b ε : ℝ}

lemma aligned {e : ℂ} (he : ‖e‖ = 1) (hp : 0 < R a q x) :
    ∃ θ : ℝ, mapPt (azimuth 2 θ) (recPt a q x b e) =
      recPt a q x b (align a q x) := by
  have n : ‖align a q x / e‖ = 1 := by rw [norm_div, norm_align hp, he, div_one]
  have nz : e ≠ 0 := norm_pos_iff.mp (he.symm ▸ zero_lt_one)
  have ha := Complex.norm_mul_exp_arg_mul_I (align a q x / e)
  rw [n, Complex.ofReal_one, one_mul] at ha
  use (align a q x / e).arg
  rw [azimuth_eq_cmul, ha, recPt, mapPt_pair, map_smul, map_smul,
    rot_send, rot_send, div_mul_cancel₀ _ nz, recPt]

lemma loc_hit (hs : 0 < speed a q) (hn : Near a q ε x) (hb : 0 < b) :
    let y := recPt a q x b (align a q x)
    let ρ := b * R a q x
    let z := coord a q x
    a.frame.pull y.1 = ρ ^ 2 • (1, z.w) ∧
    (a.frame.pull y.2).2 = ρ⁻¹ • z.p ∧
    0 < (a.frame.pull y.2).1.re := by
  dsimp only [recPt, coord]
  rw [map_smul, map_smul, pull_send, pull_send (r := align a q x), ← qLoc, ← vLoc,
    Euler.W.w_pack, Euler.W.p_pack]
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
    Complex.re_ofReal_mul]
  refine ⟨?_, ?_, mul_pos (div_pos hs hb) hn.sign_pos⟩
  · have ha := div_mul_cancel₀ (↑(R a q x ^ 2) : ℂ) (q_ne hn.pos)
    rw [← align] at ha
    constructor <;> vector [ha, hn.pos]
  · vector [hn.pos]

lemma Fit.hits (h : Fit a q) (g : a.frame.Good)
    {ψ : RPt 2} (hj : regJ ψ = j • north 2)
    {e : ℂ} (he : ‖e‖ = 1) (hb : 0 < b) (hn : Near a q ε x)
    {t : ℝ} (pass : Pass a 0 ψ ((sys a 2).ofOrd (recPt a q x b e)) t) :
    Hit a .future j ε ψ t (b * R a q x) := by
  have hd : 2 = 2 ∨ 2 = 3 := .inl rfl
  obtain ⟨θ, hθ⟩ := aligned (b := b) he hn.pos
  rw [← Split.ord_A h.pos] at pass
  have hop := pass.hop.rotate_right hd θ
  rw [Split.mapR_ord _ h.pos (isRot_azimuth hd θ).norm_map, hθ] at hop
  obtain ⟨dom, en⟩ := (Split.good_ord _ h.pos).mp (hop.good_right h.pos hd)
  have spin := (hop.vertical h.pos hd).mp hj
  rw [Split.regJ_ord _ h.pos dom] at spin
  have hz : J (recPt a q x b (align a q x)) 0 = j := by
    rw [spin, PiLp.smul_apply, north_two_apply, smul_eq_mul, mul_one]
  obtain ⟨hq, hv, sign⟩ := loc_hit h.speed_pos hn hb
  obtain ⟨on, eq⟩ := g.hit (s := .future) (mul_pos hb hn.pos) dom en hz hq hv sign
  refine ⟨_, 0 - θ, on, hn.small, ?_⟩
  rw [PFrame.slice, eq, Wedge.frame_m, ← Split.ord_A h.pos]
  exact hop

/-! ### Two intermediate-value arguments -/

open Set

variable {p₀ : P}

lemma escapes_of_path {ψ : P → RPt 2} {s : Side}
    (time : P → ℝ → ℝ) (radius : P → ℝ → ℝ)
    (path : ∀ᶠ u in 𝓝 p₀, ContinuousOn (time u) (Ici 0) ∧ Tendsto (time u) atTop atTop)
    (cont : ∀ t ≥ 0, ContinuousAt (time · t) p₀)
    (cr : ContinuousOn (radius p₀) (Ici 0))
    (rt : Tendsto (radius p₀) atTop atTop)
    (late : ∀ ε > 0, ∀ᶠ v in 𝓝 p₀ ×ˢ atTop,
      Hit a s j ε (ψ v.1) (time v.1 v.2) (radius v.1 v.2)) :
    Escapes a s j ψ p₀ := by
  intro ε he
  obtain ⟨pu, hu, pt, ht, hit⟩ := eventually_prod_iff.mp (late ε he)
  obtain ⟨t₀, h₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and ht)
  have pos := (h₀ _ le_rfl).1
  obtain ⟨T, hpos, hT⟩ := exists_gt (max 0 (time p₀ t₀)) |>.imp (fun _ h => max_lt_iff.mp h)
  refine ⟨T, hpos, ?_, ?_⟩
  · filter_upwards [hu, path, (cont _ pos).eventually (gt_mem_nhds hT)] with u hu hp htime
    intro t ht
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Ici (hp.1.mono (Ici_subset_Ici.mpr pos))
      hp.2 (le_trans htime.le ht)
    exact ⟨_, hit hu (h₀ _ hr).2⟩
  · have eventually := (eventually_ge_atTop 0).and (ht.and
      (path.self_of_nhds.2.eventually (eventually_gt_atTop T)))
    obtain ⟨t₁, h₁⟩ := eventually_atTop.mp eventually
    filter_upwards [eventually_ge_atTop (radius p₀ t₁)] with ρ hρ
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Ici
      (cr.mono (Ici_subset_Ici.mpr (h₁ _ le_rfl).1)) rt hρ
    exact ⟨_, (h₁ _ hr).2.2, hit hu.self_of_nhds (h₁ _ hr).2.1⟩

def start (a : Wedge) (q : Model ℝ) (x : State ℝ) (b : ℝ) : RPt 2 :=
  (sys a 2).ofOrd (recPt a q x b 1)

lemma Fit.escapes_future (h : Fit a q) (g : a.frame.Good)
    {x : P → State ℝ} {b : P → ℝ} (cx : ContinuousAt x p₀) (cb : ContinuousAt b p₀)
    (ok : ∀ᶠ u in 𝓝 p₀, Clean q (x u) ∧ 0 < b u ∧ regJ (start a q (x u) (b u)) = j • north 2)
    (emit : Emits q x p₀) :
    Escapes a .future j (fun u => start a q (x u) (b u)) p₀ := by
  obtain ⟨y, out, lim⟩ := emit
  obtain ⟨z, hz, to_eq, cont⟩ := h.expansions cx cb
    ((ok.and out).mono fun _ ⟨⟨hx, hb, _⟩, ho⟩ => ⟨hx, hb, ho⟩) lim
  apply escapes_of_path (fun u t => (z u t).2.2.2) (fun u t => (z u t).2.1 * R a q (z u t).1)
  · exact hz.mono fun _ h => ⟨h.continuous.snd.snd.snd, h.time_top⟩
  · exact fun t ht => (cont t ht).snd.snd.snd
  · have c := hz.self_of_nhds.continuous
    exact c.snd.fst.mul ((continuous_iff_continuousAt.mpr (cR a q)).comp_continuousOn c.fst)
  · exact hz.self_of_nhds.scale_top.atTop_mul_pos
      (h.eventually_near g zero_lt_one).self_of_nhds.pos ((cR _ _ _).tendsto.comp
        (to_eq.comp (tendsto_const_nhds.prodMk tendsto_id)))
  · intro ε he
    filter_upwards [tendsto_fst.eventually hz, tendsto_fst.eventually ok,
      tendsto_snd.eventually (eventually_ge_atTop 0), to_eq.eventually (h.eventually_near g he)]
      with v exp hok pos near
    exact h.hits g hok.2.2 (exp.frame pos) (exp.scale pos) near (exp.pass pos)

/-! ### Reflection -/

lemma reflect_twice (x : State ℝ) : reflect (reflect x) = x := by
  apply state_ext
  · simp [ξ_reflect]
  · simp [p_reflect]
  · simp [W_reflect]
  · rfl

lemma continuous_reflect : Continuous (reflect : State ℝ → State ℝ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> first | exact continuous_apply _ | exact continuous_const.sub (continuous_apply _)

local notation "mir" => flipAxis 2 1

lemma flip_plane (z) : mir (plane z) = plane (conj z) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [flipAxis_apply_apply, plane_zero, plane_zero, Complex.conj_re, ite_eq_right (by decide)]
  · rw [flipAxis_apply_apply, plane_one, plane_one, Complex.conj_im, ite_eq_left (by rfl)]

lemma flip_start (ha : a.Pos) (x : State ℝ) (b) :
    revR 2 (mapR mir (start a q x b)) = start a q (reflect x) b := by
  rw [start, start, ← Split.ord_A ha, ← Split.ord_A ha,
    Split.mapR_ord _ ha (isOrth_flipAxis _ _), Split.revR_ord _ ha]
  have em : ∀ v w, rev 2 (v, w) = (v, -w) := fun _ _ => rfl
  simp only [recPt, mapPt_pair, map_smul, send, mapQ_pair, paint_apply, one_mul, flip_plane, em,
    Z_reflect, w_reflect, W_reflect, Vin_reflect, map_neg]
  congr 1
  vector

lemma flip_J (ha : a.Pos)
    (hx : regJ (start a q x b) = j • north 2) :
    regJ (start a q (reflect x) b) = j • north 2 := by
  rw [← flip_start ha, regJ_revR, regJ_mapR, hx, map_smul, wedgeMap_flipAxis_one_north,
    smul_neg, neg_neg]

lemma Hit.past (ha : a.Pos) (g : a.frame.Good) {t ρ : ℝ}
    (hf : Hit a .future j ε (start a q (reflect x) b) t ρ) :
    Hit a .past j ε (start a q x b) t ρ := by
  obtain ⟨z, θ, on, small, hop⟩ := hf
  have om := g.on_mirror a.frame_real on
  have hd : 2 = 2 ∨ 2 = 3 := .inl rfl
  have hr := ((hop.meridian ha hd).rev ha hd).symm ha hd
  rw [flip_start ha, reflect_twice, ← g.slice_mirror .future a.frame_real on,
     ← g.slice_rev .future om, neg_neg j] at hr
  have or' := om.rev
  rw [neg_neg] at or'
  refine ⟨_, - - -θ, or', ?_, hr⟩
  suffices ‖z.mirror.rev‖ = ‖z‖ by rwa [this]
  simp only [Euler.W.mirror, Euler.W.rev, Prod.norm_def, Prod.fst_neg, Prod.snd_neg, norm_neg]

lemma Fit.escapes_past (h : Fit a q) (g : a.frame.Good)
    {x : P → State ℝ} {b : P → ℝ} (cx : ContinuousAt x p₀) (cb : ContinuousAt b p₀)
    (ok : ∀ᶠ u in 𝓝 p₀, Clean q (x u) ∧ 0 < b u ∧ regJ (start a q (x u) (b u)) = j • north 2)
    (emit : Emits q (fun u => reflect (x u)) p₀) :
    Escapes a .past j (fun u => start a q (x u) (b u)) p₀ := by
  have esc := h.escapes_future g (continuous_reflect.continuousAt.comp cx) cb
    (ok.mono fun u hu => ⟨h.reflect_clean hu.1, hu.2.1, flip_J h.pos hu.2.2⟩) emit
  intro ε he
  obtain ⟨T, hT, ht, hr⟩ := esc ε he
  exact ⟨T, hT, ht.mono fun _ hu t ht =>
    (hu t ht).imp fun _ hi => hi.past h.pos g,
    hr.mono fun _ hρ => hρ.imp fun _ ⟨ht, hi⟩ => ⟨ht, hi.past h.pos g⟩⟩

/-! ### Application to the two halves of an arc -/

lemma Chart.escapes (h : Fit a q) (g : a.frame.Good) (hj : 0 < j) (s : Side)
    {f : Quad → State ℝ} {c : P → Quad} (hc : Chart q f (c p₀))
    (cc : ContinuousAt c p₀)
    (emit : match s with
      | .past => Emits q (fun u => reflect (f (c u))) p₀
      | .future => Emits q (fun u => f (c u)) p₀) :
    Escapes a s j (seamPoint a q j f ∘ c) p₀ := by
  have cx := hc.analytic.continuousAt.comp cc
  have cb := (h.seamScale_analytic j hc.ang_pos).continuousAt.comp cc
  have ok : ∀ᶠ u in 𝓝 p₀, Clean q (f (c u)) ∧ 0 < seamScale a q j (c u) ∧
      regJ (seamPoint a q j f (c u)) = j • north 2 :=
    (cc.eventually hc.eventually).mono fun _ hx =>
      ⟨hx.on.toClean, h.seamScale_pos hj hx.ang_pos, hx.spin h hj⟩
  cases s with
  | past => exact h.escapes_past g cx cb ok emit
  | future => exact h.escapes_future g cx cb ok emit

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

/-!
## Transport of the crease to the cuts

We continue one passage from the seam to a far cut (on each side). This
gives us symplectic transition maps, with simple constant rescalings
of the forms, as well as a bridge by continuation between the two cuts.

By choosing the base passage late enough, the preceding escape result
also gives the staying property for our transported families: we compare
any later time to the given escape at the same elapsed physical time.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Euler Triple Filter Symp
open scoped Topology ContDiff

/-- One side: symplectic map from seam to far cut, with fees. At the
parameters coming from the validated arc we land within the staying set. -/
structure Wing (a : Wedge) (ψ : Quad → RPt 2) (s : Side) (ε ρ j t : ℝ)
    (c : Pair × Quad → Quad) (F : Quad → Quad) (fee : Quad → Pair) : Prop where
  analytic : AnalyticAt ℝ F (c ((t, 0), 0))
  cont : ContinuousAt fee (c ((t, 0), 0))
  pos : 0 < s.time (fee (c ((t, 0), 0))).1
  pass : ∀ᶠ z in 𝓝 (c ((t, 0), 0)), Hop a 0 (ψ z) (a.frame.slice s ρ 0 (j, F z)) (fee z)
  pull : ∀ᶠ z in 𝓝 (c ((t, 0), 0)), pull (PFrame.sliceForm ρ) (fderiv ℝ F z) = j • form4
  lands : Lands a.frame s ε ρ j t (F ∘ c)

variable {a : Wedge} {ψ : Quad → RPt 2} {s : Side} {ε ρ j t : ℝ}
variable {c : Pair × Quad → Quad} {F : Quad → Quad} {fee : Quad → Pair}

lemma stays {p : RPt 2} {z : Quad} {d : Pair} {T : ℝ}
    (ha : a.Pos)
    (hp : ∀ t ≥ T, ∃ r, Hit a s j ε p t r)
    (hd : T < s.time d.1)
    (hop : Hop a 0 p (a.frame.slice s ρ 0 (j, z)) d) :
    Scattering.Stays a.frame s ε ρ j z := by
  intro t ht
  obtain ⟨r, y, θ, on, small, reached⟩ := hp _ (hd.le.trans (le_add_of_nonneg_right ht))
  refine ⟨r, y, -d.2 + θ, small, on, ?_⟩
  have hn : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3 := .inl rfl
  have h := (hop.symm ha hn).trans reached ha hn
  have eq : -d + (s.time (s.time d.1 + t), θ) = (s.time t, -d.2 + θ) := by
    cases s <;> simp only [Side.time] <;> vector
  rw [eq] at h
  exact h

lemma seam_to_cut_pull {B : ℝ × Quad → RPt 2} {Ω : Bil Quad} {z : Quad}
    (slice : SliceAt ω a 0 Ω B (j, F z))
    (dψ : DifferentiableAt ℝ ψ z) (dF : DifferentiableAt ℝ F z)
    (de : DifferentiableAt ℝ fee z)
    (hp : ∀ᶠ v in 𝓝 z, Hop a 0 (ψ v) (B (j, F v)) (fee v)) :
    pull Ω (fderiv ℝ F z) = pull2 (regForm 2) ψ z := by
  have dj : DifferentiableAt ℝ (fun _ => j) z := differentiableAt_const _
  have dy : DifferentiableAt ℝ (fun v => B (j, F v)) z :=
    (slice.contDiffAt.analyticAt.differentiableAt).comp z (dj.prodMk dF)
  have h := Hop.pull2 slice.pos (.inl rfl) dψ dy de (differentiableAt_const 0)
    (j := fun _ => j) ((dj.prodMk dF).continuousAt.eventually slice.eventually_J) hp
  rw [slice.pull_comp dj dF] at h
  apply bil_ext
  intro x y
  have e := congrArg (fun A : Bil Quad => A x y) h
  simpa [wedge1_apply] using e

lemma wing {q : Model ℝ} {f : Quad → State ℝ} (h : Fit a q) (g : a.frame.Good)
    (hj : 0 < j) (s : Side) (cc : AnalyticAt ℝ c ((t, 0), 0))
    (hc : Chart q f (c ((t, 0), 0)))
    (emit : match s with
      | .past => Emits q (fun u => reflect (f (c u))) ((t, 0), 0)
      | .future => Emits q (fun u => f (c u)) ((t, 0), 0))
    (he : 0 < ε) :
    ∀ᶠ ρ in atTop, ∃ F fee, Wing a (seamPoint a q j f) s ε ρ j t c F fee := by
  let z := c ((t, 0), 0)
  obtain ⟨T, hT, late, far⟩ := hc.escapes h g hj s cc.continuousAt emit ε he
  filter_upwards [far] with ρ hit
  obtain ⟨t', ht, y, θ, on, small, hop⟩ := hit
  have aim := (g.sliceAt s on).aim (p := z) (j := fun _ => j) .const
  obtain ⟨F, e, Fz, ez, dF, de, pass⟩ := aim.exists_continuation (AnalyticAt.cAt (hc.analytic_seam h hj))
    (hc.eventually.mono fun _ hy => ⟨hy.good h hj, hy.spin h hj⟩) hop
  have time : T < s.time (e z).1 := by
    rw [ez]; cases s <;> simpa [Side.time]
  have time' : ∀ᶠ w in 𝓝 z, T < s.time (e w).1 := by
    have cs : Continuous s.time := by
      cases s
      · exact continuous_id
      · exact continuous_id.neg
    exact (cs.continuousAt.comp de.continuousAt.fst).eventually (lt_mem_nhds time)
  have ty := dF.continuousAt.tendsto
  rw [Fz] at ty
  have small' : ∀ᶠ w in 𝓝 z, ‖F w‖ < ε := ty.norm.eventually (gt_mem_nhds small)
  have on' : ∀ᶠ w in 𝓝 z, a.frame.On ρ 0 j (F w) :=
    (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ty))).eventually
      (g.eventually_on on)
  have aF := dF.contDiffAt.analyticAt
  refine ⟨F, e, aF, de.continuousAt, hT.trans time, pass, ?_, aF.comp cc, ?_⟩
  · filter_upwards [hc.eventually, on', pass.eventually_nhds, aF.eventually_analyticAt,
      de.contDiffAt.analyticAt.eventually_analyticAt] with w hw ho hp hd he
    exact (seam_to_cut_pull (g.sliceAt s ho) (hw.analytic_seam h hj).differentiableAt
      hd.differentiableAt he.differentiableAt hp).trans (hw.pull_seam h hj)
  · filter_upwards [late,
      cc.continuousAt.eventually (on'.and (small'.and (time'.and pass)))]
      with p hl ⟨ho, hs, ht, hp⟩
    exact ⟨ho, hs, stays h.pos hl ht hp⟩

namespace Wing

variable (w : Wing a ψ s ε ρ j t c F fee)
include w

lemma on : a.frame.On ρ 0 j (F (c ((t, 0), 0))) :=
  w.lands.stays.self_of_nhds.1

lemma injective (hj : 0 < j) : Function.Injective (fderiv ℝ F (c ((t, 0), 0))) :=
  (preserves_iff.mpr w.pull.self_of_nhds).injective (symp_form4.smul hj.ne')

lemma crease (hj : 0 < j)
    (cc : AnalyticAt ℝ c ((t, 0), 0)) (hc : Crease (fun z => c (z, 0)) t) :
    Crease (fun z => F (c (z, 0))) t := by
  have ca : AnalyticAt ℝ (fun z => c (z, 0)) (t, 0) := by cd [cc]
  apply hc.transfer _ hj.ne' w.on.pos.ne'
  · filter_upwards [ca.continuousAt.eventually w.pull,
      ca.eventually_analyticAt, ca.continuousAt.eventually w.analytic.eventually_analyticAt]
      with z hp dc df
    rw [area, area, fderiv_fun_comp z df.differentiableAt dc.differentiableAt]
    exact (preserves_iff.mpr hp _ _).symm
  · rw [fderiv_fun_comp (f := fun z => c (z, 0)) _ w.analytic.differentiableAt ca.differentiableAt]
    exact (w.injective hj).comp hc.inj

end Wing

lemma bridge {u : Quad} {X Y : Quad → Quad}
    (fs : FrameSpec) (ha : a.Pos)
    (onX : a.frame.On ρ 0 j (X u)) (onY : a.frame.On ρ 0 j (Y u))
    (cx : ContinuousAt X u) (cy : ContinuousAt Y u) (ce : ContinuousAt fee u)
    (pos : 0 < (fee u).1)
    (hp : ∀ᶠ z in 𝓝 u, Hop a 0 (a.frame.slice .past ρ 0 (j, X z))
       (a.frame.slice .future ρ 0 (j, Y z)) (fee z)) :
    ∃ b, Bridge a ρ j (X u) b ∧
      (fun z => b (a, 0, j, X z)) =ᶠ[𝓝 u] Y := by
  have src := Wedge.sliceFamily fs ha .past onX
  have dst := Wedge.sliceFamily fs ha .future onY
  obtain ⟨b, e, b₀, e₀, cb, de, pass⟩ := src.exists_continuation dst hp.self_of_nhds
  refine ⟨b, ⟨cb.contDiffAt.analyticAt, e, de.contDiffAt.analyticAt, ?pos⟩, ?_⟩
  case pos =>
    rw [← e₀] at pos
    exact (de.continuousAt.fst.eventually (lt_mem_nhds pos)).and pass
  have tx : Tendsto (fun z => ((a, 0, j, X z) : Vars Quad)) (𝓝 u) (𝓝 (a, 0, j, X u)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds cx))
  have ty := cb.continuousAt.tendsto.comp tx
  rw [b₀] at ty
  have te := (de.continuousAt.tendsto.comp tx).sub ce
  rw [e₀, sub_self] at te
  exact (dst.slice.unique tendsto_const_nhds ty cy te (tx.eventually pass) hp).1

/-- The outgoing map applied to two seam points that differ by d:
nonsingular derivative of their difference at d=0. -/
lemma mismatch {f r s : Quad → Quad}
    (df : DifferentiableAt ℝ f (r 0)) (dr : DifferentiableAt ℝ r 0)
    (inj : Function.Injective (fderiv ℝ f (r 0)))
    (eq : s =ᶠ[𝓝 0] f ∘ r) :
    Function.Injective (fderiv ℝ (fun d => f (r d + d) - s d) 0) := by
  have hd : HasFDerivAt (fun d => f (r d + d) - f (r d)) (fderiv ℝ f (r 0)) 0 := by
    cd [df, dr]
    · vector
    · intro v; vector
  have hd' : HasFDerivAt (fun d => f (r d + d) - s d) (fderiv ℝ f (r 0)) 0 :=
    hd.congr_of_eventuallyEq (EventuallyEq.rfl.sub eq)
  rwa [hd'.fderiv]

lemma Fit.crosses {q : Model ℝ} {f : Quad → State ℝ}
    (h : Fit a q) (fs : FrameSpec) (arc : Arc q f c t) :
    Crosses a := by
  intro j hj ε he
  have g := fs.frame h.pos
  let c' : Pair × Quad → Quad := fun z => c z + z.2
  let u := c ((t, 0), 0)
  have u' : c' ((t, 0), 0) = u := add_zero _
  have cc' : AnalyticAt ℝ c' ((t, 0), 0) := by unfold c'; cd [arc.analytic]
  have src := wing h g hj .past arc.analytic arc.chart arc.incoming he
  have dst := wing h g hj .future cc' (u'.symm ▸ arc.chart) arc.outgoing he
  filter_upwards [src, dst] with ρ hw hw'
  obtain ⟨X, e, w⟩ := hw
  obtain ⟨Y, e', w'⟩ := hw'
  have onY := w'.on
  have aY := w'.analytic
  have ce := w'.cont
  have pos := w'.pos
  have hop := w'.pass
  rw [u'] at onY aY ce pos hop
  have hd : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3 := .inl rfl
  obtain ⟨b, br, eq⟩ := bridge fs h.pos w.on onY w.analytic.continuousAt aY.continuousAt
    (w.cont.neg.add ce) (add_pos w.pos pos)
    ((w.pass.and hop).mono fun _ hz => (hz.1.symm h.pos hd).trans hz.2 h.pos hd)
  refine ⟨t, X ∘ c, Y ∘ c', b, w.lands, w'.lands, br, ?_, ?_, w.crease hj arc.analytic arc.crease⟩
  · have tend : Tendsto (fun z => c (z, 0)) (𝓝 (t, 0)) (𝓝 u) :=
      arc.analytic.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [tend.eventually eq] with z hz
    change _ = Y (c (z, 0) + 0)
    rw [add_zero]; exact hz
  · have dr : DifferentiableAt ℝ (fun d => c ((t, 0), d)) 0 := by cd [arc.analytic]
    have inj := w'.injective hj
    rw [u'] at inj
    exact mismatch (r := fun d => c ((t, 0), d)) aY.differentiableAt dr inj
      (eq.comp_tendsto dr.continuousAt)

/-- The crease from the validator, on the late cuts. -/
public theorem crosses (v : ValSpec) {m : Wedge} (hm : m.Ordered) (fs : FrameSpec) :
    Crosses m := by
  have h := model_fit hm.pos
  obtain ⟨s⟩ := v _ ⟨(frac_pos hm.pos).le, frac_le hm.pos hm.ab⟩
    _ (Set.Ioc_subset_Icc_self (param_mem hm.pos hm.ab hm.bc))
  obtain ⟨_, _, _, arc⟩ := h.arc s
  exact h.crosses fs arc

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
