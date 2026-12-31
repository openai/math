module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Tin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Energy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Comparing the optical sleeve with the junction sleeve

The spectrum and sharp width accounting is in *solver*
coordinates. The actual normalization is set up in *glider*
coordinates. The two agree to very high price *before*
pitch rescaling, so we can carry the tests over.

We present the glider energy inputs and spectrum. Key calculation
through site translations: compose the inverse change of chart
**between** translation and inverse translation, to see a
high-price correction to identity, as well as the path analyticity.
It's easiest with site translators before scaling.
See ADS `dstations`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open T.Glide
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

structure Loom extends Room, Stage where
  spine : Spine K
  book : Book

namespace Loom

variable (s : Loom)

abbrev j : Ray.Junction := ⟨s.toStage, s.spine, s.ann, s.pJ, s.book⟩
abbrev scene := s.j.scene
abbrev belt (u : X4) := Price (s.ny (-s.v 230.35)) (u 2)

structure Square : Prop where
  proper : ∃ G, s.Proper s.toStage G
  hatch : s.Hatched s.toStage s.spine
  regular : s.spine.Regular s.seam
  interior : |s.pJ - s.spine.p₀| < s.spine.quiet / 2
  flown : s.spine.Flown s.seam
  frame : s.frame = s.spine.frame s.pJ s.α

abbrev naked (u : X4) : X4 := Ray.pen s.spine s.pJ s.α u

/-- Change from the naked sleeve (expressed with site d) to the solver sleeve. -/
def hem (d : K) (y : X4) : X4 :=
  dil s.α⁻¹ (s.site (-(s.α*d)) (s.fold (s.naked (s.site d y))))

/-! ### Moving small discs -/

section
omit [Request] [Design] [Forecast]
variable {A B : Type} [AddCommGroup A] [Prices A] [Arcs A]
  [AddCommGroup B] [Prices B] [Arcs B]

structure Move (p : ℝ) (x : A) (y : K → A) : Prop where
  arc : Arc y
  near : ∀ t ∈ delta, y t ∈ disc p x

structure Easy (w : ℝ) (f : A → B) (x : A) : Prop where
  hol : Hol f (disc w x)
  cheap : ∀ y ∈ disc w x, Price 0 (f y - f x)

variable {p q w : ℝ} {f : A → B} {x : A}

theorem easy {R S : Type} [Reps A R] [Reps B S] {U : Set A}
    (g : ShiftRate w U f) (h : x ∈ U) : Easy w f x :=
  ⟨g.hol x h, fun y hy => (g.diff x h y hy).price⟩

variable [ArcTheory] [Module K A] [Module K B] [Cart A] [Cart B]

theorem Easy.pass (g : Easy w f x) {y : A} (hy : High p (y - x))
    (d : w ≤ p) (e : q ≤ p - w) : High q (f y - f x) := by
  have h := (g.hol.sub (.const (f x))).high_sub_disc g.cheap
    (hy.mono d) (by simp) hy
  simp only [sub_sub_sub_cancel_right, zero_add] at h
  exact h.mono e

theorem Easy.move (g : Easy w f x) {y : K → A} (m : Move p x y)
    (d : w ≤ p) (e : q ≤ p - w) : Move q (f x) (fun t => f (y t)) :=
  ⟨g.hol m.arc (fun _ ht => disc_anti d (m.near _ ht)),
    fun t ht => g.pass (m.near t ht) d e⟩

end

section
omit [Request] [Design] [Forecast]

theorem dil_dil {a : K} (ha : a ≠ 0) (u : X4) : dil a (dil a⁻¹ u) = u := by
  ext i; fin_cases i <;> simp [dil,dilWeight,ha]

theorem dil_arc (a : K) {y} (hy : Arc y) : Arc (fun t => dil a (y t)) :=
  arc_pi_iff.mpr fun i => (Arc.const _).mul (hy.apply i)

theorem dil_pass {a : K} {x y : X4} {p q}
    (g : ∀ i, Price q (dilWeight a i))
    (h : High p (x - y)) : High (q + p) (dil a x - dil a y) := by
  apply high_pi_iff.mpr
  intro i
  rw [Pi.sub_apply,dil,dil,← mul_sub]
  exact (g i).mul_high (h.apply i)

end

theorem α_fee : ExactPrice (s.fy ((1-s.β)/2)) s.α := .mon _

theorem hem_site (d) (y : X4) :
    dil s.α (s.site d (s.hem d y)) = s.fold (s.naked (s.site d y)) := by
  rw [hem, ← Plane.site_dil, dil_dil s.α_fee.ne_zero,
    Plane.site_site, add_neg_cancel, Plane.site_zero]

theorem dil_move {u : X4} {y} (m : Move (s.ny 1) u y) :
    Move (s.ny 1) (dil s.α u) (fun t => dil s.α (y t)) := by
  refine ⟨dil_arc _ m.arc, fun t ht => ?_⟩
  have h := s.α_fee.price.mono (show 0 ≤ _ by eprice [s.weight_pos])
  have g : ∀ i, Price 0 (dilWeight s.α i) := by
    apply Plane.byFour
    · exact h
    · change Price 0 (s.α^2); simpa using h.pow 2
    · exact h
    · exact Price.one
  exact (dil_pass g (m.near t ht)).mono (zero_add _).ge

/-! ### Site motion before the scale change -/

section
omit [Request] [Design] [Forecast]

theorem site_easy [PlaneTheory] {p : Plane} {w} (v : p.Valid w)
    {a : K} (ha : Price 0 a) {x : X4} (hx : Price 0 (x 2)) :
    Easy w (p.site a) x := by
  refine ⟨(v.geometry.site_uniform _).hol _, fun y hy => ?_⟩
  have h := (mem_disc.mp hy).price.mono v.nonneg
  have yp : Price 0 (y 2) := by simpa using (h.apply 2).add hx
  have b := v.bounds
  have mul0 {r t : K} (hr : Price 0 r) (ht : Price 0 t) : Price 0 (r*t) := by
    simpa using hr.mul ht
  have hp : Price 0 (2*p.c) := mul0 (.ofNat _) b.c.price
  have hd : Price 0 (p.W (y 3) - p.W (x 3)) := by
    have g : Price 0 (2*p.c*y 3 - 2*p.c*x 3) := by
      rw [← mul_sub]
      exact mul0 hp (h.apply 3)
    exact ((b.W _).price.sub_trans g).sub_trans (b.W _).price.sub_symm
  have md {r t u : K} (hr : Price 0 r) (ht : Price 0 (t-u)) :
      Price 0 (r*t-r*u) := by rw [← mul_sub]; exact mul0 hr ht
  have ad {r t u z : K} (hr : Price 0 (r-t)) (ht : Price 0 (u-z)) :
      Price 0 (r+u-(t+z)) := by rw [add_sub_add_comm]; exact hr.add ht
  have sd {r t u z : K} (hr : Price 0 (r-t)) (ht : Price 0 (u-z)) :
      Price 0 (r-u-(t-z)) := by rw [sub_sub_sub_comm]; exact hr.sub ht
  have ξ (z) := (b.ξ.value z).price
  have d (z) := (b.ξ.dif z).price
  have aq : Price 0 (a^2/2) := by ezprice [ha]
  apply price_pi_iff.mpr
  apply Plane.byFour
  · exact ad (h.apply 0) (md ha hd)
  · exact sd (sd (h.apply 1) (md ha (ad ((mul0 (d _) yp).sub (mul0 (d _) hx)) (h.apply 0))))
      (md aq (ad ((mul0 (d _) (ξ _)).sub (mul0 (d _) (ξ _))) hd))
  · exact ad (h.apply 2) (md ha ((ξ _).sub (ξ _)))
  · exact h.apply 3

end

namespace Square

variable {s} (g : s.Square)
include g

theorem proper' : s.Proper s.toStage g.proper.choose := g.proper.choose_spec

theorem stage : s.toStage.Valid := g.proper'.valid

theorem plane : s.toPlane.Valid (s.fy s.geom) := g.stage.frame.plane

theorem ann : s.ann.Regular s.seam := g.proper'.regular

theorem pitch : s.spine.Quiet s.pJ :=
  lt_trans g.interior (half_lt_self g.regular.quiet.pos)

theorem near : s.spine.Near s.pJ := g.regular.quiet_near g.pitch

theorem drift : (s.spine.flight s.pJ).Valid s.seam := g.flown.flights g.near

theorem x_pos : 0 < s.xJ :=
  (half_pos (mon_pos _)).trans_le g.proper'.x_lo

theorem x_price : ExactPrice (s.fy s.w) s.xJ := by
  constructor
  · exact Price.of_le (by ezprice []) g.x_pos.le g.proper'.x_hi
  · intro h
    have k : Low (s.fy s.w) (mon (s.fy s.w) / 2) := by ezprice []
    have j := h.abs_lt k
    rw [abs_of_pos g.x_pos,abs_of_pos (half_pos (mon_pos _))] at j
    exact j.not_ge g.proper'.x_lo

theorem dirY : Price (-s.seam) (s.spine.dirY s.pJ) := by
  apply price_pi_iff.mpr
  apply Plane.byFour
  · exact g.drift.ct_price
  · exact g.drift.cz_price
  · exact Price.zero
  · exact Price.zero

theorem dirU : Price (-s.seam) (s.spine.dirU s.pJ) := by
  apply price_pi_iff.mpr
  apply Plane.byFour
  · exact Price.zero
  · exact g.drift.cu_price
  · exact Price.zero
  · exact Price.zero

theorem vector : Price (-s.seam) (s.spine.drift s.pJ) := by
  apply price_pi_iff.mpr
  apply Plane.byFour
  · exact g.drift.τ_price
  · exact g.drift.dz_price
  · exact Price.zero
  · exact Price.one.mono (neg_nonpos.mpr g.regular.width)

omit g in
theorem moving (y) :
    s.spine.moving s.pJ y =
      y 0 • s.spine.dirY s.pJ + y 1 • s.spine.dirU s.pJ +
        y 2 • (Pi.single 2 1 : X4) + y 3 • s.spine.drift s.pJ := by
  have e : y 2 • (Pi.single 2 1 : X4) = Pi.single 2 (y 2) := by
    ext i; by_cases h : i = 2 <;> simp [h]
  rw [e]; rfl

theorem easy_moving (x) :
    Easy s.seam (fun y => (s.pJ, s.spine.moving s.pJ y)) x where
  hol := by
    intro p hp _
    simp only [moving]
    exact (Arc.const _).pair (((((hp.apply 0).smul (.const _)).add
      ((hp.apply 1).smul (.const _))).add
      ((hp.apply 2).smul (.const _))).add ((hp.apply 3).smul (.const _)))
  cheap y hy := by
    rw [Prod.mk_sub_mk,price_prod_iff,sub_self]
    refine ⟨Price.zero, ?_⟩
    have a : Price (-s.seam) (Pi.single 2 1 : X4) := by
      apply price_pi_iff.mpr
      intro i
      rw [Pi.single_apply]; split
      · exact Price.one.mono (neg_nonpos.mpr g.regular.width)
      · exact Price.zero
    have h := (mem_disc.mp hy).price
    rw [moving, moving, add_sub_add_comm, add_sub_add_comm, add_sub_add_comm,
      ← sub_smul, ← sub_smul, ← sub_smul, ← sub_smul, ← add_neg_cancel s.seam]
    exact ((((h.apply 0).smul g.dirY).add ((h.apply 1).smul g.dirU)).add
      ((h.apply 2).smul a)).add ((h.apply 3).smul g.vector)

variable {u : X4} {y : X4} {d : K}

omit g in
theorem moving_two (x) : s.spine.moving s.pJ x 2 = x 2 := by
  simp [Spine.moving, Spine.dirY, Spine.dirU, Spine.drift]
  rfl

omit g in
theorem scale (h : s.belt u) :
    Price (s.fy 0.48) ((dil s.α u) 2) :=
  (s.α_fee.price.mul h).mono (by eprice [s.weight_pos])

omit g in
theorem sleeve (h : s.belt u) : dil s.α u ∈ s.Y :=
  (scale h).high (by eprice [s.weight_pos])

theorem domain (h : s.belt u) : (s.pJ, s.spine.moving s.pJ (dil s.α u)) ∈ s.spine.gdom := by
  refine ⟨g.near, ?_⟩
  dsimp only
  rw [moving_two]
  have k := g.regular.near
  have low : Low s.seam s.spine.near := by ezprice [k.inv,k.pos]
  exact ((scale h).high (by eprice [s.weight_pos]) |>.abs_lt low).trans_eq (abs_of_pos k.pos)

theorem b_band (h : s.belt u) : s.naked u ∈ s.spine.band := g.regular.into (g.domain h)

theorem n_price (h : s.belt u) : Price (s.fy 0.48) (s.naked u 2 - s.pJ) := by
  have n := g.regular.gauss_n (g.domain h)
  rw [moving_two] at n
  rw [← add_sub_cancel_right (s.naked u 2 - s.pJ) ((dil s.α u) 2)]
  refine Price.sub ((scale h).of_abs_le ?_) (scale h)
  rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
  exact n.trans (by linarith only [abs_nonneg ((dil s.α u) 2)])

theorem q_mem (h : s.belt u) : s.naked u ∈ s.toRoom.Q s.toStage :=
  (g.n_price h).high (by eprice [s.weight_pos])

theorem n_here (h : s.belt u) :
    |s.ann.x (s.naked u 2) - s.xJ| ≤ 0.01 * s.xJ := by
  have hi : High (s.fy s.w) (100 * (s.ann.x (s.naked u 2) - s.xJ)) := by
    rw [Room.xJ, Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]
    exact ((Price.ofNat _).mul (g.ann.a.val.mul (g.n_price h))).high (by eprice [s.weight_pos])
  have a := hi.abs_lt g.x_price.low
  rw [abs_mul, abs_of_pos g.x_pos, abs_of_pos (by norm_num : (0:K) < 100)] at a
  linarith only [a]

theorem lifts :
    LiftsOn s.naked {u | s.belt u} := by
  have h : LiftsOn (fun u => s.spine.moving s.pJ (dil s.α u)) {u | s.belt u} := ?_
  exact g.regular.gauss_reg.lifts.comp (.pair (.const _) h) (fun _ h => g.domain h)
  simp only [moving]
  have z : LiftsOn (dil s.α) {u | s.belt u} := .pi (fun i => (.mul (.const _) (.apply .id i)))
  exact (((((z.apply _).smul (.const _)).add ((z.apply _).smul (.const _))).add
    ((z.apply _).smul (.const _))).add ((z.apply _).smul (.const _)))

variable [PlaneTheory]

theorem shift (hu : Price 0 (u 2)) :
    s.belt (s.site d u) ↔ Price (s.ny (-s.v 230.35)) d := by
  have hu' := hu.mono (show s.ny (-s.v 230.35) ≤ _ by eprice [s.weight_pos])
  have ξ := (g.plane.bounds.ξ_unit (u 3)).exactPrice
  constructor
  · intro h
    have e : d = ((s.site d u) 2 - u 2) * (s.ξ (u 3))⁻¹ := by
      change d = (u 2 + d * s.ξ (u 3) - _) * _
      rw [add_sub_cancel_left,mul_inv_cancel_right₀ ξ.ne_zero]
    rw [e]
    exact ((Price.sub h hu').mul ξ.inv.price).mono (by simp)
  · intro h
    exact hu'.add ((h.mul ξ.price).mono (by simp))

variable [ArcTheory]

omit [PlaneTheory] in
/-- Back up onto the solver chart before rescaling. -/
theorem fold_near (h : s.belt u) :
    High (s.fy (0.74*s.cost)) (s.fold (s.naked u) - dil s.α u) := by
  have q := g.proper'.deploy_maps (sleeve h)
  have c := (g.hatch.deploy (sleeve h)).sub_symm.high
    (show s.fy (0.745*s.cost) < _ by eprice [s.weight_pos])
  have k : Easy _ s.fold (s.deploy (dil s.α u)) := easy g.proper'.fold_rate q
  have t := k.pass c (by eprice [s.weight_pos])
    (show s.fy (0.74*s.cost) ≤ _ by eprice [s.weight_pos])
  rwa [g.proper'.fold_deploy (sleeve h)] at t

omit g [PlaneTheory] [ArcTheory] in
theorem handle (hd : Price (s.ny (-s.v 230.35)) d) :
    Price 0 (s.α*d) :=
  (s.α_fee.price.mul hd).mono (by eprice [s.weight_pos])

/-- Undo the site translation in the same units. The chart error
stays high even through the subsequent rescaling. -/
theorem hem_near (hd : Price (s.ny (-s.v 230.35)) d) (h : s.belt (s.site d u)) :
    High (s.fy (0.7*s.cost)) (s.hem d u - u) := by
  have k := site_easy g.plane (handle hd).neg
    ((scale h).mono (by eprice [s.weight_pos]))
  have t := k.pass (g.fold_near h) (by eprice [s.weight_pos])
    (show s.fy (0.72*s.cost) ≤ _ by eprice [s.weight_pos])
  rw [← Plane.site_dil, Plane.site_site, neg_add_cancel, Plane.site_zero] at t
  have p : ∀ i, Price (s.fy (-2)) (dilWeight s.α⁻¹ i) := by
    have a := s.α_fee.inv.price
    have b := a.mono (show s.fy (-2) ≤ _ by eprice [s.weight_pos])
    apply Plane.byFour
    · exact b
    · exact (a.pow 2).mono (by norm_num; eprice [s.weight_pos])
    · exact b
    · exact Price.one.mono (by eprice [s.weight_pos])
  have e : dil s.α⁻¹ (dil s.α u) = u := by
    simpa using dil_dil (inv_ne_zero s.α_fee.ne_zero) u
  have z := dil_pass p t
  rw [e] at z
  exact z.mono (by eprice [s.weight_pos])

omit [PlaneTheory] [ArcTheory] in
theorem hem_hit (h : s.belt (s.site d u)) :
    rig s.toParams s.toRoom (s.site d (s.hem d u)) = s.ann.chart (s.naked (s.site d u)) := by
  rw [rig, hem_site, Room.φ, g.proper'.deploy_fold (g.q_mem h)]

section
variable (hu : Price 0 (u 2)) (h : s.belt (s.site d u))
  {z : K → X4} (hz : Move (s.ny 1) u z)
include hu h hz

omit [ArcTheory] in
theorem roam {t} (ht : t ∈ delta) : s.belt (s.site d (z t)) := by
  refine (g.shift ?_).mpr ((g.shift hu).mp h)
  rw [← sub_add_cancel (z t 2) (u 2)]
  exact Price.add (((mem_disc.mp (hz.near t ht)).price.apply 2).mono
    (by eprice [s.weight_pos])) hu

theorem naked_move :
    Move (s.ny 0.9) (s.naked (s.site d u)) (fun t => s.naked (s.site d (z t))) := by
  have hy : Price 0 (dil s.α u 2) :=
    (s.α_fee.price.mul hu).mono (by eprice [s.weight_pos])
  have t := (site_easy g.plane (handle ((g.shift hu).mp h)) hy).move (s.dil_move hz)
    (by eprice [s.weight_pos])
    (show s.ny 0.97 ≤ _ by eprice [s.weight_pos])
  simp only [Plane.site_dil] at t
  have m := (g.easy_moving _).move t (by eprice [s.weight_pos])
    (show s.ny 0.94 ≤ _ by eprice [s.weight_pos])
  exact (easy g.regular.gauss_reg (g.domain h)).move m
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos])

theorem hem_move : Move (s.ny 1) u (fun t => s.hem d (z t)) where
  arc := by
    have m := (easy g.proper'.fold_rate (g.q_mem h)).move (g.naked_move hu h hz)
      (by eprice [s.weight_pos]) (show s.ny 0.88 ≤ _ by eprice [s.weight_pos])
    exact dil_arc _ ((g.plane.geometry.site_uniform _).hol _ m.arc
      (fun _ k => disc_anti (by eprice [s.weight_pos]) (m.near _ k)))
  near t k := by
    have n := g.hem_near ((g.shift hu).mp h) (g.roam hu h hz k)
    exact (n.mono (by eprice [s.weight_pos])).sub_trans (hz.near t k)

/-- Transfer the sharp test. -/
theorem lens {ν f} (a : Tin s.j s.toRoom ν f) :
    Arc (fun t => f (0,s.ann.chart (s.naked (s.site d (z t))))) := by
  have m := g.hem_move hu h hz
  refine (a.lens d u ?_ hu m.arc (fun _ => m.near _)).congr ?_
  · exact ((g.shift hu).mp h).mono
      (show s.ny (-s.v 230.36) ≤ _ by eprice [s.weight_pos])
  · intro t ht
    exact congrArg (fun x => f (0,x)) (g.hem_hit (g.roam hu h hz ht))

end

/-- Stability of the pitch test, without assumptions on the pitch label
beyond success of the test itself. -/
theorem pitch_pass (h : s.belt u) (e : High (s.fy (0.7*s.cost)) (y-u))
    (a : K) (p : Price (s.ny (-0.5)) (u 2 - s.ξ (u 3) * a)) :
    Price 0 ((y 2 - s.ξ (y 3) * a) - (u 2 - s.ξ (u 3) * a)) := by
  have v := (g.plane.bounds.ξ_unit (u 3)).exactPrice
  have b : Price (s.ny (-s.v 230.35)) (s.ξ (u 3) * a) := by
    rw [← sub_sub_cancel (u 2) (s.ξ (u 3) * a)]
    exact Price.sub h (p.mono (by eprice [s.weight_pos]))
  have pa : Price (s.ny (-s.v 230.35)) a := by
    simpa [v.ne_zero] using v.inv.price.mul b
  have d := (g.plane.ξ_reg.hol (u 3)).high_sub_disc
    (fun _ _ => (g.plane.bounds.ξ.value _).price)
    ((e.apply 3).mono (by eprice [s.weight_pos])) (by simp) (e.apply 3)
  rw [sub_sub_sub_comm, ← sub_mul]
  exact ((e.apply 2).price.mono (by eprice [s.weight_pos])).sub
    ((d.price.mul pa).mono (by eprice [s.weight_pos]))

theorem allowed (h : s.belt u) (e : High (s.fy (0.7*s.cost)) (y-u))
    {ν} (a : s.j.Allowed u ν) : s.j.Allowed y ν := by
  obtain ⟨m,c,l,i,j,k,g₁,g₂,g₃,g₄⟩ := a
  refine ⟨m,c,l,i,j,k,g₁,g₂,g₃,fun n => ?_⟩
  obtain ⟨p,q⟩ := g₄ n
  have d := g.pitch_pass h e _ p
  have pass {x y : K} {t} (ht : t ≤ 0) (r : Price 0 (x-y)) (w : Price t y) : Price t x := by
    simpa using (r.mono ht).add w
  exact ⟨pass (show s.ny (-0.5) ≤ 0 by eprice [s.weight_pos]) d p,
    fun m => pass le_rfl d (q m)⟩

theorem spectrum {ν f} (a : Tin s.j s.toRoom ν f) (h : s.belt u)
    {k} (hk : CartInt k)
    (occurs : fourierCoeffZ (fun a => f (sky ν a,s.ann.chart (s.naked u))) k ≠ 0) :
    s.j.Allowed u (k.1 * ν, k.2) := by
  have z : s.belt (s.site 0 u) := by rwa [Plane.site_zero]
  have e := g.hem_near Price.zero z
  have hit := g.hem_hit z
  rw [Plane.site_zero,Plane.site_zero] at hit
  have b : s.belt (s.hem 0 u) := by
    unfold belt
    rw [← sub_add_cancel (s.hem 0 u 2) (u 2)]
    exact ((e.apply 2).price.mono (by eprice [s.weight_pos])).add h
  exact g.allowed b e.sub_symm (a.spectrum _ b k hk (by rwa [hit]))

end Square

/-! ## Cost of going through phase charts -/

section
variable [ArcTheory]

omit [Request] [Design] [Forecast]

omit [ArcTheory] in
theorem trans_price {w : ℝ} {A : KMat 4 4} (h : Price w A) :
    Price w Aᵀ :=
  price_matrix_iff.mpr fun i j => price_matrix_iff.mp h j i

theorem jac_gap {w p : ℝ} {x : X4} {f g : X4 → X4}
    (a : Hol f (disc w x)) (b : Hol g (disc w x))
    (k : ∀ y ∈ disc w x, Price p (f y - g y)) :
    Price (p-w) (T.Glide.jac f x - T.Glide.jac g x) := by
  refine price_matrix_iff.mpr (fun i j => ?_)
  rw [Matrix.sub_apply, T.Glide.jac, T.Glide.jac, Matrix.of_apply, Matrix.of_apply,
    ← HolAt.difZ_sub ⟨_,a.apply i⟩ ⟨_,b.apply i⟩]
  nth_rw 1 [← add_zero p]
  refine ((a.apply i).sub (b.apply i)).price_difZ_disc (fun y hy => (k y hy).apply i)
    (by simp) (price_pi_iff.mpr ?_)
  intro m
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem inv_price {w : ℝ} {b : Spine K} (g : b.Regular w) {x} (h : x ∈ b.band) :
    Price (-(5*w)) (T.Glide.jac b.chart x)⁻¹ := by
  let J := T.Glide.jac b.chart x
  let C := b.gCart (b.chart x)
  have tube : b.chart x ∈ b.tube := by
    show b.Wide _
    rwa [g.pitch_chart h]
  have nz : (b.g x).det ≠ 0 := by
    rw [Spine.g, T.Glide.pull, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    have l := g.len.pos.ne'
    have c := (g.cart_det tube).ne
    have j := g.chart_det h
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ l)))
      (mul_ne_zero (mul_ne_zero j c) j)
  have id : J⁻¹ = (b.g x)⁻¹ * ((b.len ^ 2)⁻¹ • (Jᵀ * C)) :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.mul_assoc, Matrix.smul_mul]
      exact Matrix.nonsing_inv_mul _ nz.isUnit)
  have jp : Price (-w) J := by
    have k := jac_gap (g.chart_reg.hol _ h) (.const (b.chart x))
      (fun y hy => (g.chart_reg.diff x h y hy).price)
    have z : T.Glide.jac (fun _ => b.chart x) x = 0 := by
      ext i j; exact difZ_const _ _ _
    rwa [z,zero_sub,sub_zero] at k
  have lip : Price (-(2*w)) (b.len ^ 2)⁻¹ := by
    rw [← inv_pow, ← mul_neg]
    simpa using g.len.inv.pow 2
  rw [id]
  exact ((g.g_inv_reg.val _ h x (by simp)).mul (lip.smul <|
    (trans_price jp).mul (g.cart_reg.val _ tube (b.chart x) (by simp)))).mono (by linarith)

end

abbrev cot (z : Ray.Point) := Plate.qchart s.ann.toSpine z

namespace Square

variable {s} (g : s.Square) {x : X4} (h : x ∈ s.toRoom.Q s.toStage)
include g h

theorem quiet : s.spine.Quiet (x 2) := by
  have k := g.regular.quiet
  have d : Low s.seam (s.spine.quiet/2) := by ezprice [k.inv,k.pos]
  have a : High s.seam (x 2 - s.pJ) := High.mono h (by eprice [s.weight_pos])
  apply lt_of_le_of_lt (abs_sub_le _ s.pJ _)
  linarith only [g.interior,(a.abs_lt d).trans_eq (abs_of_pos (half_pos k.pos))]

theorem wide : x ∈ s.spine.band :=
  g.regular.near_wide (g.regular.quiet_near (g.quiet h))

omit g in
theorem q_neighborhood : disc s.shirt x ⊆ s.toRoom.Q s.toStage :=
  fun _ m => ((mem_disc.mp m).apply 2).sub_trans h

variable [RoomTheory]

theorem near_ann : s.ann.Near (x 2) :=
  g.ann.quiet_near (g.proper'.kit.Q_quiet h)

theorem wide_ann : x ∈ s.ann.band := g.proper'.kit.Q_band h

omit h
variable [ArcTheory]

variable {z : Ray.Point}

theorem discrepancy (hz : z ∈ Plate.band) (hx : z.1 ∈ s.toRoom.Q s.toStage) :
    Price (s.fy (0.9*s.cost)) ((s.cot z).2 - (Ray.cart s.spine z).2) := by
  let a := T.Glide.jac s.ann.chart z.1
  let b := T.Glide.jac s.spine.chart z.1
  have ae : IsUnit a := (Matrix.isUnit_iff_isUnit_det _).mpr
    (g.ann.chart_det (g.wide_ann hx)).isUnit
  have be : IsUnit b := (Matrix.isUnit_iff_isUnit_det _).mpr
    (g.regular.chart_det (g.wide hx)).isUnit
  have d : Price (s.fy s.cost - s.shirt) (b-a) := by
    have le : s.seam ≤ s.shirt := by eprice [s.weight_pos]
    exact (jac_gap
      ((g.ann.chart_reg.hol _ (g.wide_ann hx)).mono (disc_anti le))
      ((g.regular.chart_reg.hol _ (g.wide hx)).mono (disc_anti le))
      (fun _ m => g.hatch.chart (q_neighborhood hx m))).sub_symm
  have di : Price (s.fy (0.9*s.cost)) (a⁻¹ - b⁻¹) := by
    rw [Matrix.inv_sub_inv (iff_of_true ae be)]
    exact (((inv_price g.ann.toRegular (g.wide_ann hx)).mul d).mul
      (inv_price g.regular (g.wide hx))).mono (by eprice [s.weight_pos])
  rw [cot,Plate.qchart,Ray.cart]
  dsimp only
  rw [← ksp_sub,← Matrix.sub_mulVec,← Matrix.transpose_sub]
  have p : Price 0 z.2 := (show ExactPrice 0 z.2 from hz).price
  exact ((trans_price di).mulVec (Price.zero.ktx p)).ksp.mono (by simp)

variable [Plate.GraftTheory]

omit [ArcTheory] [RoomTheory] in
theorem coordinates : Plate.Coordinates s.ann.toSpine s.seam :=
  Plate.coordinates g.ann.toRegular

omit [ArcTheory] in
theorem budget (hz : z ∈ Plate.band) (hx : z.1 ∈ s.toRoom.Q s.toStage) :
    ∃ p, -s.seam ≤ p ∧ p ≤ 0 ∧ ExactPrice p (s.cot z).2 := by
  have c := g.coordinates
  have k := (c.slit_iff (g.wide_ann hx)).mpr (Plate.band_subset_slit hz)
  obtain ⟨p,d⟩ := exists_exact (show (s.cot z).2 ≠ 0 from k)
  have b : ExactPrice 0 z.2 := hz
  have lo := c.price (g.near_ann hx) b.price
  rw [zero_sub] at lo
  exact ⟨p,lo.le d.low,(c.price_back (g.near_ann hx) d.price).le b.low,d⟩

theorem cot_move (hz : z ∈ Plate.band) (hx : z.1 ∈ s.toRoom.Q s.toStage)
    {f} (m : Move (s.ny 0.5) z f) :
    Move (s.ny 0.45) (s.cot z) (fun t => s.cot (f t)) := by
  have hol : Hol s.cot (disc s.shirt z) :=
    (g.coordinates.hol (g.near_ann hx)).mono (disc_anti (by eprice [s.weight_pos]))
  have mem (t) (ht : t ∈ delta) : f t ∈ disc s.shirt z :=
    disc_anti (by eprice [s.weight_pos]) (m.near t ht)
  refine ⟨hol m.arc (fun _ => mem _), fun t ht => ?_⟩
  have d := mem_disc.mp (m.near t ht)
  refine high_prod_iff.mpr ⟨?_,?_⟩
  · exact (easy g.ann.chart_reg (g.wide_ann hx)).pass d.fst
      (by eprice [s.weight_pos]) (by eprice [s.weight_pos])
  · have val (y) (hy : y ∈ disc s.shirt z) : Price (0-s.seam) (s.cot y).2 := by
      have h := mem_disc.mp hy
      refine g.coordinates.price (g.near_ann (q_neighborhood hx h.fst)) ?_
      exact (exact_disc (show ExactPrice 0 z.2 from hz)
        (h.snd.mono (by eprice [s.weight_pos]))).price
    exact (hol.snd.high_sub_disc val (mem t ht) (by simp) d).mono (by eprice [s.weight_pos])

end Square

/-! ## Presenting the station to the normalization -/

open D

/-- Range where we construct the energy. -/
abbrev canvas := slab s.toParams s.toRoom

/-- Inputs about the backdrop, only at the sharp scale actually
used. No very wide family of motion tests needed. -/
structure Light (back : Back) : Prop where
  still (x) : x ∈ s.canvas → ∀ g ∈ back, ∀ a p, ExactPrice 0 p → g a (x,p) = g 0 (x,p)
  glow {y : X4} : |s.ann.x (y 2) - s.xJ| ≤ 0.01 * s.xJ →
    ∀ (u p : K → X4), Arc u → Arc p →
    (∀ t ∈ delta, u t ∈ disc (s.ny 0.4) y) →
    (∀ t ∈ delta, ExactPrice 0 (p t)) →
    (∀ t ∈ delta, High (s.ny 0.4) (p t - p 0)) →
    ∀ g ∈ back, Arc (fun t => g 0 (s.ann.chart (u t), p t))

structure Focus (r : Purse) (back : Back) (w : Wind r.active) (H : Ham) : Prop
    extends s.Square, s.Light back where
  menu : s.m = r.y.page
  weight : s.weight = r.z.x
  ann : s.ann = r.h.ann
  cap : r.active.cap ≤ s.m.v 241.28
  fitting : Fitting s.j s.toRoom r.y.time.merged w
  flight : Flight r w .merged back H
  close (x) : x ∈ s.canvas →
    Price (s.fy (0.75*s.cost)) (bed r w 0 x - s.ann.gCart x)

/-- Drawn graph. -/
abbrev view (r : Purse) (H : Ham) (z : Ray.Point) : K :=
  Energy r H 0 (s.cot z)

/-! ### The sleeve contains the canvas -/

theorem slant (p q) :
    s.ann.x p - s.ann.x q = s.ann.a * (p-q) := by
  rw [Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]

theorem bottom_pos : 0 < 0.86 * s.front :=
  mul_pos (by norm_num) (mon_pos _)

abbrev topVal := s.fy (0.324*s.w)

namespace Square

variable {s} (g : s.Square)
include g

theorem lower : 10 * s.front < s.xJ := by
  have a : Price s.frontCost s.front := (ExactPrice.mon _).price
  have h := (((Price.ofNat 10).mul a).high
    (show s.fy s.w < _ by unfold Params.frontCost; eprice [s.weight_pos])).abs_lt g.x_price.low
  exact (le_abs_self _).trans_lt (h.trans_eq (abs_of_pos g.x_pos))

theorem upper : 10 * s.xJ < mon s.topVal := by
  have h := (((Price.ofNat 10).mul g.x_price.price).high
    (show s.topVal < _ by eprice [s.weight_pos])).abs_lt (ExactPrice.mon _).low
  exact (le_abs_self _).trans_lt (h.trans_eq (abs_of_pos (mon_pos _)))

theorem within {x : K} (h : |x - s.xJ| ≤ 0.01 * s.xJ) :
    0.86 * s.front ≤ x ∧ x ≤ mon s.topVal := by
  rw [abs_le] at h
  constructor <;> linarith only [h,g.lower,g.upper,g.x_pos]

theorem sleeve_depth {p} (k : Price s.topVal (s.ann.x p)) :
    High s.shirt (p - s.pJ) := by
  have h : Price s.topVal (s.ann.x p - s.ann.x s.pJ) :=
    k.sub (g.x_price.price.mono (by eprice [s.weight_pos]))
  have d := g.ann.a.inv.mul h
  rw [slant, inv_mul_cancel_left₀ g.ann.a.pos.ne'] at d
  exact d.high (by eprice [s.weight_pos])

omit g in
theorem depth {x} (h : x ∈ s.canvas) : Price s.topVal (s.ann.level x) :=
  (Price.mon _).of_le (s.bottom_pos.le.trans h.1) h.2

theorem x_canvas {x} (h : x ∈ s.canvas) : x ∈ s.toRoom.X s.toStage :=
  g.sleeve_depth (depth h)

theorem q_scene {z} (h : s.scene.On z) : z.1 ∈ s.toRoom.Q s.toStage := by
  obtain ⟨a,b⟩ := g.within h
  exact g.sleeve_depth ((Price.mon _).of_le (s.bottom_pos.le.trans a) b)

variable [RoomTheory]

theorem tube {x} (h : x ∈ s.canvas) : x ∈ s.ann.tube :=
  g.proper'.kit.X_tube (g.x_canvas h)

theorem cot_pitch {z} (h : s.scene.On z) :
    s.ann.pitch (s.cot z).1 = z.1 2 :=
  g.ann.pitch_chart (g.wide_ann (g.q_scene h))

theorem cot_canvas {z} (h : s.scene.On z) :
    (s.cot z).1 ∈ s.canvas := by
  apply g.within
  rwa [Ann.level,g.cot_pitch h]

theorem cot_slit [Plate.GraftTheory] {z} (h : s.scene.On z) (hz : z ∈ Plate.slit) :
    s.cot z ∈ Plate.slit :=
  (g.coordinates.slit_iff (g.wide_ann (g.q_scene h))).mpr hz

end Square

namespace Focus

variable {s} {r : Purse} {back : Back} {w : Wind r.active} {H : Ham}
  (f : s.Focus r back w H)

include f

theorem toll : Eye.toll r = s.seam := by
  rw [Eye.toll,← f.menu,← f.weight]

theorem span (q) : Eye.tab r q = s.fy (s.v q) := by
  rw [Eye.tab,← f.menu,← f.weight]

theorem width (q) : r.width q = s.fy (c q) := by
  rw [Purse.width, ← f.weight]

variable [RoomTheory] {z : Ray.Point} {x : X4}

theorem vest (h : x ∈ s.canvas) : Vest r w (Cadence.merged.project 0) x := by
  rw [Cadence.project_zero]
  constructor
  · rw [← f.ann]; exact f.tube h
  · rw [← f.ann, f.span]
    exact (f.close _ h).mono (by eprice [s.weight_pos])

variable [Silo.Warden.LowTheory]

theorem healthy (h : x ∈ s.canvas) : Healthy (s.ann.gCart x) := by
  rw [f.ann]
  exact f.flight.pilot_body (f.vest h)

theorem head (h : s.scene.On z) : Healthy (s.spine.gCart (s.spine.chart z.1)) := by
  have q := f.q_scene h
  have b := f.wide q
  exact (f.healthy (f.cot_canvas h)).transfer
    (f.regular.cart_symm (by show s.spine.Wide _; rwa [f.regular.pitch_chart b]))
    ((f.hatch.cart' q).sub_symm.high (by eprice [s.weight_pos]))

theorem station : s.scene.HealthyAt s.pJ := by
  intro q h
  apply f.head (z := (q,0))
  change |s.ann.x (q 2) - s.xJ| ≤ 0.01 * s.xJ
  rw [h, ← Room.xJ, sub_self, abs_zero]
  exact mul_nonneg (by norm_num) f.x_pos.le

section
variable [Plate.GraftTheory] [ArcTheory]

omit [Request] [Design] [Forecast] [RoomTheory] [Plate.GraftTheory] f in
theorem root_compare {g g'} (a : Healthy g) (a' : Healthy g')
    {p p' : KV 3} {e t} (e₀ : 0 ≤ e) (hp : ExactPrice t p)
    (k : High e (g' - g)) (d : High (e+t) (p' - p)) :
    High (e+t) (OpticK.root g' p' - OpticK.root g p) := by
  have v : ExactPrice 0 (mon (-t) • p) := by simpa using (ExactPrice.mon (-t)).smul hp
  have u : High e (mon (-t) • p' - mon (-t) • p) := by
    rw [← smul_sub]
    exact ((Price.mon _).smul_high d).mono (by linarith)
  have w := Flight.root_high a a' v e₀ k u
  rw [a.root_smul (mon_pos _).le,a'.root_smul (mon_pos _).le,← mul_sub] at w
  have v := (ExactPrice.mon (-t)).inv.price.mul_high w
  rwa [inv_mul_cancel_left₀ (mon_pos _).ne',neg_neg,add_comm] at v

/-- Through the error of the normalization. -/
theorem fee (h : s.scene.On z) (hz : z ∈ Plate.band) :
    Price s.scene.fund (s.view r H z - Ray.pil s.spine z) := by
  have q := f.q_scene h
  obtain ⟨p,lo,hi,k⟩ := f.budget hz q
  have c := f.cot_canvas h
  have cr : Price (s.fy (0.75*s.cost))
      (bed r w (Cadence.merged.project 0) (s.cot z).1 - r.h.ann.gCart (s.cot z).1) := by
    rw [← f.ann,Cadence.project_zero]
    exact f.close _ c
  have a := f.flight.price (f.vest c) k (by rw [f.span]; eprice [s.weight_pos]) cr
  rw [Emitter.pilot, beacon] at a
  dsimp only at a
  rw [← f.ann] at a
  have b := root_compare (f.healthy c) (f.head h)
    (show 0 ≤ s.fy (0.75*s.cost) by eprice [s.weight_pos]) k
    ((f.hatch.cart' q).sub_symm.high (by eprice [s.weight_pos]))
    ((f.discrepancy hz q).sub_symm.high (by eprice [hi,s.weight_pos]))
  exact (a.sub_trans b.price.sub_symm).mono
    (show s.fy (0.5*s.cost) ≤ _ by eprice [lo,s.weight_pos])

end

/-! ### Tape and spectrum -/

section
omit [RoomTheory] [Silo.Warden.LowTheory]

def ledger : Ledger := f.fitting.choose

theorem owns : f.ledger.Owns w still (s.m.v 241.29) := f.fitting.choose_spec.1

theorem tin {d} (k : d ≤ s.m.v 241.29) {a} (ha : f.ledger (tick d) a) :
    Tin s.j s.toRoom r.y.time.merged (a ()) :=
  f.fitting.choose_spec.2 _ (f.owns.raise k le_rfl ha)

theorem ceiling : r.active.cap ≤ s.m.v 241.29 := f.cap.trans (by eprice [])

theorem active : f.ledger.Owns w Cadence.merged.project r.active.cap :=
  f.owns.restrict f.ceiling

theorem rise : (beacon r).rises r.active.cap ≤ s.m.v 241.29 := calc
  _ ≤ r.active.cap * r.y.page.v 241.13 := rises_bound ..
  _ ≤ s.m.v 241.28 * s.m.v 241.13 := by rw [← f.menu]; exact Nat.mul_le_mul_right _ f.cap
  _ ≤ _ := by eprice []

end

variable [HullTheory]

theorem slice (hz : z ∈ Plate.slit) (h : z.1 ∈ s.canvas) :
    Slice f.ledger z.1 ((beacon r).rises r.active.cap)
      (fun a => KC.ofK (Energy r H a z)) := by
  refine (beacon r).slice f.owns f.rise (fun i => ?_)
  have hi := f.flight.query_exact (f.vest h) hz i
  exact (f.flight.tint _ f.active).slice f.active le_rfl hi
    (fun _ k _ => (f.still _ h _ k _ _ hi).trans (f.still _ h _ k _ _ hi).symm)

omit f [RoomTheory] [Silo.Warden.LowTheory] [Request] [Design] [Forecast] in
theorem absent [(unitZ : MeasureZ (K × K)).Finite]
    {b : Ledger} {X : X4} {d : ℕ} {g : Sky → KC}
    (hf : Slice b X d g) {ν : K} {k : K × K}
    (h : ∀ a, b (tick d) a → fourierCoeffZ (fun t => a () (sky ν t,X)) k = 0) :
    fourierCoeffZ (fun t => g (sky ν t)) k = 0 := by
  let T (g : Unit → Sky → KC) (_ : Unit) (_ : K) :=
    fourierCoeffZ (fun t => g () (sky ν t)) k
  have hn : Hull.IsNormal T := by
    unfold T
    simp_rw [fourierCoeffZ_apply, smul_eq_mul]
    refine Hull.normal_kernel unitZ (fun _ => ())
      (k:=fun _ _ t => waveZ (-k) t)
      (u:=fun _ _ t => sky ν t) (fun _ => ?_) (fun _ => ?_)
    · exact ((LiftsOn.const _).pairZ LiftsOn.id.snd).wave
    apply LiftsOn.pi
    intro i
    fin_cases i
    · exact LiftsOn.id.snd.fst.mul (.const _)
    · exact LiftsOn.id.snd.snd.mul (.const _)
    · exact LiftsOn.const _
  have he := Hull.mapElim hf Hull.stable_eq_zero hn (by
    rintro _ ⟨a,ha,rfl⟩ _
    funext _ _
    exact h a ha)
  exact congrFun (congrFun he ()) 0

theorem axial (hz : z ∈ Plate.slit) (h : z.1 ∈ s.canvas)
    (out : z.1 ∉ pocket s.toParams s.toRoom) :
    Plate.AxialAt (Energy r H 0) z := by
  intro θ
  have e : Energy r H ![0,θ,0] z = Energy r H 0 z :=
    KC.ofK_injective ((f.slice hz h).eq (fun _ ha => (f.tin f.rise ha).axis _ h out θ))
  have zero : still ![0,θ,0] = ![0,θ,0] := by
    funext i; fin_cases i <;> rfl
  have q := f.flight.turn (f.vest h) hz ![0,θ,0] 0
  rw [zero,add_zero,yaw,e] at q
  change _ = Energy r H 0 (Plate.shift 0 (Plate.rot θ _)) at q
  rw [shift_zero] at q
  exact q.symm

section

variable [Plate.GraftTheory] {h : Ray.Graph}
  (showing : ∀ z ∈ Plate.slit, s.scene.On z → h z = s.view r H z)
include showing

omit [HullTheory] in
theorem translated (hz : z ∈ Plate.slit) (k : s.scene.On z)
    (t θ : K) :
    h (slide t θ z.1, z.2) = Energy r H ![t,θ,0] (s.cot z) := by
  have hs : s.scene.On (slide t θ z.1,z.2) := by
    simpa only [Ray.Scene.On,slide,Pi.add_apply,Plane.getFour,add_zero]
  let r₁ := Plate.Graft.slide 1 θ z
  have hs₁ : s.scene.On r₁ := by simpa [r₁,Ray.Scene.On,Plate.Graft.slide]
  have eq : (slide t θ z.1, z.2) = Plate.shift t r₁ := by
    refine Prod.ext (funext ?_) rfl
    intro i
    fin_cases i <;> simp [slide,Plate.shift,r₁,Plate.Graft.slide]
  have q := f.flight.turn (f.vest (f.cot_canvas k)) (f.cot_slit k hz) ![t,θ,0] 0
  have gap : still ![t,θ,0] = ![t,θ,0] := by
    funext i; fin_cases i <;> rfl
  rw [gap,add_zero] at q
  rw [showing (slide t θ z.1,z.2) hz hs,q,eq,view,cot,f.coordinates.shift_eq (f.wide_ann (f.q_scene hs₁))]
  unfold r₁
  rw [f.coordinates.rot_eq (f.wide_ann (f.q_scene k))]
  rfl

theorem support (hz : z ∈ Plate.slit) (k : s.scene.On z) (hard : Ray.Hard h z) :
    Price (s.ny (-s.v 230.31)) ((z.1 2 - s.pJ) / s.α) := by
  rw [← f.cot_pitch k]
  change (s.cot z).1 ∈ pocket s.toParams s.toRoom
  by_contra g
  obtain ⟨θ,e⟩ := hard
  apply e
  rw [f.translated showing hz k,showing _ hz k]
  exact KC.ofK_injective ((f.slice (f.cot_slit k hz) (f.cot_canvas k)).eq
    (fun _ ha => (f.tin f.rise ha).axis _ (f.cot_canvas k) g θ))

theorem spectrum [ArcTheory] [PlaneTheory] [(unitZ : MeasureZ (K × K)).Finite]
    {t : Ray.Tempo} (freq : t.freq = r.y.time.merged)
    {y} (hy : y ∈ s.j.region)
    (ν) (occurs : t.Active h (s.j.probe y) ν) :
    s.j.Allowed y.1 ν := by
  obtain ⟨k,hk,rfl,g⟩ := occurs
  have scene : s.scene.On (s.j.probe y) := f.n_here hy.1
  have slit : s.j.probe y ∈ Plate.slit := hy.2.ne_zero
  simp_rw [f.translated showing slit scene, freq] at g
  rw [Ray.Tempo.freqOf,freq]
  by_contra d
  apply g
  refine absent (ν := r.y.time.merged)
    (f.slice (f.cot_slit scene slit) (f.cot_canvas scene)) ?_
  intro _ a
  by_contra n
  exact d (f.toSquare.spectrum (f.tin f.rise a) hy.1 hk n)

end

/-! ### The sharp width -/

variable [Plate.GraftTheory] [ArcTheory] [ElemTheory]

section

variable {u : K → Ray.Point}
  (hz : z ∈ Plate.band) (k : s.scene.On z)
  (m : Move (s.ny 0.5) z u)
  (n : ∀ t ∈ delta, s.scene.On (u t))
include hz k m n

theorem sharp
    (tin : ∀ g, Tin s.j s.toRoom r.y.time.merged g →
      Arc (fun t => g (0,(s.cot (u t)).1))) :
    Arc (fun t => s.view r H (u t)) := by
  have q := f.q_scene k
  have c := f.cot_move hz q m
  have d t ht := (mem_disc.mp (c.near t ht)).sub_trans
    (mem_disc.mp (c.near 0 High.zero)).sub_symm
  obtain ⟨p,lo,hi,g⟩ := f.budget hz q
  have v t ht := f.vest (f.cot_canvas (n t ht))
  have path : Flight.Path r w .merged p (fun t => s.cot (u t)) := {
    arc := c.arc
    reach := fun t ht => (d t ht).fst.mono (by rw [f.toll]; eprice [s.weight_pos])
    vest := fun t ht => ⟨0,v t ht⟩
    price := fun t ht => exact_disc g
      ((mem_disc.mp (c.near t ht)).snd.mono (by eprice [s.weight_pos,hi])) }
  refine f.flight.arc path (.const _) f.active ?_
    (fun _ ha => tin _ (f.tin f.ceiling ha))
  intro a ha i
  rw [Cadence.project_zero]
  refine f.glow (y := z.1) k _ _ m.arc.fst (f.flight.query_arc path i)
    (fun t ht => (mem_disc.mp (m.near t ht)).fst.mono (by eprice [s.weight_pos]))
    (fun t ht => f.flight.query_exact (v t ht) (path.price t ht).ne_zero i)
    (fun t ht => f.flight.query_high path ht (by eprice [s.weight_pos])
      ((d t ht).fst.mono (by rw [f.toll]; eprice [s.weight_pos]))
      ((d t ht).snd.mono (by eprice [s.weight_pos,hi])) i)
    _ ha

end

variable {h : Ray.Graph}
variable (showing : ∀ z ∈ Plate.slit, s.scene.On z → h z = s.view r H z)
include showing

theorem hol [PlaneTheory] {d u n}
    (k : (s.site d u, n) ∈ s.j.region) (hu : Price 0 (u 2)) :
    Hol (fun x => h (s.j.probe (s.site d x.1,x.2)))
      (disc (s.ny 1) u ×ˢ disc (s.ny 0.5) n) := by
  intro y hy near
  have m : Move (s.ny 1) u (fun t => (y t).1) := ⟨hy.fst,fun _ ht => (near ht).1⟩
  have a := f.naked_move hu k.1 m
  let z := s.j.probe (s.site d u, n)
  let v t := s.j.probe (s.site d (y t).1, (y t).2)
  have mv : Move (s.ny 0.5) z v :=
    ⟨a.arc.pair hy.snd, fun t ht => high_prod_iff.mpr
      ⟨(mem_disc.mp (a.near t ht)).mono (by eprice [s.weight_pos]), (near ht).2⟩⟩
  have vn : ∀ t ∈ delta, s.scene.On (v t) :=
    fun _ ht => f.n_here (f.roam hu k.1 m ht)
  refine (f.sharp (z := z) k.2 (f.n_here k.1) mv vn (fun _ => f.lens hu k.1 m)).congr ?_
  intro t ht
  refine (showing _ ?_ (vn t ht)).symm
  exact (exact_disc (show ExactPrice 0 z.2 from k.2)
    ((mem_disc.mp (mv.near t ht)).snd.mono (by eprice [s.weight_pos]))).ne_zero

omit [HullTheory] [ArcTheory] [ElemTheory] in
theorem lifts : LiftsOn (fun x => h (s.j.probe x)) s.j.region := by
  have m : LiftsOn s.j.probe s.j.region :=
    (f.toSquare.lifts.comp LiftsOn.id.fst (fun _ k => k.1)).pair LiftsOn.id.snd
  have n := f.coordinates.lifts.comp m (fun _ k => f.near_ann (f.q_mem k.1))
  refine (f.flight.lifts_energy.comp ((LiftsOn.const 0).pair n) ?_).congr ?_
  · intro y hy
    have a : s.scene.On (s.j.probe y) := f.n_here hy.1
    exact ⟨f.vest (f.cot_canvas a),f.cot_slit a hy.2.ne_zero⟩
  · exact fun y hy => (showing (s.j.probe y) hy.2.ne_zero (f.n_here hy.1)).symm

theorem input [PlaneTheory] [(unitZ : MeasureZ (K × K)).Finite]
    {t : Ray.Tempo} (v : t.Valid s.toParams) (freq : t.freq = r.y.time.merged)
    (conic : Plate.Conic h) (periodic : t.Periodic h) : s.j.Input t h where
  valid := v
  conic := conic
  periodic := periodic
  support _ k hz := f.support showing hz k
  paid x hx := by
    have k : s.scene.On (s.j.probe x) := f.n_here hx.1
    rw [showing (s.j.probe x) hx.2.ne_zero k]
    exact f.fee k hx.2
  lifts := f.lifts showing
  hol _ _ _ := f.hol showing
  spectrum _ hx := f.spectrum showing freq hx

end Focus
end Loom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye
