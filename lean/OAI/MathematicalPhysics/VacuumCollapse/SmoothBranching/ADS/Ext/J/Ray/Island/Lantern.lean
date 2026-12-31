module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island.Catalog

/-!
# Reconstructing the resonant Hamiltonian

Work in oscillator variables. Recover from filtered data a Hamiltonian
(`lantern`) and a marker correction `tag` to axial momentum such that axial
momentum plus correction is **exactly** conserved. The marker reconstruction
is by the exit integral as in ADS; it uses the same directions as the
projection of the Hamiltonian. We apply both procedures anew in the reader's
zoom. Thus only filtered *ingredients* have to survive zoom changes. At
birth zoom `lantern` is exactly the input station Hamiltonian in K (near
normalized points of its working region).

We also estimate analytic width and give real rendering operations.

For navigating station islands (incl. manuscript locators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Rotor Marker Station

variable [Zoom]

/-! ## Definition -/

/-- The normalized action point. -/
def landmark (z : Orbit) := shape (Shell.spat (action z))

/-- Normalize momentum to unit axial. -/
def axialize (z : Orbit) := OpticK.scale (ax z)⁻¹ z

def roll (z : Orbit) (θ : Triple K) := spatial ((2*K.pi) • θ) z

namespace Catalog

variable (c : Catalog K)

/-- The ingredient (before resonance projection): normalized Hamiltonian along the torus. -/
def signal (z : Orbit) (θ : Triple K) :=
  c.Rosc (roll (axialize z) θ)

/-- The averaging kernel at one phase. -/
def shade (z : Orbit) (θ : Triple K) :=
  ax z * Harmonic.blend c.code c.η (landmark z) (c.signal z) θ

def lantern (z : Orbit) := integralZ unitZ (c.shade z)

def tag (z : Orbit) := ax z * charge c.code c.η (landmark z)

end Catalog
/-! ## Homogeneity and periodicity -/

variable {z : Orbit}

theorem landmark_eq (z : Orbit) : landmark z = address (action z) := by
  change (action z 1)⁻¹ • _ = (_ / _, _ / _)
  rw [div_eq_inv_mul, div_eq_inv_mul]
  rfl

theorem ax_axialize (hz : ax z ≠ 0) : ax (axialize z) = 1 :=
  inv_mul_cancel₀ hz

theorem landmark_scale {a : K} (ha : a ≠ 0) (z : Orbit) :
    landmark (OpticK.scale a z) = landmark z := by
  rw [landmark_eq, action_scale ha, landmark_eq]
  simp only [address, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha]

theorem axialize_scale {a : K} (ha : a ≠ 0) (z : Orbit) :
    axialize (OpticK.scale a z) = axialize z := by
  refine Prod.ext rfl ?_
  change (a * ax z)⁻¹ • a • z.2 = (ax z)⁻¹ • z.2
  rw [← mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]

def translate (v : Rotor.Actions) (z : Orbit) := (z.1+v, z.2)

theorem landmark_translate {v} (h : v 2 = 0) (z : Orbit) :
    landmark (translate v z) = landmark z := by
  simp [landmark, action, osc, xx, yy, ax, translate, h]

theorem roll_translate {v} (h : v 2 = 0) (z : Orbit) (θ) :
    roll (translate v z) θ = translate v (roll z θ) := by
  simp only [roll, spatial, act, spin, rotx, roty, xx, yy, ax, translate, Pi.add_apply, h, add_zero]
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> simp [h] <;> abel
namespace Catalog

variable {c : Catalog K} {p : Plate.Frame K}

theorem lantern_scale [IntegrationTheory] {a : K} (ha : a ≠ 0) (z : Orbit) :
    c.lantern (OpticK.scale a z) = a * c.lantern z := by
  have e : c.signal (OpticK.scale a z) = c.signal z := by
    unfold signal; rw [axialize_scale ha]
  unfold lantern shade
  rw [landmark_scale ha, e, integralZ_const_mul, integralZ_const_mul, ← mul_assoc]
  rfl

theorem tag_scale {a : K} (ha : a ≠ 0) (z : Orbit) :
    c.tag (OpticK.scale a z) = a * c.tag z := by
  rw [tag, tag, landmark_scale ha, ← mul_assoc]; rfl

theorem Deck.lantern (g : Deck p c) {v} (hv : (tempo p).Deck v) (z) :
    c.lantern (translate v z) = c.lantern z := by
  have e : c.signal (translate v z) = c.signal z := by
    funext θ
    change c.Rosc (roll (translate v (axialize z)) θ) = _
    rw [roll_translate hv.pitch]
    exact g.Rosc_per _ _ _ hv
  unfold Catalog.lantern shade
  rw [landmark_translate hv.pitch, e]; rfl

theorem tag_translate {v} (hv : v 2 = 0) (z) :
    c.tag (translate v z) = c.tag z := by
  rw [tag, tag, landmark_translate hv]; rfl

end Catalog

/-! ## Drawing the fields

Draw at the level of the kernel inside the torus integral, allowing rendering
of derivatives by moving them inside as well. -/

namespace Raw
def axialize (z : Phase ℝ) := (z.1, (z.2 1)⁻¹ • z.2)

def landmark (z : Phase ℝ) :=
  let a := z.2 1
  a⁻¹ • (z.2 3, a * (z.1 2 ^ 2 + (z.2 2 / a)^2) / 2)

def roll (z : Phase ℝ) (θ : Triple ℝ) : Phase ℝ :=
  let a := z.2 1
  let x := z.1 2
  let y := z.2 2 / a
  let t := (2*Real.pi) • θ
  let c := Real.cos (t 2)
  let s := Real.sin (t 2)
  let rx := c*x + s*y
  let ry := c*y - s*x
  (![z.1 0 + 0, z.1 1 + t 0 + (x*y-rx*ry)/2, rx, z.1 3 + t 1],
   ![z.2 0, a, a*ry, z.2 3])

variable (r : Catalog ℝ)

def signal (z : Phase ℝ) (θ) := r.Rosc (roll (axialize z) θ)

def shade (z : Phase ℝ) (θ) :=
  z.2 1 * Harmonic.blend r.code r.η (landmark z) (signal r z) θ

def tag (z : Phase ℝ) := z.2 1 * rawCharge r.code r.η (landmark z)

end Raw

theorem draw_axialize (hz : ax z ≠ 0) : DrawsAt axialize Raw.axialize z := by
  have h := DrawsAt.id (a:=z)
  exact h.fst.pair (((h.snd.apply 1).inv hz).smul h.snd)

theorem draw_landmark (hz : ax z ≠ 0) : DrawsAt landmark Raw.landmark z := by
  have h := DrawsAt.id (a:=z)
  have a := h.snd.apply 1
  have y := (h.snd.apply 2).div a hz
  exact (a.inv hz).smul ((h.snd.apply 3).pair
    ((a.mul (((h.fst.apply 2).pow 2).add (y.pow 2))).div (.const (.ofNat 2)) two_ne_zero))

theorem draw_roll (x : Orbit × Triple K) (hz : ax x.1 ≠ 0) :
    DrawsAt (fun x => roll x.1 x.2) (fun x => Raw.roll x.1 x.2) x := by
  have h := DrawsAt.id (a:=x)
  have q := h.fst.fst
  have p := h.fst.snd
  have t := (DrawsAt.const Cell.tau).smul h.snd
  have a := p.apply 1
  have X := q.apply 2
  have y := (p.apply 2).div a hz
  have c := (t.apply 2).cos
  have s := (t.apply 2).sin
  have rx := (c.mul X).add (s.mul y)
  have ry := (c.mul y).sub (s.mul X)
  have f := ((X.mul y).sub (rx.mul ry)).div (.const (.ofNat 2)) two_ne_zero
  refine .pair (.pi fun i => ?_) (.pi fun i => ?_)
  · fin_cases i
    · exact (q.apply 0).add .zero
    · exact ((q.apply 1).add (t.apply 0)).add f
    · exact rx
    · exact (q.apply 3).add (t.apply 1)
  · fin_cases i
    · exact p.apply 0
    · exact a
    · exact a.mul ry
    · exact p.apply 3
open Ultra
variable {c : Catalog K} {p : Plate.Frame K} {r : Hy (Catalog ℝ)} {d : ℝ}

namespace Catalog.Basic
variable (h : Basic d c r)
include h

theorem draw_signal (x : Orbit × Triple K) (hz : ax x.1 ≠ 0) :
    DrawsAt (fun x => c.signal x.1 x.2) (fun x => Raw.signal r x.1 x.2) x := by
  have i := DrawsAt.id (a:=x)
  have z := ((draw_axialize hz).comp i.fst).pair i.snd
  have y := (draw_roll _ ?_).comp z
  · exact (h.Rosc.draws _).comp y
  · exact (ax_axialize hz).trans_ne one_ne_zero

attribute [local irreducible] DrawsAt
theorem draw_shade (x : Orbit × Triple K) (hz : ax x.1 ≠ 0) :
    DrawsAt (fun x => c.shade x.1 x.2) (fun x => Raw.shade r x.1 x.2) x := by
  have i := DrawsAt.id (a:=x)
  have a := (draw_landmark hz).comp i.fst
  have w := (h.marker.drawWeight h.readsη _).comp a
  have m := (h.marker.drawMode _).comp a
  have t := i.fst.pair (Harmonic.drawTilt.comp (m.pair i.snd))
  have j := (h.draw_signal _ (by exact hz)).comp t
  have k := h.draw_signal x hz
  unfold shade Raw.shade Harmonic.blend
  exact (i.fst.snd.apply 1).mul (k.add (w.mul (j.sub k)))

theorem reads_tag [RenderIntegrationTheory] (hz : ax z ≠ 0) {y : Hy (Phase ℝ)}
    (hy : Reads z y) : Reads (c.tag z) (Raw.tag r y) :=
  (hy.snd.apply 1).mul (h.marker.readsCharge ((draw_landmark hz).reads hy) h.readsη)

theorem lifts_signal (hz : ax z ≠ 0) : Lifts (c.signal z) :=
  ⟨Raw.signal r (rep z), fun θ _ _ hy => (h.draw_signal (z, θ) hz).reads ((Reads.rep z).pair hy)⟩

theorem lifts_shade (hz : ax z ≠ 0) : Lifts (c.shade z) :=
  ⟨Raw.shade r (rep z), fun θ _ _ hy => (h.draw_shade (z, θ) hz).reads ((Reads.rep z).pair hy)⟩

end Catalog.Basic

/-! ## Analytic width

Our phase-space wave helper has no cost restriction on the free positions
themselves (time, axial coordinate, circuit coordinate), only their
variation. -/

structure Tide (W b : ℝ) (z : K → Orbit) : Prop where
  q : Flutter (W-b) (fun t => (z t).1)
  x : Wave W b (fun t => xx (z t))
  P : Wave W b (fun t => (z t).2)
  low : Low b (ax (z 0))

variable {W a b : ℝ}

namespace Tide
variable {z : K → Orbit}

theorem flutter (h : Tide W b z) : Flutter (W-b) z :=
  h.q.pair h.P.toFlutter

theorem mono (h : Tide W a z) (l : a ≤ b) : Tide W b z :=
  ⟨h.q.mono (sub_le_sub_left l _), h.x.mono l, h.P.mono l, h.low.mono l⟩

theorem axial (h : Tide W b z) : Wave W b (fun t => ax (z t)) :=
  h.P.apply 1

variable [ArcTheory]

theorem inv (h : Tide W b z) (hb : 0 ≤ b) (hw : 2*b ≤ W) :
    Wave W (3*b) (fun t => (ax (z t))⁻¹) :=
  h.axial.toFlutter.inv h.low (by linarith only [hw]) (by linarith only [hb]) (by linarith only)

theorem ne (h : Tide W b z) (hw : 2*b ≤ W) {t} (ht : t ∈ delta) : ax (z t) ≠ 0 :=
  (h.axial.low h.low (by linarith only [hw]) ht).ne_zero

private theorem y (h : Tide W b z) (hb : 0 ≤ b) (hw : 2*b ≤ W) :
    Wave W (4*b) (fun t => yy (z t)) := by
  simp only [yy, div_eq_mul_inv]
  exact ((h.P.apply 2).mul (h.inv hb hw)).mono (by linarith only)

omit [ArcTheory] in
private theorem half {f : K → K} (h : Wave W a f) : Wave W a (fun t => f t / 2) := by
  have p : Price 0 (2⁻¹ : K) := Price.one.of_le (by norm_num) (by norm_num)
  simp only [div_eq_inv_mul]
  exact h.cmul p

theorem landmark (h : Tide W b z) (hb : 0 ≤ b) (hw : 2*b ≤ W) :
    Wave W (12*b) (fun t => landmark (z t)) := by
  have x := h.x.mono (show b ≤ 4*b by linarith only [hb])
  have o := half (h.axial.mul (x.sq.add (h.y hb hw).sq))
  have g := ((h.P.apply 3).mono (by linarith only [hb])).pair o
  exact ((h.inv hb hw).smul g).mono (by linarith only)

theorem axialize (h : Tide W b z) (hb : 0 ≤ b) (hw : 2*b ≤ W) :
    Tide W (4*b) (fun t => axialize (z t)) := by
  refine ⟨h.q.mono (by linarith only [hb]), h.x.mono (by linarith only [hb]),
    ((h.inv hb hw).smul h.P).mono (by linarith only), ?_⟩
  rw [ax_axialize h.low.ne_zero]
  exact ExactPrice.one.low.mono (by positivity)

variable [ElemTheory]

theorem roll (h : Tide W b z) (hb : 0 ≤ b) (hw : 2*b ≤ W) {θ : K → Triple K}
    (ht : Wave W b θ) : Flutter (W-10*b) (fun t => roll (z t) (θ t)) := by
  have p : Price 0 (2*K.pi) := by
    simpa only [zero_add] using! (Price.ofNat 2).mul (Price.real Real.pi)
  have u := ((Wave.c p).smul ht).mono (zero_add _).le
  have l : b ≤ W := by linarith only [hb, hw]
  have c := (u.apply 2).cos hb l
  have s := (u.apply 2).sin hb l
  have x := h.x.mono (show b ≤ 4*b by linarith only [hb])
  have y := h.y hb hw
  have rx := (c.mul x).add (s.mul y)
  have ry := (c.mul y).sub (s.mul x)
  have f := half (((x.mul y).mono (by linarith only [hb])).sub (rx.mul ry))
  have m : W-10*b ≤ W-b := by linarith only [hb]
  refine .pair (.pi fun i => ?_) (.pi fun i => ?_)
  · fin_cases i
    · exact ((h.q.apply 0).add (.const 0)).mono m
    · exact (((h.q.apply 1).add (u.apply 0).toFlutter).mono m).add
        (f.toFlutter.mono (by linarith only))
    · exact rx.toFlutter.mono (by linarith only [hb])
    · exact ((h.q.apply 3).add (u.apply 1).toFlutter).mono m
  · have P := h.P.toFlutter.mono m
    fin_cases i
    · exact P.apply 0
    · exact P.apply 1
    · exact (h.axial.mul ry).toFlutter.mono (by linarith only [hb])
    · exact P.apply 3

end Tide

namespace Catalog.Basic

variable (h : Basic d c r) [ArcTheory] [ElemTheory]
  {z : K → Orbit} (hz : Tide W b z) (hb : d ≤ b) (hw : 500*b ≤ W)
include h hz hb hw

private theorem wave_signal {θ : K → Triple K} (ht : Wave W (36*b) θ) :
    Wave W (362*b) (fun t => c.signal (z t) (θ t)) := by
  have n := h.nonneg.trans hb
  have i := hz.axialize n (by linarith only [n, hw])
  have f := (i.mono (by linarith only [n])).roll (by positivity) (by linarith only [hw, n]) ht
  exact h.Rosc.val f (by linarith only [hw, n, hb]) (by linarith only [hb, n])
    (by linarith only [hb])

theorem wave_shade (θ) (ht : θ ∈ unitZ.set) :
    Wave W (640*b) (fun t => c.shade (z t) θ) := by
  have n := h.nonneg.trans hb
  have a := (hz.landmark n (by linarith only [hw, n])).toFlutter
  have l : d ≤ 12*b := by linarith only [hb, n]
  have m : 12*(12*b) ≤ W := by linarith only [hw, n]
  have i := h.marker.waveMode a l m
  have w := h.marker.waveWeight a l m
  have t : Wave W 0 (fun _ => θ) := by
    refine .c (fun j => ?_)
    have e := mem_unitZ_set_pi.mp ht j
    rw [unitZ_set_k] at e
    exact Price.one.of_le e.1 e.2
  have j := h.wave_signal hz hb hw (t.mono (by positivity))
  have k := h.wave_signal hz hb hw ((Harmonic.waveTilt i t).mono (by linarith only))
  exact (hz.axial.mul ((j.mono (by linarith only [n])).add (w.mul (k.sub j)))).mono
    (by linarith only [n])

variable [GenericTheory] [IntegrationTheory]

theorem wave_tag : Wave W (169*b) (fun t => c.tag (z t)) := by
  have n := h.nonneg.trans hb
  have a := (hz.landmark n (by linarith only [hw, n])).toFlutter
  have w := h.marker.waveCharge a (by linarith only [hb, n]) (by linarith only [hw, n])
  exact (hz.axial.mul w).mono (by linarith only)

theorem wave_lantern : Wave W (640*b) (fun t => c.lantern (z t)) := by
  have n := h.nonneg.trans hb
  refine .integral (h.wave_shade hz hb hw) (fun t ht => ?_) (by rw [unitZ_mass]; exact .one)
  exact (h.lifts_shade (hz.ne (by linarith only [n, hw]) ht)).mono (Set.subset_univ _)
end Catalog.Basic

structure Calm (b : ℝ) (z : Orbit) : Prop where
  x : Price (-b) (xx z)
  P : Price (-b) z.2
  low : Low b (ax z)

theorem calm_exists (hz : ax z ≠ 0) (d : ℝ) : ∃ b, d ≤ b ∧ Calm b z := by
  obtain ⟨p, hp⟩ := exists_price z
  obtain ⟨q, hq⟩ := exists_exact hz
  have l : -max d (max q (-p)) ≤ p := by rw [neg_le]; simp
  exact ⟨_, le_max_left d _, (hp.fst.apply 2).mono l, hp.snd.mono l, hq.low.mono (by simp)⟩

namespace Calm

theorem move {y : Orbit} (h : Calm b z) (hb : 0 ≤ b) (hy : y ∈ disc b z) : Calm b y := by
  have k := mem_disc.mp hy
  have p := k.price.mono (neg_le_self_iff.mpr hb)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Prod.fst_sub, Pi.sub_apply, xx, sub_add_cancel] using (p.fst.apply 2).add h.x
  · simpa only [Prod.snd_sub, sub_add_cancel] using p.snd.add h.P
  · have e := h.low.sub (k.snd.apply 1).sub_symm
    simpa only [ax, sub_sub_cancel] using e

theorem const (h : Calm b z) : Tide W b (fun _ => z) :=
  ⟨.const _, .const h.x, .const h.P, h.low⟩

theorem tide {g : K → Orbit} (h : Calm b (g 0))
    (k : Flutter (W-b) g) (hw : 0 ≤ W) : Tide W b g :=
  ⟨k.fst, (k.fst.apply 2).wave h.x le_rfl (by linarith only [hw]),
    k.snd.wave h.P le_rfl (by linarith only [hw]), h.low⟩

theorem disc {g : K → Orbit} (h : Calm b z) (hb : 0 ≤ b) (hw : 2*b ≤ W)
    (k : Arc g) (m : Set.MapsTo g delta (disc (W-b) z)) : Tide W b g :=
  (h.move hb ((mem_disc.mp (m zero_mem_delta)).mono (by linarith only [hw]))).tide
    (.of_disc k m) (by linarith only [hw, hb])

end Calm

theorem Catalog.Basic.hol_lantern [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    (h : Catalog.Basic d c r) (hz : ax z ≠ 0) : HolAt c.lantern z := by
  obtain ⟨b, l, g⟩ := calm_exists hz d
  have n := h.nonneg.trans l
  have e : Hol c.lantern (disc (500*b-b) z) := fun _ k m =>
    (h.wave_lantern (g.disc n (by linarith only [n]) k m) l le_rfl).arc
  exact e.at_disc mem_disc_self

/-! ## Conservation -/

def tau := 2*K.pi

theorem roll_sum (hz : ax z ≠ 0) (u v) : roll z (u+v) = roll (roll z v) u := by
  unfold roll spatial
  rw [← act_add hz, smul_add]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

namespace Catalog
theorem Deck.periodic (g : Deck p c) (m : IntK p.m) (hz : ax z ≠ 0) :
    PeriodicZ (c.signal z) := by
  have n := (ax_axialize hz).trans_ne one_ne_zero
  intro θ k j
  have e (i) : IntK (tau * k i / (2*K.pi)) := by
    rw [tau, mul_div_cancel_left₀ _ Cell.tau_pos.ne']
    exact j ⟨i, ()⟩
  unfold signal
  rw [add_comm, roll_sum n, roll, spatial, act_shift _ _ (e 2)]
  · refine g.Rosc_per _ _ _ ⟨?_, ?_, rfl, e 1⟩
    · change IntK (_ * 0 / _)
      rw [mul_zero, zero_div]
      exact .zero
    · change IntK (_ * _ / _)
      rw [mul_div_assoc]
      exact m.mul (e 0)
  · exact n

namespace Basic

variable [IntegrationTheory] (h : Basic d c r)
include h

theorem invariant (g : Deck p c) (m : IntK p.m) (hz : ax z ≠ 0) {u}
    (hu : weight c.code c.η (landmark z) ≠ 0 → mode c.code (landmark z) ⬝ᵥ u = 0) :
    c.lantern (roll z u) = c.lantern z := by
  have n := (ax_axialize hz).trans_ne one_ne_zero
  have a : landmark (roll z u) = landmark z := by
    rw [landmark, roll, spatial, action_act hz]; rfl
  have s : c.signal (roll z u) = fun θ => c.signal z (θ+u) := by
    funext θ
    rw [signal, signal, roll_sum n]
    have e : axialize (roll z u) = roll (axialize z) u :=
      (act_scale (inv_ne_zero hz) _ _).symm
    rw [e]
  unfold lantern shade
  rw [a, s, integralZ_const_mul, integralZ_const_mul]
  rw [Harmonic.invariant (g.periodic m hz) (h.lifts_signal hz) hu]
  rfl
end Basic

/-- The corrected action (as a function on phase space). -/
def integral (c : Catalog K) (z : Orbit) := ax z + c.tag z

private def compose (c : Catalog K) (x : Rotor.Actions) :=
  conserved c.code c.η (Shell.spat x)

private theorem dif_compose (c : Catalog K) (x v : Rotor.Actions) :
    difZ c.compose x v = difZ (conserved c.code c.η) (Shell.spat x) (Shell.spat v) :=
  difZ_congr_line (.of_forall (fun _ => rfl))

namespace Basic

variable [IntegrationTheory] [ArcTheory] [ElemTheory] [GenericTheory] (h : Basic d c r)
include h

private theorem hol_compose (hz : ax z ≠ 0) : HolAt c.compose (action z) :=
  (h.marker.holConserved (x:=Shell.spat (action z)) hz).comp
    (holAt_pi_iff.mpr fun i => HolAt.id.apply i.succ)

theorem hol_integral (hz : ax z ≠ 0) : HolAt c.integral z :=
  (h.hol_compose hz).comp (holAt_action hz)

theorem br (g : Deck p c) (m : IntK p.m) (hz : 0 < ax z) :
    OpticK.br c.lantern c.integral z = 0 := by
  have f := h.hol_compose hz.ne'
  have shape : c.integral = fun z => c.compose (action z) := rfl
  rw [shape]
  refine first_integral hz.ne' f (h.hol_lantern hz.ne') (fun t => ?_)
  let v := rates c.compose (action z)
  have time : v 0 = 0 := by
    unfold v rates
    rw [dif_compose]
    have e : Shell.spat (Pi.single 0 1) = 0 := by ext i; simp [Shell.spat]
    rw [e, difZ_dir_zero]
  let s := t / (2*K.pi)
  let u := s • Shell.spat v
  have e : act (t • v) z = roll z u := by
    unfold roll spatial u s
    rw [← mul_smul, mul_div_cancel₀ t Cell.tau_pos.ne']
    congr 1
    funext i
    cases i using Fin.cases
    · simp [time]
    · simp [Shell.spat]
  rw [e]
  apply h.invariant g m hz.ne'
  intro hit
  let w := mode c.code (landmark z)
  have n := h.marker.dif_mode (x:=Shell.spat (action z)) hz hit
  let j : Rotor.Actions := Fin.cons 0 w
  have k : Shell.spat j = w := by ext; simp [j, Shell.spat]
  have dot : j ⬝ᵥ v = 0 := by
    rw [← dif_rates f, dif_compose, k]
    exact n
  have e : w ⬝ᵥ Shell.spat v = 0 := by
    rw [dotProduct, Fin.sum_univ_succ] at dot
    simpa [j, Shell.spat, dotProduct] using dot
  change w ⬝ᵥ s • Shell.spat v = 0
  rw [dotProduct_smul, e, smul_zero]

end Basic

end Catalog
/-! ## Recovery -/

theorem axialize_eq (hz : ax z = 1) : axialize z = z := by
  rw [axialize, hz, inv_one]
  exact Prod.ext rfl (one_smul ..)

namespace Deposit
variable {η : K} {a : T.Glide.Ann K} {H : Graph} {i : Station}
  (k : Deposit b η i c r) (h : Star b η a p H i)
include k h

theorem restore (hz : ax z = 1) (onR : z ∈ i.onR) : c.lantern z = i.R z := by
  have t (θ) : c.signal z θ = i.R (roll z θ) := by
    rw [Catalog.signal, axialize_eq hz]
    exact k.R_eq (h.orbit onR _)
  have f (θ) : c.shade z θ = i.R z := by
    rw [Catalog.shade, hz, one_mul, k.tag, k.length, landmark_eq]
    refine Harmonic.recover ?_ θ
    rcases h.license onR hz with const | ⟨j, pos, e, y⟩
    · exact Or.inl fun θ => (t θ).trans (const _)
    · right
      let x := address (action z)
      have int : ∀ u, IntK (i.code x u) := fun u => j ⟨u, ()⟩
      have l := IntK.zero.add_one_le (int 0) pos
      rw [zero_add] at l
      refine ⟨int, l, ?_, fun θ e => (t θ).trans (y _ ?_)⟩
      · simp only [finish, div_eq_inv_mul] at e
        exact (congrFun e 0).le
      · rw [dotProduct_smul, e, smul_zero]
  rw [Catalog.lantern, funext f, unitZ_const]
open Filter

theorem lantern [IntegrationTheory] (hz : ax z = 1) (onR : z ∈ i.onR) :
    c.lantern =ᶠ[nhdsZ z] i.R := by
  have m := (draw_axialize (hz.trans_ne one_ne_zero)).tendsto (NearZ.disc b _)
  rw [axialize_eq hz] at m
  filter_upwards [m, NearZ.disc 0 z] with y h' hy
  have e := ax_disc (by rw [hz]; exact .one) hy
  have P : 0 < ax y := by
    have f : High 0 (ax y - 1) := by rw [← hz]; exact (mem_disc.mp hy).snd.apply 1
    have l := (abs_lt.mp (f.abs_lt ExactPrice.one.low)).1
    rw [abs_one] at l
    linarith only [l]
  have r : axialize y ∈ i.onR := h.R.wide z onR h'
  have s : OpticK.scale (ax y) (axialize y) = y := by
    refine Prod.ext rfl ?_
    exact smul_inv_smul₀ P.ne' _
  calc
    c.lantern y = ax y * c.lantern (axialize y) := by rw [← Catalog.lantern_scale P.ne', s]
    _ = i.R y := by rw [k.restore h (ax_axialize P.ne') r, ← h.conic r _ P e, s]

end Deposit
/-! ## Reconstructing the generating function

In the station convention, the mixed generating function includes
nonperiodic terms linear in date and angles. For width estimates subtract
linear gauge terms first; for real render and in the equations we can use the
actual mixed function.
-/

theorem polar_scale {a : K} (ha : a ≠ 0) (z : Orbit) :
    polar (OpticK.scale a z) = polar z :=
  Prod.ext rfl (congr_arg (fun z : Orbit => z.2) (axialize_scale ha z))

theorem hol_polar [ArcTheory] (hz : ax z ≠ 0) : HolAt polar z := by
  have i := HolAt.id (x:=z)
  exact ((i.fst.apply 2).pair (i.fst.apply 3)).pair (((i.snd.apply 1).inv hz).smul i.snd)

namespace Catalog

def paper (c : Catalog K) := mixed c.S

def land (c : Catalog K) := Shell.dst c.paper

def trial (c : Catalog K) := Shell.test c.paper c.lantern

theorem paper_scale {a : K} (ha : a ≠ 0) (z : Orbit) :
    c.paper (OpticK.scale a z) = a * c.paper z := by
  unfold paper mixed
  rw [polar_scale ha]
  simp only [OpticK.scale, ax, Pi.smul_apply, smul_eq_mul]
  ring

theorem Deck.paper (g : Deck p c) {v} (hv : (tempo p).Deck v) (z) :
    c.paper (translate v z) = c.paper z + v ⬝ᵥ z.2 := by
  simp only [Catalog.paper, mixed, polar, translate, ax, Pi.add_apply, dotProduct, Fin.sum_univ_four,
    hv.pitch, add_zero]
  rw [g.S_per _ _ _ _ hv.circuit]
  ring

private def trim (c : Catalog K) (v : Rotor.Actions) (z : Orbit) :=
  c.paper z - v ⬝ᵥ z.2

private theorem d_dot (z v : Orbit) (u : Rotor.Actions) :
    HasDifZ (fun z : Orbit => u ⬝ᵥ z.2) z v (u ⬝ᵥ v.2) := by
  intro p
  refine ⟨0, fun t _ ht => ?_⟩
  dsimp only
  rw [Prod.snd_add, dotProduct_add, add_sub_cancel_left, Prod.smul_snd, dotProduct_smul,
    inv_smul_smul₀ ht, sub_self]
  exact .zero

namespace Basic

variable [ArcTheory] (h : Basic d c r)
include h

theorem hol_paper (hz : ax z ≠ 0) : HolAt c.paper z := by
  have q := (HolAt.id (x:=z)).fst
  have v := (HolAt.id (x:=z)).snd
  have s := ((h.S.hol _).at_disc mem_disc_self).comp (hol_polar hz)
  exact ((((q.apply 0).mul (v.apply 0)).add ((q.apply 1).mul (v.apply 1))).add
    ((q.apply 3).mul (v.apply 3))).add ((v.apply 1).mul s)

theorem hol_land (hz : ax z ≠ 0) : HolAt c.land z := Shell.holAt_dst (h.hol_paper hz)
private theorem d_translate (hz : ax z ≠ 0) (g : Deck p c) {v} (hv : (tempo p).Deck v) (u) :
    difZ c.paper (translate v z) u = difZ c.paper z u + v ⬝ᵥ u.2 := by
  refine (difZ_congr_line ?_).trans
    (((h.hol_paper hz).hasDifZ u).add (d_dot _ _ v)).difZ
  refine .of_forall fun t => ?_
  rw [show translate v z + t • u = translate v (z+t • u) from
    Prod.ext (add_right_comm _ _ _) rfl, g.paper hv]

open OpticK

theorem land_translate (hz : ax z ≠ 0) (g : Deck p c) {v} (hv : (tempo p).Deck v) :
    c.land (translate v z) = translate v (c.land z) := by
  refine Prod.ext (funext fun i => ?_) rfl
  change difZ c.paper _ _ = _
  rw [h.d_translate hz g hv]
  dsimp only
  rw [dotProduct_single, mul_one]
  rfl

private theorem d_scale (hz : ax z ≠ 0) {a : K} (ha : a ≠ 0) (u) :
    difZ c.paper (scale a z) (scale a u) = a * difZ c.paper z u := by
  refine (difZ_congr_line ?_).trans ((h.hol_paper hz).difZ_const_smul a u)
  refine .of_forall fun t => ?_
  have e : scale a z + t • scale a u = scale a (z+t • u) := by
    refine Prod.ext rfl ?_
    simp only [scale, Prod.snd_add, Prod.smul_snd, smul_add, smul_comm t a]
  rw [e, paper_scale ha]
  rfl

theorem land_scale (hz : ax z ≠ 0) {a : K} (ha : a ≠ 0) :
    c.land (scale a z) = scale a (c.land z) := by
  have n : ax (scale a z) ≠ 0 := mul_ne_zero ha hz
  refine Prod.ext (funext fun i => ?_) rfl
  let u : Orbit := (0, Pi.single i 1)
  have e : a • u = scale a u := Prod.ext (smul_zero _) rfl
  change difZ c.paper (scale a z) u = difZ c.paper z u
  apply smul_right_injective K ha
  dsimp only
  rw [← (h.hol_paper n).difZ_dir_smul, e, h.d_scale hz ha]
  rfl

omit [ArcTheory] h in
private theorem d_edge (hz : ax z = 0) (v) :
    difZ c.paper z (v, 0) = v 0 * z.2 0 + v 3 * z.2 3 := by
  apply HasDifZ.difZ
  intro p
  refine ⟨0, fun t _ ht => ?_⟩
  have e : c.paper (z+t • (v, 0)) - c.paper z = t * (v 0 * z.2 0 + v 3 * z.2 3) := by
    change z.2 1 = 0 at hz
    simp [paper, mixed, ax, hz]
    ring
  rw [e, smul_eq_mul, inv_mul_cancel_left₀ ht, sub_self]
  exact .zero

omit h [ArcTheory] in
private theorem lantern_edge (hz : ax z = 0) : c.lantern z = 0 := by
  unfold lantern shade
  simp only [hz, zero_mul, unitZ_const]
theorem trial_translate (g : Deck p c) {v} (hv : (tempo p).Deck v) (q P) :
    c.trial (q+v) P = c.trial q P := by
  let z := (q, P)
  refine Prod.ext ?_ (funext fun i => ?_)
  · change c.lantern (c.land (translate v z)) = c.lantern (c.land z)
    by_cases n : ax z = 0
    · rw [lantern_edge, lantern_edge] <;> exact n
    · rw [h.land_translate n g hv, g.lantern hv]
  · let u : Actions := Pi.single i.succ 1
    change difZ c.paper (translate v z) (u, 0) = difZ c.paper z (u, 0)
    by_cases n : ax z = 0
    · rw [d_edge, d_edge n]
      · rfl
      · exact n
    · rw [h.d_translate n g hv]
      simp

theorem trial_scale [IntegrationTheory] {a : K} (ha : a ≠ 0) (q P) :
    c.trial q (a • P) = a • c.trial q P := by
  let z := (q, P)
  have e (hn : ax z = 0) : ax (scale a z) = 0 := mul_eq_zero_of_right _ hn
  refine Prod.ext ?_ (funext fun i => ?_)
  · change c.lantern (c.land (scale a z)) = a * c.lantern (c.land z)
    by_cases n : ax z = 0
    · rw [lantern_edge, lantern_edge, mul_zero]
      · exact n
      · exact e n
    · rw [h.land_scale n ha, lantern_scale ha]
  · let u : Actions := Pi.single i.succ 1
    change difZ c.paper (scale a z) (u, 0) = a * difZ c.paper z (u, 0)
    by_cases n : ax z = 0
    · rw [d_edge (e n), d_edge n]
      simp only [scale, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [← h.d_scale n ha]
      simp [scale]
section
variable {z : K → Orbit} (hz : Tide W b z) (hb : d ≤ b)
include hz hb

private theorem arc_paper (hw : 6*b ≤ W) : Arc (fun t => c.paper (z t)) := by
  have n := h.nonneg.trans hb
  have v := (hz.inv n (by linarith only [hw, n])).smul hz.P
  have w : Flutter (W-4*b) (fun t => polar (z t)) := by
    have q := hz.q.mono (show W-4*b ≤ _ by linarith only [n])
    exact .pair ((q.apply 2).pair (q.apply 3)) (v.toFlutter.mono (by linarith only))
  have s := (h.S.hol (polar (z 0))) w.arc (w.maps (by linarith only [hb, n, hw]))
  have j i := (hz.q.apply i).arc.mul (hz.P.apply i).arc
  exact (((j 0).add (j 1)).add (j 3)).add (hz.axial.arc.mul s)

end
private theorem trimmed (g : Calm b z) (hb : d ≤ b) :
    Hol (c.trim z.1) (disc (6*b-b) z) ∧
      ∀ y ∈ disc (6*b-b) z, Price (-b + -b) (c.trim z.1 y) := by
  have n := h.nonneg.trans hb
  constructor
  · intro v a m
    have hz := g.disc n (by linarith only [n]) a m
    exact (h.arc_paper hz hb le_rfl).sub (.sum fun i _ => (.mul (.const _) (a.snd.apply i)))
  · intro y my
    have k := mem_disc.mp my
    have p := (g.move n (k.mono (by linarith only [n]))).P
    have q := k.price.fst.mono (show -b ≤ _ by linarith only [n])
    let f (i : Fin 4) := (y.1 i - z.1 i) * y.2 i
    have j i : Price (-b + -b) (f i) := (q.apply i).mul (p i)
    rw [show c.trim z.1 y = f 0 + f 1 + f 3 - xx z * y.2 2 + ax y * c.S (polar y) by
      simp only [trim, paper, mixed, f, xx, ax, dotProduct, Fin.sum_univ_four]
      ring]
    exact ((((j 0).add (j 1)).add (j 3)).sub (g.x.mul (p 2))).add
      ((p 1).mul ((h.S.price _).mono (neg_le_neg hb)))
variable {z : K → Orbit} (hz : Tide W b z) (hb : d ≤ b) (hw : 6*b ≤ W)
include hz hb hw

private theorem paid_diff (u : Orbit) (pu : Price 0 u) :
    Wave W (13*b) (fun t => difZ c.paper (z t) u - (z 0).1 ⬝ᵥ u.2) := by
  have n := h.nonneg.trans hb
  have k : Calm b (z 0) := ⟨hz.x.center, hz.P.center, hz.low⟩
  obtain ⟨g, p⟩ := h.trimmed k hb
  refine (hz.flutter.post (g.hol_difZ_const (.disc _ _) u)
    (fun _ m => g.price_difZ_disc p m pu) (by linarith only [hw])
    (by linarith only [n]) (by linarith only)).congr fun t mt => ?_
  exact (((h.hol_paper (hz.ne (by linarith only [hw, n]) mt)).hasDifZ u).sub
    (d_dot _ _ (z 0).1)).difZ

omit h hz hb hw [ArcTheory] in
private theorem unit (i) : Price 0 (Pi.single i 1 : Actions) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem wave_dx : Wave W (13*b) (fun t => dx c.paper (z t)) := by
  refine .pi fun i => ?_
  simpa only [dotProduct_zero, sub_zero] using!
    h.paid_diff hz hb hw (Pi.single i 1, 0) ⟨unit _, .zero⟩

theorem tide_land : Tide W (13*b) (fun t => c.land (z t)) := by
  have n := h.nonneg.trans hb
  have l : b ≤ 13*b := by linarith only [n]
  have v i : Wave W (13*b) (fun t => (c.land (z t)).1 i - (z 0).1 i) := by
    simpa only [dotProduct_single, mul_one] using!
      h.paid_diff hz hb hw (0, Pi.single i 1) ⟨.zero, unit _⟩
  refine ⟨.pi (fun i => ?_), ?_, hz.P.mono l, hz.low.mono l⟩
  · simpa only [sub_add_cancel] using! (v i).toFlutter.add (.const ((z 0).1 i))
  · simpa only [xx, sub_add_cancel] using! (v 2).add (.const (hz.x.mono l).center)

end Basic

end Catalog

namespace Raw

def polar (z : Phase ℝ) := ((z.1 2, z.1 3), (axialize z).2)

def paper (r : Catalog ℝ) (z : Phase ℝ) :=
  z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.1 3 * z.2 3 + z.2 1 * r.S (polar z)

def dx (r : Catalog ℝ) (z : Phase ℝ) (i) :=
  fderiv ℝ (paper r) z (Pi.single i 1, 0)

def land (r : Catalog ℝ) (z : Phase ℝ) : Phase ℝ :=
  (fun i => fderiv ℝ (paper r) z (0, Pi.single i 1), z.2)

end Raw
namespace Catalog.Basic

private theorem reads_single (i) : Reads (Pi.single i 1 : Actions) (Pi.single i 1) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa using (Reads.one (A:=K))
  · simpa [e] using (Reads.zero (A:=K))

variable (h : Basic d c r)
include h

attribute [local irreducible] DrawsAt

theorem draw_paper (hz : ax z ≠ 0) : DrawsAt c.paper (Raw.paper r) z := by
  have q := (DrawsAt.id (a:=z)).fst
  have v := (DrawsAt.id (a:=z)).snd
  have pl : DrawsAt polar Raw.polar z :=
    ((q.apply 2).pair (q.apply 3)).pair (draw_axialize hz).snd
  have s := (h.S.draws _).comp pl
  have j i := (q.apply i).mul (v.apply i)
  exact (((j 0).add (j 1)).add (j 3)).add ((v.apply 1).mul s)

variable [TransferTheory]

theorem draw_dx (hz : ax z ≠ 0) : DrawsAt (OpticK.dx c.paper) (Raw.dx r) z :=
  .pi fun i => (h.draw_paper hz).difZ_apply (.const ((reads_single i).pair .zero))

theorem draw_land (hz : ax z ≠ 0) : DrawsAt c.land (Raw.land r) z :=
  .pair (.pi fun i => (h.draw_paper hz).difZ_apply (.const (.pair .zero (reads_single i))))
    DrawsAt.id.snd

end Catalog.Basic
namespace Deposit

open Filter

variable [ArcTheory] {η : K} {a : T.Glide.Ann K} {H : Graph} {i : Station}
  (k : Deposit b η i c r) (h : Star b η a p H i)
  {x : Point} (s : i.Solves b H x)
include k h s

theorem germ : c.paper =ᶠ[nhdsZ (i.source x)] mixed i.S := by
  have n : ax (i.source x) ≠ 0 := s.axial.trans_ne one_ne_zero
  filter_upwards [(hol_polar n).contAtZ.tendsto (NearZ.disc b _)] with z hz
  rw [Catalog.paper, mixed, mixed, k.S_eq (h.S.wide _ s.paper hz)]

theorem land : c.land (i.source x) = i.destination x :=
  Prod.ext (funext fun _ => difZ_congr (k.germ h s) _) rfl

theorem trial [IntegrationTheory] :
    c.trial x.1 =ᶠ[nhdsZ (i.seed x)] i.equation x := by
  have n : ax (i.source x) ≠ 0 := s.axial.trans_ne one_ne_zero
  have j := (k.toBasic.hol_land n).contAtZ.tendsto
  rw [k.land h s] at j
  have e : ax (i.destination x) = 1 := s.axial
  have t : Tendsto (fun P => (x.1, P)) (nhdsZ (i.seed x)) (nhdsZ (i.source x)) :=
    ((HolAt.const _).pair .id).contAtZ.tendsto
  filter_upwards [t.eventually (eventually_eventually_nhdsZ (k.germ h s)),
    (j.comp t).eventually (k.lantern h e s.lands)] with P g r
  exact Prod.ext (r.trans (congr_arg _ (Prod.ext (funext fun _ => difZ_congr g _) rfl)))
    (funext fun _ => difZ_congr g _)

end Deposit
namespace Catalog.Basic

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] (h : Basic d c r)
include h

theorem hol_trial (q P : Actions) (hz : P 1 ≠ 0) : HolAt (c.trial q) P := by
  unfold trial
  exact Shell.holAt_test (m:=(q, P)) (h.hol_paper hz)
    (h.hol_lantern (z:=Shell.dst c.paper (q, P)) hz)

theorem dif_trial_scale (q P : Actions) (hz : P 1 ≠ 0) {a : K} (ha : a ≠ 0) :
    difZ (c.trial q) (a • P) = difZ (c.trial q) P := by
  have n : (a • P) 1 ≠ 0 := mul_ne_zero ha hz
  funext u
  apply smul_right_injective _ ha
  dsimp only
  rw [← (h.hol_trial q _ n).difZ_dir_smul,
    ← (h.hol_trial q P hz).difZ_const_smul a u]
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [smul_comm t a, ← smul_add, h.trial_scale ha]

end Catalog.Basic

/-! ## The implicit problem

We use the trial value with spatial momentum subtracted, regarded simply as
an endofunction of extended momentum space. This 'error' goes into Root. -/

namespace Catalog

def column {R : Type} (w : R × Triple R) : Quad R := Fin.cons w.1 w.2

def row (v : Rotor.Actions) := (v 0, Shell.spat v)

theorem row_col (w : K × Triple K) : row (column w) = w := by
  ext <;> simp [row, column, Shell.spat]

theorem col_row (v) : column (row v) = v := by
  funext j
  cases j using Fin.cases <;> simp [row, column, Shell.spat]

def matrix : K × Triple K →ₗ[K] Actions where
  toFun := column
  map_add' x y := by
    funext j
    cases j using Fin.cases <;> simp [column]
  map_smul' a x := by
    funext j
    cases j using Fin.cases <;> simp [column]

def error (c : Catalog K) (x : Point) (P : Actions) :=
  column (c.trial x.1 P - (0, x.2))

variable {x : Point} {P : Actions}

theorem solved : c.error x P = 0 ↔ c.trial x.1 P = (0, x.2) := by
  change matrix _ = 0 ↔ _
  have i : Function.Injective matrix := Function.LeftInverse.injective row_col
  rw [← map_zero matrix, i.eq_iff, sub_eq_zero]
theorem Basic.error_translate [ArcTheory] (h : Basic d c r) (g : Deck p c)
    {v} (hv : (tempo p).Deck v) (x : Point) :
    c.error (x.1+v, x.2) = c.error x := by
  funext P
  rw [error, h.trial_translate g hv]
  rfl

section
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] (h : Basic d c r)
include h

theorem Basic.hol_error (x : Point) (hz : P 1 ≠ 0) : HolAt (c.error x) P :=
  ((h.hol_trial x.1 P hz).sub (.const _)).linear matrix

theorem Basic.dif_error (x : Point) (hz : P 1 ≠ 0) (u) :
    difZ (c.error x) P u = column (difZ (c.trial x.1) P u) := by
  have j := (((h.hol_trial x.1 P hz).hasDifZ u).sub (.const (0, x.2))).linear matrix
  rw [sub_zero] at j
  exact j.difZ

theorem Basic.simple (hz : P 1 ≠ 0) (s : Function.Bijective (difZ (c.error x) P)) :
    Function.Bijective (difZ (c.trial x.1) P) := by
  have e := funext (h.dif_error x hz)
  rw [e] at s
  constructor
  · exact fun _ _ g => s.1 (congr_arg _ g)
  · intro y
    obtain ⟨v, hv⟩ := s.2 (column y)
    exact ⟨v, Function.LeftInverse.injective row_col hv⟩

end

def mote (c : Catalog K) (x : Point) (P : Actions) (θ : Triple K) :=
  let z := (x.1, P)
  column (c.shade (c.land z) θ, Shell.spat (OpticK.dx c.paper z) - x.2)

theorem error_eq (c : Catalog K) (x : Point) (P) :
    c.error x P = integralZ unitZ (c.mote x P) := by
  funext i
  rw [error, integralZ_apply]
  cases i using Fin.cases
  · simp only [column, Fin.cons_zero, Prod.fst_sub, sub_zero, mote]
    rfl
  · simp only [column, Fin.cons_succ, Prod.snd_sub, mote, unitZ_const]
    rfl

end Catalog
namespace Raw
variable (r : Catalog ℝ) (x : Plate.Pt ℝ)

def mote (P : Quad ℝ) (θ) :=
  let z := (x.1, P)
  Catalog.column (shade r (land r z) θ, (fun i => dx r z i.succ) - x.2)

def error (P) := Render.boxIntegral 0 1 (mote r x P)

def jac (P v) := Render.boxIntegral 0 1 fun θ => fderiv ℝ (fun y => mote r x y θ) P v

end Raw

namespace Catalog.Basic

variable (h : Basic d c r) {x : Point} {P : Actions}
  {y : Hy (Plate.Pt ℝ)} {z' : Hy (Quad ℝ)}

private theorem corner : Reads (Cart.one : Triple K) 1 := by
  intro i
  simp
  exact .one

include h

theorem draw_mote [TransferTheory] (hz : P 1 ≠ 0)
    (hx : Reads x y) {θ : Triple K} {t : Hy (Triple ℝ)} (ht : Reads θ t) :
    DrawsAt (fun P => c.mote x P θ) (fun P => Raw.mote r y P t) P := by
  have i := (DrawsAt.const hx.fst).pair (DrawsAt.id (a:=P))
  have n : ax (x.1, P) ≠ 0 := hz
  have dx := (h.draw_dx n).comp i
  have j := ((h.draw_land n).comp i).pair (.const ht)
  have s := (h.draw_shade _ (by exact hz)).comp j
  refine .pi fun k => ?_
  cases k using Fin.cases with
  | zero =>
    simp only [mote, Raw.mote, column, Fin.cons_zero]
    exact s
  | succ k =>
    simp only [mote, Raw.mote, column, Fin.cons_succ, Pi.sub_apply, Shell.spat]
    exact (dx.apply _).sub (.const (hx.snd.apply k))

theorem lifts_mote [TransferTheory] (x : Point) (hz : P 1 ≠ 0) : Lifts (c.mote x P) :=
  ⟨Raw.mote r (rep x) (rep P), fun _ _ _ ht => (h.draw_mote hz (.rep x) ht).reads (.rep P)⟩

theorem reads_error [TransferTheory] [RenderIntegrationTheory]
    (hz : P 1 ≠ 0) (hx : Reads x y) (hP : Reads P z') :
    Reads (c.error x P) (Raw.error r y z') := by
  rw [error_eq]
  exact render_boxZ_pi .zero corner (fun _ _ _ ht => (h.draw_mote hz hx ht).reads hP)
end Catalog.Basic

/-- Cheap state in the mixed problem. -/
structure Poise (b : ℝ) (pt : Point) (u : Actions) : Prop extends Calm b (pt.1, u) where
  n : Price (-b) pt.2

/-- Wave in the mixed problem. -/
structure Bob (W b : ℝ) (pt : K → Point) (u : K → Actions) : Prop
    extends Tide W b (fun t => ((pt t).1, u t)) where
  n : Wave W b (fun t => (pt t).2)

namespace Poise

variable {x : Point} {P : Actions}

theorem exists_of_ne (x : Point) (hz : P 1 ≠ 0) (d : ℝ) : ∃ b, d ≤ b ∧ Poise b x P := by
  obtain ⟨p, hp⟩ := exists_price x.2
  obtain ⟨b, hb, g⟩ := calm_exists (z:=(x.1, P)) hz (max d (-p))
  exact ⟨b, (le_max_left ..).trans hb, g, hp.mono (neg_le.mpr ((le_max_right ..).trans hb))⟩

theorem const (g : Poise b x P) : Bob W b (fun _ => x) (fun _ => P) :=
  ⟨g.toCalm.const, .const g.n⟩

theorem axial (g : Poise b x P) : P 1 ≠ 0 := g.low.ne_zero

theorem move (g : Poise b x P) (hb : 0 ≤ b) (ha : b ≤ a) {y} (hy : y ∈ disc a P) :
    Poise b x y :=
  ⟨g.toCalm.move hb (mem_disc.mpr (by
      change High _ (x.1-x.1, y-P)
      rw [sub_self]
      exact High.pair .zero ((mem_disc.mp hy).mono ha))), g.n⟩

theorem bob {x : K → Point} {P : K → Actions}
    (g : Poise b (x 0) (P 0)) (hx : Flutter (W-b) x) (hp : Flutter (W-b) P) (hw : 0 ≤ W) :
    Bob W b x P :=
  ⟨g.toCalm.tide (hx.fst.pair hp) hw, hx.snd.wave g.n le_rfl (by linarith only [hw])⟩

theorem bob_disc (g : Poise b x P) (hb : 0 ≤ b) (hw : 2*b ≤ W) (ha : W-b ≤ a)
    {y : K → Actions} (hy : Arc y) (m : Set.MapsTo y delta (disc a P)) :
    Bob W b (fun _ => x) y :=
  (g.move hb (by linarith only [ha, hw]) (m zero_mem_delta)).bob (.const x)
    ((Flutter.of_disc hy m).mono ha) (by linarith only [hb, hw])

end Poise

namespace Catalog.Basic

variable [ArcTheory] [ElemTheory] (h : Basic d c r)
include h

section
variable {x : K → Point} {P : K → Actions}
  (g : Bob W b x P) (hb : d ≤ b) (hw : 6500*b ≤ W)
include g hb hw

theorem wave_mote (θ) (ht : θ ∈ unitZ.set) :
    Wave W (10000*b) (fun t => c.mote (x t) (P t) θ) := by
  have n := h.nonneg.trans hb
  have j : 6*b ≤ W := by linarith only [n, hw]
  have l := h.tide_land g.toTide hb j
  have s := h.wave_shade l (by linarith only [hb, n]) (by linarith only [hw]) θ ht
  have dx := h.wave_dx g.toTide hb j
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [mote, column, Fin.cons_zero]
    exact s.mono (by linarith only [n])
  | succ i =>
    simp only [mote, column, Fin.cons_succ, Pi.sub_apply, Shell.spat]
    exact ((dx.apply i.succ).mono (by linarith only [n])).sub
      ((g.n.apply i).mono (by linarith only [n]))

theorem wave_error [TransferTheory] [GenericTheory] [IntegrationTheory] :
    Wave W (10000*b) (fun t => c.error (x t) (P t)) := by
  simp only [error_eq]
  have n := h.nonneg.trans hb
  refine .integral (h.wave_mote g hb hw) (fun t ht => ?_) (by rw [unitZ_mass]; exact .one)
  exact (h.lifts_mote _ (g.ne (by linarith only [hw, n]) ht)).mono (Set.subset_univ _)

end

variable [TransferTheory] [IntegrationTheory]
  {x : Point} {P : Actions}

theorem hol_error_disc [GenericTheory] (g : Poise b x P) (hb : d ≤ b) (ha : 6500*b ≤ a) :
    Hol (c.error x) (disc a P) := by
  have n := h.nonneg.trans hb
  intro y hy m
  exact (h.wave_error
    (g.bob_disc n (by linarith only [ha, n]) (by linarith only [n]) hy m) hb ha).arc

theorem price_error [GenericTheory] (g : Poise b x P) (hb : d ≤ b) :
    Price (-(10000*b)) (c.error x P) :=
  (h.wave_error g.const hb le_rfl).center

private theorem dif_error_eq (x : Point) (hz : P 1 ≠ 0) (v) :
    difZ (c.error x) P v =
      integralZ unitZ (fun θ => difZ (fun y => c.mote x y θ) P v) := by
  obtain ⟨b, hb, g⟩ := Poise.exists_of_ne x hz d
  have n := h.nonneg.trans hb
  rw [funext (c.error_eq x)]
  refine dif_integral_disc (r:=6500*b) (fun θ ht y hy m => ?_) (fun y hy => ?_) v
  · exact (h.wave_mote (g.bob_disc n (by linarith only [n]) (by linarith only [n]) hy m)
      hb le_rfl θ ht).arc
  · exact (h.lifts_mote x (g.move n (by linarith only [n]) hy).axial).mono (Set.subset_univ _)

theorem reads_dif_error [RenderIntegrationTheory] (hz : P 1 ≠ 0)
    {y : Hy (Plate.Pt ℝ)} {z' u : Hy (Quad ℝ)} {v : Actions}
    (hx : Reads x y) (hP : Reads P z') (hv : Reads v u) :
    Reads (difZ (c.error x) P v) (Raw.jac r y z' u) := by
  rw [h.dif_error_eq x hz]
  exact render_boxZ_pi .zero corner (fun _ _ _ ht => (h.draw_mote hz hx ht).reads_difZ hP hv)

end Catalog.Basic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island
