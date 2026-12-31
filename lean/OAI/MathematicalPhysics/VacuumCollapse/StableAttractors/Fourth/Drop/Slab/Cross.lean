module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Bridge
-- begin internal
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Cross.Pulses
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Passage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Relay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Reduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM

-- end internal

/-!
# Crossing through a shutter

Transmit a single entry plane through the window; assemble the full crossing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

noncomputable section

-- begin internal

namespace Cross
open scoped Price VDom

open scoped Accelerate
open Torus Axial Filter Topology

namespace Stage

variable (d : Stage)

abbrev c := d.gate.scene.c

lemma buffer (z : ℋ ℝ) (hz : d.Seam z) :
    Ev (z ∈ d.gate.W.buffers) := by
  change Ev (2*d.σ ≤ |z| ∧ |z| ≤ 5*d.σ)
  unfold Seam at hz
  vdom [hz, d.width]

variable {d} {a : ℝ} (t : d.Port a d.entry d.launch)

namespace Port

/-! ## Retuning the carrier -/

/-- Use the given deck; τ now centered on this incident frequency. -/
def W : ℋ Window :=
  { d.gate.W with start := d.entry, τ := t.p 0 }

def scene : Window.Scene t.W where
  __ := d.gate.scene
  K := d.s.K
  m := d.m
  soft_le := d.gate.scene.soft_le.trans_eq d.gate.freq
  table := by simpa only [d.gate.scale] using! d.gate.scene.table
  carrier := t.dir.carrier
  shutter := d.mag
  waist := by simpa only [d.gate.scale] using! d.gate.scene.waist
  loss := by simpa only [d.gate.scale] using! d.gate.scene.loss
  cost := by simpa only [d.gate.scale] using! d.gate.scene.cost
  radius := by simpa only [d.gate.scale] using! d.gate.scene.radius
  entry := d.buffer d.entry d.entry_seam

lemma admits : t.scene.Admits d.gate.C := by
  have h := d.gate.admits
  unfold Window.Scene.Admits at h
  rw [d.gate.scale] at h
  exact h

lemma angles : t.scene.Angles ordinary d.s.β :=
  let h := d.gate.anglesβ
  ⟨d.s.β_mag, h.shift, h.v, h.lapse, h.lapse_inv, h.gamma, h.ell⟩

/-! ## Encoding, solution, decoding

Take incident field (`input`, periodic projection of the lifted plane);
encode (`enc`); restrict to entry (`data`); pass through window
(`axial`); decode on window (`dec`, or `raw` rearranged). -/

abbrev S := t.scene.strip
abbrev O : ℋ (Ops Signal) := t.W.medium.ops
abbrev A : ℋ (Wave.LinearEq d.k.Idx) := t.W.pull d.gate.C

def input : ℋ (Physical2 d.k Signal) :=
  fun i x => t.u.circle x i

def enc : ℋ (Window.Signals d.k) :=
  (design d.k).enc2 t.O t.input

def data : ℋ (Window.Data d.k) :=
  fun b i => atU d.entry (t.enc b i)

def axial : ℋ (Window.Signals d.k) :=
  t.W.pass d.gate.C t.data

def dec : ℋ (Physical2 d.k Signal) :=
  (design d.k).dec2 t.O (t.O.couple t.A) 0 t.axial

def raw : ℋ d.k.Field := fun x i => t.dec i x

/-! ## Maintaining spectral angle

The encoder, solver and decoder each preserve both the strip condition
and an ordinary angle estimate on buffers; these together give the
direction condition `d.Dir`.
-/

abbrev Ratio := t.scene.Ratio ordinary d.s.β

lemma readout {f : ℋ Signal} (hb : t.S.Band f) (hr : t.scene.Buff t.Ratio f) :
    t.scene.Buff d.Dir f := by
  intro z hz k hk
  obtain ⟨j, hj, hs⟩ := hk.of_atU hb.reg
  have ht : d.s.K.Bd (d.m - d.δ/100) (lat k 0 - t.p 0) := by
    refine (hb.on_spec hs).t.congr ?_
    evt [hj]; rw [← hj]; rfl
  have he : ordinary.Dom (X.tail (lat k)) (d.s.β * t.p 0) := hr z hz k hk
  exact ⟨by vdom! [ht, t.dir.tau, d.ok.freq, d.pos],
    he.trans (Gauge.Dom.refl.mul (by vdom! [t.dir.tau]))⟩

lemma input_band (i) : t.S.Band (t.input i) := by
  obtain ⟨hr, -, hs⟩ := t.u.spectrum i
  refine ⟨hr, fun k hk => ?_⟩
  obtain ⟨x, hx, hf⟩ := hs k hk
  have h : d.s.K.Bd d.m (lat k) :=
    ((hf.mono d.qlt.le).add (t.u.cov_bound hx)).congr (Ev.all (sub_add_cancel ..))
  refine ⟨(h.coord 0).mono (t.S.mq.trans t.S.qw), ?_, fun j => (h.coord _).mono t.S.mq⟩
  change d.s.K.Bd (d.m - d.δ/100) (lat k 1 - t.p 0)
  have hq : d.q ≤ d.m - d.δ/100 := by unfold q; price only [d.pos, d.gap]
  refine ((hf.coord 1).mono hq).congr ?_
  evt [t.focus x (d.inner hx).center.box (hx.mono And.left)] with he
  rw [← he]; rfl

lemma wide : t.scene.Wide t.Ratio := t.scene.wide_ratio _ _ d.s.β_mag

lemma enc_band (b i) : t.S.Band (t.enc b i) :=
  t.scene.ok.closed.enc2 _ t.input_band b i

lemma enc_ratio (b i) : t.scene.Buff t.Ratio (t.enc b i) := by
  apply t.scene.enc2_buff t.wide t.input_band
  intro j z _ k hk
  change ordinary.Dom (X.tail (lat k)) (d.s.β * t.p 0)
  exact ((t.u.trace z).dir j k hk).eta.trans (Gauge.Dom.refl.mul (by vdom! [t.dir.tau]))

lemma ready : t.scene.Ready t.data := by
  intro b i
  have h := t.enc_band b i
  exact t.scene.inlet_of_band h
    (fun z hz k hk => (t.readout h (t.enc_ratio b i) z hz k hk).size) _ t.scene.entry

lemma solved :
    t.scene.Solved Window.toll t.W.medium t.A t.data t.axial
      (t.W.lead d.gate.C t.data) :=
  t.scene.solved t.admits t.ready

lemma axial_band (b i) : t.S.Band (t.axial b i) :=
  t.solved.full.band b i

lemma link : Link t.S d.c t.A :=
  t.scene.link t.admits

lemma dec_band (i) : t.S.Band (t.dec i) :=
  t.scene.ok.closed.dec2 _ t.link.linked (fun _ => Strip.In.zero) t.axial_band i

lemma dec_ratio (i) : t.scene.Buff t.Ratio (t.dec i) :=
  t.scene.dec2_buff t.admits t.wide t.axial_band
    (t.solved.full.ratio _ _ t.angles (fun b j => t.enc_ratio b j _ t.scene.entry)) i

end Port

/-! ## Price accounting -/

/-- Crude aggregation, paying one solver toll per block. -/
lemma energy {k : Shape} {W : ℋ Window} {s : Window.Scene W}
    {M : ℋ Medium} {A : ℋ (Wave.LinearEq k.Idx)} {g : ℋ (Window.Data k)}
    {u v : ℋ (Window.Signals k)}
    (h : s.Solved Window.toll M A g u v)
    (hp : 0 ≤ s.m + s.c)
    (hg : ∀ b i, s.K.L2T a (g b i)) (b i) :
    s.K.L2T (a + 6 * (Window.toll * (s.m + s.c))) (u b i) := by
  let e := (Fintype.orderIsoFinOfCardEq k.Pair rfl).symm
  have h6 : (e b).val ≤ 6 := (e b).isLt.le.trans (by cases k <;> decide)
  have hn := mul_nonneg Window.toll_pos.le hp
  refine ((h.energy (fun c => a + (e c).val * (Window.toll * (s.m + s.c))) ?_ ?_).field b i).mono ?_
  · intro c c' h
    have he : (e c).val < (e c').val := e.strictMono h
    price only [hn, he]
  · exact fun c j => (hg c j).mono (by price only [hn])
  · price only [hn, h6]

def charge : ℝ := 2 * penalty + 6 * Window.toll + 2

lemma charge_nonneg : 0 ≤ charge := by
  unfold charge
  price only [one_le_penalty, Window.toll_pos]

abbrev axialPrice (d : Stage) (a : ℝ) :=
  a + 10*d.N + penalty*(d.m+d.c) + 6 * (Window.toll * (d.m+d.c)) + 2*(d.m+d.c)

/-- From price of entry plane to price of decoded output:
lift, encoder, window, sup bound, decoder. -/
def fare (d : Stage) (a : ℝ) :=
  a + 10*d.N + charge*d.N

namespace Port

lemma input_sup (i) : d.s.K.SupT (a + 10*d.N) (t.input i) :=
  (t.u.spectrum i).2.1

lemma axial_sup (b i) : d.s.K.SupT (d.axialPrice a) (t.axial b i) := by
  refine ((t.axial_band b i).sup_of_l2 (energy t.solved
    (add_nonneg d.mpos.le t.scene.ok.pos.le) (a := a + 10*d.N + penalty*(d.m+d.c)) ?_ b i)).mono ?_
  · intro c j
    exact Scale.SupT.l2 fun x => t.scene.ok.prices.enc_sup t.input_band t.input_sup c j _
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t.scene.ok.width (by norm_num))

lemma dec_sup (i) : d.s.K.SupT (d.fare a) (t.dec i) := by
  refine (t.scene.ok.prices.dec_sup t.link t.axial_band t.axial_sup i).mono ?_
  change d.axialPrice a + penalty*(d.m+d.c) ≤ d.fare a
  calc
    _ = a + 10*d.N + charge*(d.m+d.c) := by unfold axialPrice charge; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl d.gate.charge) charge_nonneg)

/-- Good exit trace. -/
lemma trace : d.Trace d.exit (d.fare a) t.raw :=
  ⟨fun i => (t.dec_band i).reg, t.dec_sup,
    fun i => t.readout (t.dec_band i) (t.dec_ratio i) _ (d.buffer _ d.exit_seam)⟩

end Port

/-! ## Spatial localization -/

/-- Near the axis: ordinary launch radius, modulo periods. -/
def Near (d : Stage) (x : ℋ (X 3)) : Prop :=
  ∃ k : ℋ (Z 3), ordinary.Dom (x + step k) d.launch

lemma stable (d : Stage) : PosStable d.s.K d.δ d.Near := by
  rintro x y ⟨j, hj⟩ k hk
  refine ⟨j-k, ?_⟩
  simp only [step_sub]
  vdom [hj, hk, d.launch_span.mag, d.pos]

lemma landed {x : ℋ (X 3)} (hx : Ev (‖x‖ < 1)) (h : d.Near x) :
    Ev (‖x‖ ≤ d.land) := by
  obtain ⟨k, hk⟩ := h
  have hb : Ev (‖x + step k‖ ≤ d.land ∧ d.land < 1) := by
    unfold Base.launch at hk
    unfold Base.land Base.reach
    vdom +npow [hk, d.s.r_small, d.s.pos_r]
  evt [hx, hb]
  have hp : 1 < Real.pi := by price only [Real.two_le_pi]
  rw [eq_zero_of_step_mem_cube (mem_cube_of_lt (hx.trans hp))
    (mem_cube_of_lt (hb.1.trans_lt (hb.2.trans hp))), step_zero, add_zero] at hb
  exact hb.1

namespace Port
open scoped Dominance

lemma input_loc (i) : t.scene.Loc4 d.Near (t.input i) := by
  intro x hx
  have hx4 : Ev (∃ k, ‖x + step k‖ < 4) := by
    evt []
    obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
    exact ⟨k, (norm_le_of_mem_cube hk).trans_lt Real.pi_lt_four⟩
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp hx4
  have hn : Ev (t.input i (x + step k) ≠ 0) := by
    refine Ev.not_iff.mpr fun hz => hx (Scale.Negl.zero.congr ?_)
    evt [hz, (t.input_band i).reg.per] with hz hp
    exact hz.symm.trans (hp x k)
  refine ⟨tailZ k, ?_⟩
  change ordinary.Dom (X.tail (x + step k)) _
  dominance only [t.u.circle_supp i hk hn]

lemma axial_loc (b i) : t.scene.Loc4 d.Near (t.axial b i) := by
  apply t.solved.full.loc d.Near d.stable
  intro b i x hx
  have hi := t.scene.enc2_loc d.stable t.input_band t.input_loc b i (X.cons d.entry x) hx
  simpa only [X.tail_cons] using hi

lemma dec_loc (i) : t.scene.Loc4 d.Near (t.dec i) :=
  t.scene.dec2_loc t.admits d.stable t.axial_band t.axial_loc i

/-! ## Geometry of compatibility zones -/

variable {x y : ℋ (X 4)}

lemma patch (hx : d.Center x) : Ev (x ∈ t.W.patch) := by
  have hr : Ev (t.W.radius = d.s.w) := d.gate.size
  evt [hx.ball, hr] with hx hr
  rw [Window.patch, Metric.mem_ball, dist_zero_right, hr]; exact hx

lemma zone_small (h : Zone t.S d.c x y) :
    Ev (dist y x ≤ d.s.K.val ^ (-d.q)) := by
  have hh : d.s.K.Bd (-(d.m - d.δ/100/2)) (y-x) := h.1
  simp only [dist_eq_norm]
  unfold q
  dominance only [hh, d.gap, d.pos]

lemma zone_thin (h : Zone t.S d.c x y) : d.s.K.Bd (-d.q) (y-x) := by
  have hz := t.zone_small h
  simp only [dist_eq_norm] at hz
  dominance only [hz]

lemma zone_center (hx : d.Inner x) (h : Zone t.S d.c x y) : d.Center y :=
  hx.margin (t.zone_thin h)

lemma accurate (hx : d.Inner x) (e) : Accurate t.S d.c t.W.medium x e := by
  refine ⟨_, _, t.scene.agrees, fun y h => ?_⟩
  have hy := t.patch (t.zone_center hx h)
  exact ⟨hy, d.gate.lapse y hy, d.gate.vacuum y hy e⟩

lemma zone_near (h : Zone t.S d.c x y) (hx : d.Near (X.tail x)) : d.Near (X.tail y) := by
  apply d.stable _ _ hx 0
  simp only [step_zero, sub_zero, ← X.tail_sub]
  exact (t.zone_thin h).tail.mono (by unfold q; price only [d.pos, d.gap])

/-! ## Tameness and flatness -/

lemma linked_smooth : Linked (fun f => Ev (COn ⊤ f t.W.patch)) t.A := by
  apply Axial.linked_smooth
  evt [d.gate.smooth, t.scene.pull_eq (C := d.gate.C), t.scene.agrees] with hs he ha
  exact fun x hx => (hs x hx).congr_of_eventuallyEq
    ((ha.isOpen.eventually_mem hx).mono (fun _ hy => he hy))

lemma dec_smooth (i) : Ev (COn ⊤ (t.dec i) t.W.patch) := by
  have h := Medium.closed_smooth t.scene.agrees
  refine h.dec2 _ t.linked_smooth (fun _ => h.zero) (fun b j => ?_) i
  evt [t.solved.smooth] with hs
  exact fun _ _ => (hs b j).2.contDiffAt

lemma tame_of_local (hx : d.Center x) {j}
    (h : ∀ i, Axial.Local t.S d.c x j (t.dec i)) :
    d.s.K.Tame x d.p j t.raw := by
  have hp : d.m + 6*d.c ≤ d.p := by
    unfold Base.p c
    price only [d.gate.charge, d.Bpos]
  refine .pi fun i => Scale.Tame.cap ⟨?_,
    (h i).sym t.scene.ok.width (t.dec_band i) (.refl ..)⟩ hp
  evt [t.dec_smooth i, t.patch hx] with hs hx
  exact hs x hx

lemma tame (hx : d.Center x) : d.s.K.Tame x d.p (d.fare a) t.raw :=
  t.tame_of_local hx fun i => .of_sup (t.dec_sup i)

/-- Decoder output is flat outside the near region. -/
lemma flat (hx : d.Center x) (hn : ¬ d.Near (X.tail x)) : Flat d.s.K x t.raw :=
  .of_cap fun b => t.tame_of_local hx fun i y h =>
    not_not.mp (fun hb => hn (t.zone_near h.symm (t.dec_loc i y hb))) b

/-! ## Compatibility

On patch, the physical equations represent Q (`solve_iff_full`).
At points with margin the decoded field solves Q (`solve`), and at entry
it also recovers the incident field (`match_entry`). Both by axial
compatibility: error price e is arbitrary because the vacuum error
and axial residual are negligible throughout a zone. -/

private lemma phys_eq {k : Shape} {M : Medium} {B : Box} {U}
    (hm : M.Agrees B U) {Q : Pair k.Idx} {C : Coupler k}
    {x : X 4} (hx : x ∈ U) {r} (hq : PresentsBox Q C B x r)
    {A : Wave.LinearEq k.Idx} (ha : A x = C.actual (B.y x))
    {u : k.Field} (hu : CAt ⊤ u x) (i) :
    Q.act u x i = r • (design k).phys2 M.ops (M.ops.couple A)
      (fun j y => u y j) i x := by
  let v := u ∘ B.inv
  have he : u =ᶠ[𝓝 x] v ∘ B.y := by
    refine (hm.isOpen.eventually_mem hx).mono fun y hy => ?_
    exact congrArg u (hm.valid.inv_y (hm.sub hy)).symm
  have hv : Axial.Rel B x v (fun j y => u y j) := by
    refine ⟨ContDiffAt.of_le ?_ (WithTop.coe_le_coe.mpr le_top),
      fun j => he.mono (fun _ h => congrFun h j)⟩
    refine ContDiffAt.comp _ ?_ (hm.valid.smooth_inv _ ⟨_, hm.sub hx, rfl⟩)
    rw [hm.valid.inv_y (hm.sub hx)]
    exact hu
  rw [Pair.act_congr _ he, hq v hv.c2,
    Represents.pair reduction.phys hm.on hx (T := Twin.of (B.wave k) C.actual) rfl ha hv]
  rfl

lemma solve_iff_full (hx : Ev (x ∈ t.W.patch)) {u : ℋ d.k.Field}
    (hu : Ev (CAt ⊤ u x)) :
    d.s.K.Negl (d.Q.act u x) ↔
      ∀ i, d.s.K.Negl ((design d.k).phys2 t.O (t.O.couple t.A)
        (fun j y => u y j) i x) := by
  obtain ⟨r, ⟨b, hr⟩, hq⟩ := d.gate.presents x hx
  have transfer {z w : ℋ ℂ} (e : Ev (z = r • w)) : d.s.K.Negl z ↔ d.s.K.Negl w := by
    constructor <;> intro h <;> dominance only [hr, e, h]
  rw [Scale.negl_pi_iff]
  refine forall_congr' fun i => transfer ?_
  evt [t.scene.agrees, hx, hq, t.scene.pull_eq (C := d.gate.C), hu] with hm hx hq ha hu
  exact phys_eq hm hx hq (ha hx) hu i

lemma residual (hx : d.Inner x) (j) (b i) :
    Axial.Local t.S d.c x j
      ((design d.k).resid2 t.O (t.O.couple t.A) 0 t.axial b i) := by
  intro y h
  have hy := t.zone_center hx h
  exact t.solved.equation b i y (t.patch hy) hy.phase j

lemma ignore_losses {K : Scale} {z : ℋ ℂ} {a b : ℝ} (h : ∀ e, K.Bd (a + e + b) z) :
    K.Negl z :=
  fun c => (h (c - a - b)).mono (by price only)

lemma solve (hx : d.Inner x) : d.s.K.Negl (d.Q.act t.raw x) := by
  apply (t.solve_iff_full (t.patch hx.center) (t.tame hx.center).smooth).mpr
  exact fun i => ignore_losses fun e =>
    (t.scene.ok.compat.solve t.link (t.accurate hx e) t.axial_band
      (fun b j => .of_sup (t.axial_sup b j)) (t.residual hx _) i).center

lemma match_entry (hx : d.Inner x) (he : Ev (x 0 = d.entry)) :
    d.s.K.Negl (t.raw x - t.u.wave x) := by
  have hc : Ev (x ∈ d.core) := he.and hx.tail
  suffices d.s.K.Negl (t.raw x - t.u.circle x) from
    this.congr ((t.u.core_eq hc).mono fun eq => by rw [eq])
  refine .of_pi fun i => ignore_losses fun e =>
    (t.scene.ok.compat.glue t.link (t.accurate hx e) t.axial_band t.input_band
      (fun j => .of_sup (t.input_sup j)) (t.residual hx _) ?_ ?_ i).center
  · -- Incident solves through zone.
    intro j y h
    have hy := t.zone_center hx h
    have hinc : d.At (a + 10*d.N) 0 t.u.circle y := by
      refine (t.beam y hy.box ?_).congr (t.u.agrees hc (t.zone_small h))
      have hq : d.δ < d.q := by unfold q; price only [d.pos, d.gap]
      unfold entry at he
      vdom! [t.zone_thin h, he, hq, d.mag, d.narrow_width, d.width]
    exact (t.solve_iff_full (t.patch hy) hinc.tame.smooth).mp
      (by simpa only [Pi.zero_apply, sub_zero] using hinc.solves) j _
  · -- Axial trace matches encoded data at entry.
    intro y _ hy b j
    refine ((t.solved.trace b j (X.tail y)).congr ?_) _
    evt [he, hy]
    have e : X.cons d.entry (X.tail y) = y := by rw [← he, ← hy, X.cons_tail]
    exact congrArg (t.axial b j - t.enc b j) e

/-! ## Window beam -/

def output : ℋ d.k.Field :=
  fun x => cuff d.land x • t.raw x

/-- Output beam through both overlaps, recovering lifted plane at entry. -/
lemma good (hx : Ev (x ∈ d.s.box)) (hp : Ev (|x 0| ≤ 4*d.σ)) :
    d.At (d.fare a) 0 t.output x ∧
      (Ev (x 0 = d.entry) → d.s.K.Negl (t.output x - t.u.wave x)) := by
  have hc : d.Center x := ⟨by vdom [hp, d.width], hx.mono And.right⟩
  have hl : Ev (-0.31 < x 0) := by vdom [hp, d.narrow_width]
  by_cases hn : d.Near (X.tail x)
  · -- Near: raw output.
    have ht := landed (by vdom [hc.tail, d.s.w_small]) hn
    have hi : d.Inner x := ⟨hp, by unfold Base.land at ht; vdom [ht]⟩
    have hg : Ev (t.output =ᶠ[𝓝 x] t.raw) := by
      evt [ht, d.land_span.pos] with ht h
      filter_upwards [cuff_in h ht] with y hy
      rw [output, hy, one_smul]
    refine ⟨Base.At.congr ⟨t.tame hc, (hl.and hi.tail).mono (fun h _ => h),
      by simpa only [Pi.zero_apply, sub_zero] using t.solve hi⟩ hg, fun he => ?_⟩
    refine (t.match_entry hi he).congr (hg.mono fun e => ?_)
    rw [e.self_of_nhds]
  · -- Far: flat output, incident zero.
    have hf : Flat d.s.K x t.output :=
      (t.flat hc hn).smul (d.cuff_tame d.land_span x)
    refine ⟨⟨hf .., ?_, ?_⟩, fun _ => ?_⟩
    · evt [hl, d.land_span.pos] with hl hr
      refine fun h => ⟨hl, le_of_not_gt fun ht => h ?_⟩
      have h' : 2*d.land ≤ ‖X.tail x‖ := by unfold Base.land; price only [ht]
      rw [output, (cuff_out hr h').self_of_nhds, zero_smul]
    · simp only [Pi.zero_apply, sub_zero]
      exact hf.act (d.gate.modt x (t.patch hc))
    · have hz : Ev (t.u.wave x = 0) := by
        by_contra h
        have ht := Ev.imp_iff.mp (t.u.supp hx) (Ev.not_iff.mpr h)
        refine hn ⟨0, ?_⟩
        simp only [step_zero, add_zero]
        dominance only [ht]
      exact .sub (fun b => (hf 0 b).val) (Scale.Negl.zero.congr (hz.mono fun e => e.symm))

/-- Continue one lifted entry plane to the end. -/
lemma advance : d.Tail d.entry (d.fare a + 10*d.N + 6*d.N) t.u.wave := by
  have hw : d.Beam (d.fare a) (d.entry-d.σ) (d.exit+d.σ) 0 t.output := by
    intro x hx ht
    unfold entry exit at ht
    exact (t.good hx (by vdom! [ht])).1
  obtain ⟨_, hv, hm⟩ := d.emit t.trace
  obtain ⟨u, hu, he⟩ := stitch d.exit_seam
    (by unfold exit entry; vdom [d.width]) (hw.mono (by price only [d.Npos])) hv hm.symm
  refine ⟨u, hu, ?_⟩
  intro x hx hx₀
  unfold entry at hx₀
  refine ((t.good hx (by vdom! [hx₀, d.width])).2 hx₀).congr ?_
  evt [he, hx₀, d.width] with he hx₀ hp
  rw [he x (by unfold exit; price! only [hx₀, hp])]

end Port

/-! ## Assembly -/

/-- Continue arbitrary directional trace from entry. -/
lemma onward {g : ℋ d.k.Field} (hg : d.Trace d.entry a g) :
    d.Tail d.entry (d.fare a + 10*d.N + 6*d.N + 6*d.N) (fun x => cuff d.launch x • g x) := by
  refine superpose hg d.launch_span.pos fun p c hp hc => ?_
  obtain ⟨t, ht⟩ := d.lift_plane d.entry_seam d.launch_span hp hc
  obtain ⟨u, hu, he⟩ := t.advance
  exact ⟨u, hu, he.trans ht⟩

end Stage

abbrev cost := 42 + Stage.charge

def Done (d : Base) : Prop :=
  ∃ u : ℋ d.k.Field, d.Beam (d.i + cost*d.N) (-1) 1 d.forcing u

lemma Base.pay (d : Base) : d.i + 10*d.N ≤ d.i + cost*d.N := by
  unfold cost; price only [d.Npos, Stage.charge_nonneg]

/-- Mild case: pre until entry; then onward. -/
lemma Stage.done (d : Stage) : Done d.toBase := by
  obtain ⟨u, hu⟩ := d.pre
  have hp : d.Beam (d.i + 10*d.N) (-1) (d.entry+d.σ) d.forcing u.wave := by
    intro x hx ht
    unfold entry at ht
    exact hu x hx (d.clear hx (by vdom! [ht, d.width]))

  obtain ⟨v, hv, hm⟩ := onward (u.trace d.entry)
  have ht : d.Beam (d.i + cost*d.N) (d.entry-d.σ) 1 d.forcing v := by
    intro x hx ht
    obtain ⟨ha, hs, he⟩ := hv x hx ht
    refine ⟨ha.mono (by unfold cost fare; apply le_of_eq; ring), hs, he.congr ?_⟩
    evt [d.med hx, ht, d.quiet, d.narrow_width] with hx ht quiet hn
    unfold entry at ht
    rw [Base.forcing, osc, quiet x hx (by price! only [ht, hn]), smul_zero, Pi.zero_apply]

  obtain ⟨r, hr, -⟩ := stitch d.entry_seam (by unfold entry; vdom [d.narrow_width])
    (hp.mono d.pay) ht ((u.match_circle d.launch_span).trans hm.symm)
  exact ⟨r, hr⟩

lemma Base.done (d : Base) : Done d := by
  rcases d.ok.mode with he|⟨⟨gate⟩, hq⟩
  · -- Unobstructed: just use pre pulse.
    obtain ⟨u, hu⟩ := d.pre
    exact ⟨u.wave, Beam.mono (fun x hx _ => hu x hx (he.mono fun e => congrFun e x)) d.pay⟩
  · exact Stage.done ⟨d, gate, hq⟩

lemma Base.finish (d : Base) : ∃ u, Crossed d.s cost d.Q d.m d.B d.i d.forcing u := by
  obtain ⟨u, hu⟩ := d.done
  have h (x : ℋ (X 4)) (hx : Ev (x ∈ d.s.box)) := hu x hx (by
    evt [hx]
    price! only [hx.1])
  exact ⟨u, Ev.forall_iff.mpr (fun x => Ev.imp_iff.mpr fun hx => (h x hx).supp),
    fun x hx => (h x hx).tame, fun x hx => (h x hx).solves⟩

end Cross

-- end internal

/-- Universal crossing loss. -/
public def toll : ℝ := /-impl-/
  Cross.cost

public theorem cross : Succeeds toll := /-impl-/
  fun s P Q m B i φ f h => Cross.Base.finish ⟨_, s, P, Q, m, B, i, φ, f, h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab
