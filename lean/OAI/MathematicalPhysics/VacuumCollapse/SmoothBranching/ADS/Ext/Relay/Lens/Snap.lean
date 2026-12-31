module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportSound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Lens through palette probes

At a fully lit point we can obtain a `Tabs.Snap` (ingredients in
the single-pen acceptance test) by taking the `Shot.Along` test and
checking the remaining ingredients explicitly (`Shot.Sight`).
See `Shot.Along.snap`. Then on such arcs we get analytic
cross-family speed for encounters with another chart meeting a
velocity test at the displaced hit (`Shot.Along.speed`). In the
**thin incident** case we also deduce:

* relative variation (`Shot.firm`): one can check the ratio
  variation on the core congruence alone, not on displacements;
* static wing gap criterion, using the sounding API
  (`Shot.Thin.scout` and `Shot.thin`).

All results here use the lens as a black box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false

public section
noncomputable section

open DSL Stave Wing Silo ZoomCalc
open scoped Matrix

variable [Zoom]

/-! ## Steadiness -/

theorem Steady.center {f : K → K} (h : Steady f) : f 0 ≠ 0 := by
  intro eq
  have v := h 0 zero_mem_delta
  rw [eq, zero_div, zero_sub] at v
  exact ExactPrice.one.neg.low v

theorem Steady.high {f : K → K} {p : ℝ} (h : Steady f)
    (h0 : Price p (f 0)) {t} (ht : t ∈ delta) :
    High p (f t - f 0) := by
  have v := (h t ht).mul_price h0
  rwa [zero_add, sub_mul, div_mul_cancel₀ _ h.center, one_mul] at v

theorem Steady.exact {f : K → K} (h : Steady f) :
    ∃ p, ∀ t ∈ delta, ExactPrice p (f t) := by
  obtain ⟨p, hp⟩ := exists_exact h.center
  refine ⟨p, fun t ht => ?_⟩
  rw [← add_sub_cancel (f 0) (f t)]
  exact hp.add (h.high hp.price ht)

theorem Steady.firm {f : K → K} (h : Steady f) : Tabs.arc.Firm 0 f := by
  obtain ⟨p, hp⟩ := exists_exact h.center
  refine Tabs.arc_firm.mpr ⟨p, hp, fun _ ht => ?_⟩
  rw [add_zero]
  exact h.high hp.price ht

theorem Steady.congr {f g : K → K} (h : Steady f)
    (e : Set.EqOn f g delta) : Steady g := by
  intro t ht
  rw [← e ht, ← e zero_mem_delta]
  exact h t ht

private theorem gate_congr {f g : K → K} (h : Tabs.arc.Gate f)
    (e : Set.EqOn f g delta) : Tabs.arc.Gate g := by
  rcases h with h|h
  · left
    change ∀ t ∈ delta, ¬Bright (g t)
    intro t ht; rw [← e ht]; exact h _ ht
  right
  obtain ⟨a,q⟩ := Tabs.arc_quiet.mp h
  refine Tabs.arc_quiet.mpr ⟨a.congr e, fun t ht => ?_⟩
  rw [← e ht, ← e zero_mem_delta]
  exact q t ht

private theorem quietLittle {w} {f g : K → K} (a : Arc g)
    (q : Tabs.arc.Little w f) (e : Set.EqOn g f delta) :
    Tabs.arc.Quiet w g := by
  refine Tabs.arc_quiet.mpr ⟨a, fun t ht => ?_⟩
  rw [e ht, e zero_mem_delta]
  exact q.1 _ ht

private theorem quiet_unit [ArcTheory] {f : K → K}
    (a : Arc f) (b : ∀ t ∈ delta, f t ∈ Set.Icc 0 1) :
    Tabs.arc.Quiet 0 f := by
  refine Tabs.arc_quiet.mpr ⟨a, fun _ ht => a.high_sub (fun t h => ?_) ht zero_mem_delta⟩
  exact Price.one.of_le (b t h).1 (b t h).2

/-! ## Polarization probe

Translation from the lens test, where screen metric itself occurs
in the `cq` evaluation. -/

private theorem cov {G P : M2} (h : P.transpose * G * P = 1) :
    G⁻¹ = P * P.transpose := by
  open Matrix in
  have e : P.transpose * (G * P) = 1 := (mul_assoc ..).symm.trans h
  have v : (G * P) * P.transpose = 1 := mul_eq_one_comm.mp e
  rw [mul_assoc] at v
  exact Matrix.inv_eq_right_inv v

/-! ## Sharp solo criterion -/

namespace Shot

structure Sight (W : ℝ) (f : K → Shot K) (a : K → Coord K) : Prop where
  light {t} : t ∈ delta → Bright ((f t).chart.light (a t))
  tilt : Tabs.arc.Little W (fun t => (f t).tilt (a t))
  gain : Tabs.arc.Little W (fun t => (f t).gain (a t))
  plus : Tabs.arc.Gate (fun t => (f t).plus (a t))
  minus : Tabs.arc.Gate (fun t => (f t).minus (a t))
  shine : Arc (fun t => (f t).shine (a t).1)
  canvas : Arc (fun t => (f t).canvas (a t))
  hinge : Arc (fun t => (f t).hinge (a t))
  mesh : Arc (fun t => (f t).mesh (a t).1)
  mesh_det : Steady (fun t => ((f t).mesh (a t).1).det)
  fine (d) : Arc (fun t => difZ (f t).fine (a t).1 d)

section
variable [ArcTheory] {r : Gear} {h : ℝ}
theorem holAt_pos {f : Shot K} (hf : Solo h r f) (a) : HolAt f.chart.pos a := by
  let lift := fun x : Coord K => ((0 : Empty → K), x)
  have h₁ : HolAt lift a := HolAt.pair (.const _) .id
  have h₂ : HolAt (fun x => f.chart.pos x.2) (lift a) := ⟨_, hf.chart.pos.hol _⟩
  exact h₂.comp h₁

variable [Theory] {W : ℝ} {f : K → Shot K} {a : K → Coord K}

theorem Along.range (hf : ∀ t ∈ delta, Solo h r (f t))
    (ha : Along r f a) (hs : Sight W f a) :
    Tabs.Range Tabs.arc W (fun t => Tabs.ruling (lens.wing (f t))) a := by
  have hp := (valid h r).probes hf ha
  have eqn := fun t (ht : t ∈ delta) =>
    (valid h r).formulas (hf t ht) (ha.ink ht)
  obtain ⟨p,hd⟩ := ha.core.exact
  have hi : Arc (fun t => ((f t).core (a t))⁻¹) :=
    hp.core.matrix_invZ (fun _ ht => (hd _ ht).price) (hd _ zero_mem_delta).low
  let b := fun t (j : K4) => unpack (((f t).core (a t))⁻¹ *ᵥ j)
  have hb (j) : Arc (fun t => b t j) := unpack_arc (hi.mulVecZ (.const j))
  refine {
    pos := fun d j => ?_
    inv := ⟨b, ?_, fun d j => (hb d).1 j, fun d => (hb d).2⟩
    stretch := hp.stretch
    slope := quietLittle hp.slope hs.tilt fun t ht => (eqn t ht).slope
    g := hp.g
    gSlope := quietLittle hp.gain hs.gain fun t ht => (eqn t ht).gain
    plus := gate_congr hs.plus fun t ht => (eqn t ht).plus.symm
    minus := gate_congr hs.minus fun t ht => (eqn t ht).minus.symm }
  · suffices Arc (fun t => difZ (f t).chart.pos (a t) d) from this j
    refine (hp.core.mulVecZ (.const (pack d))).congr fun t ht => ?_
    exact (dif_pos (holAt_pos (hf t ht) _) _).symm
  · intro t ht d
    change unpack (_ *ᵥ difZ (f t).chart.pos (a t) d) = d
    rw [dif_pos (holAt_pos (hf t ht) _), Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd _ ht).ne_zero),
      Matrix.one_mulVec, unpack_pack]

omit [ArcTheory] in
theorem Along.focus (hf : ∀ t ∈ delta, Solo h r (f t))
    (ha : Along r f a) (light : ∀ t ∈ delta, Bright ((f t).chart.light (a t)))
    {z} (hz : z ∈ r.portal) :
    Tabs.Focus Tabs.arc (fun t => lens.wing (f t)) a z := by
  have hp := (valid h r).probes hf ha
  refine {
    jac := ⟨fun j k => hp.jac hz j k, (hp.jac_det hz).firm⟩
    root := (hp.first hz).firm
    w_ := fun j k => hp.primitive z j k
    pol := fun j k => hp.pol z j k
    relative := Tabs.arc_little.mpr fun _ ht => ?_
    cq := Steady.firm ((hp.cq hz).congr fun t ht => ?_) }
  · have v := (hp.pol_move z ht).sub (hp.pol_move z zero_mem_delta)
    rw [sub_sub_sub_cancel_right] at v
    exact v
  · have e := ((valid h r).legal (hf t ht)).pose hz (light t ht)
    dsimp only
    rw [cov e.orthonormal]

theorem Along.snap (hf : ∀ t ∈ delta, Solo h r (f t))
    (ha : Along r f a) (hs : Sight W f a) :
    Tabs.Snap Tabs.arc r W (fun t => lens.wing (f t)) a := by
  have hp := (valid h r).probes hf ha
  exact {
    palette := ha.range hf hs
    leg := hp.leg
    shine := quiet_unit hs.shine fun t ht => ((hf t ht).meets 0).aperture.shine _
    canvas := quiet_unit hs.canvas fun t ht => ((hf t ht).meets 0).aperture.canvas _
    hinge := hs.hinge
    q := fun j k => ha.q j k
    p := fun j k => ha.p j k
    theta := hp.theta
    mesh := fun j k => hs.mesh j k
    mesh_det := hs.mesh_det.firm
    fine := hs.fine
    u := hp.u
    skew_fst := fun z j => (hp.skew z).1 j
    skew_snd := fun z => (hp.skew z).2
    unskew_fst := fun z j => (hp.unskew z).1 j
    unskew_snd := fun z => (hp.unskew z).2
    drift := fun z => Tabs.arc_quiet.mpr ⟨hp.drift z, fun _ => hp.drift_small z⟩
    pose := ha.focus hf (fun _ => hs.light) }

end

/-! ## Encounter speeds -/

private theorem period_jac {w : Wing K} (p : w.Periods)
    {k} (hk : IntK k) (z a) : w.jac (z+k) a = w.jac z a := by
  have e (u b) : w.hit (u+k) b = w.hit u b := by
    rw [Wing.hit, Wing.enter, p.skew u k (cartInt_k.mpr hk)]
    rfl
  ext i j
  unfold Wing.jac
  simp only [Matrix.of_apply]
  apply congrFun _ i
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  change w.hit (z+k + _) _ = _
  rw [add_right_comm z k, e]
  rfl

private theorem as_port {r : Gear} (hr : r.Valid) {z}
    (hz : z ∈ r.band (1/10) (9/10)) :
    ∃ k, IntK k ∧ z-k ∈ r.portal := by
  by_cases ht : r.tiled = true
  · rw [Gear.band, ite_eq_left ht] at hz
    obtain ⟨k,hk,h₁,h₂⟩ := hz
    refine ⟨k,hk,?_⟩
    rw [Gear.portal, ite_eq_left ht]
    have := hr.port_pos
    exact ⟨by linarith only [this,h₁], by linarith only [this,h₂]⟩
  exact ⟨0,.zero, by rw [Gear.portal, ite_eq_right ht]; trivial⟩

section
variable [Theory] {r : Gear} {h : ℝ} {f : K → Shot K} {a : K → Coord K}

theorem Along.jac (hf : ∀ t ∈ delta, Solo h r (f t))
    (ha : Along r f a) {z} (hz : z ∈ r.band (1/10) (9/10)) :
    Arc (fun t => (lens.wing (f t)).jac z (a t)) := by
  obtain ⟨k,hk,hp⟩ := as_port (hf _ zero_mem_delta).valid hz
  refine ((valid h r).probes hf ha).jac hp |>.congr fun t ht => ?_
  have e := period_jac ((valid h r).legal (hf t ht)).periods hk (z-k) (a t)
  rw [sub_add_cancel] at e
  exact e.symm

private theorem displacement {f : Shot K} (hf : Solo h r f) (z) :
    High (r.pitch/3) (lens.mu f z) := by
  have hb := hf.valid.cost_nonneg.trans hf.valid.cost_le
  have hl : r.pitch/3 < r.pitch := by linarith only [hb,hf.valid.lt_pitch]
  have hm := hf.meets 0
  have he : Price 0 (lens.fold f.port z) := by
    refine Price.one.of_abs_le (((valid h r).fold hf).small z |>.trans ?_)
    rw [abs_one]
    linarith only [hm.port_small]
  apply Price.high _ hl
  simpa only [Mechanism.mu, add_zero] using hm.tau.price.mul he

theorem Along.g (hf : ∀ t ∈ delta, Solo h r (f t))
    (ha : Along r f a) (z : K) :
    Arc (fun t => (f t).g ((lens.wing (f t)).hit z (a t))) := by
  obtain ⟨σ,_,hr,pr⟩ := ha.route
  refine ((pr 1 ⟨zero_le_one,le_rfl⟩).g High.zero
    (displacement (hf _ zero_mem_delta) z)).congr fun t ht => ?_
  dsimp only
  rw [hr.finish ht, Prod.mk.eta, add_zero, ((valid h r).formulas (hf t ht) (ha.ink ht)).hit]
  unfold Mechanism.mu
  rw [ha.tau ht, ha.port ht]

theorem Along.speed (hf : ∀ t ∈ delta, Solo h r (f t))
    (ha : Along r f a) {z} (hz : z ∈ r.band (1/10) (9/10))
    {u : K → K4 → K4} (hu : Arc (fun t => u t ((lens.wing (f t)).hit z (a t)))) :
    Arc (fun t => (lens.wing (f t)).speed (u t) (f t).g z (a t)) := by
  unfold Wing.speed
  refine Arc.neg (Arc.dotZ ?_ ((ha.g hf z).mulVecZ hu))
  exact fun j => ha.jac hf hz j 3

end

/-! ### Paying for relative variation -/

private theorem from_relative {σ q : K → K} {p H : ℝ}
    (h : ExactPrice p (σ 0)) (hq : Tabs.arc.Firm H q) (c : K)
    (approximation : ∀ t ∈ delta, High (max p (p+H)) (σ t - c * q t)) :
    Tabs.arc.Firm H σ := by
  obtain ⟨r,hr,high⟩ := Tabs.arc_firm.mp hq
  have hmain : ExactPrice p (c * q 0) := by
    have v := h.sub ((approximation _ zero_mem_delta).mono (le_max_left ..))
    rwa [sub_sub_cancel] at v
  have hc : Price (p-r) c := by
    have v := (hmain.div hr).price
    rwa [mul_div_cancel_right₀ _ hr.ne_zero] at v
  refine Tabs.arc_firm.mpr ⟨p,h,fun t ht => ?_⟩
  have e := ((approximation t ht).sub (approximation _ zero_mem_delta)).mono (le_max_right ..)
  have move := hc.mul_high (high t ht)
  rw [← add_assoc, sub_add_cancel, mul_sub] at move
  have v := e.add move
  rwa [sub_sub_sub_comm, sub_add_cancel] at v

theorem firm [Theory] {r : Gear} {h H : ℝ} {f : K → Shot K} {a : K → Coord K}
    {u : K → K4 → K4} {s : K → K}
    (hf : ∀ t ∈ delta, Solo h r (f t))
    {z} (hz : z ∈ r.band (1/10) (9/10))
    (hH : H ≤ r.b)
    (thin : ∀ t ∈ delta, (f t).Thin r (a t) (u t))
    (aligns : ∀ t ∈ delta, (f t).Aligns r (a t) (u t) (s t))
    (p : Tabs.arc.Firm H (fun t => s t * (f t).separation (a t)))
    (tau : ∀ t ∈ delta, (f t).tau = (f 0).tau) :
    Tabs.arc.Firm H (fun t => (lens.wing (f t)).speed (u t) (f t).g z (a t)) := by
  have hr := (hf _ zero_mem_delta).valid
  have v := fun t ht => (valid h r).resolved (hf t ht) (thin t ht)
  obtain ⟨k,hk,hw⟩ := as_port hr hz
  obtain ⟨x,bd,hx,_⟩ := (v _ zero_mem_delta).band hz
  refine from_relative hx p (((f 0).tau * (z-k))^2) fun t ht => ?_
  have e := (v t ht).expansion (aligns t ht) hk hw
  rw [tau t ht, mul_assoc] at e
  exact e.high (by
    have := hr.cost_nonneg.trans hr.cost_le
    rw [max_lt_iff]
    constructor <;> linarith only [this,hr.lt_pitch,hH,bd.2])

/-! ## Gap -/

theorem thin {r : Gear} {ρ : Type} {p : (ρ → K) → Ruling}
    {g : (ρ → K) → K4 → M4} {w : (ρ → K) → Wing K} {f : Shot K}
    {v : ρ → K} {a : Coord K}
    (sound : Tabs.Sounding r p g w)
    (hv : Tabs.Encounter p w v a)
    (eqn : (w v).chart = f.chart)
    (hr : r.Valid) (ht : r.tiled = true)
    (separation : Low (100*r.b) (f.separation a))
    (aligns : ∀ ⦃a'⦄, Price (r.pitch - r.b) (a'-a) →
      ∃ s, f.Aligns r a' (p v).velocity s) :
    f.Thin r a (p v).velocity := by
  have hb := hr.cost_nonneg.trans hr.cost_le
  exact {
    tiled := ht
    light := by rw [← eqn]; exact hv.1
    price := by rw [← eqn]; exact (sound.cheap hv).mono (by linarith only [hb])
    low := by
      rw [← eqn]
      obtain ⟨j,hj⟩ := sound.low hv
      exact fun h => hj ((h.apply j).mono (by linarith only [hb]))
    nearby := by
      intro b hd
      rw [← eqn]
      have near : Price (r.pitch - r.b) ((v,b)-(v,a)) :=
        Price.pair (by rw [sub_self]; exact Price.zero) hd
      exact (sound.change_price hv (by linarith only [hb, hr.lt_pitch]) near).mono
        (by linarith only [hb])
    separation := separation
    aligns := @aligns }

theorem Thin.scout [Theory] {r : Gear} {h : ℝ}
    {f : Shot K} {a : Coord K} {u : K4 → K4}
    (thin : f.Thin r a u)
    (hf : Solo h r f) :
    Tabs.ScoutGap r (fun z => (lens.wing f).speed u f.g z a) := by
  right
  intro z hz
  have band : z ∈ r.band (1/10) (9/10) := by
    rw [Gear.band, ite_eq_left thin.tiled]
    exact ⟨0,.zero, by rwa [sub_zero]⟩
  obtain ⟨q,⟨h₁,h₂⟩,h⟩ := ((valid h r).resolved hf thin).band band
  exact ⟨q, abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩, h⟩

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
