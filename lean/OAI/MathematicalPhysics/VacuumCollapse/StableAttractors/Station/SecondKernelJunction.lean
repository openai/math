module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelFace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param

/-!
# Connecting outlets and inlets

[V] I3, I4: trace the readout distributions on outlet rays to get
the kernels B (unstable emission coefficient) and K (direct voice
transfer). The definitions in `Trace` use limits of mollified line
integrals; in the regular regime the limits exist and define
smooth functions of the ports.

* Check transversality (`Latch` namespace) using the propagation results
  (`Face`). For K the ports should be in strict chronological
  relation (negative delays also OK); then only actual ray contact
  can obstruct, and we get regular *weighted* line integrals as
  long as we exclude any such contact. For B and also for families
  of sufficiently late subtracted readings, no obstruction.
* Recover the kernels (`Junction` namespace), establishing regularity (for K
  in the non-contact case) and causality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

noncomputable section

open scoped Accelerate FastAdditive

section
namespace Latch

open Set Filter Topology Kernel Cyl Ray Door Weak Veil Console

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}
variable {p q : Port} {T t : ℝ} {ξ : Pt}
variable (hs : s.Good) (hl : s.Lobby R)
include hs hl

/-! ## Access for direct voice -/

section
variable (hp : s.Outlet R p) (hq : s.Inlet R q) (hc : s.direct.Clear p q)
include hp hq hc

-- No forward null chord, by null cone separation.

lemma out {w} (ht : p.time ≤ q.time)
    (h : Segment s.glass p.time q.time w s.clear)
    (ha : Ray.event p.time w = p.1)
    (hb : s.land p.time w q.time = q.1) : False := by
  have a := h.subset clear_subset_tube
  have e : Ray.event p.time (s.euler p.time w) = p.1 := by
    rw [hs.event_euler, ha]
    exact (hl.phi_germ hs hp.rad.le).eq_of_nhds
  apply hl.cone.achronal (e.symm ▸ hp.rad.le) ht (hs.euler_segment.mpr a)
  rw [e, ← hs.euler_land a, hb, (hl.phi_germ hs hq.rad.le).eq_of_nhds]
  exact (hc rfl).resolve_right ht.not_gt

lemma in_ray (ht : p.time ≤ q.time) (he : q.hit s.glass p.time = p.1) : False := by
  have seg := Console.past hs hl hq ht
  exact out hs hl hp hq hc ht seg.symm he
    (by rw [land, seg.flows.flow_symm]; exact event_aim)

/-- No wavefront at the emitting vertex: each of the three cases
(vertex, ray conormal, propagation) would give a null chord. -/
lemma initial (hw : PWF s.direct.family q p.1 ξ) : False := by
  rcases Face.front hs hl hq (hl.clear hs hp.rad.le) hw with
    e | ⟨lt, e, _⟩ | ⟨lt, w, a, h, b, _⟩
  · have et : p.time = q.time := congrFun e 0
    exact in_ray hs hl hp hq hc et.le (by rw [et, hit_self, e])
  · exact in_ray hs hl hp hq hc lt.le e
  · exact out hs hl hp hq hc lt.le h a b

/-- What about wavefront along the emitting ray? With a
nontransversal covector ξ, propagation from receiver vertex would
mean that the ray leading to that vertex and this ray are just one
ray, by Lorentzian geometry. But then we'd have a null chord. So
the propagation case (and vertex itself) are excluded; only actual
contact with the receiver's query ray (ξ conormal) is possible. -/
lemma direct_case (ht : p.time ≤ t) (h : Route s p t)
    (hw : PWF s.direct.family q (p.hit s.glass t) ξ)
    (hz : ξ ⬝ᵥ p.l s.glass t = 0) :
    t < q.time ∧ s.Contact p q ∧ p.hit s.glass t = q.hit s.glass t ∧
      ξ ⬝ᵥ q.l s.glass t = 0 := by
  have et : p.hit s.glass t 0 = t := rfl
  rcases Face.front hs hl hq h.stop hw with e | c | c
  · have e' : t = q.time := congrFun e 0
    subst t
    exact (out hs hl hp hq hc ht h.leg event_aim e).elim
  · rw [et] at c
    obtain ⟨lt, e, z⟩ := c
    refine ⟨lt, ?_, e.symm, z⟩
    rw [hl.contact_iff hs hp.rad.le hp.ne hq.rad.le hq.ne]
    refine ⟨t, ⟨ht, lt.le⟩, ?_, e.symm⟩
    have pilot := hl.aim_pilot hs hp.rad.le hp.ne
    exact (pilot.land_le hs (h.leg.subset clear_subset_tube)).mp
      (show s.airGap (p.hit s.glass t) ≤ 0 from e ▸ ((Console.inlet hs hl hq).inside lt.le).le)
  · unfold chord at c
    rw [et] at c
    obtain ⟨lt, z, a, k, b, r, e⟩ := c
    rw [←a] at e
    have hr : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact hw.1 e
    replace hz := (h.tangent ξ).mpr hz
    rw [e, smul_dotProduct, smul_eq_zero, or_iff_right hr] at hz
    obtain ⟨u, hu, eq⟩ := Face.axis_prop h.ok k.flows.start a hz
    let z' := Ray.dil u (s.aim p)
    have w : flow s.glass 0 p.time t z' = z := (h.leg.flows.flow_dil hu).trans eq.symm
    have l : Segment s.glass p.time t z' s.clear := h.leg.to_dil hu
    rw [←w] at k b
    rw [l.flows.flow_trans k.flows] at b
    exact (out hs hl hp hq hc (ht.trans lt.le) (l.trans k) (event_aim (s := s)) b).elim

end

/-! ## Unobstructed access for bass and twilight -/

omit hs hl [c.Ready] in
lemma layer {A : Type} {K} {f : A → Port → ER.TenF → ℝ}
    (h : Face.Layer s K f q) (x : s.Exit p T)
    (seg : Segment s.glass p.time T (s.aim p) K) (ht : t ∈ Icc p.time T)
    (hw : PWF (packReg s.clear f) q (p.hit s.glass t) ξ) :
    ξ ⬝ᵥ p.l s.glass t ≠ 0 := by
  have r := route x ht
  have st : Segment s.glass p.time t (s.aim p) K :=
    seg.mono (by rwa [uIcc_of_le x.2.1.le])
  intro hz
  refine h.transverse (z := wing s p t) (st.change seg) ?_ hw ((r.tangent ξ).mpr hz)
  rw [r.through (last x)]
  exact x.2.2.2

public lemma bass_front (e : s.U →L[ℝ] ℝ) (x : s.Exit p T) (ht : t ∈ Icc p.time T)
    (hw : PWF (Listener.family (some e)) q (p.hit s.glass t) ξ) :
    s.airGap (p.hit s.glass t) = 0 ∧ ξ ⬝ᵥ p.l s.glass t ≠ 0 := by
  exact ⟨Face.bass_edge hs hl e (route x ht).stop hw,
    layer (Face.bass_layer hs hl Subset.rfl e) x x.2.2.1 ht hw⟩

/-! ## Regular taps -/

variable {m : s.Listener}

public theorem start (hq : m.Allowed R q) (hp : s.Outlet R p) (hc : m.Clear p q) (ξ) :
    ¬ PWF m.family q p.1 ξ := by
  intro hw
  cases m with
  | none => exact initial hs hl hp (hq rfl) hc hw
  | some e =>
    exact (hl.inside hs hp.rad.le).ne
      (Face.bass_edge hs hl e (hl.clear hs hp.rad.le) hw)

public theorem obstruction (hq : m.Allowed R q) (hp : s.Outlet R p) (hc : m.Clear p q)
    (x : s.Exit p T) (t) (ht : t ∈ Icc p.time T) (ξ)
    (hw : PWF m.family q (p.hit s.glass t) ξ) (hz : ξ ⬝ᵥ p.l s.glass t = 0) :
    m = none ∧ t < q.time ∧ s.Contact p q ∧ p.hit s.glass t = q.hit s.glass t ∧
      ξ ⬝ᵥ q.l s.glass t = 0 := by
  cases m with
  | none => exact ⟨rfl, direct_case hs hl hp (hq rfl) hc ht.1 (route x ht) hw hz⟩
  | some e => exact ((bass_front hs hl e x ht hw).2 hz).elim

open ER

-- Translation to string calculus.

omit hs hl [c.Ready] in
lemma probe {A : Type} (F : A → 𝒲 (Port × Pt → Ten ℝ))
    (x : s.Exit p T) (w : (Port × Port) × ℝ → ℝ)
    (wreg : ∀ t ∈ Icc p.time T, ∀ᶠ z in 𝓝 ((p, q), t), CAt ⊤ w z)
    (pw : ∀ y, y ∈ s.clear → PWAt F q y)
    (a : ∀ ξ, ¬ PWF F q p.1 ξ)
    (b : ∀ ξ, ¬ PWF F q (p.hit s.glass T) ξ)
    (hz : ∀ t ∈ Icc p.time T, ∀ ξ, PWF F q (p.hit s.glass t) ξ → ξ ⬝ᵥ p.l s.glass t = 0 →
      w =ᶠ[𝓝 ((p, q), t)] 0) :
    ∀ᶠ y in 𝓝 (p, q),
      Kernel.Regular (fun i => fun z => s.tap (fun b => F i (z.2, b)) z.1 T (fun t => w (z, t))) y := by
  let v := fun z : (Port × Port) × ℝ => w z • s.beam z.1.1 z.2
  have hp : Probe F Prod.snd (fun z => z.1.1.hit s.glass z.2) v
      (fun z => z.1.time) (fun _ => T) (p, q) := by
    let f := fun z : (Port × Port) × ℝ => (z.1.1, z.2)
    have hf (z) : CAt ⊤ f z := contDiffAt_fst.fst.prodMk contDiffAt_snd
    have near {t} (ht : t ∈ Icc p.time T) :
        ∀ᶠ z in 𝓝 ((p, q), t), Route s z.1.1 z.2 :=
      (hf ((p, q), t)).continuousAt.eventually (p := fun z => Route s z.1 z.2) (route x ht).near
    refine ⟨x.2.1, .of_forall fun _ => contDiffAt_pi.mp contDiffAt_fst.fst 0,
      .of_forall fun _ => contDiffAt_const, .of_forall fun _ => contDiffAt_snd,
      (fun _ ht => (near ht).mono fun z h => h.hitQ.1.comp (f := f) z (hf z)),
      (fun _ ht => ((wreg _ ht).and (near ht)).mono fun z h =>
        h.1.smul (h.2.beam.comp (f := f) z (hf z))),
      (fun _ ht => pw _ (route x ht).stop), ?_⟩
    intro t ht hs ξ hw
    change PWF F q _ ξ at hw
    refine ⟨⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, ?_⟩
    · rintro rfl
      rw [hit_self] at hw
      exact a ξ hw
    · rintro rfl
      exact b ξ hw
    · change ξ ⬝ᵥ deriv (p.hit s.glass) t ≠ 0
      rw [(route x ht).deriv.deriv]
      intro e
      have w0 := hz t ht ξ hw (((route x ht).tangent ξ).mp e)
      have v0 : v =ᶠ[𝓝 ((p, q), t)] 0 := w0.mono fun z h => by simp [v, h]
      exact notMem_tsupport_iff_eventuallyEq.mpr v0 hs
  simpa only [tap, v, dotProduct_smul, smul_eq_mul] using hp.regular_near

public theorem tap_regular (hq : m.Allowed R q) (hp : s.Outlet R p) (hc : m.Clear p q)
    (x : s.Exit p T) (w : (Port × Port) × ℝ → ℝ)
    (wreg : ∀ t ∈ Icc p.time T, ∀ᶠ z in 𝓝 ((p, q), t), CAt ⊤ w z)
    (hz : m = none → s.Contact p q →
      ∀ t ∈ Icc p.time T, t < q.time → p.hit s.glass t = q.hit s.glass t →
        w =ᶠ[𝓝 ((p, q), t)] 0) :
    ∀ᶠ y in 𝓝 (p, q), Kernel.Regular
      (fun _ : Unit => fun z => s.tap (m.field z.2) z.1 T (fun t => w (z, t))) y := by
  refine probe m.family x w wreg (pw hs hl m q hq) (start hs hl hq hp hc)
    (fun _ => no_front hs hl m hq (.inl x.2.2.2) (last x).stop) ?_
  intro t ht ξ hw e
  obtain ⟨m0, l, c, f, _⟩ := obstruction hs hl hq hp hc x t ht ξ hw e
  exact hz m0 c t ht l f

/-- Regularity of the whole family of sufficiently late
(subtracted) readings. Unlike in the relay for K, no chronology
or contact assumption at all between p and q. -/
public theorem night {D η} (hd : s.Deck D) (hf : s.Fading D R η) (he : 0 < η)
    (hp : s.Outlet R p) (hq : s.Inlet R q) (x : s.Exit p T) :
    ∀ᶠ N in atTop, ∀ᶠ y in 𝓝 (p, q),
      Kernel.Regular (fun n => fun z => s.tap
        (fun b => packReg s.clear (s.twilight η N) n (z.2, b)) z.1 T 1) y := by
  obtain ⟨_, kc, hk, seg⟩ := Face.smaller x.2.2.1
  filter_upwards [Face.night_layer hs hl hf he hq kc hk,
    Face.night_start hs hl hf he hd hq (hl.inside hs hp.rad.le)] with N l a
  refine probe _ x (fun _ => 1) (fun _ _ => .of_forall fun _ => contDiffAt_const)
    (fun _ => Face.night_pw hs hl hf he hq N) a (fun _ => l.out seg.mem x.2.2.2) ?_
  intro t ht ξ hw hz
  exact (layer l x seg ht hw hz).elim

end Latch
end

namespace Junction

open Set Filter Topology Kernel ER Weak Cyl Veil Door Console MeasureTheory

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]

lemma by_dual_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → E} {x} (h : ∀ l : E →L[ℝ] ℝ, CAt ⊤ (l ∘ f) x) :
    CAt ⊤ f x := by
  let b := Module.finBasis ℝ E
  rw [← show (fun y => ∑ i, b.repr (f y) i • b i) = f from funext fun _ => b.sum_repr _]
  exact ContDiffAt.sum fun i _ => (h (b.coord i).toContinuousLinearMap).smul contDiffAt_const

lemma by_dual_lim {f : 𝒲 E}
    (h : ∀ l : E →L[ℝ] ℝ, ∃ r, Tendsto (l ∘ Weak.seq f) atTop (𝓝 r)) :
    Tendsto (Weak.seq f) atTop (𝓝 (wlim f)) := by
  choose r hr using h
  let b := Module.finBasis ℝ E
  have a (i) := (hr (b.coord i).toContinuousLinearMap).smul_const (b i)
  have u := tendsto_finsetSum Finset.univ (fun i _ => a i)
  rw [show (fun n => ∑ i, ((b.coord i).toContinuousLinearMap ∘ Weak.seq f) n • b i) = Weak.seq f
    from funext fun _ => b.sum_repr _] at u
  rwa [wlim, u.limUnder_eq]

end

/-! ## Unweighted line integrals -/

variable {c : Source.Config} {s : Station c}

@[expose] public def plug (s : Station c) (f : TenF) (p : Port) (t : ℝ) :=
  f (p.hit s.glass t) ⬝ᵥ s.beam p t

/-- Pin into this listener along the emitting ray: a scalar sequence. -/
@[expose] public def pin (m : s.Listener) (q p : Port) (T : ℝ) : 𝒲 ℝ :=
  s.tap (m.field q) p T 1

variable {p q : Port} {T S : ℝ} {m : s.Listener}

public lemma tap_eq (f) : s.tap f p T 1 = ∫ t in Icc p.time T, plug s f p t := by
  simp [plug, tap]

/-- Regular regime of interest (chronological positive delay and no contact for direct). -/
@[expose] public def Live (m : s.Listener) (R : ℝ) (p q : Port) :=
  m = none → s.Inlet R q ∧ Ch (s.G .inner) p.1 q.1 ∧ ¬ s.Contact p q

lemma Live.allowed {R} (h : Live m R p q) : m.Allowed R q :=
  fun hm => (h hm).1

public lemma wlim_congr {f g : 𝒲 ℝ} (he : Weak.seq f =ᶠ[atTop] Weak.seq g) :
    wlim f = wlim g := by rw [wlim, wlim, limUnder, limUnder, Filter.map_congr he]

variable [c.Ready] (hs : s.Good) {R : ℝ} (hl : s.Lobby R)
include hs hl

lemma pin_regular (hp : s.Outlet R p) (h : Live m R p q) (x : s.Exit p T) :
    ∀ᶠ y in 𝓝 (p, q), Kernel.Regular (fun _ : Unit => fun z => pin m z.2 z.1 T) y :=
  Latch.tap_regular hs hl h.allowed hp (fun hm => .inl (h hm).2.1) x 1
    (fun _ _ => .of_forall fun _ => contDiffAt_const) (fun hm hc => ((h hm).2.2 hc).elim)

lemma plug_smooth (hq : m.Allowed R q) (r : Route s p T) [Tick] :
    CAt ⊤ (plug s (m.field q) p) T := by
  have f := (pw hs hl m q hq _ r.stop).smooth ()
  have g : CAt ⊤ (p.hit s.glass) T :=
    r.hitQ.1.comp (f := Prod.mk p) T (contDiffAt_const.prodMk contDiffAt_id)
  have j := f.comp (f := fun t => (q, p.hit s.glass t)) T (contDiffAt_const.prodMk g)
  have k := r.beam.comp (f := Prod.mk p) T (contDiffAt_const.prodMk contDiffAt_id)
  exact CAt.Rules.dot j k

public lemma plug_int (hq : m.Allowed R q) (x : s.Exit p T) [Tick] :
    IntegrableOn (plug s (m.field q) p) (Icc p.time T) :=
  (show ContinuousOn _ (Icc p.time T) from fun _ ht =>
    (plug_smooth hs hl hq (route x ht)).continuousAt.continuousWithinAt).integrableOn_Icc

lemma silent (hq : m.Allowed R q) {I : Set ℝ} (hc : IsCompact I)
    (h : ∀ t ∈ I, Route s p t ∧
      (0 < s.airGap (p.hit s.glass t) ∨ m = none ∧ q.time < t)) :
    ∀ᶠ n in atTop, ∀ t ∈ I, plug s (Weak.seq (m.field q) n) p t = 0 := by
  apply Face.uniform hc
  intro t ht
  obtain ⟨r, g⟩ := h t ht
  have e := zero hs hl m hq (x := p.hit s.glass t) g
  filter_upwards [(r.deriv.continuousAt.tendsto.prodMap tendsto_id).eventually e] with z hz
  rw [plug, show Weak.seq (m.field q) z.2 (p.hit s.glass z.1) = 0 from hz, zero_dotProduct]

/-- Independence of exit time: even before limit, the mollifications
are eventually identically zero on the intervening segment, by the
strong support property. -/
lemma same (hq : m.Allowed R q) (hx : s.Exit p T) (hy : s.Exit p S) :
    Weak.seq (pin m q p T) =ᶠ[atTop] Weak.seq (pin m q p S) := by
  wlog h : S ≤ T generalizing S T
  · exact (this hy hx (le_of_not_ge h)).symm
  have z := silent hs hl hq (isCompact_Icc (a := S) (b := T)) (p := p) fun t ht =>
    have f := route hx (t := t) ⟨hy.2.1.le.trans ht.1, ht.2⟩
    ⟨f, Or.inl (outer hs (last hy) f ht.1 hy.2.2.2)⟩
  filter_upwards [z] with n hn
  change s.tap (Weak.seq (m.field q) n) p T 1 = s.tap _ p S 1
  rw [tap_eq, tap_eq]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc_right h) ?_
  intro t ht
  exact hn _ ⟨le_of_not_gt (fun e => ht.2 ⟨ht.1.1, e.le⟩), ht.1.2⟩

/-! ## Vector vs scalar output

The direct kernel is scalar; the limit in its definition agrees
with our convention immediately. For B we need to recover a
vector-valued limit from its components. -/

omit hs hl [c.Ready] in
lemma direct_integral [Tick] :
    rayIntegral s.orbit.pull (s.voice q) p T = pin s.direct q p T := by
  rw [pin, tap_eq, rayIntegral]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change dot (s.voice q (p.hit s.glass t)) (s.beam p t) =
    s.voice q (p.hit s.glass t) ⬝ᵥ s.beam p t
  rw [dotProduct_comm]
  rfl

omit hs hl [c.Ready] in
lemma direct : s.K p q = wlim (pin s.direct q p (s.finish p)) := by
  unfold Station.K
  simp only [direct_integral]

section
variable (l : s.U →L[ℝ] ℝ)

omit hs hl [c.Ready] in
public lemma bass_allow : Listener.Allowed (some l) R q := by intro a; contradiction

omit hs hl [c.Ready] in
public lemma bass_live : Live (some l) R p q := by intro a; contradiction

-- Density of vector-valued line integral.

def cable (s : Station c) [Tick] (p : Port) (t : ℝ) :=
  dot (s.back (p.hit s.glass t)) (s.beam p t)

omit hs hl [c.Ready] in
lemma cable_eq [Tick] :
    l (cable s p T) = plug s (Listener.field (some l) q) p T := by
  rw [cable, dot, map_sum, plug, dotProduct_comm, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => map_smul l _ _

lemma cable_int (x : s.Exit p T) [Tick] :
    IntegrableOn (cable s p) (Icc p.time T) := by
  have := hs.host.dynamics.finite
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  refine (by_dual_smooth (f := cable s p) ?_).continuousAt.continuousWithinAt
  intro l
  simp only [Function.comp_def, cable_eq (q := 0)]
  exact plug_smooth hs hl (bass_allow l) (route x ht)

lemma bass_integral (x : s.Exit p T) (q) [Tick] :
    l (rayIntegral s.orbit.pull s.back p T) = pin (some l) q p T := by
  have := hs.host.dynamics.finite
  change l (∫ t in Icc p.time T, cable s p t) = _
  rw [← l.integral_comp_comm (cable_int hs hl x), pin, tap_eq]
  simp only [cable_eq (q := q)]

public lemma B_pin (hp : s.Outlet R p) (q) :
    Tendsto (Weak.seq (pin (some l) q p (s.finish p))) atTop (𝓝 (l (s.B p))) := by
  have := hs.host.dynamics.finite
  let y : 𝒲 s.U := rayIntegral s.orbit.pull s.back p (s.finish p)
  have x := outlet hs hl hp
  have he (l : s.U →L[ℝ] ℝ) : l ∘ Weak.seq y = Weak.seq (pin (some l) q p (s.finish p)) :=
    funext fun n => letI : Tick := ⟨n⟩; bass_integral hs hl l x q
  rw [← he l]
  refine l.continuous.continuousAt.tendsto.comp (by_dual_lim ?_)
  intro u
  rw [he u]
  exact ⟨_, (pin_regular hs hl hp (bass_live (q := q) u) x).self_of_nhds.tendsto ()⟩

end

/-! ## Retrieving the kernels -/

/-- Computes both kernels with arbitrary exit time. Without transversality
this doesn't say the sequence converges; it says the chosen value
(`limUnder`) agrees. -/
public theorem kernel (hq : m.Allowed R q) (hp : s.Outlet R p) (x : s.Exit p T) :
    wlim (pin m q p T) = m.kernel p q := by
  rw [wlim_congr (same hs hl hq x (outlet hs hl hp))]
  cases m with
  | none => exact direct.symm
  | some u => exact (B_pin hs hl u hp q).limUnder_eq

public theorem smooth_pin (hp : s.Outlet R p) (h : Live m R p q) (x : s.Exit p T) :
    CAt ⊤ (Function.uncurry m.kernel) (p, q) ∧
      ∀ᶠ z in 𝓝 (p, q),
        Tendsto (Weak.seq (pin m z.2 z.1 T)) atTop (𝓝 (m.kernel z.1 z.2)) ∧
        ∀ [Tick], IntegrableOn (plug s (m.field z.2) z.1) (Icc z.1.time T) := by
  have r := pin_regular hs hl hp h x
  obtain ⟨_, a, b⟩ := r.self_of_nhds.limit
  have v := ((hl.outlet_near hs hp).and (near hs x)).prodMk_nhds
    ((venue hs hl m).mem_nhds h.allowed)
  refine ⟨(b.smooth () _ (mem_of_mem_nhds a)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [v] with z hz
    exact (kernel hs hl hz.2 hz.1.1 hz.1.2).symm
  · filter_upwards [r, v] with z hr hz
    rw [← kernel hs hl hz.2 hz.1.1 hz.1.2]
    exact ⟨hr.tendsto (), plug_int hs hl hz.2 hz.1.2⟩

public lemma B_smooth (hp : s.Outlet R p) : CAt ⊤ s.B p := by
  have := hs.host.dynamics.finite
  have x := outlet hs hl hp
  exact by_dual_smooth fun u =>
    (smooth_pin hs hl (q := 0) hp (bass_live u) x).1.comp (f := fun p => (p, 0)) _ (by fun_prop)

public theorem K_causal (hp : s.Outlet R p) (hq : s.Inlet R q) (ht : q.time < p.time) :
    s.K p q = 0 := by
  rw [direct]
  have x := outlet hs hl hp
  have z := silent hs hl (m := s.direct) (fun _ => hq) isCompact_Icc
    fun _ hu => ⟨route x hu, Or.inr ⟨rfl, ht.trans_le hu.1⟩⟩
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [z] with n hn
  change 0 = s.tap (Weak.seq (s.direct.field q) n) _ _ 1
  rw [tap_eq, setIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) hn, integral_zero]

end Junction

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
