module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song.SecondKernelTestRange
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Console.SecondKernelSurface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Face
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossingAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport

/-!
# End stations for forward propagation

[V] I2–3. For the transposed response, exclude wavefront by
following a ray towards the future.

* Geometric stopping argument (`end_point`): either one reaches
  the exterior or (optional) some sufficiently late time, or one
  can stop with an open channel (`Channel`) just before a visit to
  the axis.
* Direct voice: this closes the ray-source propagation argument
  (`Strung.front`), so wavefront comes only from the query ray and
  propagation from the vertex.
* Bass (unstable coefficients) and twilight (late normalized
  stable responses): no singular source in the
  (clear) region of interest; propagate
  to the exterior or a channel. We get **interior** smoothness,
  plus transversality for rays crossing into the exterior there
  (we don't need to classify possible WF on the horizon itself).

The last point for twilight requires a compactness argument:
increasingly late tails give the uniform conclusions at more and more
places. We prove absence of WF at an interior point by treating each
cotangent direction separately and using compactness of directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

noncomputable section

open scoped Accelerate FastAdditive

/-! ## No fronts out of support -/

section
namespace Console

open Set Filter Topology Kernel Veil ER Weak

lemma Dead.no_front {A : Type} {q : Port} {x : Pt} {D : Set Pt} {V : Set Port}
    {T : A → Port → TenF → ℝ} (h : Dead T q x) (hd : IsOpen D) (hv : IsOpen V)
    (ht : ParamAction V D T) (hq : q ∈ V) (hx : x ∈ D) {ξ} :
    ¬ PWF (packReg D T) q x ξ := by
  obtain ⟨N, hn, hz⟩ := h
  exact no_pwf_packReg hv hd ht hq hx hn hz ξ

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ} {q : Port} {x : Pt}

public lemma no_front (hs : s.Good) (hl : s.Lobby R) (m : s.Listener) (hq : m.Allowed R q)
    (hx : 0 < s.airGap x ∨ m = none ∧ q.time < x 0)
    (hd : x ∈ s.clear) {ξ} :
    ¬ PWF m.family q x ξ :=
  (dead hs hl m hq hx).no_front isOpen_clear (venue hs hl m) (action hs hl m) hq hd

end Console
end

namespace Face

open Set Filter Topology Kernel Cyl Ray Weak Song Console

variable {c : Source.Config} [c.Ready] {s : Station c}
variable (hs : s.Good)
include hs

variable {t u : ℝ} {z : Phase 3}

/-! ## The stopping argument -/

/-- A finite future segment reaching the outside or a given stopping
condition — not necessarily through the clear region. -/
def Range (s : Station c) (t : ℝ) (z : Phase 3) (stop : ℝ → Prop) :=
  ∃ u ≥ t, Flows s.glass 0 t u z ∧ (0 < s.airGap (s.land t z u) ∨ stop u)

-- If it fails to flow as long as we want, it at least reaches the rim, outside.

lemma long (hx : s.airGap (Ray.event t z) ≤ 0) (hz : z.2 ≠ 0)
    {stop : ℝ → Prop} {T} (hT : t ≤ T)
    (he : Segment s.glass t T z (tube 1) → 0 < s.airGap (s.land t z T) ∨ stop T) :
    Range s t z stop := by
  by_cases h : Segment (s.G .inner) t T (s.euler t z) (tube 1)
  · have ha := hs.euler_segment.mp h
    exact ⟨_, hT, ha.flows, he ha⟩
  have hx : len (s.euler t z).1 ≤ 1 := hs.euler_ball (interior_subset (hs.airGap_tube hx))
  obtain ⟨u, hu, hseg, he⟩ := hs.sideTwo.failure_rim hx (hs.euler_ne.mpr hz) h
  rw [uIcc_of_le hT] at hu
  have seg := hs.euler_segment.mp hseg
  refine ⟨u, hu.1, seg.flows, Or.inl ?_⟩
  rw [airGap, hs.euler_land seg, gap]
  apply sub_pos.mpr
  refine (hs.horTwo.range _ trivial).2.trans ?_
  simpa [rad, Ray.event, he] using (show (0.26 : ℝ) < 1 by norm_num)

lemma reach (hp : s.Pilot t z) : Range s t z (fun _ => False) := by
  obtain ⟨_, he⟩ := exists_gt (s.airTime t z)
  exact long hs hp.inside.le hp.ne ((hp.time_gt hs).trans he).le
    fun h => .inl (lt_of_not_ge fun e => he.not_ge ((hp.land_le hs h).mp e))

/-- Propagation end-point alternative. `B` is an optional neighborhood
condition to impose near the axis. -/
lemma end_point {stop : ℝ → Prop} (hx : Ray.event t z ∈ s.clear) (r : Range s t z stop)
    {D R η} (hd : s.Deck D) (hfade : s.Fading D R η) (he : 0 < η) (q : Port)
    {B : X 4 → Prop} (hb : ∀ x, X.tail x = focus → ∀ᶠ y in 𝓝 x, B y) :
    ∃ l ≥ t, Segment s.glass t l z s.clear ∧
      ((0 < s.airGap (s.land t z l) ∨ stop l) ∨
        B (s.land t z l) ∧ ∃ N,
          Channel s η (s.Query R q) N q l (flow s.glass 0 t l z)) := by
  obtain ⟨u, hu, hf, last⟩ := r
  let y := s.land t z
  have fs {v} (hv : v ∈ Icc t u) : Flows s.glass 0 t v z := hf.mono (by rwa [uIcc_of_le hu])
  have hc {v} (hv : v ∈ Icc t u) : ContinuousAt y v := (fs hv).event_deriv.continuousAt
  by_cases h : ∀ v ∈ Icc t u, y v ∈ s.clear
  · exact ⟨u, hu, ⟨hf, by rwa [uIcc_of_le hu]⟩, Or.inl last⟩

  -- First point of leaving clear.
  have kc : IsCompact (Icc t u ∩ (y ⁻¹' s.clearᶜ)) :=
    isCompact_Icc.of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed (fun _ h => (hc h).continuousWithinAt)
        isClosed_Icc isOpen_clear.isClosed_compl) inter_subset_left
  push Not at h
  obtain ⟨v, ⟨hv, hn⟩, hmin⟩ := kc.exists_isLeast h
  change y v ∉ s.clear at hn
  have ht : t < v := hv.1.lt_of_ne (by rintro rfl; simp [y, land, hx] at hn)
  have left : ∀ᶠ l in 𝓝[<] v, l ∈ Ioo t v :=
    Ioo_mem_nhdsLT ht
  have seg {l} (hl : l ∈ Ioo t v) : Segment s.glass t l z s.clear := by
    refine ⟨fs ⟨hl.1.le, hl.2.le.trans hv.2⟩, ?_⟩
    rw [uIcc_of_le hl.1.le]
    intro w hw
    by_contra ne
    exact (hw.2.trans_lt hl.2).not_ge (hmin ⟨⟨hw.1, (hw.2.trans hl.2.le).trans hv.2⟩, ne⟩)
  have hcv := (hc hv).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio v))

  -- If exterior, stop just before.
  by_cases hg : 0 < s.airGap (y v)
  · obtain ⟨l, hl, hg⟩ := (left.and (hcv.eventually (hs.airGap_outer_open.mem_nhds hg))).exists
    exact ⟨l, hl.1.le, seg hl, Or.inl (Or.inl hg)⟩

  -- Otherwise on axis; again stop just before, with a channel.
  have ax : X.tail (y v) = focus := by_contra fun ne => hn (hs.clear_airGap (le_of_not_gt hg) ne)
  have ch := channel hd hfade he q (fs hv).good ax (pole hs (fs hv) (clear_nonfocus hx) ax)
  obtain ⟨l, hl, hb, N, h⟩ := (left.and ((hcv.eventually (hb _ ax)).and ch)).exists
  rw [(fs hv).flow_trans ((fs hv).symm.mono (by rw [uIcc_of_ge ht.le]; exact ⟨hl.1.le, hl.2.le⟩))] at h
  exact ⟨l, hl.1.le, seg hl, Or.inr ⟨hb, N, h⟩⟩

/-! ## Direct voice -/

variable {R : ℝ} (hl : s.Lobby R) {q : Port} {x ξ : X 4}
include hl

/-- There's a patch around (q,x) with smooth RHS. -/
def Patch (s : Station c) (q : Port) (x : X 4) :=
  ∃ V, q ∈ V ∧ ∃ D, x ∈ D ∧ Bare s V D (fun _ : Unit => s.alto)

lemma patch (hq : s.Inlet R q) {x} (hx : X.tail x = focus) :
    ∀ᶠ y in 𝓝 x, y ∈ s.clear → Patch s q y := by
  have h := inlet hs hl hq
  obtain ⟨D, hD, hm⟩ := misses s R q hx
  let V := {p | Far s D p}
  have hV : V ∈ 𝓝 q := hm h
  let U := interior (V ∩ {p | s.Query R p})
  let B := interior D ∩ s.clear
  have hu : q ∈ U := mem_interior_iff_mem_nhds.mpr (inter_mem hV h.near)
  have ha : Bare s U B (fun _ : Unit => s.alto) :=
    bare_alto hs hl inter_subset_right (isOpen_interior.inter isOpen_clear) isOpen_interior
      (fun _ hp => (interior_subset hp).2)
      fun _ hp t ht hb => (interior_subset hp).1 t ht (interior_subset hb.1)
  exact Eventually.mono (interior_mem_nhds.mpr hD) fun _ hy hc => ⟨U, hu, B, ⟨hy, hc⟩, ha⟩

/-- Close the argument of `Strung.front`. -/
public theorem front (hq : s.Inlet R q) (hx : x ∈ s.clear)
    (hw : PWF s.direct.family q x ξ) : ChordFront s.glass s.clear q x ξ := by
  obtain ⟨_, h⟩ := strung hs hl
  have a : s.direct.Allowed R q := fun _ => hq
  have p := inlet hs hl hq
  refine h.front a hx hw ?_
  intro z e _ hz
  have hc : Ray.event (x 0) z ∈ s.clear := e.symm ▸ hx
  have gap : s.airGap (Ray.event (x 0) z) ≤ 0 := by
    rw [e]
    exact le_of_not_gt fun g => no_front hs hl _ a (.inl g) hx hw
  obtain ⟨T, hT⟩ := exists_gt (max (x 0) q.time)
  obtain ⟨hT, hT'⟩ := max_lt_iff.mp hT
  obtain ⟨_, hd, _⟩ := hs.exists_deck
  obtain ⟨_, he, hf⟩ := hd.fading hl
  obtain ⟨l, later, seg, h⟩ := end_point hs hc
    (long hs gap hz (stop := fun u => q.time < u) hT.le (fun _ => .inr hT'))
    hd hf he q (fun _ => patch hs hl hq)
  refine ⟨l, later, seg, ?_⟩
  rcases h with h | ⟨b, N, r⟩
  · exact no_front hs hl _ a (h.imp_right fun h => ⟨rfl, h⟩) seg.mem
  · obtain ⟨_, hm, _, hb, _, ha⟩ := b seg.mem
    exact r.no_front hs ha hm hb seg.flows.good.snd_ne (plays_alto p)

/-! ## Interior smoothing (bass and twilight) -/

open ER
variable {A : Type}

/-- Conditions sufficient for propagation on K; in particular we
have a single bare region covering K. -/
public def Layer (s : Station c) (K : Set (X 4)) (T : A → Port → TenF → ℝ) (q : Port) :=
  (∃ V, q ∈ V ∧ ∃ B, K ⊆ B ∧ Bare s V B T) ∧
  ∀ y, 0 < s.airGap y → Dead T q y

section
omit hs hl [c.Ready]
variable {K : Set (X 4)} {T : A → Port → TenF → ℝ}

public lemma Layer.out (h : Layer s K T q) (hx : x ∈ K) (hg : 0 < s.airGap x) :
    ¬ PWF (packReg s.clear T) q x ξ :=
  let ⟨_, m, _, hb, _, a⟩ := h.1
  (h.2 _ hg).no_front isOpen_clear a.p_open a.action m (a.sub (hb hx))

lemma Layer.elliptic (h : Layer s K T q) (hx : x ∈ K) (hw : PWF (packReg s.clear T) q x ξ) :
    (s.glass x).inv.bil ξ ξ = 0 :=
  let ⟨_, m, _, hb, _, a⟩ := h.1
  a.elliptic m (hb hx) hw

lemma Layer.propagate (h : Layer s K T q)
    (seg : Segment s.glass t u z K) (hw : PWF (packReg s.clear T) q (Ray.event t z) ξ)
    (hr : ∃ r : ℝ, ξ = r • Ray.momentum s.glass 0 t z) :
    PWF (packReg s.clear T) q (s.land t z u) (Ray.momentum s.glass 0 u (flow s.glass 0 t u z)) := by
  obtain ⟨_, m, B, hb, _, a⟩ := h.1
  have seg' : Segment s.glass t u z B := seg.subset hb
  obtain ⟨r, rfl⟩ := hr
  have r0 : r ≠ 0 := by rintro rfl; exact hw.1 (zero_smul ℝ _)
  have pw := pw_packReg a.action a.p_open isOpen_clear _ m _ (a.sub seg'.start)
  exact a.propagate m seg' ((front_smul_iff pw r0).mp hw)

/-- Transversality to a ray which reaches outside through K. -/
public lemma Layer.transverse (h : Layer s K T q)
    (seg : Segment s.glass t u z K) (hg : 0 < s.airGap (s.land t z u))
    (hw : PWF (packReg s.clear T) q (Ray.event t z) ξ) :
    ξ ⬝ᵥ Ray.event 1 (rhs s.glass 0 t z) ≠ 0 := by
  intro hz
  have hc := h.elliptic seg.start hw
  exact h.out seg.mem hg (h.propagate seg hw (normal_prop seg.flows.start hc hz))

public lemma smaller (seg : Segment s.glass t u z K) :
    ∃ J, IsCompact J ∧ J ⊆ K ∧ Segment s.glass t u z J :=
  ⟨s.land t z '' uIcc t u,
    isCompact_uIcc.image_of_continuousOn fun _ hv =>
      (seg.flows.mono hv).event_deriv.continuousAt.continuousWithinAt,
    image_subset_iff.mpr seg.stays,
    seg.flows, fun v hv => ⟨v, hv, rfl⟩⟩

end

omit hl in
/-- Interior smoothing in a given direction ξ. Ellipticity suffices in
non-null directions. For null directions, the propagation argument uses:
* an endpoint, and thus a **compact** K, chosen in response to ξ;
* sufficiently late tails that the open channel (if needed) applies. -/
theorem interior_direction {D η} (hd : s.Deck D) (hfade : s.Fading D R η) (he : 0 < η) (q : Port)
    (hx : s.airGap x < 0) (ξ : X 4) :
    ∃ K, IsCompact K ∧ K ⊆ s.clear ∧
    ∃ N,
    ∀ {A : Type} (T : A → Port → TenF → ℝ),
      Layer s K T q → Plays s η (s.Query R q) N T →
        ¬ PWF (packReg s.clear T) q x ξ := by
  have c := hs.clear_inside hx
  by_cases hc : ξ ≠ 0 ∧ (s.glass x).inv.bil ξ ξ = 0
  · let t := x 0
    obtain ⟨p, hp, r, _, hr⟩ := exists_cov_null (temporal_clear c).temporal hc.1 hc.2
    let z : Phase 3 := (X.tail x, p)
    have ex : Ray.event t z = x := by simp [t, z, Ray.event]
    have pilot : s.Pilot t z := ⟨hp, by rwa [ex]⟩
    obtain ⟨u, _, seg, h⟩ := end_point hs (pilot.clear hs) (reach hs pilot)
      hd hfade he q (B := fun _ => True) (fun _ _ => .of_forall fun _ => trivial)
    obtain ⟨K, hK, hsub, a⟩ := smaller seg
    refine ⟨K, hK, hsub, ?_⟩
    have hr : ∃ r : ℝ, ξ = r • Ray.momentum s.glass 0 t z := by
      unfold Ray.momentum
      rw [ex]
      exact ⟨r, hr⟩
    rcases h with (hg | he) | ⟨_, N, h⟩
    · exact ⟨0, fun _ l _ hw =>
        l.out a.mem hg (l.propagate a (by rwa [ex]) hr)⟩
    · contradiction
    · refine ⟨N, fun _ l plays hw => ?_⟩
      obtain ⟨_, m, _, hb, _, ha⟩ := l.1
      exact h.no_front hs ha m (hb a.mem) a.flows.good.snd_ne plays
        (l.propagate a (by rwa [ex]) hr)
  · exact ⟨{x}, isCompact_singleton, singleton_subset_iff.mpr c, 0,
      fun _ l _ hw => hc ⟨hw.1, l.elliptic rfl hw⟩⟩

public theorem bass_layer {K} (hK : K ⊆ s.clear) (e : s.U →L[ℝ] ℝ) :
    Layer s K (fun (_ : Unit) _ φ => e (s.bass φ)) q :=
  ⟨⟨univ, trivial, _, hK, bare_bass hs hl e⟩, fun _ hg => dead_bass hs e hg⟩

/-- In particular, unstable wavefront lies over the horizon. -/
public theorem bass_edge (e : s.U →L[ℝ] ℝ) (hx : x ∈ s.clear)
    (hw : PWF (Listener.family (some e)) q x ξ) : s.airGap x = 0 := by
  rcases lt_trichotomy (s.airGap x) 0 with hg | he | hg
  · obtain ⟨_, hd, _⟩ := hs.exists_deck
    obtain ⟨_, he, hf⟩ := hd.fading hl
    obtain ⟨_, _, hK, _, nf⟩ := interior_direction hs hd hf he q hg ξ
    exact (nf _ (bass_layer hs hl hK e) (plays_bass _) hw).elim
  · exact he
  · exact ((bass_layer hs hl Subset.rfl e).out hx hg hw).elim

/-! ## Taking late tails -/

omit hs hl [c.Ready] in
public lemma uniform {A B : Type} [TopologicalSpace A] {K : Set A} (hc : IsCompact K)
    {P : A → B → Prop} {f : Filter B}
    (h : ∀ a ∈ K, ∀ᶠ z : A × B in 𝓝 a ×ˢ f, P z.1 z.2) :
    ∀ᶠ b in f, ∀ a ∈ K, P a b := by
  obtain ⟨U, hu, V, hv, e⟩ := mem_prod_iff.mp (hc.mem_nhdsSet_prod_of_forall h)
  exact (eventually_mem_set.mpr hv).mono fun b hb a ha =>
    e (show (a, b) ∈ U ×ˢ V from ⟨subset_of_mem_nhdsSet hu ha, hb⟩)

variable {D : Wedge.Drum} {η : ℝ} (hf : s.Fading D R η) (he : 0 < η)
include hf he

public theorem night_pw (hq : s.Inlet R q) (N) (hx : x ∈ s.clear) :
    PWAt (packReg s.clear (s.twilight η N)) q x :=
  pw_packReg (twilight_param (V := {q | s.direct.Allowed R q}) (fun _ h => inlet hs hl (h rfl)) hf he _)
    (venue hs hl s.direct) isOpen_clear _ (fun _ => hq) _ hx

/-- On any given compact piece of the clear region, we can propagate
the joint wavefront of the family indexed by n ≥ N, once N is large
enough for all the rays to miss a neighborhood of that piece. -/
public theorem night_layer (hq : s.Inlet R q) {K} (hc : IsCompact K) (hk : K ⊆ s.clear) :
    ∀ᶠ N in atTop, Layer s K (s.twilight η N) q := by
  obtain ⟨C, hc, kn, cs⟩ := exists_compact_between hc isOpen_clear hk
  have h := inlet hs hl hq
  obtain ⟨U, hu, I, hi, a⟩ := mem_prod_iff.mp (Aerial.miss h hc cs)
  obtain ⟨L, b⟩ := mem_atTop_sets.mp hi
  filter_upwards [eventually_ge_atTop L] with N hN
  refine ⟨⟨interior (U ∩ {q | s.Query R q}), mem_interior_iff_mem_nhds.mpr (inter_mem hu h.near),
    _, kn, bare_twilight hs hl hf he N (interior_subset.trans cs) isOpen_interior isOpen_interior
      (fun _ hp => (interior_subset hp).2) ?_⟩, fun _ hg => dead_twilight hs h hg η N⟩
  exact fun p hp n hn t _ ht =>
    a (show (p, n) ∈ U ×ˢ I from ⟨(interior_subset hp).1, b n (hN.trans hn)⟩) t (interior_subset ht)

/-- Once the tail cutoff is late enough (depending on q and x),
no wavefront over x at all. -/
public theorem night_start (hd : s.Deck D) (hq : s.Inlet R q) (hx : s.airGap x < 0) :
    ∀ᶠ N in atTop, ∀ ξ, ¬ PWF (packReg s.clear (s.twilight η N)) q x ξ := by
  have pw (N) := night_pw hs hl hf he hq N (hs.clear_inside hx)
  suffices H : ∀ᶠ N in atTop, ∀ ξ ∈ Metric.sphere 0 1, ¬ PWF (packReg s.clear (s.twilight η N)) q x ξ by
    exact H.mono fun N a ξ hw => a (‖ξ‖⁻¹ • ξ)
      (by simp [norm_smul, hw.ne_zero])
      ((front_smul_iff (pw N) (by simpa using hw.ne_zero)).mpr hw)

  -- For each ξ, interior_direction and night_layer let us pick
  -- a tail with no wavefront at ξ; then none near ξ; then the
  -- same remains true if we pass to later tails. Use compactness.
  apply uniform (isCompact_sphere _ _)
  intro ξ hξ
  have h := inlet hs hl hq
  obtain ⟨_, hc, hk, L, r⟩ := interior_direction hs hd hf he q hx ξ
  obtain ⟨M, ly, le⟩ := ((night_layer hs hl hf he hq hc hk).and (eventually_ge_atTop L)).exists
  have nf := r _ ly (plays_twilight h le)
  have nt : ∀ᶠ ζ in 𝓝 ξ, ¬ PWF (packReg s.clear (s.twilight η M)) q x ζ :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      (not_front_near nf (by rintro rfl; simp at hξ))
  filter_upwards [tendsto_fst.eventually nt, tendsto_snd.eventually (eventually_ge_atTop M)]
    with z hz le hfr
  exact hz (Front.of_reindex (g := fun n : Ici z.2 => ⟨n, le.trans n.2⟩) hfr (pw M))

end Face

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
