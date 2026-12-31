module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Transition
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Patch

/-!
# Rank surgery: building the degree barrier

Cf. Xf2.2, Xl (also Ag). Over a family, work in a small sleeve: the
actual metrics may be perturbed within it. We show:

* If the criterion for surgery (the program-success locus is thin on each
  continuously selected sheet) holds there, we get a 'bad' family with the
  degree-blocking condition of `Rig.Mirror.Bad`.

Only the center of the sleeve has to support the infinite-rank argument.
And the finite-dimensional box is an arbitrary *test* for the barrier,
not a box we impose on the original parameters. For each test in turn,
`Sleeve.avoid` gets the perturbation avoiding the sheet. In the full
setting (no pin test) we retain degree directly on the box; the
`wall` is just the set of good points in the sleeve.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open Cal SmoothBranching.Hb Branching.Cyl SmoothBranching.Cyl Set Filter TopologicalSpace
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances

variable {X : Type} (d : Patch X)

section
variable [SiteCore]

/-- What we know at wall points; in particular the period is fixed. -/
structure Ticket (φ : Farm) (x : X) (s : Shell) : Prop where
  mem : x ∈ d.K
  on_ : d.On x s
  period : s.p = d.p
  isCd : IsCd d.j s.g
  isCd_f : IsCd d.j s.f
  dwells : Dwells φ d.r s

/-- Sufficient criterion for a barrier, expressed locally on converging
families of program successes at points with a ticket. -/
def Thin (φ : Farm) (h n : ℕ) (P : X → Shell → Program → Prop) : Prop :=
  ∀ x q₀, d.Ticket φ x (d.s x) → P x (d.s x) q₀ →
    ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
      (s : ι → Shell) (q : ι → Program),
      TendsCOn d.j l (Shell.g ∘ s) (d.s x).g Cyl.X →
      TendsCOn d.j l (Shell.f ∘ s) (d.s x).f Cyl.X →
      Tendsto q l (𝓝 q₀) →
      (∀ᶠ i in l, ∃ y, d.Ticket φ y (s i) ∧ P y (s i) (q i)) →
      Probe.Thin (cutAll d.r) d.p n h (d.s x).g (map (Shell.g ∘ s) l)

variable [TopologicalSpace X]

/-- The data the barrier argument needs, slightly weaker than a placement
patch for use on the raw crossing too. `n` is probe order, `d.j` is sleeve
order, `h` is restored order. -/
structure Ready (φ : Farm) (h n : ℕ) : Prop where
  farm : φ.Valid
  compact : IsCompact d.K
  cont : ContinuousOn d.pin d.K
  pos : 0 < d.p
  radius : 0 < d.η
  period : ∀ x ∈ d.K, (d.s x).p = d.p
  dwells : ∀ x ∈ d.K, Dwells φ d.r (d.s x)
  tracks : Tracks (d.j + Probe.toll) d.K (Shell.g ∘ d.s)
  tracks_f : Tracks (d.j + Probe.toll) d.K (Shell.f ∘ d.s)
  damp : ∀ x ∈ d.K, Damping.Damped (h + Probe.toll) (d.s x).g
  high : φ.j ≤ d.j
  core : Render.coreLevel ≤ n
  range : d.j ∈ Icc n h

end

/-! ## The basic sleeve and its continuity -/

abbrev Pair := X × Probe.Cell d.p d.j

def shell (z : d.Pair) : Shell := (d.s z.1).move z.2.val

def highLift (x : X) := Cyc.lift d.p (d.j + Probe.toll) (d.s x).g

def center (x : X) : d.Pair :=
  (x, Cyc.lower (Nat.le_add_right _ _) (d.highLift x))

lemma lowerC {ι : Type} {l : Filter ι} {f : ι → Fabric} {g : Fabric}
    {j k : ℕ} (h : TendsCOn j l f g Cyl.X) (hk : k ≤ j) :
    TendsCOn k l f g Cyl.X :=
  fun _ hx => (h _ hx).of_le (by exact_mod_cast hk)

variable [TopologicalSpace X] [SiteCore] {φ : Farm} {h n : ℕ} {x : X}

omit [SiteCore] in
lemma shell_tracks (S : Set d.Pair) : Tracks d.j S (Shell.g ∘ d.shell) :=
  fun _ _ => Cyc.tends continuous_snd.continuousWithinAt

namespace Ready

variable {d} (r : d.Ready φ h n)
include r

lemma highLift_val (hx : x ∈ d.K) : (d.highLift x).val = (d.s x).g := by
  have hd := (r.dwells x hx).header
  exact Cyc.val_lift r.pos (r.period x hx ▸ hd.echo)
    ⟨hd.isCd.at_zero, fun hy => (r.tracks x hx _ hy).contDiffAt⟩

lemma cont_highLift : ContinuousOn d.highLift d.K :=
  fun _ hx => (Cyc.tendsto_iff r.pos).mpr
    ((r.tracks.congr fun _ hy => (r.highLift_val hy).symm) _ hx)

lemma center_val (hx : x ∈ d.K) : (d.center x).2.val = (d.s x).g :=
  (Cyc.val_lower ..).trans (r.highLift_val hx)

lemma shell_center (hx : x ∈ d.K) : d.shell (d.center x) = d.s x := by
  rw [shell, r.center_val hx]
  exact Shell.move_self _

lemma cont_center : ContinuousOn d.center d.K :=
  continuousOn_id.prodMk ((Cyc.lower _).continuous.comp_continuousOn r.cont_highLift)

variable {z : d.Pair}

lemma shell_period (hz : z.1 ∈ d.K) : (d.shell z).p = d.p :=
  r.period _ hz

lemma coated (hz : z.1 ∈ d.K) : Coated φ (d.shell z) :=
  (r.dwells _ hz).header.coated.move (by rw [r.period _ hz]; exact z.2.echo)
    (z.2.isCd.of_le (by exact_mod_cast r.high))

lemma shell_tracks_f {S : Set d.Pair} (hs : MapsTo Prod.fst S d.K) :
    Tracks d.j S (Shell.f ∘ d.shell) :=
  have hj := Nat.le_add_right d.j Probe.toll
  have hf := (r.tracks_f.of_le hj).pull continuous_fst.continuousOn hs
  have hg := (r.tracks.of_le hj).pull continuous_fst.continuousOn hs
  fun _ hz => (hf _ hz).add ((d.shell_tracks S _ hz).sub (hg _ hz))

lemma strong {S : Set d.Pair} (hs : MapsTo Prod.fst S d.K) (hz : z ∈ S) :
    StrongShell φ (𝓝[S] z) d.shell (d.shell z) where
  same := eventually_mem_nhdsWithin.mono fun _ hy =>
    (r.shell_period (hs hy)).trans (r.shell_period (hs hz)).symm
  coated := eventually_mem_nhdsWithin.mono fun _ hy => r.coated (hs hy)
  tends := lowerC (d.shell_tracks S z hz) r.high
  tends_f := lowerC (r.shell_tracks_f hs z hz) r.high

end Ready

/-! ## Corridor -/

def domain : Set d.Pair :=
  {z | z.1 ∈ d.K ∧ Render.Reg (cutAll d.r) d.p (d.shell z).g}

structure Good (φ : Farm) (z : d.Pair) : Prop where
  mem : z.1 ∈ d.K
  dist_lt : dist z.2 (d.center z.1).2 < d.η
  dwells : Dwells φ d.r (d.shell z)

namespace Ready

variable {d} (r : d.Ready φ h n) {z : d.Pair}
include r

lemma good_center (hx : x ∈ d.K) : d.Good φ (d.center x) where
  mem := hx
  dist_lt := by simpa [center] using r.radius
  dwells := by rw [r.shell_center hx]; exact r.dwells _ hx

variable [SiteBridge]

lemma domain (hg : d.Good φ z) : z ∈ d.domain :=
  ⟨hg.mem, r.shell_period hg.mem ▸ hg.dwells.reg⟩

lemma on_good (hg : d.Good φ z) : d.On z.1 (d.shell z) :=
  ⟨z.2, by rw [← r.center_val hg.mem, Cyc.lift_val]; exact hg.dist_lt, (r.domain hg).2, rfl⟩

lemma near (hg : d.Good φ z) : ∀ᶠ y in 𝓝[d.domain] z, d.Good φ y := by
  have hs : MapsTo Prod.fst d.domain d.K := fun _ h => h.1
  have hz := r.domain hg
  have hf : Tendsto Prod.fst (𝓝[d.domain] z) (𝓝[d.K] z.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin hs
  have hc := (r.cont_center _ hg.mem).tendsto.comp hf
  have hd := (continuous_snd.continuousWithinAt.tendsto.dist hc.snd_nhds).eventually
    (gt_mem_nhds hg.dist_lt)
  have hm : ∀ᶠ y in 𝓝[d.domain] z, y ∈ d.domain := eventually_mem_nhdsWithin
  have ht := r.strong hs hz
  have hw : ∀ᶠ y in 𝓝[d.domain] z, Dwells φ d.r (d.shell y) := by
    filter_upwards [hm, hg.dwells.strong ht] with y hy h
    exact h hy.2.vac
  filter_upwards [hm, hd, hw] with y hy d w
  exact ⟨hy.1, d, w⟩

lemma width [MetrizableSpace X] : ∃ ε > 0, ∀ z ∈ d.domain,
    dist z.2 (d.center z.1).2 < ε → d.Good φ z := by
  let := metrizableSpaceMetric X
  have hc := r.compact.image_of_continuousOn r.cont_center
  have ht : {z | z ∈ d.domain → d.Good φ z} ∈ 𝓝ˢ (d.center '' d.K) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact eventually_nhdsWithin_iff.mp (r.near (r.good_center hx))
  obtain ⟨ε, hε, h⟩ := (Metric.mem_nhdsSet_iff hc).mp ht
  refine ⟨ε, hε, fun z hz hd =>
    h (Metric.mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ hz.1, ?_⟩) hz⟩
  rw [Prod.dist_eq]
  exact max_lt (by simpa [center] using hε) hd

end Ready

def wall (φ : Farm) : Set d.Pair := {z | d.Good φ z}

variable [SiteBridge]

namespace Ready

variable {d} (r : d.Ready φ h n)
include r

lemma ticket {z : d.Pair} (hz : z ∈ d.wall φ) : d.Ticket φ z.1 (d.shell z) := by
  have hg : d.Good φ z := hz
  have hp := r.shell_period hg.mem
  have hf := r.shell_tracks_f (S := d.wall φ) (fun _ hy => Good.mem hy) z hz
  exact {
    mem := hg.mem
    on_ := r.on_good hg
    period := hp
    isCd := z.2.isCd
    isCd_f := ⟨hg.dwells.header.isCd_f.at_zero, fun hx => (hf _ hx).contDiffAt⟩
    dwells := hg.dwells }

end Ready

open Bad (box)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! ## Avoiding a sheet above a finite-dimensional test -/

variable {P : X → Shell → Program → Prop}

def attach (e : Y → X) (v : Y × Probe.Cell d.p d.j) : d.Pair := (e v.1, v.2)

namespace Ready

variable {d} (r : d.Ready φ h n) (ht : d.Thin φ h n P)
    {Q : Set Y} {e : Y → X}
    {S C : Set (Y × Probe.Cell d.p d.j)}
include r ht

omit [NormedSpace ℝ Y] in
lemma sheet_thin (he : ContinuousOn e Q) (hm : MapsTo e Q d.K)
    (hc : IsClosed C)
    (hs : S = {v ∈ C | v.1 ∈ Q ∧ d.attach e v ∈ d.wall φ})
    {q : Y × Probe.Cell d.p d.j → Program}
    (hq : ContinuousOn q S)
    (hp : ∀ v ∈ S, P (e v.1) (d.shell (d.attach e v)) (q v))
    (y : Y) (hy : y ∈ Q) :
    Probe.Thin (cutAll d.r) d.p n h (d.highLift (e y)).val
      (map (fun v => v.2.val) (𝓝[S] (y, (d.center (e y)).2))) := by
  subst S
  let S := {v ∈ C | v.1 ∈ Q ∧ d.attach e v ∈ d.wall φ}
  let w := (y, (d.center (e y)).2)
  by_cases hb : 𝓝[S] w = ⊥
  · exact .inl (by rw [hb, map_bot])
  have : (𝓝[S] w).NeBot := ⟨hb⟩
  have hx := hm hy
  have ha : Tendsto (d.attach e) (𝓝[S] w) (𝓝 (d.center (e y))) :=
    ((he y hy).tendsto.comp (continuous_fst.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => h.2.1))).prodMk_nhds continuous_snd.continuousWithinAt
  have hv : ∀ᶠ v in 𝓝[S] w, v ∈ S := eventually_mem_nhdsWithin
  have hg : d.center (e y) ∈ d.wall φ :=
    r.good_center hx
  have hw : w ∈ S :=
    ⟨hc.mem_of_tendsto continuousWithinAt_id (hv.mono fun _ h => h.1), hy, hg⟩
  have hl := tendsto_nhdsWithin_iff.mpr
    ⟨ha, hv.mono fun _ h => h.2.2⟩
  rw [r.highLift_val hx]
  refine ht (e y) (q w) ?_ ?_ (d.shell ∘ d.attach e) q ?_ ?_ (hq w hw) ?_
  · rw [← r.shell_center hx]
    exact r.ticket hg
  · rw [← r.shell_center hx]
    exact hp w hw
  · rw [← r.shell_center hx]
    exact fun _ h => (d.shell_tracks _ _ hg _ h).reindex hl
  · rw [← r.shell_center hx]
    exact fun _ h => (r.shell_tracks_f (fun _ hz => Good.mem hz) _ hg _ h).reindex hl
  · exact hv.mono fun _ h => ⟨_, r.ticket h.2.2, hp _ h⟩

variable [MetrizableSpace X]

lemma avoid [FiniteDimensional ℝ Y] [Probe.Sleeve]
    (hk : IsCompact Q) (he : ContinuousOn e Q) (hm : MapsTo e Q d.K)
    (hc : IsClosed C)
    (hs : S = {v ∈ C | v.1 ∈ Q ∧ d.attach e v ∈ d.wall φ})
    {q : Y × Probe.Cell d.p d.j → Program}
    (hq : ContinuousOn q S)
    (hp : ∀ v ∈ S, P (e v.1) (d.shell (d.attach e v)) (q v)) :
    ∃ u : Y → Probe.Cell d.p d.j, ContinuousOn u Q ∧
      ∀ y ∈ Q, d.Good φ (e y, u y) ∧ (y, u y) ∉ S := by
  obtain ⟨ε, hε, hw⟩ := r.width
  obtain ⟨u, hu, hv⟩ := Probe.Sleeve.avoid r.pos r.core r.range.1 r.range.2 hk
    (r.cont_highLift.comp he hm)
    (fun y hy => by
      have hx := hm hy
      rw [Function.comp_apply, r.highLift_val hx]
      exact ⟨r.period _ hx ▸ (r.dwells _ hx).reg, r.damp _ hx⟩)
    (r.sheet_thin ht he hm hc hs hq hp) hε
  refine ⟨u, hu, fun y hy => ?_⟩
  obtain ⟨hr, hd, hs⟩ := hv y hy
  exact ⟨hw _ ⟨hm hy, hr⟩ hd, hs⟩

end Ready

variable [MetrizableSpace X]

/-! ## Putting the barrier on the standard parameter space -/

def barrier (φ : Farm) (i : d.Pair → Param) (g : Param → d.Pair) : Bad X where
  T := i '' d.wall φ
  σ t := (g t).1
  shell t := d.shell (g t)

namespace Ready

variable [Probe.Sleeve] {d}
    (r : d.Ready φ h n) (ht : d.Thin φ h n P)
include r ht

lemma stop {i : d.Pair → Param} {g : Param → d.Pair}
    (hi : Continuous i) (hg : Function.LeftInverse g i) :
    (d.barrier φ i g).Stop d.K d.pin P := by
  rintro Y _ _ _ B hne hk hb e he hm hep W ⟨C, hc, rfl⟩ q hq hp
  let Q := box B
  have hQ : IsCompact Q := isCompact_Icc.prod hk
  -- Pull the sheet back
  let f := fun v => (v.1, i (d.attach e v))
  have hf : ContinuousOn f (Prod.fst ⁻¹' Q) :=
    continuousOn_fst.prodMk (hi.comp_continuousOn
      ((he.comp continuousOn_fst (mapsTo_preimage ..)).prodMk continuousOn_snd))
  let D := Prod.fst ⁻¹' Q ∩ f ⁻¹' C
  have hd : IsClosed D :=
    hf.preimage_isClosed_of_isClosed (hQ.isClosed.preimage continuous_fst) hc
  let S := {v ∈ D | v.1 ∈ Q ∧ d.attach e v ∈ d.wall φ}
  have hσ (z : d.Pair) : (d.barrier φ i g).σ (i z) = z.1 :=
    congrArg Prod.fst (hg z)
  have hs : MapsTo f S ((d.barrier φ i g).total Q e ∩ C) :=
    fun _ hv => ⟨⟨hv.2.1, mem_image_of_mem _ hv.2.2, hσ _⟩, hv.1.2⟩
  have hcq := hq.comp (hf.mono (fun _ h => h.2.1)) hs
  have hpq (v) (hv : v ∈ S) : P (e v.1) (d.shell (d.attach e v)) ((q ∘ f) v) := by
    have hh : (d.barrier φ i g).shell (f v).2 = d.shell (d.attach e v) :=
      congrArg d.shell (hg _)
    rw [← hh]
    exact hp _ (hs hv)
  -- Avoid it and take degree
  obtain ⟨u, hu, hv⟩ := r.avoid ht hQ he hm hd rfl hcq hpq
  have hf : Force Q Q id :=
    .start hQ ((nonempty_Icc.mpr (by norm_num)).prod hne) ((convex_Icc ..).prod hb)
  refine ⟨Q, subset_rfl, hf.snd, _, hi.comp_continuousOn (he.prodMk hu),
    fun _ hy => mem_image_of_mem _ (hv _ hy).1, fun y hy => ⟨hσ _, fun hw => ?_⟩⟩
  exact (hv y hy).2 ⟨⟨hy, hw.2⟩, hy, (hv y hy).1⟩

omit [SiteCore] [SiteBridge] [Probe.Sleeve] r ht in
private lemma embed [SecondCountableTopology X] [Nonempty X] :
    ∃ (i : X → Param) (g : Param → X),
      Continuous i ∧ Function.LeftInverse g i ∧ ContinuousOn g (Set.range i) := by
  let := metrizableSpaceMetric X
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let i : X → Param := fun x n => (e x n).val
  have hi : Topology.IsEmbedding i :=
    (Topology.IsEmbedding.piMap fun _ => .subtypeVal).comp he
  have hg := Function.leftInverse_invFun hi.injective
  refine ⟨_, _, hi.continuous, hg, hi.continuousOn_iff.mpr (continuousOn_id.congr ?_)⟩
  rintro _ ⟨x, rfl⟩
  exact congrArg i (hg x)

lemma jam [SecondCountableTopology X] [Nonempty X] {k : ℕ} (hk : k ≤ d.j) :
    ∃ b : Bad X, b.Legal φ d.r d.p k d.K d.pin P ∧
      ∀ y ∈ b.T, d.On (b.σ y) (b.shell y) := by
  have : SecondCountableTopology (Probe.Cell d.p d.j) := Cyc.secondCountable r.pos
  obtain ⟨i, g, hi, hg, hc⟩ := embed (X := d.Pair)
  let b := d.barrier φ i g
  have hm : MapsTo g b.T (d.wall φ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hg z).symm ▸ hz
  have hg' : ContinuousOn g b.T := hc.mono (image_subset_range ..)
  refine ⟨b, ?_, fun _ hy => r.on_good (hm hy)⟩
  exact {
    maps := fun _ hy => (Good.mem (hm hy))
    cont := hg'.fst
    period := fun _ hy => r.shell_period (Good.mem (hm hy))
    header := fun _ hy => (Good.dwells (hm hy)).header
    tracks := ((d.shell_tracks _).pull hg' hm).of_le hk
    tracks_f := ((r.shell_tracks_f (fun _ hz => Good.mem hz)).pull hg' hm).of_le hk
    stop := r.stop ht hi hg }

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Patch
