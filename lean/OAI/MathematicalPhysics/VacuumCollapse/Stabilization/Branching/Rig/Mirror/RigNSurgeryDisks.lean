module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.SafetyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header.StrongMarks
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header.RigNSurgerySeed
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror

/-!
# Rank surgery: getting the disks

Xf2, Xl. We apply surgery first to the raw host just for
restoration; then to a placement challenge for the full calibration
(up to the tier in question). At center successes
we have clearance. Thus the Hessian criterion for surgery; if we cannot
get a rank disk (even in a sleeve) we can avoid the successes and thus
get the degree barrier. Key here: recovering dial coordinates at nearby
successes, so the criterion applies on each sheet used in the degree
test. This does not require the whole success locus to be closed.

We assemble the argument with the order choices to give `MirrorAPI`.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open SmoothBranching SmoothBranching.Rig

open Cal SmoothBranching.Hb Branching.Cyl SmoothBranching.Cyl Set Filter TopologicalSpace
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances

/-- Probe and sleeve orders and restoration hypotheses here are fixed.
We will set the thresholds later. -/
structure Fit [SiteCore] (φ : Farm) (h J n : ℕ) : Prop where
  core : Render.coreLevel ≤ n
  high : φ.j ≤ n
  low : n ≤ J
  le : J ≤ h
  tests {r s} : Dwells φ r s → IsCd J s.g →
    Rank.Tests (cutAll r) s.p n s.g (Flight.rate φ.θ.S)
  damp {r s} : Dwells φ r s → Damping.Damped (h + Probe.toll) s.g

variable {φ : Farm} {h J n : ℕ} {r : ℝ}
    {s : Shell}

variable [SiteCore]

section
open SmoothBranching.Extensions
variable [SiteBridge]

/-! ## The raw host -/

lemma raw_disk (hs : Dwells φ 0.2019 s) (hf : s.g = s.f)
    {v : Probe.Cell s.p h} (hv : v.val = s.g) :
    Host φ h :=
  ⟨s, fun _ => v, hs, hf, hv, contDiffAt_const, .of_forall fun _ => hv.symm ▸ hs.reg⟩

omit [SiteCore] [SiteBridge] in
/-- Thin criterion with no rank requirement: restoration itself is ruled out. -/
private lemma thin_low {α : ℝ} {p : ℕ} {g : Fabric} {l : Filter Fabric}
    (hl : ∀ᶠ g' in l, ¬∃ v : Probe.Cell p h, v.val = g') : Probe.Thin α p n h g l := by
  have ha : Probe.Active α p n (fun _ (_ _ : ℝ) => (0 : Empty → ℝ)) g 0 0 := by
    refine ⟨contDiffAt_const, fun r _ _ => ContinuousLinearMap.ext fun x => ?_⟩
    rw [show x = 0 from Subsingleton.elim .., map_zero, map_zero]
  refine .intro ha fun _ hV => hl.mono fun _ hg => ⟨_, mem_of_mem_nhds hV, ?_⟩
  rintro ⟨_, hw, -⟩
  exact hg ⟨_, hw⟩

lemma raw_thin (hn : ¬Host φ h)
    {X : Type} (d : Patch X) (hr : d.r = 0.2019)
    (clean : ∀ x ∈ d.K, (d.s x).g = (d.s x).f) :
    d.Thin φ h n (fun _ _ _ => True) := by
  intro x q _ _ ι l _ v _ _ _ _ hv
  refine thin_low (eventually_map.mpr ?_)
  filter_upwards [hv] with i hi
  obtain ⟨y, ht, -⟩ := hi
  have he : (v i).g = (v i).f := by
    obtain ⟨_, _, _, e⟩ := ht.on_
    rw [e, Shell.move_g, Shell.move_f, ← clean y ht.mem, add_sub_cancel]
  rw [← ht.period]
  rintro ⟨_, hw⟩
  exact hn (raw_disk (hr ▸ ht.dwells) he hw)

variable [Probe.Sleeve]

lemma host (hf : Fit φ h J n) {k : ℕ} (hk : J + Probe.toll ≤ k)
    (hc : Stabilization.RawHost φ k) : Host φ h := by
  by_contra hn
  obtain ⟨s, hd, he, hk'⟩ := hc
  let d : Patch ℝ := {
    K := Icc (-1) 1
    pin := id
    p := s.p
    s := fun _ => s
    j := J
    η := 1
    r := 0.2019 }
  have seed (x) : Dwells φ 0.202 (d.s x) := hd
  have ht : Tracks k d.K (Shell.g ∘ d.s) :=
    fun _ _ _ hz => (hk'.contDiffAt hz).tendsCAt
  have r : d.Ready φ h n := {
    farm := hd.header.farm
    compact := isCompact_Icc
    cont := continuousOn_id
    pos := hd.header.p_pos
    radius := zero_lt_one
    period := fun _ _ => rfl
    dwells := fun x _ => (seed x).mono (by norm_num [d]) (by norm_num [d])
    tracks := ht.of_le hk
    tracks_f := (ht.of_le hk).congr fun _ _ => he
    damp := fun x _ => hf.damp (seed x)
    high := hf.high.trans hf.low
    core := hf.core
    range := ⟨hf.low, hf.le⟩ }
  obtain ⟨b, hb, -⟩ := r.jam (raw_thin hn d rfl (fun _ _ => he)) le_rfl
  -- Every point is forbidden on the constant sheet!
  obtain ⟨A, ha, hF, u, -, hu, hv⟩ := hb.stop ({0} : Set ℝ) (singleton_nonempty _)
    isCompact_singleton (convex_singleton _) Prod.fst continuousOn_fst
    (fun _ hy => hy.1) (fun _ _ => rfl) _
    ⟨univ, isClosed_univ, rfl⟩ (fun _ => default) continuousOn_const (fun _ _ => trivial)
  obtain ⟨x, hx⟩ := hF.nonempty
  exact (hv x hx).2 ⟨⟨ha hx, hu hx, (hv x hx).1⟩, trivial⟩

end

/-! ## Placements -/

variable {m : Brief} {t : Tier}

lemma Brief.Valid.loss (hv : m.Valid) (t : Tier) (p : ℕ) :
    (m.job t p).loss + 10 ≤ m.order := by
  cases t <;> simp [order, job, Job.loss, Job.depth, depth, hv.J] <;> omega

omit [SiteCore] in
lemma Brief.high (m : Brief) : m.φ.j ≤ m.order :=
  Nat.le_add_right ..

omit [SiteCore] in
lemma small_house :
    interior gatehouse ⊆ {y | rad (sp y) < Geometry.Sector.R} :=
  fun y hy => lt_of_lt_of_le
    (show rad (sp y) < 0.112 from interior_subset (s := gatehouse) hy)
    (show (0.112 : ℝ) ≤ _ by norm_num [Geometry.Sector.R])

lemma house_sliced [HeaderFace] (hs : Header φ r s) :
    ∀ y ∈ interior gatehouse, Sliced (s.i y) :=
  fun y hy => (hs.setting.setup.reg y ⟨trivial, rad_nonneg _, le_of_lt (small_house hy)⟩).sliced

abbrev Target (s : Shell) (seed : Bichar.Phase) : Prop :=
  Frame.Safe s.P s.rev.i seed (s.rev.red 0) gatehouse

lemma Target.strong [HeaderWorld] [HeaderStrong] [HeaderFace] [Frame.ReadingAPI]
    {seed} (ht : Target s seed)
    (hs : Header φ r s) {ι : Type} {l : Filter ι} {v : ι → Shell}
    (hv : StrongShell φ l v s) :
    ∀ᶠ i in l, Target (v i) seed :=
  hs.rev.safe_strong hv.rev isOpen_gatehouse
    (isOpen_gatehouse.interior_eq ▸ small_house) ht

/- Use a period equality to transport to a disk with the site's natural job. -/

omit [SiteCore] in
lemma disk_mk {a : Site} {p : ℕ} (hp : p = a.p)
    {d : Dials} {x : Dials.X (m.job t p)} {b : Dials.A (m.job t p)}
    (hw : d.kit.Works (m.job t p) m.θ.S)
    (hm : d.Mounted (m.job t p) gatehouse a.g x b a.program)
    {seed} (ht : Target a.shell seed)
    (hd : Probe.Disc (cutAll r) p h
      (fun g => d.eval (m.job t p) (Dials.revRates (m.job t p) seed) g x) a.g b) :
    Disk m.φ r h (m.job t a.p) a := by
  subst p
  exact ⟨_, _, _, _, rfl, hw, hm, ht, hd⟩

omit [SiteCore] in
private lemma event_logic [MarkAPI] {j : Job} {g : Bichar.Met} {p : Program}
    (hm : IsMarked j g p) {k : Code.Gate} (hk : k ∈ j.c.emitters) :
    p.event (outCord k) = logicEvent p.knob k := by
  obtain ⟨z, r, hc, hr⟩ := hm.realized
  have hw : outCord k ∈ j.c.cords := j.c.arm_mem_cords.mpr (j.c.away_mem_arms.mpr hk)
  obtain ⟨hg, hn⟩ := j.c.mem_emitters.mp hk
  have h : logicEvent z k = logicEvent p.knob k :=
    congrArg₂ tx (hr.compatible _ (j.mem_keys.mpr (.inr hg)) id)
      (funext fun _ => hr.compatible _ (j.mem_keys.mpr (.inr hk)) id)
  rw [← MarkAPI.event hc.toValid.basic hr hw, ← h]
  exact ite_eq_right hn

lemma Assets.clearance [SiteBridge] [HeaderWorld] [HeaderFace] [ClearanceAPI] [MarkAPI]
    {a : Site} (ha : Assets m t a) {r' : ℝ}
    (hc : Rank.Tests (cutAll r) a.p n a.g (Flight.rate m.θ.S))
    (hs : Header m.φ r' a.shell)
    (hd : Dwells m.φ r a.shell) (hr : r < r') :
    ∃ seed shield, Target a.shell seed ∧
      Rank.Extra (cutAll r) a.p n a.g (Dials.revRates (m.job t a.p) seed) shield ∧
      Rank.Clearance (cutAll r) a.p a.g (Flight.rate m.θ.S) (m.job t a.p) a.program shield := by
  have hl : 0.182 ≤ r := le_trans (by norm_num : (0.182 : ℝ) ≤ 0.193) hd.header.r_lo
  obtain ⟨_, h⟩ := ha.safety
  obtain ⟨hb, hj⟩ := ClearanceAPI.joint hs hl hr ha.clean rfl
    ha.marked.marks ha.marked.geo ha.ports.bridge
    (fun _ k hk => event_logic ha.marked.marks hk ▸ ha.ports.logic k hk)
    (fun _ => ⟨_, h.valid hs⟩)
  refine ⟨a.shell.rev.red 0, _, ?_,
    hc.opposite rfl (cutAll_pos _) hd.rev.reg hs.rev.frame_red hb, hj⟩
  exact hs.rev.safe_red (fun _ hz =>
    lt_trans hz (by norm_num : (0.104 : ℝ) < 0.112))

namespace Patch.Ticket

variable [HeaderFace] [GraphPersistenceAPI]
    {X : Type} {p : Patch X} {x : X} {q : Program}

lemma active [SiteBridge] [HeaderWorld] [ClearanceAPI] [MarkAPI]
    (ht : p.Ticket m.φ x s)
    (ha : Assets m t ⟨s, q, default⟩)
    (hc : Rank.Tests (cutAll p.r) s.p n s.g (Flight.rate m.θ.S))
    {r' : ℝ} (hs : Header m.φ r' s) (hr : p.r < r')
    (hn : (m.job t s.p).loss + 10 ≤ n) :
    ∃ d : Dials, ∃ y b seed, Target s seed ∧ d.kit.Works (m.job t s.p) m.θ.S ∧
      d.Mounted (m.job t s.p) gatehouse s.g y b q ∧
      Probe.Active (cutAll p.r) s.p n
        (d.eval (m.job t s.p) (Dials.revRates (m.job t s.p) seed)) s.g y b := by
  obtain ⟨seed, _, hd, hx, hj⟩ := ha.clearance hc hs ht.dwells hr
  have hprotect : protectedRays m.c s.i q ⊆ interior gatehouse := by
    rw [isOpen_gatehouse.interior_eq]
    intro y hy
    have hh : rad (sp y) < 0.104 := hs.protected_lt ha.marked.geo hy
    exact hh.trans (by norm_num)
  obtain ⟨d, y, b, hw, hm, h⟩ :=
    hc.joint rfl hn hx ha.marked.marks hprotect (house_sliced hs) hj m.θ.S
  exact ⟨d, y, b, seed, hd, hw, hm, h⟩

lemma recover [HeaderWorld] [HeaderStrong] [Frame.ReadingAPI] [DialAPI]
    (ht : p.Ticket m.φ x s)
    (hj : m.φ.j ≤ p.j) (hl : (m.job t s.p).loss ≤ p.j)
    (ha : Assets m t ⟨s, q, default⟩)
    {d : Dials} {seed} (hd : Target s seed)
    (hw : d.kit.Works (m.job t s.p) m.θ.S)
    {y b} (hm : d.Mounted (m.job t s.p) gatehouse s.g y b q)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → Shell} {qs : ι → Program}
    (hg : TendsCOn p.j l (Shell.g ∘ v) s.g Cyl.X)
    (hf : TendsCOn p.j l (Shell.f ∘ v) s.f Cyl.X)
    (hq : Tendsto qs l (𝓝 q))
    (hv : ∀ᶠ i in l, ∃ z, p.Ticket m.φ z (v i))
    (hs : ∀ᶠ i in l, Assets m t ⟨v i, qs i, default⟩) :
    ∃ ys bs, Tendsto ys l (𝓝 y) ∧ Tendsto bs l (𝓝 b) ∧
      ∀ᶠ i in l, Target (v i) seed ∧
        d.Mounted (m.job t s.p) gatehouse (v i).g (ys i) (bs i) (qs i) := by
  have hc : StrongShell m.φ l v s := by
    refine ⟨hv.mono ?_, hv.mono ?_, lowerC hg hj, lowerC hf hj⟩
    · rintro i ⟨_, hi⟩
      exact hi.period.trans ht.period.symm
    · rintro i ⟨_, hi⟩
      exact hi.dwells.header.coated
  have he : ∀ᶠ i in l, IsMarked (m.job t s.p) (v i).i (qs i) := by
    filter_upwards [hs, hc.same] with i hi hp
    rw [← hp]
    exact hi.marked.marks
  have hh := ht.dwells.header
  have hp : (m.job t s.p).P = s.P := rfl
  have hb := (hh.marked_strong hc hp ha.marked.marks ha.marked.geo hq he).1.programBundle
  have hmetric := hh.tendsMetric hc hp small_house (lowerC hg hl)
  obtain ⟨ys, bs, hy, hb, he⟩ :=
    DialAPI.recover (gs := Shell.g ∘ v) hw hm hmetric hq he hb
  exact ⟨ys, bs, hy, hb, (hd.strong hh hc).and he⟩

end Patch.Ticket

section
variable [SiteBridge] [HeaderFace] [HeaderWorld] [HeaderStrong] [Frame.ReadingAPI]
  [DialAPI] [MarkAPI]

lemma surgeon [ClearanceAPI]
    [GraphPersistenceAPI] [Probe.Sleeve]
    (hf : Fit m.φ h J n) (hm : m.Valid) (hn : m.order ≤ n) :
    Surgeon m h J := by
  intro X _ _ _ _ p hB t P hh
  have hj := hf.low.trans hB.range.1
  have hr : p.Ready m.φ h n := {
    farm := hm.farm
    compact := hB.compact
    cont := hB.cont
    pos := hB.pos
    radius := hB.radius
    period := hB.period
    dwells := hB.dwells
    tracks := hB.tracks
    tracks_f := hB.tracks_f
    damp := fun _ h => hf.damp (hB.dwells _ h)
    high := hf.high.trans hj
    core := hf.core
    range := ⟨hj, hB.range.2⟩ }
  refine or_iff_not_imp_left.mpr fun hnone => hr.jam ?_ (hn.trans hj)
  intro x q ht hp ι l _ v qs hg hfake hq hv
  -- At the center
  have ha := hh _ ht.mem _ ht.on_ _ hp
  have hreg := hf.tests ht.dwells (ht.isCd.of_le (by exact_mod_cast hB.range.1))
  obtain ⟨_, hlt, hrob⟩ := hB.robust
  have hloss := (hm.loss t (p.s x).p).trans hn
  obtain ⟨d, y, b, seed, hd, hw, hmount, hact⟩ :=
    ht.active ha hreg (hrob _ ht.mem _ ht.on_) hlt.1 hloss
  -- Recover at neighbors
  have hv' := hv.mono fun _ hi => hi.imp fun _ => And.left
  have hs : ∀ᶠ i in l, Assets m t ⟨v i, qs i, default⟩ := by
    filter_upwards [hv] with i hi
    obtain ⟨_, ht', hp⟩ := hi
    exact hh _ ht'.mem _ ht'.on_ _ hp
  obtain ⟨ys, bs, hy, hb, he⟩ := ht.recover hr.high (by omega) ha hd hw hmount hg hfake hq hv' hs
  rw [← ht.period]
  refine .intro hact fun V hV => eventually_map.mpr ?_
  filter_upwards [hv, hs, he, (hy.prodMk_nhds hb).eventually hV] with i hi ha' he hVi
  obtain ⟨z, ht', hp⟩ := hi
  refine ⟨(ys i, bs i), hVi, fun hD => ?_⟩
  -- A joint disk here would be enough
  have hdisk := disk_mk (a := ⟨v i, qs i, default⟩) (ht.period.trans ht'.period.symm) hw he.2 he.1 hD
  have hheart := ht'.dwells
  exact hnone ⟨z, ht'.mem, _, ⟨hheart, ha', hdisk⟩, ht'.on_, ht'.isCd_f, hp⟩

end

/-! ## The site -/

variable [SiteData] [SiteIntro]

lemma finish {a : Site} (ha : Medal m h .top (cap false) a) (n : ℕ) :
    ∃ safety b, SiteGood ⟨m.φ, m.π, safety, false, n, default⟩ false b ∧
      b.shell.rev.dirty = ∅ ∧ Disk m.φ (cap false) h (m.job .top b.p) b := by
  have ha' := ha.assets
  obtain ⟨S, hS⟩ := ha'.safety
  let env : Env := ⟨m.φ, m.π, S, false, n, default⟩
  have hp : Posture env false a.shell :=
    .of_header ha.heart.header (fun _ => hS)
  have hs : SiteMarks env a :=
    ⟨ha'.marked.marks, ha'.marked.geo, ha'.marked.crossing rfl, ha'.ports.bridge, ha'.ports.link⟩
  exact ⟨S, a, .of_marks hp ha.heart hs, ha'.clean, ha.disk⟩

end

open SmoothBranching SmoothBranching.Rig

open Cal SmoothBranching.Hb Branching.Cyl SmoothBranching.Cyl Set Filter
open scoped Topology

/-! ## Choosing orders

We need to separate the order for making the raw host from the orders
for the placements. The former only needs `φ.j` as an initial target;
thus a raw host at the given order is enough to start. We restore
much higher, even at this first step, via the damping / playback
mechanism behind `Sleeve`. Then there's room for both placements and
surgery, targeting even `m.order` and allowing all the additional
order demands to depend upon it. Reserved thresholds here do *not*
have to depend on combinatorial size.
-/

def top (S : ℕ) := 97 * S / 100

lemma top_large (j : ℕ) : ∀ᶠ S in atTop, j ≤ top S :=
  (eventually_ge_atTop (100 * j)).mono fun S h => by unfold top; omega

lemma damping_bound (j : ℕ) :
    ∀ᶠ S in atTop, (1.0001 : ℝ) / S ≤ 1 / ((top S + j : ℕ) + 0.5 : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (100 * (j+1))]
    with S hp h
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have h' : 100 * top S ≤ 97 * S := by unfold top; omega
  rify at h h'
  push_cast
  linarith

lemma rate_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, Flight.rate S ∈ Ioo 0 ε := by
  have ht : Tendsto Flight.rate atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with S hp h
  exact ⟨by unfold Flight.rate; positivity, h⟩

lemma provision [Placement.Theory] (j : ℕ) :
    ∃ I, ∀ᶠ S in atTop, ∀ m : Brief, m.θ.S = S → Supply m (top S) j I := by
  obtain ⟨i, k, s, hs⟩ := Placement.placement j 1000000 (· + Probe.toll)
  refine ⟨max j i, ?_⟩
  filter_upwards [eventually_ge_atTop s, top_large (max j i + 1), top_large k]
    with S h hi hk m hm
  subst S
  exact ⟨le_max_left .., hi, k, hk, (hs _ h).raise (le_max_right ..)⟩

variable [SiteCore] [SiteBridge] [HeaderWorld] [Rank.API]

lemma fitting (N : ℕ) :
    ∃ J n, N ≤ n ∧ N + 100 ≤ J ∧ 1000000001 ≤ J ∧
      ∀ᶠ S in atTop, ∀ φ : Farm, φ.θ.S = S → φ.j ≤ N → Fit φ (top S) J n := by
  let n := Render.coreLevel + N + 1000000101
  have hc : Render.coreLevel ≤ n := by unfold n; omega
  obtain ⟨k, ε, hε, hk⟩ := Rank.API.threshold n hc (by unfold n; omega)
  have hn : N ≤ n := by unfold n; omega
  refine ⟨n + k, n, hn, by unfold n; omega, by unfold n; omega, ?_⟩
  filter_upwards [top_large (n+k), damping_bound Probe.toll, rate_small hε]
    with S ht hd hr φ h hj
  subst S
  exact {
    core := hc
    high := hj.trans hn
    low := Nat.le_add_right ..
    le := ht
    tests := fun hw hcd => hk hw.header.p_pos hw.reg
      (hcd.of_le (by exact_mod_cast Nat.le_add_left k n)) hr
    damp := fun hw => hw.header.world.ma.damped hd }

variable [Probe.Sleeve]

lemma raw (N : ℕ) :
    ∃ t, ∀ φ : Farm, φ.j ≤ N → t ≤ φ.θ.S →
      ∀ k ≥ t, Stabilization.RawHost φ k → Host φ (top φ.θ.S) := by
  obtain ⟨J, _, _, _, _, hf⟩ := fitting N
  obtain ⟨s, hs⟩ := eventually_atTop.mp hf
  refine ⟨max (J + Probe.toll) s, fun φ hj ht k hk =>
    host (hs _ ((le_max_right ..).trans ht) _ rfl hj) ((le_max_left ..).trans hk)⟩

variable [ClearanceAPI] [SiteData] [SiteIntro] [HeaderFace] [HeaderStrong]
  [Frame.ReadingAPI] [GraphPersistenceAPI] [MarkAPI] [DialAPI] [Placement.Theory] [TransitionAPI]

lemma final_mirrors (N : ℕ) :
    ∃ t, ∀ m : Brief, m.Valid → m.order ≤ N → t ≤ m.θ.S → Host m.φ (top m.θ.S) →
      ∀ n, ∃ safety b, SiteGood ⟨m.φ, m.π, safety, false, n, default⟩ false b ∧
        b.shell.rev.dirty = ∅ ∧
        Disk m.φ (cap false) (top m.θ.S) (m.job .top b.p) b := by
  obtain ⟨J, n, hn, hj, hl, hf⟩ := fitting N
  obtain ⟨i, hw⟩ := provision J
  obtain ⟨k, hs⟩ := provision i
  obtain ⟨t, ht⟩ := eventually_atTop.mp (hf.and (hw.and hs))
  refine ⟨t, ?_⟩
  intro m hv ho hS hh
  obtain ⟨hf, hw, hs⟩ := ht _ hS
  have high : High m J := ⟨by omega, hl⟩
  have fit := hf _ rfl (m.high.trans ho)
  obtain ⟨_, ha⟩ := TransitionAPI.reach m _ J i k hv high
    (hw _ rfl) (hs _ rfl) hh (surgeon fit hv (ho.trans hn))
  exact finish ha

open SmoothBranching.Ultra

theorem build : MirrorAPI where
  install := by
    choose t ht using raw
    choose u hu using final_mirrors
    let n := fun θ : Turf => 101 * θ.M
    let N := fun θ : Turf => n θ + 100000 * (θ.J + θ.a + 1)
    have hn : Std 20 (n Param.turf) :=
      (std_giant (by decide : 0 < 20)).map (101 * ·)
    have hJ := std_giant (by decide : 0 < 1800)
    have ha : Std 1000 Param.turf.a :=
      (std_giant (by decide : 0 < 1000)).map (fun x => 75 * x + 37)
    have hN : Std 1800 (N Param.turf) :=
      (hn.mono (by decide : 20 ≤ 1800)).map₂ (hJ.map₂ (ha.mono (by decide)) (· + ·))
        (fun x y => x + 100000 * (y+1))
    filter_upwards [(hn.map t).lt_giant (by decide : 20 < 500),
      (hn.map t).lt_giant (by decide : 20 < 2000),
      (hN.map u).lt_giant (by decide : 1800 < 2000)]
      with i h1 h2 h3 φ hφ hc π hj hg
    have htotal : φ.Valid := by
      obtain ⟨_, hd, -⟩ := hc
      exact hd.header.farm
    have hS : giant 2000 ≤ φ.θ.S := by rw [hφ]; exact Nat.le_succ _
    have hh := ht (n Param.turf) φ (by unfold Farm.j; rw [hφ]) (h2.le.trans hS) _ h1.le hc
    exact hu (N Param.turf) ⟨φ, π⟩ ⟨htotal, hj, hg⟩
      (show N φ.θ ≤ N Param.turf by rw [hφ]) (h3.le.trans hS) hh

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Mirror.build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror
