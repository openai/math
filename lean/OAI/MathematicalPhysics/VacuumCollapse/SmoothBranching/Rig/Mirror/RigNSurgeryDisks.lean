module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMSafetyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Header.SiteStrongMarks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AccessTools

/-!
# Rank surgery: getting the disks

Xf2, Xl. We apply surgery first to the raw crossing, with just the pin
as rank test; then to a placement challenge for the full calibration
(up to the tier in question). At center successes on the pin frontier
we have clearance. Thus the Hessian criterion for surgery; if we cannot
get a rank disk (even in a sleeve) we can avoid the successes and thus
get the degree barrier. Key here: recovering dial coordinates at nearby
successes, so the criterion applies on each sheet used in the degree
test. This does not require the whole success locus to be closed.

Also included: recovering pin rank from these disks (to certify that
we have a `Heart`), and arranging spin separation after the last stage;
assembling the argument with the order choices to give `MirrorAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror

set_option autoImplicit false
@[expose] public section
noncomputable section

section

open Cal Hb Cyl Set Filter TopologicalSpace
open scoped Topology Matrix.Norms.Elementwise FastInstances

/-- Probe and sleeve orders and restoration hypotheses here are fixed.
We will set the thresholds later. -/
structure Fit [SiteCore] (φ : Farm) (h J n : ℕ) : Prop where
  core : Render.coreLevel ≤ n
  high : φ.j ≤ n
  low : n ≤ J
  le : J ≤ h
  tests {r s} : Dwells φ r s → IsCd J s.g →
    Rank.Tests (cut r) s.p n s.g (Flight.rate φ.θ.S)
  damp {r s} : Dwells φ r s → Damping.Damped (h + Probe.toll) s.g

variable {φ : Farm} {h J n : ℕ} {r : ℝ}
    {s : Shell} {e : Bichar.Phase} {D : Pin.Device}

/-! ## Pin rank -/

lemma ranked (hr : 0.193 ≤ r) (hU : φ.zone.U ≤ h)
    (he : Tangency φ.zone s.p s.g e)
    (hd : D.Centered s.e s.P (Pin.cage φ.K) e)
    {u : ℝ → Probe.Cell s.p h} (hu : (u 0).val = s.g)
    (hc : ContDiffAt ℝ 1 u 0)
    (hf : ∀ᶠ t in 𝓝 0, Render.Reg (cut r) s.p (u t).val ∧
      D.read (ge (u t).val) s.P = t) :
    Ranked φ.zone s.p s.g := by
  have ha : 0 < (0.193 : ℝ) := by norm_num
  have hl := cut_strictMonoOn.monotoneOn ha (ha.trans_le hr) hr
  refine ⟨e, D, _, _, he, hd, hu, hf.mono ?_,
    Secant.of_cyc (hc.differentiableAt one_ne_zero).hasDerivAt hU, ?_⟩
  · exact fun t ht => ⟨ht.1.echo, (u t).isCd.of_le (by exact_mod_cast hU), ht.1.vac.mono hl⟩
  · exact ne_of_eq_of_ne ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq
      (hf.mono fun _ ht => ht.2)).deriv one_ne_zero

lemma disk_ranked (hr : 0.193 ≤ r) (hU : φ.zone.U ≤ h)
    {j : Job} {a : Site} (hD : Disk φ r h j a) (hj : j.pinned = φ.pinned) :
    Qualified φ.zone a.p a.g := by
  intro hb
  obtain ⟨d, x, b, H⟩ := hD
  obtain ⟨w, hw, -, hc, hf⟩ := H.disc
  let v : ℝ → Dials.Y j := fun t => (fun _ => t, 0)
  have hv : ContDiffAt ℝ 1 v 0 :=
    .prodMk (contDiffAt_pi.mpr fun _ => contDiffAt_id) contDiffAt_const
  have hd := H.mounted.pin (hj.trans hb)
  have hp : j.P = a.shell.P := H.period
  rw [hp] at hd
  refine ranked hr hU (H.tangent hb) hd (u := fun t => (w (v t)).1) hw
    ((hc.comp (f := v) 0 hv).fst) ?_
  filter_upwards [hv.continuousAt.eventually hf] with t ht
  refine ⟨ht.2, ?_⟩
  have he : (d.eval j (w (v t)).1.val x (w (v t)).2).1 = (d.eval j a.g x b).1 + (v t).1 :=
    congrArg Prod.fst ht.1
  rw [H.mounted.zero.1, zero_add] at he
  rw [← hp]
  exact congrFun he ⟨(), hj.trans hb⟩

variable [SiteCore]

lemma locus [HeaderWorld] (hs : Header φ r s)
    (he : Tangency φ.zone s.p s.g e) :
    ∀ t ∈ Icc 0 s.P, (Bichar.ray s.e 0 e t).1 ∈ φ.locus := by
  intro t _
  have h := hs.egood.localized _ he.toUp
  exact interior_subset ((h.stays t).mem t right_mem_uIcc)

/-- In pin mode: tangency and a centered device (hence the pin phase is the state). -/
structure PinTarget (φ : Farm) (s : Shell) (D : Pin.Device) : Prop where
  tangent : φ.pinned = true → Tangency φ.zone s.p s.g (D.state s.e s.P)
  centered : φ.pinned = true → D.Centered s.e s.P (Pin.cage φ.K) (D.state s.e s.P)

omit [SiteCore] in
lemma PinTarget.unpinned (hb : φ.pinned = false) : PinTarget φ s D := by
  constructor <;> simp [hb]

namespace Patch.Ticket

variable [SiteBridge] [AccessAPI] {X : Type} {d : Patch X} {x : X}

lemma pin (h : d.Ticket φ x s) : ∃ D, PinTarget φ s D := by
  cases hb : φ.pinned
  · exact ⟨⟨0,0,0⟩, .unpinned hb⟩
  obtain ⟨e, he⟩ := h.tangent
  specialize he hb
  obtain ⟨D, hd, -⟩ := h.dwells.stage.axis_device h.dwells.header.farm.proper he
  rw [← hd.state_eq] at he hd
  exact ⟨D, fun _ => he, fun _ => hd⟩

lemma stays (h : d.Ticket φ x s) (hU : φ.zone.U ≤ d.j) (hd : PinTarget φ s D)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → Shell}
    (hg : TendsCOn d.j l (Shell.g ∘ v) s.g Cyl.X)
    (hv : ∀ᶠ i in l, ∃ y, d.Ticket φ y (v i)) :
    ∀ᶠ i in l, PinTarget φ (v i) D := by
  cases hb : φ.pinned
  · exact .of_forall fun _ => .unpinned hb
  have ho : ∀ᶠ i in l, Output φ.zone s.p (v i).g := by
    filter_upwards [hv] with i hi
    obtain ⟨_, ht⟩ := hi
    rw [h.period, ← ht.period]
    exact ht.dwells.output
  filter_upwards [hv, h.dwells.stage.stays_centered h.dwells.header.farm.proper
      (hd.tangent hb) (hd.centered hb) ho (lowerC hg hU)] with i hi hc
  obtain ⟨_, ht⟩ := hi
  rw [h.period, ← ht.period] at hc
  obtain ⟨e, he⟩ := ht.tangent
  specialize he hb
  have hd := hc _ he
  rw [← hd.state_eq] at he hd
  exact ⟨fun _ => he, fun _ => hd⟩

end Patch.Ticket

section
variable [SiteBridge]

/-! ## The raw crossing -/

lemma raw_disk (hs : Dwells φ 0.2019 s) (hf : s.g = s.f)
    (ha : QualifiedAccess φ.zone φ.anchor s.p s.g)
    (hb : φ.pinned = true)
    (hd : PinTarget φ s D) (hU : φ.zone.U ≤ h)
    (hD : Probe.Disc (cut 0.2019) s.p h (fun g => Rank.pinning D s.P g 0) s.g 0) :
    Host φ h := by
  obtain ⟨w, hw, -, hc, ht⟩ := hD
  have hz : ∀ᶠ t in 𝓝 0, Render.Reg (cut 0.2019) s.p (w t).1.val ∧
      D.read (ge (w t).1.val) s.P = t := by
    have h0 : D.read (ge s.g) s.P = 0 := (hd.centered hb).read_zero
    exact ht.mono fun _ hi => ⟨hi.2, by simpa only [Rank.pinning, h0, zero_add] using hi.1⟩
  have hr := ranked hs.header.r_lo hU (hd.tangent hb) (hd.centered hb) hw hc.fst hz
  exact ⟨s, D, _, _, .of_access hs (fun _ => hr) ha, hf, hd.tangent, hd.centered, hw, hc.fst,
    hz.mono fun _ ht => ⟨ht.1, fun _ => ht.2⟩⟩

lemma raw_unpinned (hs : Dwells φ 0.2019 s) (hf : s.g = s.f)
    (ha : QualifiedAccess φ.zone φ.anchor s.p s.g)
    (hb : φ.pinned = false)
    {v : Probe.Cell s.p h} (hv : v.val = s.g) :
    Host φ h := by
  have hn : φ.pinned ≠ true := by simp [hb]
  exact ⟨s, ⟨0,0,0⟩, 0, fun _ => v, .of_access hs (fun b => (hn b).elim) ha, hf,
    fun b => (hn b).elim, fun b => (hn b).elim, hv, contDiffAt_const,
    .of_forall fun _ => ⟨hv.symm ▸ hs.reg, fun b => (hn b).elim⟩⟩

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

variable [AccessAPI] [HeaderWorld] [ClearanceAPI]

lemma raw_thin (hf : Fit φ h J n) (hn : ¬Host φ h)
    {X : Type} (d : Patch X) (hj : d.j = J) (hr : d.r = 0.2019)
    (seed : ∀ x ∈ d.K, Header φ 0.202 (d.s x))
    (clean : ∀ x ∈ d.K, (d.s x).g = (d.s x).f) :
    d.Thin φ h n (fun _ _ _ => True) := by
  subst J
  intro x q ht _ ι l _ v _ hg _ _ hv
  have hv' : ∀ᶠ i in l, ∃ y, d.Ticket φ y (v i) :=
    hv.mono fun _ hi => hi.imp fun _ => And.left
  have he {s y} (ht' : d.Ticket φ y s) : s.g = s.f := by
    obtain ⟨_, _, _, e⟩ := ht'.on_
    rw [e, Shell.move_g, Shell.move_f, ← clean y ht'.mem, add_sub_cancel]
  cases hb : φ.pinned
  · refine thin_low (eventually_map.mpr ?_)
    filter_upwards [hv'] with i hi
    obtain ⟨_, ht'⟩ := hi
    rw [← ht'.period]
    rintro ⟨_, hw⟩
    exact hn (raw_unpinned (hr ▸ ht'.dwells) (he ht') ht'.access hb hw)
  obtain ⟨D, hd⟩ := ht.pin
  have hs := seed _ ht.mem
  have hw := ht.dwells.stage.floor.cage_sliced hs.farm.proper
  have hc := ClearanceAPI.pin hs (show 0.182 ≤ d.r by rw [hr]; norm_num)
    (by rw [hr]; norm_num) ((hd.tangent hb).stays _).lives (locus hs (hd.tangent hb))
  have ha := (hf.tests ht.dwells ht.isCd).pin (hd.centered hb) hw hc
  have hU := ((Patch.U_le φ).trans hf.high).trans hf.low
  rw [← ht.period]
  refine .intro ha fun V hV => eventually_map.mpr ?_
  filter_upwards [hv', ht.stays hU hd hg hv'] with i hi hd'
  obtain ⟨y, ht'⟩ := hi
  refine ⟨(0, 0), mem_of_mem_nhds hV, fun hD =>
    hn (raw_disk (hr ▸ ht'.dwells) (he ht') ht'.access hb hd' (hU.trans hf.le) ?_)⟩
  rw [hr, ht.period, ← ht'.period] at hD
  exact hD

variable [Probe.Sleeve]

lemma host (hf : Fit φ h J n) {k : ℕ} (hk : J + Probe.toll ≤ k)
    (hc : Sphere.Crossing k φ) : Host φ h := by
  by_contra hn
  obtain ⟨p, g, hg, hd, hp, hm⟩ := hc
  let f := fun x : ℝ => (1-x)/2
  let d : Patch ℝ := {
    K := Icc (-1) 1
    pin := id
    p := p
    s := fun x => ⟨p, (g (f x)).val, (g (f x)).val⟩
    j := J
    η := 1
    r := 0.2019 }
  have seed (x) : Dwells φ 0.202 (d.s x) := hd _
  have ht : Tracks k d.K (Shell.g ∘ d.s) := by
    have hfc : Continuous f := by unfold f; fun_prop
    exact fun _ _ => Cyc.tends ((hg.comp hfc).continuousWithinAt)
  have r : d.Ready φ h n := {
    farm := (hd 0).header.farm
    compact := isCompact_Icc
    cont := continuousOn_id
    pos := (hd 0).header.p_pos
    radius := zero_lt_one
    period := fun _ _ => rfl
    dwells := fun x _ => (seed x).mono (by norm_num [d]) (by norm_num [d])
    tracks := ht.of_le hk
    tracks_f := ht.of_le hk
    minus := fun x _ (hx : x = -1) => by subst x; norm_num [d, f]; exact hm
    plus := fun x _ (hx : x = 1) => by subst x; simpa [d, f] using hp
    damp := fun x _ => hf.damp (seed x)
    high := hf.high.trans hf.low
    core := hf.core
    range := ⟨hf.low, hf.le⟩ }
  obtain ⟨b, hb, -⟩ := r.jam (raw_thin hf hn d rfl rfl
    (fun x _ => (seed x).header) (fun _ _ => rfl)) le_rfl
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

/- Use a period equality to transport to a disk with the site's natural job. -/

omit [SiteCore] in
lemma disk_mk {a : Site} {p : ℕ} (hp : p = a.p)
    {d : Dials} {x : Dials.X (m.job t p)} {b : Dials.A (m.job t p)}
    (hw : d.kit.Works (m.job t p) m.θ.S)
    (hm : d.Mounted (m.job t p) gatehouse (Pin.cage m.φ.K)
      a.g x b a.program (d.pin.state a.e a.P))
    (ht : PinTarget m.φ a.shell d.pin)
    (hd : Probe.Disc (cut r) p h (fun g => d.eval (m.job t p) g x) a.g b) :
    Disk m.φ r h (m.job t a.p) a := by
  subst p
  exact ⟨_, _, _, rfl, hw, hm, ht.tangent, hd⟩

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

lemma Assets.clearance [HeaderWorld] [ClearanceAPI] [MarkAPI]
    {a : Site} (ha : Assets m t a) {r' : ℝ}
    (hs : Header m.φ r' a.shell) (hl : 0.182 ≤ r) (hr : r < r')
    (he : m.φ.pinned = true → Tangency m.φ.zone a.p a.g e) :
    Rank.Clearance (cut r) a.p a.g (Flight.rate m.θ.S) (m.job t a.p) a.program e := by
  obtain ⟨_, h⟩ := ha.safety
  refine ClearanceAPI.joint hs hl hr (fun b => ((he b).stays _).lives)
    (fun b => locus hs (he b)) rfl
    ha.marked.marks ha.marked.geo ha.ports.bridge (fun _ k hk => ?_) (fun _ => ⟨_, h.valid hs⟩)
  rw [event_logic ha.marked.marks hk]
  exact ha.ports.logic k hk

namespace Patch.Ticket

variable [SiteBridge] [AccessAPI] [HeaderFace] [GraphPersistenceAPI]
    {X : Type} {p : Patch X} {x : X} {q : Program}

lemma active [HeaderWorld] [ClearanceAPI] [MarkAPI]
    (ht : p.Ticket m.φ x s)
    (ha : Assets m t ⟨s, q⟩)
    (hc : Rank.Tests (cut p.r) s.p n s.g (Flight.rate m.θ.S))
    {r' : ℝ} (hs : Header m.φ r' s) (hr : p.r < r')
    (hn : (m.job t s.p).loss + 10 ≤ n) :
    ∃ d : Dials, ∃ y b, PinTarget m.φ s d.pin ∧ d.kit.Works (m.job t s.p) m.θ.S ∧
      d.Mounted (m.job t s.p) gatehouse (Pin.cage m.φ.K) s.g y b q (d.pin.state s.e s.P) ∧
      Probe.Active (cut p.r) s.p n (d.eval (m.job t s.p)) s.g y b := by
  obtain ⟨D, hd⟩ := ht.pin
  have hw := ht.dwells.stage.floor.cage_sliced hs.farm.proper
  have hl := le_trans (by norm_num : (0.182 : ℝ) ≤ 0.193) ht.dwells.header.r_lo
  have hprotect : protectedRays m.c s.i q ⊆ interior gatehouse := by
    rw [isOpen_gatehouse.interior_eq]
    intro y hy
    have hh : rad (sp y) < 0.104 := hs.protected_lt ha.marked.geo hy
    exact hh.trans (by norm_num)
  obtain ⟨d, y, b, rfl, hw, hm, h⟩ :=
    hc.joint rfl hn hd.centered hw ha.marked.marks hprotect (house_sliced hs)
      (ha.clearance hs hl hr hd.tangent) m.θ.S
  exact ⟨d, y, b, hd, hw, hm, h⟩

lemma recover [HeaderStrong] [DialAPI] (ht : p.Ticket m.φ x s)
    (hj : m.φ.j ≤ p.j) (hl : (m.job t s.p).loss ≤ p.j)
    (ha : Assets m t ⟨s, q⟩)
    {d : Dials} (hd : PinTarget m.φ s d.pin)
    (hw : d.kit.Works (m.job t s.p) m.θ.S)
    {y b} (hm : d.Mounted (m.job t s.p) gatehouse (Pin.cage m.φ.K)
      s.g y b q (d.pin.state s.e s.P))
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {v : ι → Shell} {qs : ι → Program}
    (hg : TendsCOn p.j l (Shell.g ∘ v) s.g Cyl.X)
    (hf : TendsCOn p.j l (Shell.f ∘ v) s.f Cyl.X)
    (hq : Tendsto qs l (𝓝 q))
    (hv : ∀ᶠ i in l, ∃ z, p.Ticket m.φ z (v i))
    (hs : ∀ᶠ i in l, Assets m t ⟨v i, qs i⟩) :
    ∃ ys bs, Tendsto ys l (𝓝 y) ∧ Tendsto bs l (𝓝 b) ∧
      ∀ᶠ i in l, PinTarget m.φ (v i) d.pin ∧
        d.Mounted (m.job t s.p) gatehouse (Pin.cage m.φ.K)
          (v i).g (ys i) (bs i) (qs i) (d.pin.state (v i).e (v i).P) := by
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
  have hpin := ht.stays ((U_le _).trans hj) hd hg hv
  obtain ⟨ys, bs, hy, hb, he⟩ := DialAPI.recover (gs := Shell.g ∘ v)
    (es := fun i => d.pin.state (v i).e (v i).P) hw hm hmetric hq he hb (by
      filter_upwards [hc.same_P, hpin] with i hi hc
      rw [hp, ← hi]
      exact hc.centered)
  exact ⟨ys, bs, hy, hb, hpin.and he⟩

end Patch.Ticket

variable [SiteBridge] [HeaderFace] [DialAPI] [MarkAPI]

lemma surgeon [HeaderStrong] [HeaderWorld] [AccessAPI] [ClearanceAPI]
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
    minus := hB.minus
    plus := hB.plus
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
  obtain ⟨d, y, b, hd, hw, hmount, hact⟩ :=
    ht.active ha hreg (hrob _ ht.mem _ ht.on_) hlt.1 hloss
  -- Recover at neighbors
  have hv' := hv.mono fun _ hi => hi.imp fun _ => And.left
  have hs : ∀ᶠ i in l, Assets m t ⟨v i, qs i⟩ := by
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
  have hdisk := disk_mk (a := ⟨v i, qs i⟩) (ht.period.trans ht'.period.symm) hw he.2 he.1 hD
  have hrank := disk_ranked ht'.dwells.header.r_lo (hr.U.trans hr.range.2) hdisk rfl
  have hheart := Heart.of_access ht'.dwells hrank ht'.access
  exact hnone ⟨z, ht'.mem, _, ⟨hheart, ha', hdisk⟩, ht'.on_, ht'.isCd_f, hp⟩

/-! ## Getting spin separation -/

variable [SiteData] [SiteIntro] [SiteContinuation] [Pin.SignAPI]

lemma finish (hm : m.Valid) (hh : m.order ≤ h)
    {a : Site} (ha : Medal m h .top (cap false) a) :
    ∃ safety b, SiteGood ⟨m.φ, m.π, safety⟩ false b ∧
      Disk m.φ (cap false) h (m.job .top b.p) b := by
  obtain ⟨d, y, b, hD⟩ := ha.disk
  have hd := ha.heart.dwells
  have ha' := ha.assets
  obtain ⟨S, hS⟩ := ha'.safety
  let env : Env := ⟨m.φ, m.π, S⟩
  have hp : Posture env false a.shell :=
    .of_header hd.header (ha'.winds rfl) (fun _ => hS)
  have hs : Scaffold env a :=
    ⟨ha'.marked.marks, ha'.marked.geo, ha'.marked.crossing rfl, ha'.ports.bridge, ha'.ports.link⟩
  have hz := hm.farm.proper
  have hj := m.high.trans hh
  have hloss := le_trans (Nat.le_add_right _ _) ((hm.loss .top a.p).trans hh)
  obtain ⟨gs, bs, qs, es, hg, -, hq, -, he⟩ := DialAPI.adjust
    hD.works hD.mounted hD.disc rfl hloss rfl (house_sliced hd.header)
    (hd.stage.floor.cage_sliced hz)
  let v := fun i => a.move (gs i) (qs i)
  have hv : StrongSite env atTop v a := {
    shell := hd.header.coated.strong_move
      (he.mono fun _ hi => hi.2.2.center_reg.echo)
      (he.mono fun _ hi => hi.2.2.center_cd.of_le (by exact_mod_cast hj)) (Patch.lowerC hg hj)
    dirty := Eventually.of_forall fun _ => (Shell.move_dirty _ _).subset
    program := hq
    high := Patch.lowerC hg hloss
    marked := he.mono fun _ hi => MarkAPI.mounted hD.works hi.1.kit }
  have hU := (Patch.U_le _).trans hj
  have hc : ∀ᶠ i in atTop, Floor m.φ.zone a.p (gs i) := by
    filter_upwards [hd.strong hv.shell, he] with i hi he
    exact (hi he.2.2.center_reg.vac).stage.floor
  have hsign : ∀ᶠ i in atTop,
      m.φ.pinned = true → d.pin.Signed (ge (gs i)) a.P m.φ.K := by
    cases hb : m.φ.pinned
    · simp
    exact (hd.stage.floor.signed hz (hD.tangent hb) (hD.mounted.pin hb) hc
      (Patch.lowerC hg (hz.two_le_U.trans hU))).mono fun _ h _ => h
  have hg' : ∀ᶠ i in atTop, SiteGood env false (v i) ∧
      Disk m.φ (cap false) h (m.job .top (v i).p) (v i) := by
    filter_upwards [he, hsign, ha.heart.strong hv.shell, hp.strong hv.shell hv.dirty,
      hs.strong hd.header hv] with i hi hsign hheart hp hs
    obtain ⟨hm, hspin, hdisc⟩ := hi
    have hD' : Disk m.φ (cap false) h (m.job .top (v i).p) (v i) := by
      refine ⟨d, y, bs i, rfl, hD.works, ⟨hm.kit, fun b => ?_, hm.angle⟩,
        fun b => (hsign b).zero (hm.pin b).read_zero, hdisc⟩
      have he := hm.pin b
      rwa [← he.state_eq] at he
    have hr := disk_ranked hd.header.r_lo hU hD' rfl
    exact ⟨.of_marks hp (hheart hD'.reg.vac hr) (hs.marks hspin), hD'⟩
  obtain ⟨i, hi⟩ := hg'.exists
  exact ⟨S, v i, hi⟩

end

open Cal Hb Cyl Set Filter
open scoped Topology

/-! ## Choosing orders

We need to separate the order for making the raw host from the orders
for the placements. The former only needs `φ.j` as an initial target;
thus a raw crossing at the given order is enough to start. We restore
much higher, even for that first disk, via the damping / playback
mechanism behind `Sleeve`. Then there's room for both placements and
surgery, targeting even `m.order` and allowing all the additional
order demands to depend upon it. Reserved thresholds here do *not*
have to depend on combinatorial size.
-/

def top (S : ℕ) := 97 * S / 100

lemma top_large (j : ℕ) : ∀ᶠ S in atTop, j ≤ top S :=
  (eventually_ge_atTop (100 * j)).mono fun S h => by unfold top; omega

lemma damping_bound (j : ℕ) :
    ∀ᶠ S in atTop, (1.01 : ℝ) / S ≤ 1 / ((top S + j : ℕ) + 0.5 : ℝ) := by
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
    tests := fun hw hcd => hk hw.header.p_pos hw.reg hw.header.echo
      (hcd.of_le (by exact_mod_cast Nat.le_add_left k n)) hr
    damp := fun hw => hw.header.ma.damped hd }

variable [AccessAPI] [ClearanceAPI] [Probe.Sleeve]

lemma raw (N : ℕ) :
    ∃ t, ∀ φ : Farm, φ.j ≤ N → t ≤ φ.θ.S →
      ∀ k ≥ t, Sphere.Crossing k φ → Host φ (top φ.θ.S) := by
  obtain ⟨J, _, _, _, _, hf⟩ := fitting N
  obtain ⟨s, hs⟩ := eventually_atTop.mp hf
  refine ⟨max (J + Probe.toll) s, fun φ hj ht k hk =>
    host (hs _ ((le_max_right ..).trans ht) _ rfl hj) ((le_max_left ..).trans hk)⟩

variable [SiteData] [SiteIntro] [SiteContinuation] [HeaderFace] [HeaderStrong]
  [Pin.SignAPI] [GraphPersistenceAPI] [MarkAPI] [DialAPI] [Placement.Theory] [TransitionAPI]

lemma final_mirrors (N : ℕ) :
    ∃ t, ∀ m : Brief, m.Valid → m.order ≤ N → t ≤ m.θ.S → Host m.φ (top m.θ.S) →
      ∃ safety b, SiteGood ⟨m.φ, m.π, safety⟩ false b ∧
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
  exact finish hv ((ho.trans hn).trans (fit.low.trans fit.le)) ha

open Ultra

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
      obtain ⟨_, _, _, hd, -⟩ := hc
      exact (hd 0).header.farm
    have hS : giant 2000 ≤ φ.θ.S := by rw [hφ]; exact Nat.le_succ _
    have hh := ht (n Param.turf) φ (by unfold Farm.j; rw [hφ]) (h2.le.trans hS) _ h1.le hc
    exact hu (N Param.turf) ⟨φ, π⟩ ⟨htotal, hj, hg⟩
      (show N φ.θ ≤ N Param.turf by rw [hφ]) (h3.le.trans hS) hh

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Mirror.build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror
