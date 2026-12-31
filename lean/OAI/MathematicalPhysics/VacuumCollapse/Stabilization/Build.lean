module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.BuildAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.GaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskPaint
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskSight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPoleFinaleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRenderFace
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.ReturnStart
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.OnCell
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Build

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Two stabilization passes with surgery between

This uses the two finales (laser stabilization) and the surgery API
to get a final stable forward station with center created and armed,
ready to restrict it to a subspace of the desired width.

See `assembly` below for the proof. All the rest of this file is private.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped SmoothBranching.Ultra.UPar

/-!
## Optical readings for surgery

During reverse stabilization, the full optical program in the opposite
chamber is carried as part of a "policy". On exiting this step we still
have to preserve it while perturbing the spacetime to improve properties
of an isolated spectral group.

Here we put its readings in finite normed coordinates for this purpose.
It will be important to use a *single* map of the physical metric and
finitely many dials throughout surgery, not to switch kit between base
metrics on the gain disk.
-/

section
namespace Optics
open SmoothBranching.Extensions
open Stabilization.Branching

open Stabilization.Pass SmoothBranching.Hb _root_.Set _root_.Filter SmoothBranching.Cyl Stabilization.Branching.Cyl
open scoped Matrix.Norms.Elementwise Topology

section

variable (j : Job)

abbrev Dials := Pass.keys j → ℝ

def extend (a : Dials j) : Knob → ℝ :=
  fun n => if hn : n ∈ Pass.keys j then a ⟨n, hn⟩ else 0

def restrict (u : Knob → ℝ) : Dials j :=
  fun n => u n

lemma continuousWithinAt_restrict {X : Type*} [TopologicalSpace X]
    {s : Set X} {x : X} {u : X → Knob → ℝ}
    (h : ∀ n ∈ Pass.keys j, ContinuousWithinAt (fun y => u y n) s x) :
    ContinuousWithinAt (fun y => restrict j (u y)) s x :=
  continuousWithinAt_pi.mpr fun n => h n n.property

lemma extend_restrict (u : Knob → ℝ) :
    EqOn (extend j (restrict j u)) u ↑(Pass.keys j) :=
  fun _ hn => dite_eq_left hn

lemma cd_extend (n : Knob) (k : ℕ) :
    ContDiff ℝ k (fun a => extend j a n) := by
  simp only [extend]; split
  · exact contDiff_apply _ _ _
  · exact contDiff_const

variable (c : Card)

def knob (a : Dials j) : Knob → ℝ :=
  c.knob j (extend j a)

def velocity (a' : Dials j) : Knob → ℝ :=
  step j (extend j a')

lemma allowed_velocity (a' : Dials j) :
    Allowed j (velocity j a') := allowed_step _ _

lemma knob_restrict (u : Knob → ℝ) :
    knob j c (restrict j u) = c.knob j u :=
  c.knob_congr j (extend_restrict j u)

lemma velocity_restrict (u : Knob → ℝ) :
    velocity j (restrict j u) = step j u := by
  funext n
  simp only [velocity, step]
  split
  · exact extend_restrict j u (Finset.mem_image_of_mem _ ‹_›)
  · rfl

lemma knob_line (a v : Dials j) (t : ℝ) :
    knob j c (a + t • v) = knob j c a + t • velocity j v := by
  rw [knob, knob, velocity, ← Card.knob_line]
  congr 1
  funext n
  simp only [extend, Pi.add_apply, Pi.smul_apply]
  split
  · rfl
  · rw [smul_zero, zero_add]

lemma knob_cd (n : Knob) (k : ℕ) :
    ContDiff ℝ k (fun a => knob j c a n) := by
  simp only [knob, Card.knob]; split
  · exact cd_extend ..
  · exact contDiff_const

def mark (g : Fabric) (a : Dials j) : Y j :=
  score j c.kit c.target (gi g) (knob j c a)

abbrev CellSpace (p k : ℕ) := Cyc p k (EAlg.Ten ℝ)

def over {p k : ℕ} (x : CellSpace p k × Dials j) : Y j :=
  mark j c x.1.val x.2

lemma split
    {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B]
    {f : ℝ → A × B} {y : A × B} (h : HasDerivAt f y 0) :
    HasDerivAt (fun t => (f t).1) y.1 0 ∧ HasDerivAt (fun t => (f t).2) y.2 0 :=
  ⟨(ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt 0 h,
   (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt 0 h⟩

lemma diff_eq {g v : Fabric} {a b : Dials j} {y : Y j}
    (h : HasDerivAt (fun t : ℝ => mark j c (g + t • v) (a + t • b)) y 0) :
    diff j c.kit (gi g) (knob j c a) (gi v) (velocity j b) = y := by
  simp only [mark, knob_line, gi, back_add, back_smul] at h
  obtain ⟨hd, hr⟩ := split h
  obtain ⟨he, hc⟩ := split hr
  refine Prod.ext (funext fun n => (hasDerivAt_pi.mp hd n).deriv)
    (Prod.ext (funext fun r => (hasDerivAt_pi.mp he r).deriv) ?_)
  simpa only [score, diff, MarkKit.dRed, gi, deriv_sub_const] using hc.deriv

end

/-! ## Reading in a fixed kit -/

open SmoothBranching.Code SmoothBranching.Bichar

variable [MarkAPI] {j : Job} {c : Card} {m : ℕ} {U : Set (V 4)}

lemma over_cd {p k : ℕ} [CompleteSpace (CellSpace p k)]
    {x : CellSpace p k × Dials j}
    (hw : c.kit.Works j m)
    (ha : c.kit.Accepts j U (gi x.1.val) (knob j c x.2) 0)
    (hg : MetricPath j (m + j.loss) (interior U) (fun y => gi y.1.val) x) :
    ContDiffAt ℝ m (over j c) x := by
  have e := MarkAPI.execute_path (z := fun y : CellSpace p k × Dials j => knob j c y.2)
    hw ha hg
    (fun n _ => ((knob_cd j c n m).fun_comp contDiff_snd).contDiffAt)
  refine .prodMk (contDiffAt_pi.mpr fun n => ?_)
    (.prodMk (contDiffAt_pi.mpr fun r => ?_)
      (e.red.contDiffAt.sub contDiffAt_const))
  · exact (e.detunePlot.detune n n.property).contDiffAt.of_le
      (Nat.cast_le.mpr (by omega))
  · exact (e.eval (v := fun _ _ => 0) (v₀ := fun _ => 0)
      (fun _ _ => contDiffAt_const.tendsCAt) r.property).contDiffAt

variable {ι : Type} {l : Filter ι} {g : ι → Fabric} {g₀ : Fabric}
  {a₀ : Dials j} {q₀ : Program}

lemma carry {a : ι → Dials j}
    (hw : c.kit.Works j m)
    (hm : c.kit.Mounted j U (gi g₀) (knob j c a₀) q₀)
    (hg : TendsMetric j j.loss (interior U) l (gi ∘ g) (gi g₀))
    (ha : Tendsto a l (𝓝 a₀))
    (hz : ∀ᶠ i in l, mark j c (g i) (a i) = 0) :
    ∃ q, Tendsto q l (𝓝 q₀) ∧
      ∀ᶠ i in l, c.kit.Mounted j U (gi (g i)) (knob j c (a i)) (q i) := by
  have ht : TendsKnobs j l (knob j c ∘ a) (knob j c a₀) :=
    fun n _ => ((knob_cd j c n 0).continuous.tendsto a₀).comp ha
  refine ⟨_, MarkAPI.tendsto_update hw hm hg ht, ?_⟩
  have hu : TendsSlip j l (fun _ => 0) 0 := fun n hn =>
    ⟨tendsto_const_nhds, .of_forall fun _ => (hm.accepts.valid.range n hn).1⟩
  filter_upwards [hz, MarkAPI.eventually_accepts hw hm.accepts hg ht hu] with i hi ha
  exact MarkAPI.solve hw ha
    (fun n hn => congrArg (fun y => y.1 ⟨n, hn⟩) hi)
    (fun r hr => congrArg (fun y => y.2.1 ⟨r, hr⟩) hi) q₀

/-- Logic events are on protected rays. Compare `event_logic` in RigN. -/
lemma logic_mem {g : Met} (hm : IsMarked j g q₀)
    {b : Gate} (hb : b ∈ j.c.emitters) :
    logicEvent q₀.knob b ∈ protectedRays j.c g q₀ := by
  obtain ⟨z, r, hc, hr⟩ := hm.realized
  obtain ⟨hg, hn⟩ := j.c.mem_emitters.mp hb
  have ha := j.c.away_mem_arms.mpr hb
  let w : Cord := .arm (.away b)
  have hw : w ∈ j.c.cords := j.c.arm_mem_cords.mpr ha
  have h : logicEvent z b = logicEvent q₀.knob b :=
    congrArg₂ tx (hr.compatible _ (j.mem_keys.mpr (.inr hg)) id)
      (funext fun _ => hr.compatible _ (j.mem_keys.mpr (.inr hb)) id)
  have e : q₀.event w = logicEvent z b := by
    rw [← MarkAPI.event hc.toValid.basic hr hw]
    exact ite_eq_right hn
  rw [← h, ← e]
  refine Or.inr (mem_iUnion₂.mpr ⟨_, j.c.arm_mem_sockets.mpr ha, q₀.time w, ?_, ?_⟩)
  · change 0 ≤ signed _ (q₀.time w - q₀.time w)
    rw [sub_self]
    cases Socket.side _ <;> simp [signed]
  · change q₀.point g w (q₀.time w) = _
    rw [Program.point, ray_self]; rfl

/-- The optical readings stay zero if the perturbation is away from
the protected rays. The kit itself may involve auxiliary data off
the rays. -/
lemma hush
    (hw : c.kit.Works j m)
    (hm : c.kit.Mounted j U (gi g₀) (knob j c a₀) q₀)
    (hz : mark j c g₀ a₀ = 0)
    (hg : TendsMetric j j.loss (interior U) l (gi ∘ g) (gi g₀))
    (he : ∀ᶠ i in l, ∀ y ∈ protectedRays j.c (gi g₀) q₀, g i =ᶠ[𝓝 (ofI y)] g₀) :
    ∀ᶠ i in l, mark j c (g i) a₀ = 0 := by
  have hq : ∀ᶠ i in l, Quiet j q₀ univ (gi g₀) (gi (g i)) := by
    filter_upwards [he] with i hi
    have e (y) (hy : y ∈ protectedRays j.c (gi g₀) q₀) :
        gi g₀ =ᶠ[𝓝 y] gi (g i) := by
      filter_upwards [((contDiff_place .i).continuous.tendsto y).eventually (hi y hy)]
        with x hx
      unfold gi Cyl.back met
      rw [hx]
    exact
      { bridges := fun n hn t _ => e _ (.inl (.inr (mem_iUnion₂.mpr ⟨n, hn, t, rfl⟩)))
        red := fun t _ => e _ (.inl (.inl ⟨t, rfl⟩))
        logic := fun _ hb => e _ (logic_mem (MarkAPI.mounted hw hm) hb)
        socket := fun x hx _ t ht => e _ (.inr (mem_iUnion₂.mpr ⟨x, hx, t, ht, rfl⟩)) }
  filter_upwards [MarkAPI.privacy hw hm hg hq] with i hi
  refine Prod.ext (funext fun n => hi.detune n n.property) ?_
  rw [← hz]
  refine Prod.ext (funext fun r => hi.eval r r.property ?_) (congrArg (· - c.target) hi.red)
  cases r.val <;> simp [Row.shielded]

end Optics
end

/-!
## Physical marks for surgery

`Book` records the standing forward marks at a physical site. These readings:
* are smooth at the low level of the spacetime retraction;
* have privacy outside the closed inside;
* suffice to continue the site across surgery.
-/

section
open Stabilization.Branching

open Set Filter SmoothBranching.Hb Stabilization.Branching.Cal SmoothBranching.Cyl Stabilization.Branching.Cyl Stabilization.Pass Optics
open scoped Matrix.Norms.Elementwise Topology

abbrev job (e : Env) (p : ℕ) : Job :=
  e.job (shift p)

abbrev high (e : Env) : ℕ :=
  Surgery.high e.θ.S

variable [SiteCore] [SiteData]

structure Book (e : Env) (p : ℕ) (s : Site) (c : Card) (a : Dials (job e p)) : Prop where
  period : s.p = p
  good : SiteGood e false s
  cd : IsCd (high e) s.g
  depth : e.design.J = e.θ.J
  works : c.kit.Works (job e p) e.θ.S
  mounted : c.kit.Mounted (job e p) enclosure s.i (knob (job e p) c a) s.program
  zero : mark (job e p) c s.g a = 0

namespace Book

variable {e : Env} {p : ℕ} {s : Site} {c : Card} {a : Dials (job e p)}
    (h : Book e p s c a)
include h

lemma valid : e.θ.Valid := h.good.header.farm.turf

lemma low_le : e.θ.L ≤ high e := by unfold high Surgery.high; upar at h.valid.tower

lemma loss_le : 5 + (job e p).loss ≤ e.θ.L := by
  change 5 + (e.design.J + 4 * e.θ.a + 150) ≤ _
  rw [h.depth]
  upar at h.valid.tower

lemma pos : 0 < p := h.period ▸ h.good.header.p_pos

lemma mem {k : ℕ} (hk : k ≤ high e) : (Cyc.gauge p k).mem s.g := by
  rw [← h.period]
  exact Cyc.mem_of_echo h.good.header.p_pos h.good.header.echo (h.cd.of_le (Nat.cast_le.mpr hk))

lemma sliced : ∀ y ∈ interior enclosure, Sliced (gi s.g y) := by
  intro y hy
  have hr : rad (sp y) ≤ 0.125 := (interior_subset hy : y ∈ enclosure)
  exact h.good.header.base.sliced_i (hr.trans (by norm_num))

lemma smooth [MarkAPI] :
    ContDiffAt ℝ 5 (over (job e p) c) (Cyc.lift p e.θ.L s.g, a) := by
  have hv := Cyc.val_lift_of_mem (h.mem h.low_le)
  apply over_cd (m := 5) (U := enclosure) (h.works.of_le (by upar at h.valid.tower))
  · dsimp
    rw [hv]
    exact h.mounted.accepts
  apply Rig.Probe.OnCell.metric_path (c := .i) rfl contDiffAt_fst h.loss_le
  simpa only [Rig.Probe.OnCell.chamber, hv] using h.sliced

variable {ι : Type} {l : Filter ι}

lemma tends {k : ℕ} (hl : e.θ.L ≤ k) (hk : k ≤ high e)
    {f : ι → CellSpace p k} (ht : Tendsto f l (𝓝 (Cyc.lift p k s.g))) :
    TendsMetric (job e p) (job e p).loss (interior enclosure) l
      (fun i => gi (f i).val) (gi s.g) := by
  have hv := Cyc.val_lift_of_mem (h.mem hk)
  have he := h.loss_le
  apply TendsMetric.of_le (m := k) _ (by omega)
  rw [← hv]
  exact Rig.Probe.OnCell.tendsMetric (c := .i) (by omega)
    (by unfold Rig.Probe.OnCell.chamber; rw [hv]; exact h.sliced) ht rfl

lemma privacy [MarkAPI] [GraphPersistenceAPI] [SiteAssets] :
    ∀ᶠ f in 𝓝 (Cyc.lift p e.θ.L s.g),
      (∀ z, s.shell.sheet.gap z ≤ 0 → f.val =ᶠ[𝓝 (ofI z)] s.g) →
        mark (job e p) c f.val a = mark (job e p) c s.g a := by
  rw [h.zero]
  apply (eventually_nhdsWithin_iff
    (s := {f : CellSpace p e.θ.L | ∀ z, s.shell.sheet.gap z ≤ 0 → f.val =ᶠ[𝓝 (ofI z)] s.g})).mp
  apply hush h.works h.mounted h.zero
    (h.tends le_rfl h.low_le (tendsto_id.mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with f hf y hy
  exact hf y (h.good.geo.protected_gap hy)

/-- Continue physical sites along a vacuum family solving the marks. -/
lemma carry [MarkAPI] [SiteBridge] [SiteContinuation] [HeaderStrong]
    [l.IsCountablyGenerated]
    {f : ι → CellSpace p (high e)} {b : ι → Dials (job e p)}
    (ht : Tendsto f l (𝓝 (Cyc.lift p (high e) s.g)))
    (hb : Tendsto b l (𝓝 a))
    (hr : ∀ᶠ i in l, Render.Reg 2 p (f i).val)
    (hz : ∀ᶠ i in l, mark (job e p) c (f i).val (b i) = 0) :
    ∃ t : ι → Site,
      StrongShell e.farm l (fun i => (t i).shell) s.shell ∧
      ∀ᶠ i in l, (t i).g = (f i).val ∧ Book e p (t i) c (b i) := by
  obtain rfl := h.period
  obtain ⟨q, hq, hm⟩ := Optics.carry h.works h.mounted (h.tends h.low_le le_rfl ht) hb hz
  have hh := Cyc.tends ht
  rw [Cyc.val_lift_of_mem (h.mem le_rfl)] at hh
  have he := h.loss_le
  have hl := h.low_le
  let t (i) : Site := ⟨s.shell.move (f i).val, q i, s.record⟩
  have hs : StrongSite e l t s := by
    refine ⟨?_, .of_forall (fun i => (s.shell.move_dirty _).subset), hq, ?_, ?_⟩
    · have hj : e.farm.j ≤ high e := by
        apply le_trans _ hl
        unfold Farm.j
        upar at h.valid.tower
      exact h.good.header.coated.strong_move
        (.of_forall fun i => (f i).echo)
        (.of_forall fun i => (f i).isCd.of_le (Nat.cast_le.mpr hj))
        (fun x hx => (hh x hx).of_le (Nat.cast_le.mpr hj))
    · have hd : (job e s.p).loss ≤ high e := by omega
      exact fun x hx => (hh x hx).of_le (Nat.cast_le.mpr hd)
    · exact hm.mono fun _ => MarkAPI.mounted h.works
  have heart : ∀ᶠ i in l, Heart e.farm (cap false) (t i).shell := by
    filter_upwards [h.good.header.strong hs.shell, hr] with i hi hir
    exact Dwells.of_reg hi (hir.at_full one_lt_two (cutAll_pos _))
  refine ⟨t, hs.shell, ?_⟩
  filter_upwards [h.good.strong hs heart, hm, hz] with i hi him hiz
  exact ⟨rfl, rfl, hi, (f i).isCd, h.depth, h.works, him, hiz⟩

lemma hasDeriv [MarkAPI]
    {v : Fabric} {da : Dials (job e p)} {y : Y (job e p)}
    (hm : (Cyc.gauge p e.θ.L).mem v)
    (hd : diff (job e p) c.kit s.i (knob (job e p) c a) (gi v) (velocity (job e p) da) = y) :
    HasDerivAt (fun t : ℝ => mark (job e p) c (s.g + t • v) (a + t • da)) y 0 := by
  let x := (Cyc.lift p e.θ.L s.g, a)
  let dx := (Cyc.lift p e.θ.L v, da)
  have hx : x.1.val = s.g := Cyc.val_lift_of_mem (h.mem h.low_le)
  have hv : dx.1.val = v := Cyc.val_lift_of_mem hm
  have ht : HasDerivAt (fun t : ℝ => x + t • dx) dx 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const dx).const_add x)
  have hcd := h.smooth.differentiableAt (by decide)
  have hc := hcd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp [x])
  simp only [Function.comp_def, over, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Cyc.val_add, Cyc.val_smul, hx, hv] at hc
  have he := (diff_eq _ _ hc).symm.trans hd
  exact he ▸ hc

end Book
end

/-!
## First laser and surgery

The reverse laser carries a fixed device, so (using the reverse policy)
we can extract a single optical card. This lets us apply surgery with
readings for the standing marks.

`Ready`: a forward book, and nearby launch to switch policy.
-/

section
open Stabilization.Branching

open Filter SmoothBranching.Hb Stabilization.Branching.Cal SmoothBranching.Cyl Stabilization.Branching.Cyl Stabilization.Pass Optics SmoothBranching.Stab Stabilization.Branching.Stab
open scoped Matrix.Norms.Elementwise Topology

variable [SiteCore] [SiteData]

/-- Ready to start the second pass. -/
def Ready (k : ℕ) (f : Env) : Prop :=
  ∃ s : Site, ∃ p c a, Book f p s c a ∧
    ∃ (n : ℕ) (cfg : East.Config n),
      Surgery.Launch f.farm k cfg (mark (job f p) c) s.shell a

variable [Cusp.Engine] [Tracks] [SightAPI] [PassAPI]

variable {f : Env} {w : Safety} (hp : Partner f (back f w))
    {s : Console (back f w).θ} (hs : Fitted (back f w) true s)

variable [SiteIntro] [SiteBridge] [HeaderWorld]
    [MarkAPI] [GraphPersistenceAPI] [SiteAssets] [EAlg.CovarianceAPI]

include hp hs in
lemma prepare (p : ℕ) (hperiod : s.site.p = p)
    (c : Card) (hw : c.kit.Works (job f p) f.θ.S)
    (hd : s.cmd.device = c.device (job f p)) :
    let a := restrict (job f p) s.cmd.knobs
    Book f p s.site.rev c a ∧
      Surgery.Prepared f.farm f.θ.L (mark (job f p) c) s.site.rev.shell a := by
  subst p
  intro a
  have hdr := hs.good.header
  have tv : f.θ.Valid := hdr.farm.turf
  have hdep : (back f w).eastDepth ≤ 969 * f.θ.S / 1000 := by
    rw [Env.eastDepth, hp.depth]
    change 6 + (f.θ.J + 4 * f.θ.a + 150) ≤ _
    upar at tv.tower
  have hi : Surgery.input (high f) ≤ 969 * f.θ.S / 1000 := by
    rw [Surgery.input, high, Surgery.high, Render.loss_eq, Surgery.depth]
    upar at tv.tower
  have hhigh : high f ≤ Surgery.input (high f) := Nat.le_add_right _ _
  have cd : IsCd (969 * f.θ.S / 1000 : ℕ) s.site.g :=
    hs.latch.deck.cd.of_le (Nat.cast_le.mpr (show _ ≤ 98 * f.θ.S / 100 by omega))
  have g : PolicyGrade (back f w) s.site :=
    ⟨⟨_, hdr⟩, cd.of_le (Nat.cast_le.mpr hdep)⟩
  have m := hs.latch.keyed.east
  rw [hd] at m
  have hi' := hp.unpack g hw m
  obtain ⟨pst, mks⟩ := hp.supports_iff.mp m.supports
  -- Pass from the reversed to the forward site.
  have heart : Heart f.farm (cap false) s.site.rev.shell :=
    hs.good.heart.rev.reach pst.header.r_lo pst.header.r_hi
  have bk : Book f s.site.p s.site.rev c a := by
    refine ⟨rfl, SiteGood.of_marks pst heart mks,
      (cd.face true).of_le (Nat.cast_le.mpr (hhigh.trans hi)), hp.optical, hw, ?_, ?_⟩
    · rw [knob_restrict]
      exact hi'.mounted
    · rw [mark, knob_restrict]
      exact Prod.ext
        (funext fun n => hi'.mounted.calibrated.zero n n.property) (Prod.ext
        (funext fun r => hi'.mounted.calibrated.rows r r.property)
        (sub_eq_zero.mpr hi'.target.symm))
  refine ⟨bk, heart, heart.reg.at_full (cutAll_pos _) one_lt_two, ?_, ⟨bk.smooth, bk.zero, ?_⟩, ?_⟩
  · apply pst.header.ma.mono
    change 1.01 / f.θ.S ≤ 1 / (Surgery.input (high f) + (0.5 : ℝ))
    have hpos : (0 : ℝ) < f.θ.S := by upar at tv.tower
    rw [div_le_div_iff₀ hpos (by upar at tv.tower)]
    upar at tv.tower [hi]
  · intro y
    -- Read the meter rank as submersion of marks on physical tangents.
    let b := send (job f s.site.p) y
    obtain ⟨v, du, tv', hv⟩ := hs.latch.tangent b
    have h2 : 2 ≤ 969 * f.θ.S / 1000 := by upar at tv.tower
    have tw : Render.CapTangent 2 s.site.p (Surgery.input (high f)) s.site.rev.g (PRS.face true v) :=
      (tv'.face_tangent h2 (cd.of_le (by exact_mod_cast h2)) hdr.base.good
        (b := true) pst.header.base.good).of_le hi
    refine ⟨_, restrict _ du, tw, bk.hasDeriv ?_ ?_⟩
    · exact Cyc.mem_of_echo bk.pos tw.echo
        (tw.of_le (bk.low_le.trans hhigh)).isCd
    · rw [hd] at hv
      have hdif := (hp.diff_eq g hw hi' tv'.echo
        (tv'.isCd.of_le (Nat.cast_le.mpr hdep)) du b).mp hv
      rw [knob_restrict, velocity_restrict]
      exact hdif.trans (parse_send _ _)
  · have hmap := Surgery.Retraction.map_nhds (Cyc.lift s.site.p f.θ.L s.site.rev.g)
    rw [Cyc.val_lift_of_mem (bk.mem bk.low_le)] at hmap
    erw [← hmap]
    exact bk.privacy

include hp in
lemma ready [Stage] [FinaleAPI] {k : ℕ} (hn : f.dim ≠ 0)
    (hen : Surgery.Enabled k f.dim (Pass.width (job f 0)) f.θ.L f.θ.S)
    (hfp : Fireproof (back f w))
    (h : ∃ t, Rendered (back f w) false t) :
    Ready k f := by
  obtain ⟨D, d, s, hv, hl, hs⟩ := FinaleAPI.reverse h hfp hn
  have hperiod (x) (hx : x ∈ Pole.disk) : (s x).site.p = D.p := by
    rw [Site.p, (hs x hx).2.1]
    exact (hv.point x hx).period
  -- Extract one fixed card.
  obtain ⟨c, hw, hd⟩ :
      ∃ c : Card, c.kit.Works (job f D.p) f.θ.S ∧ d = c.device (job f D.p) := by
    have hx : (0 : Pole.Mat (back f w).n) ∈ Pole.disk := Metric.mem_closedBall_self zero_le_one
    rw [← hperiod 0 hx, ← (hs 0 hx).2.2.1]
    exact hp.card (hs 0 hx).1.latch.keyed.east
  let J := job f D.p
  let a (x) := restrict J (s x).cmd.knobs
  have hc : ContinuousOn a Pole.disk := fun x hx =>
    continuousWithinAt_restrict J fun i hi =>
      (hs x hx).2.2.2 i (hd.symm ▸ hi)
  have prep (x) (hx : x ∈ Pole.disk) :
      Book f D.p (s x).site.rev c (a x) ∧
      Surgery.Prepared f.farm f.θ.L (mark J c) (s x).site.rev.shell (a x) :=
    prepare hp (hs x hx).1 D.p (hperiod x hx) c hw ((hs x hx).2.2.1.trans hd)
  -- Use surgery, possible since the mark dimension ignores the period.
  obtain ⟨x, hx, _, cfg, hcfg⟩ := hen (φ := f.farm) (D := D) (f := mark J c) rfl rfl hv hl hc
    (fun x hx => by rw [← (hs x hx).2.1]; exact (prep x hx).2)
  refine ⟨(s x).site.rev, D.p, c, a x, (prep x hx).1, _, cfg, ?_⟩
  rw [← (hs x hx).2.1] at hcfg
  exact hcfg

open SmoothBranching.Ultra Stabilization.Branching.Ultra

/-- Ready in forward orientation, with design. -/
lemma inbound [Stage] [Pass.StartAPI] [FinaleAPI] [Surgery.API]
    (G : Network) (k : ℕ) :
    Ev (∃ f : Env, f.θ = Param.turf ∧ f.circuit = G.circuit ∧ f.rev = false ∧
      f.design.Good f.circuit f.θ.Λ ∧ Ready k f) := by
  -- Fix a large center dimension.
  let n := (Fintype.card (pairs k))^2 + 1
  -- Make a threshold depending only on mark dimension and low level.
  have hthr (m l) :
      ∃ t, Render.coreLevel ≤ l → ∀ S ≥ t, Surgery.Enabled k n m l S := by
    by_cases h : Render.coreLevel ≤ l
    · obtain ⟨t, ht⟩ := eventually_atTop.mp
        (Surgery.API.threshold k n m l (Nat.le_succ _) h)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose t ht using hthr
  let m : Hy ℕ := Pass.width
    ⟨G.circuit, plainDesign Param.turf.Λ Param.turf.J, .top, shift 0, Param.turf.a, false⟩
  have std : Std 1900 (t m Param.turf.L) := by upar
  have hh : Ev (t m Param.turf.L ≤ Param.turf.S) := by
    filter_upwards [std.lt_giant (show 1900 < 2000 by decide)] with i hi
    exact hi.le.trans (Nat.le_succ _)
  have hl : Ev (Render.coreLevel ≤ Param.turf.L) := by
    filter_upwards [(Std.const Render.coreLevel).lt_giant (show 0 < 1900 by decide)] with i hi
    exact hi.le
  filter_upwards [hh, hl, Pass.StartAPI.run, Param.turf_valid] with i hh hl run tv
  let π : Plan := ⟨G.circuit, plainDesign Param.turf.Λ Param.turf.J⟩
  have gd : π.design.Good π.circuit Param.turf.Λ :=
    G.circuit_good (by upar at tv.tower) (by upar at tv.tower)
  obtain ⟨f, w, hπ, hθ, hf, hn, hp, _, hfp, hr⟩ := run π rfl gd G.no_writes n
  refine ⟨f, hθ, congrArg Plan.circuit hπ, hf, ?_, ready hp ?_ ?_ hfp hr⟩
  · rw [Env.design, Env.circuit, hπ, hθ]
    exact gd
  · rw [hn]
    exact Nat.succ_ne_zero _
  · rw [hn, job, Env.job, Env.circuit, Env.design, hπ, hθ]
    exact ht _ _ hl _ hh

end

/-!
## Second pass

After surgery we can keep the old physical book. We no longer need
the old station in reverse; the purpose of that stabilization was
experimental. Instead take the spectral marker as our new policy, paint
an analytic station using the joint physical rank, and stabilize in
the forward direction.
-/

section
open Stabilization.Branching

open Filter SmoothBranching.Hb Stabilization.Branching.Cal SmoothBranching.Cyl Stabilization.Branching.Cyl Stabilization.Pass Optics SmoothBranching.Stab Stabilization.Branching.Stab
open scoped Matrix.Norms.Elementwise Topology

variable [SiteCore] [SiteData]
variable {f : Env} {p k n : ℕ} {s : Site} {c : Card} {a : Dials (job f p)}
  {cfg : East.Config n}

lemma active [MarkAPI] [SiteBridge] [SiteContinuation] [HeaderStrong]
    [HeaderFace] [HeaderWorld]
    (b : Book f p s c a)
    (l : Surgery.Launch f.farm k cfg (mark (job f p) c) s.shell a) :
    ∃ t a', Book f p t c a' ∧
      Surgery.Active f.farm k cfg (mark (job f p) c) p t.g a' ∧
      East.Inside t.shell cfg.prototype := by
  obtain rfl := b.period
  let x := Cyc.lift s.p (high f) s.g
  let A (z : CellSpace s.p (high f) × Dials (job f s.p)) :=
    Surgery.Active f.farm k cfg (mark (job f s.p) c) s.p z.1.val z.2
  have hm := Surgery.Retraction.map_nhds x
  rw [Cyc.val_lift_of_mem (b.mem le_rfl)] at hm
  have h := l.near
  erw [← hm, ← map_id (f := 𝓝 a), prod_map_map_eq, frequently_map, ← nhds_prod_eq] at h
  let L := 𝓝[{z | A z}] (x, a)
  have : L.NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr h)
  have hA : ∀ᶠ z in L, A z := self_mem_nhdsWithin
  have ht : Tendsto id L (𝓝 (x, a)) := tendsto_id.mono_left nhdsWithin_le_nhds
  rw [nhds_prod_eq] at ht
  obtain ⟨t, hs, hb⟩ := b.carry ht.fst ht.snd (hA.mono fun _ h => h.reg)
    (hA.mono fun _ h => h.exact_marks)
  have hi := East.Inside.persist b.good.header l.live.sound.right l.inside hs
  obtain ⟨z, ⟨e, b'⟩, h, hi⟩ := (hb.and (hA.and hi)).exists
  exact ⟨_, _, b', by rw [e]; exact h, hi⟩

/-- Update policy to monitor the quadratic and center. -/
def arm (f : Env) (k : ℕ) (cfg : East.Config n) : Env :=
  { f with policy := cfg.policy f.θ k }

lemma armed_good [SiteAssets] [SiteIntro]
    (hs : SiteGood f false s) (k : ℕ) (cfg : East.Config n) :
    SiteGood (arm f k cfg) false s :=
  SiteGood.of_marks
    (Posture.of_header hs.header (fun _ => hs.posture.safe)) hs.heart
    ⟨hs.marked, hs.geo, hs.marks.crossing, hs.marks.hits⟩

omit [SiteCore] [SiteData] in
lemma line (g v : Fabric) (t : ℝ) : geP (g + t • v) = geP g + t • geP v := by
  rw [geP, back_add, back_smul]

lemma draft {a : Dials (job f s.p)}
    (b : Book f s.p s c a)
    (h : Surgery.Active f.farm k cfg (mark (job f s.p) c) s.p s.g a)
    (holds : cfg.Holds f.θ k s.shell)
    (gauge : (cfg.device f.θ s.P).Gauge (75 * f.θ.S / 100) s.P s.e 0) :
    Draft (arm f k cfg) s c.kit (knob (job f s.p) c a) (cfg.device f.θ s.P) 0 := by
  have hn : 92 * f.θ.S / 100 ≤ high f := by unfold high Surgery.high; omega
  refine ⟨b.cd.of_le (Nat.cast_le.mpr hn), b.works, b.mounted.mono ?_,
    holds, fun _ _ => rfl, gauge, ?_⟩
  · exact fun _ hx => lt_of_le_of_lt (show _ ≤ (0.125 : ℝ) from hx) (by norm_num)
  · intro y q
    change Y (job f s.p) at y
    let M := (East.flat n).symm (fun i => q i)
    obtain ⟨v, da, tv, hd⟩ := h.rank (y, M)
    have h₁ := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt 0 hd
    have h₂ := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t : ℝ => cfg.mat s.P (geP (s.g + t • v))) M 0 at h₂
    refine ⟨v, velocity (job f s.p) da, 0, tv.of_le hn, allowed_velocity _ _,
      diff_eq _ _ h₁, ?_⟩
    have h' : HasDerivAt (fun t : ℝ => cfg.mat s.P (s.e + t • geP v)) M 0 :=
      h₂.congr_of_eventuallyEq (.of_forall fun t => congrArg _ (line s.g v t).symm)
    intro i hi
    exact (cfg.dval f.θ s.P s.e 0 h' 0 ⟨i, hi⟩).trans
      (congrFun ((East.flat n).apply_symm_apply (fun j => q j)) ⟨i, hi⟩)

public theorem assembly
    [Cusp.Engine] [Tracks] [SightAPI] [PassAPI] [SiteIntro] [SiteBridge]
    [HeaderWorld] [MarkAPI] [GraphPersistenceAPI] [SiteAssets] [EAlg.CovarianceAPI] [Stage]
    [StartAPI] [FinaleAPI] [Surgery.API]
    [SiteContinuation] [HeaderStrong] [HeaderFace] [PaintAPI]
    [Distinguish.GaugeAPI] [East.LicenseAPI] :
    BuildAPI where
  forward G k := by
    filter_upwards [inbound G k] with i h
    obtain ⟨f, hθ, hG, hf, hdes, s, p, c, a, b, n, cfg, l⟩ := h
    obtain ⟨t, a', b', h, hin⟩ := active b l
    obtain rfl := b'.period
    let e := arm f k cfg
    have holds : cfg.Holds e.θ k t.shell := ⟨h.live, h.mat, h.armed, hin⟩
    have hs := armed_good b'.good k cfg
    have hp : e.policy = cfg.policy e.θ k := rfl
    have legit : Legit e :=
      ⟨hs.header.farm, hdes, b'.depth, East.LicenseAPI.license hp b'.depth⟩
    have fire : Fireproof e := East.LicenseAPI.fireproof hp
    have r := PaintAPI.paint legit hs (draft b' h holds
      (Distinguish.GaugeAPI.gauge hs.heart b'.cd holds))
    have hn : e.n = 0 := ite_eq_right (by change ¬ f.rev = true; simp [hf])
    obtain ⟨u, hu⟩ := FinaleAPI.forward r fire hn
    exact ⟨e, u, n, cfg, hθ, hG, hf, rfl, hu⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Build.assembly

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Build
