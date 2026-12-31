module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Dawn
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig

open Stabilization

/-!
# Smooth paths

Optical coordinates in the expanding chamber. Even if the filled
metric isn't very regular at the centers, the high regularity needed
here holds along our beams. We bootstrap regularity of the paths
from the belt (using west labels) and the ray ODE.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

-- Keep a common API context across a stage.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray

open Set Filter Stabilization.Branching.Cal SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Cyl Stabilization.Branching.Cyl Bichar Ultra Geometry
open PRS PRS.Flight
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open SmoothBranching.Extensions

def sail (a : Rig) (i : Fin a.n) (p : Label × ℝ) : Sky :=
  a.fly i p.1 p.2

def state (a : Rig) (i : Fin a.n) (p : Label × ℝ) : Phase :=
  (a.sail i p).phase

def contact (a : Rig) (i : Fin a.n) (p : Label × ℝ) : V 4 :=
  (a.sail i p).cov a.air

/-- After entry. -/
structure OpenAt (a : Rig) (i : Fin a.n) (p : Label × ℝ) : Prop where
  label : p.1 ∈ a.fleet.labels
  after : a.entry i p.1 < p.2

abbrev fine (a : Rig) : ℕ := order a.φ - 1

variable {a : Rig} {i : Fin a.n} {p : Label × ℝ} {x : V 4}
lemma OpenAt.go (g : a.OpenAt i p) : a.Goes i p.1 p.2 := ⟨g.label, g.after.le⟩

lemma state_pos : a.hit i p = tx p.2 (a.state i p).1 := by
  simpa [hit_time] using! (tx_sp (a.hit i p)).symm

abbrev Travels (a : Rig) (i : Fin a.n) (p : Label × ℝ) := a.Goes i p.1 p.2

namespace Ready

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]
variable (h : a.Ready) {l : Label}
include h

lemma nozzle (i) (hl : l ∈ a.fleet.labels) :
    Nozzle (shrink false a.fake) (a.init i) l := by
  have n := h.nav i hl
  have c : shrink false a.fake (a.init i l).1 = a.shell.i (a.init i l).1 :=
    ((Shell.notMem_dirty (n.launch_radius.le.trans (by norm_num))).mp
      (n.vi.clean n.vi.start)).self_of_nhds.symm
  have m := (h.route.spray i (Fleet.le_wide hl)).launch.self_of_nhds
  exact ⟨m.cd, fun v => by rw [Sky.cov, c]; exact m.taut v, m.vert, m.rank⟩

lemma cd_ray (i) (hl : l ∈ a.fleet.labels) :
    ContDiffAt ℝ ∞ (a.ray i) l :=
  cd_turn.contDiffAt.comp l (h.nozzle i hl).cd

lemma D_ray (i) (hl : l ∈ a.fleet.labels) (v) :
    fderiv ℝ (a.ray i) l v = turnSky (fderiv ℝ (a.init i) l v) :=
  DFunLike.congr_fun (turnL.hasFDerivAt.comp l (h.nozzle i hl).diff.hasFDerivAt).fderiv v

lemma cross_cont (i) (hl : l ∈ a.fleet.labels) {r} (hr : r ∈ ringSet) :
    ContinuousAt (fun l => a.cross i l r) l :=
  ((h.profile i hl).crosses true hr).cd.continuousAt.comp
    (f := fun l => (a.ray i l, r)) ((h.cd_ray i hl).continuousAt.prodMk_nhds continuousAt_const)

lemma entry_cont (i) (hl : l ∈ a.fleet.labels) : ContinuousAt (a.entry i) l :=
  h.cross_cont i hl ring_rad

lemma near_open (g : a.OpenAt i p) : ∀ᶠ y in 𝓝 p, a.OpenAt i y := by
  filter_upwards [continuousAt_fst (a.fleet.labels_open.mem_nhds g.label),
    ((h.entry_cont i g.label).comp (x := p) continuousAt_fst).eventually_lt
      continuousAt_snd g.after] with _ hl ht
  exact ⟨hl, ht⟩

lemma cd_hit (g : a.Travels i p) : ContDiffAt ℝ 2 (a.hit i) p :=
  by
    have d : ContDiffAt ℝ 2 (fun p => (a.ray i p.1, p.2)) p :=
      (((h.cd_ray i g.label).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp p contDiffAt_fst).prodMk
        contDiffAt_snd
    have cx := (h.point g).cd.comp p d
    exact cx.fst

lemma D_hit (g : a.Travels i p) (v) :
    fderiv ℝ (a.hit i) p v =
      (fderiv ℝ (fun y : Sky × ℝ => sky a.fake false true y.1 y.2)
        (a.ray i p.1, p.2) (fderiv ℝ (a.ray i) p.1 v.1, v.2)).1 := by
  have j := HasTan.id p v
  exact (((j.fst.comp (HasTan.of_diff
    ((h.cd_ray i g.label).differentiableAt (by simp)))).prod j.snd).comp
      (HasTan.of_diff ((h.point g).cd.differentiableAt (by simp)))).fst.eq

lemma time (g : a.Travels i p) (v) : fderiv ℝ (a.hit i) p v 0 = v.2 := by
  let m := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  have e : m ∘ a.hit i = Prod.snd := funext hit_time
  have d := m.hasFDerivAt.comp p ((h.cd_hit g).differentiableAt (by simp)).hasFDerivAt
  rw [e] at d
  exact DFunLike.congr_fun (d.unique (hasFDerivAt_snd)) v

lemma phase (g : a.Travels i p) (v) :
    a.contact i p ⬝ᵥ fderiv ℝ (a.hit i) p v = v.1.1 := by
  rw [h.D_hit g]
  refine ((h.point g).contact _).trans ?_
  dsimp only
  rw [h.D_ray i g.label, Rig.ray, turnSky_fst,
    (in_out a.fake false).dot (h.cast i g.label).start.run.start.1, (h.nozzle i g.label).taut]
  simp

lemma vert (i) (hl : l ∈ a.fleet.labels) {u : Label} (hu : u.1 = 0) :
    (fderiv ℝ (a.ray i) l u).1 = 0 := by
  rw [h.D_ray i hl, turnSky_fst, (h.nozzle i hl).vert u hu]
  simp [taus]

lemma rank (i) (hl : l ∈ a.fleet.labels) {u : Label} (hu : u.1 = 0) {r : ℝ}
    (hp : (fderiv ℝ (a.ray i) l u).2 = r • (a.ray i l).2) : u = 0 := by
  rw [h.D_ray i hl, Rig.ray, turnSky_snd, turnSky_snd, smul_neg, neg_inj] at hp
  exact (h.nozzle i hl).rank u r hu hp

lemma switch (g : a.Travels i p) : Switch 2 (a.hit i) p := by
  refine Switch.make (by simp [Label, V, Module.finrank_prod]) (by simp) (h.cd_hit g) ?_
  intro v e
  have ht : v.2 = 0 := by rw [← h.time g, e]; rfl
  have hu : v.1.1 = 0 := by rw [← h.phase g, e, dotProduct_zero]
  rw [h.D_hit g, ht, ← Prod.eta (fderiv ℝ (a.ray i) p.1 v.1), h.vert i g.label hu] at e
  obtain ⟨_, hp⟩ := (h.point g).lens (by simp) _ e
  exact Prod.ext (h.rank i g.label hu hp) ht

lemma strict {k : ℤ} (g : a.Travels i p)
    (hx : 0.113 < radF (sp (a.path i k p))) : a.OpenAt i p := by
  refine ⟨g.label, ((h.point g).rad_lt_iff ring_rad).mp ?_⟩
  rw [path, sp_add, step, Fleet.sp_step, add_zero, lt_radF_iff (by norm_num) (by norm_num)] at hx
  exact hx.trans (by norm_num [rflip, Flight.radius])

/-! ## Bootstrap high regularity from the belt -/

lemma large : 3 ≤ order a.φ := h.route.three

lemma fine_two : (2 : ℕ∞ω) ≤ a.fine := by
  exact_mod_cast (Nat.le_sub_one_of_lt h.large)

lemma on_belt (g : a.Travels i p) (b : radF (sp (a.hit i p)) ∈ Ioo 0.113 0.134) :
    ∃ d, a.fleet.On i d p.1 (World.switchF (a.hit i p)) :=
  (h.belt_base i g.label b).mpr ⟨p.2, g, rfl⟩

lemma cd_belt (g : a.OpenAt i p) (b : radF (sp (a.hit i p)) ∈ Ioo 0.113 0.134) :
    ContDiffAt ℝ a.fine (a.state i) p := by
  let M := order a.φ
  have pos : (M : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le (by decide) h.large)
  have le : (a.fine : ℕ∞ω) + 1 ≤ M := by
    exact_mod_cast (show a.fine + 1 ≤ M from Nat.sub_add_cancel
      ((by decide : 1 ≤ 3).trans h.large) |>.le)
  let X := a.hit i
  let L (x : V 4) := (a.fleet.label (World.switchF x), x 0)
  have s : Switch 2 X p := h.switch g.go
  have c : ContDiffAt ℝ M L (X p) := by
    obtain ⟨_, o⟩ := h.on_belt g.go b
    exact ((h.full.smooth.label o.lanes o.field).comp (X p)
      ((World.contDiff_switchF.of_le (WithTop.coe_le_coe.mpr (le_top (a := (M : ℕ∞))))).contDiffAt)).prodMk
        (contDiff_apply ℝ ℝ 0).contDiffAt
  have e : L ∘ X =ᶠ[𝓝 p] id := by
    filter_upwards [h.near_open g, s.diff.continuousAt ((continuous_radF.comp continuous_sp)
      |>.continuousAt (isOpen_Ioo.mem_nhds b))] with y gy by'
    obtain ⟨_, o⟩ := h.on_belt gy.go by'
    exact Prod.ext (h.full.toGeometry.on_label o) (hit_time y)
  -- Raise regularity by descent
  have cd : ContDiffAt ℝ M X p := by
    have both : Switch M L (X p) := by
      have d := e.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp p (c.differentiableAt pos) s.diff, fderiv_id] at d
      refine ⟨pos, c, Function.Bijective.of_comp_iff _ s.full |>.mp ?_⟩
      exact show Function.Bijective ⇑((fderiv ℝ L (X p)).comp (fderiv ℝ X p)) by
        rw [d]
        exact Function.bijective_id
    rw [← (show L (X p) = p from e.self_of_nhds)]
    exact both.descend (contDiffAt_id.congr_of_eventuallyEq (s.near
      (e.mono fun _ ey => congrArg X ey)))
  have c₀ := cd.of_le ((le_add_of_nonneg_right zero_le_one).trans le)
  -- Momentum is visible as the phase gradient
  let u := fun x => (L x).1.1
  have cu : ContDiffAt ℝ a.fine (grad u) (X p) :=
    contDiffAt_pi.mpr fun _ =>
      (c.fst.fst.fderiv_right le).clm_apply contDiffAt_const
  have eq : a.contact i =ᶠ[𝓝 p] grad u ∘ X := by
    filter_upwards [h.near_open g, e.eventuallyEq_nhds] with y gy ey

    exact ((h.switch gy.go).gradient (φ := u) (p := fun y => y.1.1)
      (ey.mono fun _ ez => congrArg (fun p => p.1.1) ez) contDiffAt_fst.fst
      (fun v => (HasTan.id y v).fst.fst.eq.trans (h.phase gy.go v).symm)).symm
  have w : a.state i = (fun y => (sp (X y), sp (a.contact i y))) := by
    funext y
    rw [contact, Sky.cov, sp_wav]; rfl
  rw [w]
  exact ((contDiff_sp.of_le (WithTop.coe_le_coe.mpr (le_top (a := (a.fine : ℕ∞))))).contDiffAt.comp p c₀).prodMk
    ((contDiff_sp.of_le (WithTop.coe_le_coe.mpr (le_top (a := (a.fine : ℕ∞))))).contDiffAt.comp p
      ((cu.comp p c₀).congr_of_eventuallyEq eq))

lemma belt_exists (i) (hl : l ∈ a.fleet.labels) :
    ∃ t, a.OpenAt i (l, t) ∧ radF (sp (a.hit i (l, t))) ∈ Ioo 0.113 0.134 := by
  have hr : 0.125 ∈ ringSet := ⟨enter_range.2.le.trans (by norm_num), by norm_num [Flight.radius]⟩
  have c := h.profile i hl
  let t := a.cross i l 0.125
  have e : rad (sp (a.hit i (l, t))) = 0.125 := (c.crosses true hr).rad_eq
  refine ⟨t, ⟨hl, c.anti true hr ring_rad (by norm_num [Flight.radius])⟩, ?_⟩
  rw [radF_eq (e.symm ▸ by norm_num), e]
  constructor <;> norm_num [rflip]

variable {s t : ℝ}

lemma move (g : a.Goes i l s) (ht : a.Goes i l t) :
    Bichar.ray a.air s (a.state i (l, s)) t = a.state i (l, t) := by
  have e := congrArg Sky.phase ((h.point g).atTime ht.after)
  rw [Sky.phase_atTime, sky_t] at e
  exact e

lemma segment (g : a.Goes i l s) (ht : a.Goes i l t) :
    Through a.air clear s (a.state i (l, s)) t := by
  refine ⟨((h.point g).through ht.after).lives, ?_⟩
  intro u hu
  have gu : a.Goes i l u := ⟨g.label, (le_min g.after ht.after).trans hu.1⟩
  rw [h.move g gu]
  exact (state_pos (p := (l, u))) ▸ h.in_clear gu

lemma flow_cd {e} (tape : Through a.air clear s e t) :
    ContDiffAt ℝ a.fine (inputs (Bichar.ray a.air)) (s, e, t) := by
  apply tape.lives.cd (le_trans (by decide) h.fine_two) (by simp)
  intro u hu
  refine (h.clear_cd (tape.mem u hu)).of_le ?_
  exact_mod_cast (by unfold fine; omega : a.fine + 1 ≤ order a.φ + 10)

lemma cd_state (g : a.OpenAt i p) :
    ContDiffAt ℝ a.fine (a.state i) p := by
  obtain ⟨s, gs, b⟩ := h.belt_exists i g.label
  let m (y : Label × ℝ) := (s, a.state i (y.1, s), y.2)
  have dm : ContDiffAt ℝ a.fine m p := contDiffAt_const.prodMk
    (((h.cd_belt gs b).comp p (contDiffAt_fst.prodMk contDiffAt_const)).prodMk contDiffAt_snd)
  refine ((h.flow_cd (h.segment gs.go g.go)).comp p dm).congr_of_eventuallyEq ?_
  filter_upwards [h.near_open g,
    (continuousAt_fst.prodMk_nhds tendsto_const_nhds).eventually (h.near_open gs)] with _ gy gy'
  exact (h.move gy'.go gy.go).symm

lemma high (g : a.OpenAt i p) : ContDiffAt ℝ a.fine (a.hit i) p := by
  rw [show a.hit i = fun p => tx _ _ from funext fun _ => state_pos]
  exact contDiffAt_snd.tx (h.cd_state g).fst

lemma pathDeriv (k) : fderiv ℝ (a.path i k) p = fderiv ℝ (a.hit i) p :=
  fderiv_add_const _

lemma pathSwitch (k) (g : a.OpenAt i p) : Switch a.fine (a.path i k) p :=
  ⟨((by decide : (0 : ℕ∞ω) < 2).trans_le h.fine_two).ne',
   (h.high g).add contDiffAt_const, h.pathDeriv k ▸ (h.switch g.go).full⟩

end Ready

/-! ## The jacket -/

def From (a : Rig) (x : V 4) (p : Label × ℝ) :=
  ∃ i k, a.Travels i p ∧ x = a.path i k p

def size (a : Rig) (p : Label × ℝ) : ℝ := a.fleet.size p.1

open Classical in
def read (a : Rig) (x : V 4) : Label × ℝ :=
  if ∃ p, a.From x p then Classical.epsilon (a.From x)
  else ((4 * a.fleet.width, 0), 0)

def beam (a : Rig) : Next.Beam where
  ρ x := trim (a.size (a.read x))
  φ x := amp (a.size (a.read x)) * (a.read x).1.1
  age x := amp (a.size (a.read x)) * (a.read x).2

def mark (a : Rig) (x : V 4) : V 3 :=
  tx (a.read x).1.1 (a.read x).1.2

lemma size_nonneg (a : Rig) (p) : 0 ≤ a.size p := by
  unfold size Fleet.size
  positivity

lemma From.add (g : a.From x p) (n) : a.From (x + a.step n) p := by
  obtain ⟨i, k, g, rfl⟩ := g
  exact ⟨i, k+n, g, by rw [path, path, add_assoc, step, Fleet.step_add]⟩

lemma read_per (a : Rig) : Function.Periodic a.read (tx a.s.P 0) := by
  rw [show tx a.s.P 0 = a.step 1 by simp [step, Fleet.step]; rfl]
  intro x
  rw [read, read, show a.From (x + a.step 1) = a.From x by
    ext p
    exact ⟨fun g => by simpa [step] using g.add (-1), fun g => g.add _⟩]

lemma per (a : Rig) : BeamPer a.beam a.s.P :=
  ⟨a.read_per.comp (fun p => trim (a.size p)), a.read_per.comp (fun p => amp (a.size p) * p.1.1),
    a.read_per.comp (fun p => amp (a.size p) * p.2)⟩

lemma mark_per (a : Rig) : Function.Periodic a.mark (tx a.s.P 0) :=
  a.read_per.comp (fun p => tx p.1.1 p.1.2)

lemma read_spec (h : ∃ p, a.From x p) : a.From x (a.read x) := by
  rw [read, ite_eq_left h]; exact Classical.epsilon_spec h

namespace Ready
open Ultra.Extensions

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]
variable (h : a.Ready)
include h

lemma found (low : a.size (a.read x) < 16) : a.From x (a.read x) := by
  apply read_spec
  by_contra off
  simp [read, off, size, Fleet.size, mul_pow,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 h.full.width_pos.ne')] at low
  norm_num at low

lemma read_path (k) (g : a.Travels i p) : a.read (a.path i k p) = p := by
  obtain ⟨_, _, g', e⟩ := read_spec ⟨_, i, k, g, rfl⟩
  obtain ⟨-, -, l, t⟩ := h.unique g' g e.symm
  exact Prod.ext l t

lemma left (k) (g : a.OpenAt i p) : a.read ∘ a.path i k =ᶠ[𝓝 p] id :=
  (h.near_open g).mono fun _ gy => h.read_path k gy.go

lemma right (k) (g : a.OpenAt i p) : a.path i k ∘ a.read =ᶠ[𝓝 (a.path i k p)] id :=
  (h.pathSwitch k g).near ((h.left k g).mono fun _ e => congrArg (a.path i k) e)

lemma cd_read (k) (g : a.OpenAt i p) : ContDiffAt ℝ a.fine a.read (a.path i k p) :=
  (h.pathSwitch k g).descend (contDiffAt_id.congr_of_eventuallyEq (h.left k g))

lemma label_iff (l) (hx : radF (sp x) ∈ Ioo 0.113 0.134) :
    (∃ t, a.From x (l, t)) ↔ ∃ i k b, a.fleet.Echo i k b l (World.switchF x) := by
  constructor
  · rintro ⟨t, i, k, g, e⟩
    exact ⟨i, -k, (h.belt i k g.label hx).mpr ⟨t, g, e.symm⟩⟩
  · rintro ⟨i, k, b, g⟩
    obtain ⟨t, h', e⟩ := (h.belt i (-k) g.small hx).mp ⟨b, by rwa [neg_neg]⟩
    exact ⟨t, i, -k, h', e.symm⟩

lemma compat {w : Next.Beam} (hw : Wears a.fleet w) (x)
    (hx : radF (sp x) ∈ Ico 0.114 0.134) :
    a.beam.ρ x = w.ρ (World.switchF x) ∧ a.beam.φ x = w.φ (World.switchF x) := by
  have b : radF (sp x) ∈ Ioo 0.113 0.134 := ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
  by_cases hx' : World.switchF x ∈ a.fleet.lanes
  · obtain ⟨t, i, k, g, e⟩ := (h.label_iff _ b).mpr (Fleet.label_spec hx')
    have r := (congrArg a.read e).trans (h.read_path k g)
    rw [(hw.lane hx').1, (hw.lane hx').2]
    simp [beam, r, size, Fleet.phase]
  · have hi : 14 ≤ a.size (a.read x) := by
      by_contra! lo
      obtain ⟨i, k, b', g⟩ := (h.label_iff _ b).mp ⟨_, h.found (lo.trans (by norm_num))⟩
      exact hx' g.lanes
    have bare := hw.bare ((World.rad_switchF (is_belt b)).trans_lt b.2) hx'
    simp [beam, bare, trim_large hi, amp_large hi]

/-! ## Topology: limited-time pieces are closed, and no late accumulation on the belt -/

lemma branches {y : Hy (V 4)} {r : ℝ} (hr : r < 16)
    (hs : Ev (a.size (a.read y) ≤ r)) :
    ∃ i, ∃ k : Hy ℤ,
      Ev (a.Travels i (a.read y) ∧ y = a.path i k (a.read y)) := by
  obtain ⟨i, hi⟩ := fin_some (hs.mono fun s => h.found (s.trans_lt hr))
  exact ⟨i, ev_exists.mp hi⟩

lemma narrow {l : Hy Label} {r} (hr : r < 16) (hl : Ev (a.fleet.size l ≤ r)) :
    ∃ m, m ∈ a.fleet.labels ∧ Near (𝓝 m) l := by
  obtain ⟨m, s, n⟩ := h.route.label_limit hl
  exact ⟨m, s.trans_lt hr, n⟩

lemma limit {p : Label × ℝ} {y : Hy (Label × ℝ)} (n : Near (𝓝 p) y)
    (g : Ev (a.Travels i y)) (hl : p.1 ∈ a.fleet.labels) :
    a.Travels i p :=
  ⟨hl, le_of_tendsto_of_tendsto
    (n.fst.map_nhds (h.entry_cont i hl)).tendsto n.snd.tendsto (g.mono fun t => t.after)⟩

lemma held {y : Hy (V 4)} (n : Near (𝓝 x) y) {r} (hr : r < 16)
    (hs : Ev (a.size (a.read y) ≤ r))
    (b : (∃ M, Ev ((a.read y).2 ≤ M)) ∨ radF (sp x) < 0.134) :
    Near (𝓝 (a.read x)) (a.read y) := by
  obtain ⟨i, k, w⟩ := h.branches hr hs
  obtain ⟨m, hm, l⟩ := h.narrow hr hs
  have top : ∃ M, Ev ((a.read y).2 ≤ M) := by
    rcases b with h'|b
    · exact h'
    have low : enter < rad (sp x) :=
      lt_of_le_of_lt (by norm_num [enter, Flight.radius, invR, rflip])
        ((radF_lt_iff (by norm_num) (by norm_num)).mp b)
    have hr' : enter ∈ ringSet := ⟨le_rfl, ring_rad.1⟩
    obtain ⟨M, hm'⟩ := exists_gt (a.cross i m enter)
    have v := (l.map_nhds (h.cross_cont i hm hr')).ev (eventually_le_nhds hm')
    refine ⟨M, ?_⟩
    filter_upwards [w, v, (n.map_nhds cont_radius.continuousAt).ev
      (eventually_gt_nhds low)] with _ g v b
    rw [Ray.radius, g.2, path, sp_add, step, Fleet.sp_step, add_zero] at b
    exact (lt_of_not_ge (((h.point g.1).rad_le_iff hr').not.mp b.not_ge)).le.trans v
  obtain ⟨M, u⟩ := top
  obtain ⟨B, b⟩ := exists_lt (a.entry i m)
  have j := (l.map_nhds (h.entry_cont i hm)).ev (eventually_ge_nhds b)
  obtain ⟨t, _, tn⟩ := isCompact_Icc.exists_near (x := (a.read y).2)
    (s := Icc B M) (((j.and u).and w).mono
      fun ⟨⟨b, hi⟩, g, _⟩ => ⟨b.trans g.after, hi⟩)
  have pn : Near (𝓝 (m, t)) (a.read y) := l.tendsto.prodMk_nhds tn.tendsto
  have g := h.limit pn w.left hm
  have hx := pn.map_nhds (h.cd_hit g).continuousAt
  obtain ⟨z, -, e⟩ := h.route.toAtlas.synchronize (k := k) hx n (w.right.mono fun e => by
    rw [← h.route.step]
    exact e.symm)
  rw [← h.route.step] at e
  rw [← e, show _ + _ = a.path i z (m, t) from rfl, h.read_path z g]
  exact pn

omit h in
lemma cd_size (a : Rig) {m : ℕ∞} : ContDiff ℝ m a.size :=
  a.fleet.cd_size.comp contDiff_fst

omit h in
lemma low {x} {r} (hr : r ≤ 13) (hx : a.beam.ρ x ≤ r) :
    a.size (a.read x) ≤ r ∧ a.beam.age x = (a.read x).2 :=
  let s := (trim_le hr).mp hx
  ⟨s, by simp [beam, amp_small (s.trans hr)]⟩

lemma closed {r} (hr : r ≤ 13) (M : ℝ) : IsClosed {x | a.beam.ρ x ≤ r ∧ a.beam.age x ≤ M} := by
  have e (x) : a.beam.ρ x ≤ r ∧ a.beam.age x ≤ M ↔
      a.size (a.read x) ≤ r ∧ (a.read x).2 ≤ M := by
    constructor
    · rintro ⟨b, c⟩
      exact ⟨(low hr b).1, (low hr b).2 ▸ c⟩
    · rintro ⟨b, c⟩
      simpa [beam, amp_small (b.trans hr), trim_small (b.trans hr)] using And.intro b c
  simp_rw [e]
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    eventually_iff_near.mpr fun y ny => ?_)
  refine ev_not.mpr fun hy => hx ?_
  have n := h.held ny (hr.trans_lt (by norm_num)) hy.left (.inl ⟨_, hy.right⟩)
  exact ⟨le_of_tendsto (n.map_nhds
    (cd_size (m := ⊤) a).continuous.continuousAt).tendsto hy.left,
    le_of_tendsto n.snd.tendsto hy.right⟩

lemma collar (hx : radF (sp x) ∈ Ioo 0.113 0.134) :
    ContDiffAt ℝ a.fine a.beam.ρ x ∧ ContDiffAt ℝ a.fine a.beam.φ x ∧
    ContDiffAt ℝ a.fine a.beam.age x := by
  by_cases low : a.size (a.read x) < 16
  · obtain ⟨i, k, g, e⟩ := h.found low
    have c : ContDiffAt ℝ a.fine a.read x := by
      rw [e]
      exact h.cd_read k (h.strict g (e ▸ hx.1))
    have d := (cd_size (m := a.fine) a).contDiffAt.comp x c
    have t := (cd_amp (m := a.fine)).contDiffAt.comp x d
    exact ⟨(cd_trim (m := a.fine)).contDiffAt.comp x d, t.mul c.fst.fst, t.mul c.snd⟩
  have high : ∀ᶠ y in 𝓝 x, ¬ a.size (a.read y) ≤ 14 := by
    refine eventually_iff_near.mpr fun y ny => ev_not.mpr fun small => low ?_
    have n := (h.held ny (show (14 : ℝ) < 16 by norm_num) small (.inr hx.2)).map_nhds
      (cd_size (m := ⊤) a).continuous.continuousAt
    exact (le_of_tendsto n.tendsto small).trans_lt (by norm_num)
  exact ⟨contDiffAt_const.congr_of_eventuallyEq
      (high.mono fun _ s => trim_large (le_of_not_ge s)),
    (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (high.mono fun _ s => by simp [beam, amp_large (le_of_not_ge s)]),
    (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (high.mono fun _ s => by simp [beam, amp_large (le_of_not_ge s)])⟩

/-! ## Optical coordinates at low aperture -/

end Ready

abbrev decode (x : V 4) : Label × ℝ := (Label.unpack x, x 0)

def localMap (a : Rig) (i : Fin a.n) (p : Label × ℝ) (v : V 4) : V 4 :=
  a.hit i (decode v + p)

def timeFee (a : Rig) (i : Fin a.n) (p : Label × ℝ) : ℝ :=
  let D := fderiv ℝ (a.hit i) p
  let G := a.air (a.hit i p)
  (-(G⁻¹ 0 0)) * ((G *ᵥ D (0, 1)) ⬝ᵥ D ((1, 0), 0))

structure Pilot (a : Rig) (A : Met) (x : V 4) (i : Fin a.n) (p : Label × ℝ) : Prop
    extends a.beam.Optical A x where
  germ_ρ : a.beam.ρ =ᶠ[𝓝 x] a.size ∘ a.read
  germ_φ : a.beam.φ =ᶠ[𝓝 x] fun y => (a.read y).1.1
  germ_age : a.beam.age =ᶠ[𝓝 x] fun y => (a.read y).2
  duration (v) : fderiv ℝ a.beam.age x v = v 0
  station : fderiv ℝ a.mark x (a.beam.vec A x) = 0
  time : (a.beam.vec A x 0)⁻¹ = a.timeFee i p

namespace Ready

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]
variable (h : a.Ready)
include h

lemma cd_mark (k) (g : a.OpenAt i p) : ContDiffAt ℝ a.fine a.mark (a.path i k p) :=
  let c := h.cd_read k g
  c.fst.fst.tx c.fst.snd

omit h in
lemma decode_add (x y) : decode (x+y) = decode x + decode y := by
  simp [decode, Label.unpack, sp_add]

omit h in
lemma decode_zero : decode 0 = 0 := by simp [decode, Label.unpack]

omit h in
lemma decode_cd : ContDiff ℝ ∞ decode :=
  Label.cd_unpack.prodMk (contDiff_apply ℝ ℝ 0)

omit h in
lemma jacmat_add_const (f : V 4 → V 4) (c x : V 4) :
    jacmat (fun y => f y + c) x = jacmat f x := by
  ext
  rw [jacmat_apply, jacmat_apply, pd, fderiv_add_const]
  rfl

lemma det (k) (g : a.OpenAt i p) :
    (jacmat (Next.Beam.frame a.mark) (a.path i k p)).det *
      (jacmat (a.localMap i p) 0).det = 1 := by
  let f := Next.Beam.frame a.mark
  let φ := fun v => decode v + p
  have cφ : ContDiff ℝ ∞ φ := decode_cd.add contDiff_const
  have z : φ 0 = p := by simp [φ, decode_zero]
  have e : f ∘ ((a.path i k) ∘ φ) =ᶠ[𝓝 0]
      fun v => v + (p.1.pack p.2 + a.step k) := by
    filter_upwards [cφ.continuous.continuousAt.eventually
      (z.symm ▸ h.left k g : a.read ∘ a.path i k =ᶠ[𝓝 (φ 0)] id)] with v ev
    change a.read (a.path i k (φ v)) = φ v at ev
    have w : φ v = decode (v + p.1.pack p.2) := by rw [decode_add]; simp [φ, decode]
    simp only [Function.comp_apply, f, Next.Beam.frame, mark, ev]
    rw [path, Pi.add_apply, hit_time, w, ← add_assoc, step, Fleet.step, tx_zero]
    generalize v + p.1.pack p.2 = u
    change tx (u 0 + _) (tx (sp u 0) (sp (sp u))) = _
    rw [tx_sp, ← add_zero (sp u), tx_add, tx_sp]

  have c : DifferentiableAt ℝ (a.path i k) (φ 0) := by rw [z]; exact (h.pathSwitch k g).diff
  have d := c.comp 0 (cφ.differentiable (by simp) 0)
  have cf : DifferentiableAt ℝ f (((a.path i k) ∘ φ) 0) := by
    rw [Function.comp_apply, z]
    exact (((contDiff_apply ℝ ℝ 0).contDiffAt.tx (h.cd_mark k g))).differentiableAt
      (h.pathSwitch k g).order
  have u := congrArg Matrix.det e.jacmat_eq
  rw [jacmat_comp cf d, Matrix.det_mul, Function.comp_apply, z, jacmat_add_const,
    show (fun v : V 4 => v) = id from rfl, jacmat_id, Matrix.det_one] at u
  rwa [show a.path i k ∘ φ = fun v => a.localMap i p v + a.step k from rfl,
    jacmat_add_const] at u

lemma east_hit (k) (g : a.OpenAt i p) : a.east (a.path i k p) = a.air (a.hit i p) := by
  have per : Function.Periodic a.east (tx a.s.P 0) :=
    h.period_eq ▸ h.header.echo.back .f
  rw [path, show a.step k = k • tx a.s.P 0 by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]; rfl, per.zsmul k]
  exact (h.clean (h.in_clear g.go)).self_of_nhds.symm

lemma tangent (g : a.OpenAt i p) :
    fderiv ℝ (a.hit i) p (0, 1) = tang (a.air (a.hit i p)) (a.sail i p).2 :=
  by
    have d : HasDerivAt (a.hit i ∘ fun x => (p.1, x)) _ p.2 :=
      (h.switch g.go).diff.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    exact d.deriv.symm.trans (h.point g.go).event_deriv

open SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next

omit h in
lemma null_symb {G : Mat 4 4} {v : V 4} (hv : Wav G v) (s : ℝ) :
    WJ.symb (s • G⁻¹) v = 0 := by
  rw [show WJ.symb (s • G⁻¹) v = bil (s • G⁻¹) v v by
    simp [WJ.symb, WJ.boxJet, bil, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]]
  rw [bil, Matrix.smul_mulVec, dotProduct_smul, ← bil, hv.null, smul_zero]

lemma invariant (k) (g : a.OpenAt i p) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {r : Label → E}
    (cf : DifferentiableAt ℝ f (a.path i k p))
    (e : f =ᶠ[𝓝 (a.path i k p)] fun y => r (a.read y).1) :
    fderiv ℝ f (a.path i k p) (fderiv ℝ (a.hit i) p (0, 1)) = 0 := by
  let q (t : ℝ) := (p.1, t)
  have s := h.pathSwitch k g
  have d : HasDerivAt q (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have c : DifferentiableAt ℝ (a.path i k) (q p.2) := s.diff
  have j := c.hasFDerivAt.comp_hasDerivAt _ d
  change DifferentiableAt ℝ f ((a.path i k ∘ q) p.2) at cf
  rw [← h.pathDeriv k]
  refine (cf.hasFDerivAt.comp_hasDerivAt _ j).unique
    ((hasDerivAt_const p.2 (r p.1)).congr_of_eventuallyEq ?_)
  filter_upwards [j.continuousAt.eventually e,
    d.continuousAt.eventually (h.left k g)] with t et u
  have e := congrArg (r ∘ Prod.fst) u
  exact et.trans e

lemma pilot {k : ℤ} {A : Met} (g : a.OpenAt i p) (lo : a.size p < 13)
    (eq : A (a.path i k p) = beamSymbol a.east (a.path i k p)) :
    Pilot a A (a.path i k p) i p := by
  let x := a.path i k p
  have z := h.cd_read k g
  have s := h.pathSwitch k g
  have near : ∀ᶠ y in 𝓝 x, a.size (a.read y) ≤ 13 :=
    ((cd_size (m := ⊤) a).continuous.continuousAt.comp z.continuousAt).eventually
      (eventually_le_nhds (by simpa only [Function.comp_apply, h.read_path k g.go] using lo))
  have ρ : a.beam.ρ =ᶠ[𝓝 x] a.size ∘ a.read := near.mono fun _ => trim_small
  have φ : a.beam.φ =ᶠ[𝓝 x] fun y => (a.read y).1.1 :=
    near.mono fun _ l => by simp [beam, amp_small l]
  have age : a.beam.age =ᶠ[𝓝 x] fun y => (a.read y).2 :=
    near.mono fun _ l => by simp [beam, amp_small l]
  have t (v) : fderiv ℝ a.beam.age x v = v 0 := by
    have e : a.beam.age =ᶠ[𝓝 x] fun y => y 0 - a.step k 0 := by
      filter_upwards [age, h.right k g] with y ay py
      rw [Function.comp_apply, path, id_eq] at py
      rw [ay, eq_sub_iff_add_eq, ← hit_time (a := a) (i := i)]
      exact congrFun py 0
    rw [e.fderiv_eq, fderiv_sub_const, fderiv_apply differentiableAt_id, fderiv_fun_id]; rfl
  have ce : a.beam.φ ∘ a.path i k =ᶠ[𝓝 p] fun y => y.1.1 :=
    (φ.comp_tendsto s.diff.continuousAt).trans ((h.left k g).mono fun _ e =>
      congrArg (Prod.fst ∘ Prod.fst) e)
  have gradEq : grad a.beam.φ x = a.contact i p :=
    s.gradient ce contDiffAt_fst.fst (fun v => by
      rw [h.pathDeriv k, h.phase g.go]
      exact (HasTan.id p v).fst.fst.eq)
  let G := a.air (a.hit i p)
  let w := (a.sail i p).2
  let D := fderiv ℝ (a.hit i) p
  let u := -(G⁻¹ 0 0)
  have ee : A x = u⁻¹ • G⁻¹ := by
    rw [eq, beamSymbol, h.east_hit k g]
  have c : Sliced G := h.sliced (h.point g.go).rad_le
  have up : 0 < u := neg_pos.mpr c.inv_neg
  have ne : w ≠ 0 := (h.point g.go).ne
  have b : aff G w < 0 := aff_neg c ne
  have v : a.beam.vec A x = (u⁻¹ * aff G w) • D (0, 1) := by
    rw [Beam.vec, ee, Matrix.smul_mulVec, gradEq]
    change u⁻¹ • (G⁻¹ *ᵥ wav G w) = _ • fderiv ℝ (a.hit i) p _
    rw [raise_wav c ne, smul_smul, h.tangent g]
  have speed : a.beam.vec A x 0 = u⁻¹ * aff G w := by
    rw [v, Pi.smul_apply, smul_eq_mul, show D (0, 1) 0 = 1 from h.time g.go _, mul_one]
  change Pilot a A x i p
  refine ⟨⟨?_, ?_, ?_⟩, ρ, φ, age, t, ?_, ?_⟩
  · rw [gradEq, ee]
    exact null_symb (wav_spec c ne) _
  · have d := (((cd_size (m := a.fine) a).contDiffAt.comp x z).congr_of_eventuallyEq ρ)
    rw [v, map_smul, h.invariant k g (d.differentiableAt s.order)
      (r := a.fleet.size) ρ, smul_zero]
  · rw [t, speed]
    exact mul_self_pos.mpr (mul_ne_zero (inv_ne_zero up.ne') b.ne)
  · rw [v, map_smul, h.invariant k g ((h.cd_mark k g).differentiableAt s.order)
      (r := fun l => tx l.1 l.2) .rfl, smul_zero]
  · have e : aff G w • (G *ᵥ D (0, 1)) = a.contact i p := by
      rw [← Matrix.mulVec_smul, show D (0, 1) = tang G w from h.tangent g,
        ← raise_wav c ne, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr c.det_ne), Matrix.one_mulVec]
      rfl
    rw [speed]
    change (u⁻¹ * _)⁻¹ = u * _
    apply inv_eq_of_mul_eq_one_right
    rw [mul_mul_mul_comm, inv_mul_cancel₀ up.ne', one_mul,
      ← smul_eq_mul, ← smul_dotProduct, e, h.phase g.go]

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig
