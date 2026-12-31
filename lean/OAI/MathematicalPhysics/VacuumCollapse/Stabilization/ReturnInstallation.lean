module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.ReturnStart
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Safety
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.FireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskPaint
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Continuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRenderFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.IVReturnDiscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RigNMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Camera
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open Stabilization

/-!
# Installing the reverse station

Start with the two-sided disk host from the network rig. Turn it around,
with a blank circuit on the new shrinking side, retaining the original
circuit as auxiliary expanding-side meters via the reverse pass policy.
The same disk prepares the resulting pair of meter systems: this gives
the physical tangent control to render.
-/

set_option autoImplicit false

noncomputable section

/-!
## Blank cartridge

At the start of the reverse pass, on the side **without** a network, set
up a circuit with just the red ray and the corresponding rate dials. No
bridges. We may use a preselected seed (to identify the rates with those
tested by a disk).
-/

section
open SmoothBranching
open Stabilization.Branching

/-! ## Nothing else to mark -/

@[local simp] theorem empty_gates : emptyCircuit.gates = ∅ := rfl

@[local simp] theorem empty_wires : emptyCircuit.wires = ∅ := rfl

@[local simp] theorem empty_emitters : emptyCircuit.emitters = ∅ := by simp [Code.Circuit.emitters]

@[local simp] theorem empty_terms : emptyCircuit.terms = ∅ := by simp [Code.Circuit.terms]

@[local simp] theorem empty_paths : emptyCircuit.paths = ∅ := by simp [Code.Circuit.paths]

@[local simp] theorem empty_nodes : emptyCircuit.nodes = ∅ := by simp [Code.Circuit.nodes]

@[local simp] theorem empty_links : emptyCircuit.links = ∅ := by simp [Code.Circuit.links]

@[local simp] theorem empty_writes : emptyCircuit.writes = ∅ := by simp [Code.Circuit.writes]

@[local simp] theorem empty_arms : emptyCircuit.arms = ∅ := by simp [Code.Circuit.arms]

@[local simp] theorem empty_cords : emptyCircuit.cords = ∅ := by simp [Code.Circuit.cords]

@[local simp] theorem empty_sockets : emptyCircuit.sockets = ∅ := by simp [Code.Circuit.sockets]

@[local simp] theorem empty_rows (d t) : Hb.rows emptyCircuit d t = ∅ := by
  simp [Hb.rows, Hb.rowBox]

namespace Blank

open SmoothBranching.Code SmoothBranching.Hb SmoothBranching.Bichar

theorem rows_empty {j : Job} (h : j.c = emptyCircuit) : j.rows = ∅ := by
  simp [Job.rows, h]

/-! ## Mounting with no detuning and no meters (besides the red ray) -/

variable {j : Job} {g : Met} {e seed : Bichar.Phase}

private theorem margins (h : j.c = emptyCircuit) (r : Sample) :
    r.Margins j := by
  have ho : Ordered j r.z := by constructor <;> simp [h]
  refine ⟨?_, ho, ?_, ?_⟩ <;> simp [h]

private theorem frames (h : j.c = emptyCircuit) (he : Lives g 0 e j.P) :
    ∃ z : Knob → ℝ, FramesOK j g z e ∧ ∀ k, k ∉ j.keys → z k = 0 := by
  have hd := (he.sub Set.left_mem_uIcc).finish
  have hs : Sliced (g (Frame.point g e 0)) := hd.1.sliced
  obtain ⟨t, ht⟩ := hs.good.exists_time
  obtain ⟨p, hp⟩ := Spin.exists_pos hs hd.2
  let A : Fin 3 → V 4 := ![t, p 0, p 1]
  let z : Knob → ℝ := fun
    | .init i k => A k i
    | _ => 0
  refine ⟨z, ⟨⟨ht, hp.initOK hs t⟩, by simp [h], by simp [h]⟩, ?_⟩
  intro k hk
  cases k <;> try rfl
  exact (hk (j.mem_keys.mpr (.inr trivial))).elim

/-- Make a blank program and knobs matching the given seed. -/
theorem load (h : j.c = emptyCircuit) (hj : j.Good)
    {r : Frame.Rates} (hr : Frame.Red j.a j.P g e r)
    {U : Set (V 4)} (hs : Frame.Safe j.P g seed e (interior U)) :
    ∃ (p : Program) (k : MarkKit) (z : Knob → ℝ),
      p.source = e ∧ IsMarked j g p ∧ k.seed = seed ∧ (∀ m, k.Works j m) ∧
      k.Mounted j U g z p ∧ ∀ i, i ∉ j.keys → z i = 0 := by
  obtain ⟨z, hf, hz⟩ := frames h hr.lives
  let k : MarkKit := { (default : MarkKit) with seed, depth := 2 }
  let p : Program := { (default : Program) with source := e, knob := z }
  let s := k.scan j g z 0
  have se : s.source = e := hs.locate_eq hr.toFixed
  have va : s.Valid j g z 0 := by
    have hre : Frame.Red j.a j.P g s.source r := se.symm ▸ hr
    refine ⟨⟨_, hre⟩, by rw [se]; exact hf, margins h _, ?_, ?_, ?_, ?_⟩ <;> simp [h]
  have ca : s.Calibrated j g z := ⟨va, by simp [h], by simp [Sample.ZeroRows, rows_empty h]⟩
  have rp : s.Represents j g z p := ⟨fun _ _ _ => rfl, se, by simp [h], by simp [h]⟩
  have ac : k.Accepts j U g z 0 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, va⟩
    · simp [h]
    · simp [h]
    · change Frame.Safe j.P g seed s.source (interior U)
      rw [se]
      exact hs
    · simp [h]
    · simp [h]
  refine ⟨p, k, z, rfl, ⟨hj, by simp [h], _, _, ca, rp⟩, rfl, ?_, ⟨ac, ca, rp⟩, hz⟩
  intro
  refine ⟨hj, ?_, ?_, ?_, le_refl 2, ?_⟩ <;> simp [h]

end Blank

/-!
## Empty cartridge and ray network

In the absence of any holes in the chamber, its only eternal
rays are sheet rays. This gives the empty network requirement.
-/

namespace Blank

open SmoothBranching.Geometry SmoothBranching.Bichar Stabilization.Branching.Cal SmoothBranching.Hb

private theorem center {g : Met} {t R} {e : Bichar.Phase}
    (h : Through g (shell 0 R) t e t) : rad e.1 ≤ R ∧ e.2 ≠ 0 :=
  ⟨by simpa using h.start.2, h.lives.start.2⟩

variable [Sheet.BasinAPI]

theorem dag {h : Sheet} {g : Met} {P R ξ}
    (hh : h.Arena g P R ξ) (B) :
    DAG emptyCircuit P R g h B where
  setting := hh.setting
  gentle := ⟨_, hh.gentle⟩
  bridge := by simp
  distinct := by simp
  inside := by simp
  past t _ _ h := by
    obtain ⟨hr, hn⟩ := center (h t le_rfl)
    exact .inl (hh.approaches _ hr hn)
  future t e he h := by
    obtain ⟨hr, hn⟩ := center (h t le_rfl)
    left
    rw [← normed_eq he]
    by_contra nz
    obtain ⟨T, ht, -, -, hout⟩ := hh.escape hr hn nz
    exact hout _ (lt_add_one T) (h _ (ht.trans (le_add_of_nonneg_right zero_le_one)))
  links := by simp

theorem geo [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell} {p : Program}
    (h : Header φ r s) (hc : emptyCircuit.Valid) (clean : s.dirty = ∅)
    (source : p.source = s.red 0) :
    MarkedGeo emptyCircuit s.P Sector.R s.i s.sheet s.src s.sink p where
  valid := hc
  dag := dag ⟨h.setting, h.gentle, by simpa only [clean, Set.sdiff_empty] using h.only⟩ _
  isolated := by simp [Isolated]
  poles := ⟨h.ns, h.periodic_src, h.periodic_sink⟩
  source := source
  marks := {
    trip := by simp
    red_unit := source.symm ▸ h.setting.valid.unit _ _
    red_lives := source.symm ▸ h.frame_red.lives
    red_fixed := source.symm ▸ h.frame_red.fixed
    ray_unit := by simp
    socket := by simp
    gate := by simp
    write := by simp }
  target := by simp
  input := by simp
  distinct_crossing := by simp
  distinct := by simp
  isolated_gate := by simp

end Blank

namespace Pass
open scoped SmoothBranching.Ultra.UPar

open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances

/-! ## Turning the site -/

private def turn (s : Site) (p : Hb.Program) : Site := ⟨s.shell.rev, p, s.program⟩

private lemma turn_rev (s : Site) (p) : (turn s p).rev = {s with record := p} :=
  congrArg (fun u : Shell => Site.mk u s.program p) s.shell.rev_rev

private lemma turn_i (s : Site) (p) : (turn s p).rev.i = s.i :=
  congrArg Shell.i s.shell.rev_rev

variable [SiteCore] [SiteData] {e : Env} {w : Safety} {s : Site}

private lemma supports [SiteAssets] (hs : SiteGood e false s) (p) :
    (back e w).policy.Supports (turn s p) := by
  change Posture e false (turn s p).rev.shell ∧ SiteMarks e (turn s p).rev
  rw [turn_rev]
  exact ⟨hs.posture, hs.marked, hs.geo, hs.crossing, hs.hits⟩

/-! ## Blank west cartridge -/

private abbrev room : Set (V 4) := {y | rad (sp y) < 0.130}

section
variable [SiteIntro] [SiteBridge] [HeaderFace] [Geometry.Sheet.BasinAPI]

private lemma west
    (legit : Legit (back e w))
    (hs : SiteGood e false s) (clean : s.shell.rev.dirty = ∅)
    (stable : w.Stable e.farm s.shell.rev)
    {seed} (safe : Frame.Safe s.P s.shell.rev.i seed (s.shell.rev.red 0) gatehouse) :
    ∃ (p : Hb.Program) (k : Hb.MarkKit) (z : Hb.Knob → ℝ),
      SiteGood (back e w) false (turn s p) ∧ k.seed = seed ∧
      k.Works ((back e w).job s.P) e.θ.S ∧
      k.Mounted ((back e w).job s.P) room s.shell.rev.i z p := by
  have heart := hs.heart.rev
  have h := heart.header
  have gj : ((back e w).job s.P).Good := ⟨h.P_pos, _, legit.design⟩
  obtain ⟨p, k, z, src, marked, hk, works, mount, -⟩ :=
    Blank.load (U := gatehouse) rfl gj h.frame_red
      (isOpen_gatehouse.interior_eq.symm ▸ safe)
  refine ⟨p, k, z, ?_, hk, works _, mount.mono ?_⟩
  · refine SiteGood.of_marks (Posture.of_header h (fun _ => stable)) heart
      ⟨marked, Blank.geo h gj.valid clean src, ?_, ?_⟩
    · change Hb.ClearCrossing emptyCircuit _ _ _ _
      simp [Hb.ClearCrossing]
    · change Hits _ emptyCircuit _ _
      constructor <;> simp
  · intro x hx
    exact (show rad (sp x) < 0.112 from hx).trans (by norm_num)

end

/-! ## Blank readings

Only the four rates remain. Under reversal these are exactly the auxiliary
rates read by the dials, since we chose the same seed.
-/

omit [SiteCore] [SiteData] in
private lemma only_red {j : Hb.Job} (hj : j.c = emptyCircuit) {a b : Y j}
    (h : a.2.2 = b.2.2) : a = b := by
  refine Prod.ext ?_ (Prod.ext ?_ h)
  · funext i
    have := i.2
    simp [hj] at this
  · funext i
    have := i.2
    simp [Blank.rows_empty hj] at this

private lemma dRed {k : Hb.MarkKit} {b} (hk : k.seed = b)
    (v : Fabric) :
    k.dRed ((back e w).job s.P) s.shell.rev.i (gi (PRS.face true v)) =
      deriv (fun t : ℝ => Dials.revRates (e.job s.P) b (s.g + t • v)) 0 := by
  simp only [Hb.MarkKit.dRed, Hb.MarkKit.red, Hb.MarkKit.source, hk, Dials.revRates, gi,
    PRS.face_add, PRS.face_smul, back_add, back_smul]
  rfl

/-! ## Joint rank and rendering -/

variable [SiteIntro] [SiteBridge] [HeaderFace] [Geometry.Sheet.BasinAPI] [SiteAssets]
variable [PassAPI] [DiscAPI] [EAlg.CovarianceAPI] [Stage] [PaintAPI]

private lemma install
    (legit : Legit (back e w)) (partner : Partner e (back e w))
    (hs : SiteGood e false s) (clean : s.shell.rev.dirty = ∅)
    (stable : w.Stable e.farm s.shell.rev)
    (disk : Disk e.farm (cap false) (97 * e.θ.S / 100) (e.job s.P) s) :
    ∃ t, Rendered (back e w) false t := by
  have cd := disk.isCd
  obtain ⟨d, x, a, phase, arm⟩ := disk
  -- Mounted pair of cartridges.
  obtain ⟨p, k, z, good, seed, works, mounted⟩ := west legit hs clean stable arm.safe
  have sub : gatehouse ⊆ enclosure := fun x hx =>
    (show rad (sp x) < 0.112 from hx).le.trans (show (0.112 : ℝ) ≤ 0.125 by norm_num)
  obtain ⟨c, u, kit, knob, hi⟩ := card_of_mount (arm.mounted.kit.mono sub)
  have work : c.kit.Works (e.job s.P) e.θ.S := kit.symm ▸ arm.works
  have installed : c.Installed (e.job s.P) (turn s p).rev.i u s.program := by
    rw [turn_i]
    exact hi
  -- Draft, except rank.
  have drop : 92 * e.θ.S / 100 ≤ 97 * e.θ.S / 100 := by omega
  have depth : (back e w).eastDepth ≤ 97 * e.θ.S / 100 := by
    change 6 + (e.θ.J + 4 * e.θ.a + 150) ≤ _
    upar at (show e.θ.Valid from hs.header.farm.turf).tower
  have grade : PolicyGrade (back e w) (turn s p) :=
    ⟨⟨_, good.header⟩, (cd.face true).of_le (Nat.cast_le.mpr depth)⟩
  have sup := supports (w := w) hs p
  have mount := partner.pack grade sup work installed
  refine PaintAPI.paint legit good ⟨(cd.face true).of_le (Nat.cast_le.mpr drop),
    works, mounted, sup, fun _ hk =>
      (partner.pack grade sup work (installed.congr hk)).mount, partner.gauge grade mount, ?_⟩
  -- Rank, by reading the physical variations given by the disk.
  intro y b
  obtain ⟨v, du, tan, allow, east, red⟩ :=
    DiscAPI.reach arm hs.header partner.optical (parse _ b) y.2.2
  have two : 2 ≤ 97 * e.θ.S / 100 := by rw [Env.eastDepth] at depth; omega
  have tv : Render.CapTangent 2 s.p (97 * e.θ.S / 100) (turn s p).g (PRS.face true v) :=
    tan.face_tangent (b := true) two (cd.of_le (by exact_mod_cast two))
      hs.header.base.good good.header.base.good
  refine ⟨_, 0, programSlots (e.job s.P) du, tv.of_le drop, fun _ _ => rfl, ?_, ?_⟩
  · apply only_red rfl
    exact (dRed (e := e) (w := w) (s := s) seed v).trans red.deriv
  · apply (partner.diff_eq grade work installed tv.echo
      (tv.isCd.of_le (Nat.cast_le.mpr depth)) _ _).mpr
    change diff (e.job s.P) c.kit _ (c.knob (e.job s.P) u) _ (step (e.job s.P) _) = _
    rw [turn_i, kit, knob, PRS.face_face, step_programSlots _ _ allow]
    exact east

public theorem makeStartAPI [HeaderWorld] [SafetyClean] [RawHostAPI] [MirrorAPI]
    [FireAPI] : StartAPI where
  run := by
    filter_upwards [RawHostAPI.raw, MirrorAPI.install] with i hraw minst π hJ design noWrite n
    obtain ⟨φ, hθ, hr⟩ := hraw
    obtain ⟨v, s, hs, clean, disk⟩ :=
      minst φ hθ hr π (by rw [hθ]; exact hJ) (by rw [hθ]; exact design) n
    let f : Env := ⟨φ, π, v, false, n, default⟩
    have turf : f.θ = Param.turf := hθ
    obtain ⟨w, stable⟩ := hs.header.rev.stable_of_empty clean
    have ft : f.θ.Valid := hs.header.farm.turf
    have hp : Partner f (back f w) :=
      ⟨rfl, hJ.trans (congrArg Turf.J turf.symm), rfl, noWrite, rfl⟩
    have hg := emptyCircuit_good (show 0 < f.θ.Λ by upar at ft.tower)
      (show 2 ≤ f.θ.J by upar at ft.tower)
    have legit : Legit (back f w) := ⟨hs.header.farm, hg, hp.depth, hp.license⟩
    exact ⟨f, w, rfl, turf, rfl, rfl, hp, legit, hp.fireproof,
      install legit hp hs clean stable disk⟩

end Pass
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Pass.makeStartAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
