module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalSolver.HorizontalSolverDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReleaseEquationsAndTrialScenes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageRelease
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Perturb.AlgebraOfResiduals

/-!
# Solving in families

1. Geometry of the dial disk, and setting it according to the post.
2. Solving, and measuring solutions, as we turn dials in the disk.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.HorizontalSolver
open Analysis.AsymptoticField
open scoped FastPack

/-!
## Projecting the post to a dial
-/

section
open Set Packet ElasticDrive Dial

variable [Scale]

/-! ## Disk constraints -/

private theorem close_test {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
    [Panel b] (w) : IsTest (Close (b := b) w) :=
  have h := isBox_good_wOver (b := b) (c := tolerance) w (Real.exp_nonneg _)
  ⟨h.toIsDisk, h.isClosed⟩

private theorem ready_test (w) : IsTest (Ready w) :=
  (((isTest_grating w).and (close_test w)).prod
    ((close_test w).prod (close_test w))).iff
      (fun _ => ⟨fun h => ⟨⟨h.shape, h.gr⟩, h.dY, h.p⟩,
        fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

section Amend

private theorem disk_tape (w) : IsDisk (tape w) :=
  (Scratch.box w .compact).toIsDisk.scale _

private theorem disk_limits (w) : IsDisk {j | Limits w j} :=
  ((IsTest.norm_le (Real.exp_nonneg _)).prod (.norm_le (Real.exp_nonneg _))).disk.prod
    (disk_tape w)

private theorem disk_box (w) : IsDisk (box w) :=
  (ready_test w).disk.prod (disk_limits w)

open scoped Pointwise in
private theorem scratch_pad {w v s} (hv : v = .narrow → w = .narrow)
    (hs : Scratch.Good w .compact s) {z : 𝓡} (hz : ‖z‖ ≤ ‖padSize‖) :
    z • s ∈ tape v := by
  refine (Scratch.box v .compact).toIsDisk.smul_mono hz ⟨s, ?_, rfl⟩
  cases v
  · exact hv rfl ▸ hs
  · exact { hs with
      Y := hs.Y.wide, p := hs.p.wide, fz := hs.fz.wide, fa := hs.fa.wide,
      fm := hs.fm.wide, dry := by intro h; cases h }

private theorem change_ok [Challenge] [SceneRule] [AxisymmetricTransport] [Vacuum] [Reference]
    {p : Post} (hp : p.Okay .compact) (b) :
    entry⁻¹ • (actual b p - ideal b p) ∈ duoSet box := by
  let c : 𝓡 := entry⁻¹ • (1 : 𝓡)
  have eq : entry⁻¹ • (actual b p - ideal b p) =
      fun w => (0, (c, c), entry⁻¹ • p.scratch w) := by
    funext w
    let x := offsets b (p.scene w)
    change entry⁻¹ • ((x, (1, 1), p.scratch w) - ((x, 0) : Dial)) = _
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.smul_mk, smul_zero]
    rfl
  rw [eq]
  have h : ‖c‖ ≤ span := by
    rw [show c = entry⁻¹ from mul_one _]
    tfast
  constructor
  · intro w
    exact ⟨(ready_test _).disk.zero, ⟨h, h.trans (by tfast)⟩,
      scratch_pad id (hp.scratch w) (by tfast)⟩
  rw [duoDiff_prod, duoDiff_const, duoDiff_prod, duoDiff_const]
  refine ⟨(ready_test _).disk.zero, (disk_limits Challenge.goal).zero.1, ?_⟩
  have both (w) : duoGap⁻¹ • entry⁻¹ • p.scratch w ∈ tape Challenge.goal := by
    rw [smul_smul]
    exact scratch_pad w.fits (hp.scratch w) (by tfast)
  change duoDiff (fun w => entry⁻¹ • p.scratch w) ∈ tape Challenge.goal
  rw [duoDiff, smul_sub]
  exact (disk_tape _).sub (both _) (both _)

end Amend

variable [Challenge] [Reference]

section Grating

variable [ElasticOp] [FullOp] [DirectMap]

private theorem gr_shape {s : Duo State} (h : Solved s) :
    (fun w => (s w).gr - origin.gr) ∈ duoSet (fun w => {g | Grating w g}) := by
  have sub : (fun w => (s w).input) - seedInput ∈ inputBox :=
    (isBox_duoSet Input.box).smul_subset (a := precision) (by tfast) h.input
  exact ⟨fun w => (sub.1 w).gr, sub.2.gr⟩

end Grating

variable [AxisymmetricTransport] [Vacuum] [SceneRule]

section Trial

variable [ElasticOp] [FullOp] [DirectMap] [Capacity] [Playbook] [SolvedLaw]
    [SceneLaw] [SceneEngineLaw] [FullBounds]

private theorem offsets_ok {b} (hb : b ≠ .cap)
    {s : Duo Scene} (h : SceneRule.test s) :
    (fun w => offsets b (s w)) ∈ duoSet (fun w => {d | Ready w d}) := by
  have e := SceneEngineLaw.full h
  have shape := gr_shape (SolvedLaw.solved e)
  have k := FullBounds.bounds e
  obtain ⟨y, p⟩ := Template.delta (SceneLaw.bounds h) k b
  have gr := fits_iff_duo.mp k.gr.delta
  have a := fits_iff_duo.mp y
  have c := fits_iff_duo.mp (p hb)
  exact ⟨fun w => ⟨shape.1 w, gr.1 w, a.1 w, c.1 w⟩, shape.2, gr.2, a.2, c.2⟩

end Trial

private theorem project [SceneRigLaw] (b i w) :
    RigOn (fun p => actual b p w) (Post.box b i) := by
  intro f h hf
  have s (z) (hz : ‖z‖ < 1) := Post.Okay.scene (hf z hz)
  have g := (h.fst.apply w).fst.fst.snd.snd.sub (.const origin.gr)
  have y := (SceneRigLaw.dY b h.fst s).apply w |>.sub (.const (staticY b))
  have p := (SceneRigLaw.dp b h.fst s).apply w |>.sub (.const (staticP b))
  exact (g.prodMk (y.prodMk p)).prodMk (.prodMk (.const _) (h.snd.apply w))

end

/-!
## Rider visits on the dial

We invoke the Wake solver and prove its paid estimates along the dial.
On a passive strip, the resulting mass is tiny by analyticity alone,
comparing with the case of zero old mass and continuity amendment.
-/

section
open Ride Wake

variable [Scale]

namespace Rider
open Perturb

variable [Challenge]

/-- Billable axial flux. -/
private lemma bill_j {r : Rider} {w}
    (f : Bound w 1 (flux r.x r.y)) (u : Allow w r.x.u₀ 1)
    (c : TrainScale w r.I pWeight (fun x => freshCost / range (Frame.z x))) :
    Bound w freshCost r.j := by
  have e : r.j = flux r.x r.y + r.I * r.x.u₀ := by
    change _ - (r.x.m₀ - r.I) * r.x.u₀ = _
    rw [sub_mul, sub_sub_eq_add_sub, add_sub_right_comm]
    rfl
  rw [e]
  refine (f.mono (by show _ ≤ freshCost; tfast)).add_same
    ((c.mul u).mono fun x _ => ?_)
  rw [Pi.mul_apply, one_mul, div_mul_cancel₀ _ (range_pos _).ne']

private lemma makeVisit {r : Rider} {w s}
    (hr : s.Good) (hx : Near w s r.x)
    (hy : Success w s r.x r.y) (hf : Bound w 1 (flux r.x r.y))
    (he : Kit.Rel Conj Conj r.x r.x → star r.now = r.now)
    (c : TrainScale w r.I pWeight (fun x => freshCost / range (Frame.z x))) :
    r.Visit w s := by
  have a := hx.estimates hr
  have u : Bound w laneRadius r.now.u :=
    (a.u₀.coarse.add hy.bound.du).mono (by tfast)
  have m : Bound w 1 r.now.m := a.m₀.add_same hy.bound.dm
  have c' : Bound w freshCost r.I :=
    c.mono fun x _ => div_le_self (Real.exp_nonneg _) (one_le_range _)
  have z : Bound w freshCost r.old.m := (a.m₀.sub c').mono (by tfast)
  have press := (m.mul hy.rr).neg
  exact {
    hy with
    near := hx
    u := u
    v := (a.v₀.add hy.bound.dv).mono (by tfast)
    m := m
    real := he
    n := (m.sub z).mono (by tfast)
    j := bill_j hf a.u₀ c
    g := (press.sub (z.mul hy.old_rr).neg).mono (by tfast) }

private lemma dry [TransportLaw] {r : Rider} (w : World) {s : Reference}
    (hr : s.Good) (h : r.Visit w.width s) (hm : r.x.m₀ = 0) (hf : r.x.fm = 0) :
    r.now.m = 0 := by
  refine TransportLaw.mass w hr h.carried ⟨h.m.train, ?_⟩ ?_
  · change TrigonometricField.Silent (r.x.m₀ + r.y.dm)
    rw [hm, zero_add]
    exact h.silent.dm
  have no : r.x.cont₀ = 0 := by simp [Kit.cont₀, hm]
  have e : r.x.cont r.y - r.x.cont₀ - r.x.fm = 0 := congrArg Run.dm h.equation
  rw [hf, no, sub_zero, sub_zero, cont, mul_comm] at e
  exact e

open Packet

section Families
variable {R : Dial → Rider} {G : Set Dial}
    (rx : RigOn (fun d => (R d).x) G) (ry : RigOn (fun d => (R d).y) G)
include rx ry

private lemma rig_bill (rc : RigOn (fun d => (R d).I) G)
    {w s} (hs : s.Good) (h : ∀ d ∈ G, (R d).Visit w s) :
    RigOn (fun d => (R d).bill) G := by
  have m := Kit.rig_m rx ry
  have z := rx.fst.snd.snd.sub rc
  have n : RigOn (fun d => (R d).n) G := m.sub z
  have j : RigOn (fun d => (R d).j) G :=
    (m.mul (Kit.rig_u rx ry)).sub (z.mul (Kit.rig_u₀ rx))
  have g : RigOn (fun d => (R d).g) G :=
    ((m.mul (Kit.rig_rr rx ry (fun d hd => (mild hs (h d hd).near).area))).neg).sub
      (z.mul (Kit.rig_rr₀ rx (fun d hd => (mild hs (h d hd).near).old))).neg
  have total := Train.rig_sumQ w
  exact (total.comp n (fun _ hd => (h _ hd).n.train)).prodMk
    ((total.comp j (fun _ hd => (h _ hd).j.train)).prodMk
      (Asymptotic.RigOn.pmap (total.comp g (fun _ hd => (h _ hd).g.train)) red))

end Families
end Rider

open Packet Dial

section Fields
variable [ElasticDrive.Reference] [GratingSpectrum] [Birth] {b : Block} {i : Strip}

private lemma dose_disc {p : 𝓡 → Dial} (h : Disc p) :
    Disc (fun z => (p z).doseCorrection b i) := by
  have a := h.fst.fst
  have g : Disc (fun z => (p z).data) := (Disc.const _).add a
  unfold doseCorrection birthCorrection dose
  split
  · exact (Asymptotic.Disc.pmap a feed).add
      (h.snd.fst.fst.smul ((Asymptotic.Disc.pmap g born).sub (Asymptotic.Disc.pmap g feed)))
  · exact (Disc.const _).add (h.snd.fst.fst.smul (.const _))

private lemma rig_fresh {s} :
    RigOn (fun d : Dial => d.fresh b i) s :=
  fun _ h _ => ((Disc.const _).add (dose_disc h)).cmap playQ

variable [ElasticDrive.Base] [AxisymmetricTransport] [Vacuum]

private lemma rig_load (b i) {s} : RigOn (fun d : Dial => d.load b i) s := by
  intro d h _
  have a := h.snd.fst.fst
  have k := h.snd.fst.snd
  have mark := h.snd.snd
  have force := mark.snd
  have y := ((Asymptotic.Disc.pmap h.fst.snd.fst liftQ).cmap playQ).add mark.fst.fst
  have p := Asymptotic.Disc.pmap h.fst.snd.snd liftQ
  have b₁ := ((Asymptotic.Disc.pmap p gz).cmap playQ).neg.add
    (force.fst.sub (mark.fst.snd.cmap TrigonometricField.dz))
  have b₂ := ((Asymptotic.Disc.pmap p da).cmap playQ).neg.add
    (force.snd.fst.sub (mark.fst.snd.cmap PhysQ.da))
  have density : Disc (fun z => (d z).density b i) := by
    unfold Dial.density
    split
    · exact a.smul (.const _)
    · exact k.smul (.const _)
  have knob (x : PhysQ) : Disc (fun z => (d z).bed • x) := a.smul (.const _)
  exact (Disc.const _).add <|
    ((knob _).prodMk ((Disc.const _).prodMk (density.add ((dose_disc h).cmap playQ)))).prodMk
      (((knob _).prodMk ((knob _).prodMk y)).prodMk
        (b₁.prodMk (b₂.prodMk (k.smul force.snd.snd))))

private lemma no_mass {d : Dial} (off : ¬ AxisymmetricTransport.banked b i) (h : d.gas = 0) :
    (d.load b i).m₀ = 0 := by
  have k : d.birthCorrection b i = 0 :=
    ite_eq_right (by rintro ⟨rfl, rfl⟩; exact off rfl)
  rw [load_m, Dial.density, ite_eq_right off, h, zero_smul, add_zero, free_passive off,
    fresh_eq, k, smul_zero, add_zero, dose_passive off, playQ.map_zero, add_zero]

end Fields

/-! ## Thin passive population -/

/-- A disc test around zero gas magnifies almost to `magnify`. -/
private lemma passive {w} {f : Dial → PhysQ} (hf : RigOn f (box w))
    (hb : ∀ d ∈ box w, Bound w 1 (f d)) (hn : ∀ d ∈ box w, d.gas = 0 → f d = 0)
    {d} (hd : d ∈ box w) (one : d.gas = 1) :
    Bound w thinRadius (f d) := by
  let β : 𝓡 := cpowN 2.5e33
  let v : Dial := (0, (0, β), 0)
  have δ : ‖β⁻¹‖ < 1 := by unfold β; tfast
  have k := disk_box w
  have hv : v ∈ box w :=
    ⟨k.zero.1, ⟨k.zero.2.1.1, (norm_cpowN _).le⟩, k.zero.2.2⟩
  have y := k.sub hd (k.smul δ.le hv)
  have z := hn _ y (show d.gas - β⁻¹ * β = 0 by
    rw [one, inv_mul_cancel₀ (cpowN_pos _).ne', sub_self])
  have target : IsDisk {f | Bound w 1 f} :=
    ⟨TrainBound.zero.mono zero_le_one, fun _ _ => TrainBound.add_same,
      fun c _ hc hx => (TrainBound.rsmul hx c).mono (mul_le_of_le_one_left zero_le_one hc)⟩
  let θ : 𝓡 := cpowN (-2.2e33)
  obtain ⟨g, tg, eq⟩ := hf.schwarz k target (TrainBound.closed ..)
    (fun d hd => hb d hd) δ
    (show ‖β⁻¹‖ < ‖θ‖ by unfold θ β; tfast)
    (x := d) y ⟨v, hv, (sub_sub_cancel ..).symm⟩
  rw [z, sub_zero] at eq
  change θ • g = _ at eq
  rw [← eq]
  exact (TrainBound.rsmul tg _).mono (by unfold θ; tfast)

/-! ## Dispatch -/

variable [Challenge] [ElasticDrive.Base] [AxisymmetricTransport]
  [Vacuum] [GratingSpectrum] [ElasticDrive.Reference] [Birth]
    [Solver] [Factory] [Wake.Law] [Loading]
    {b : Block} {i : Strip} (c : track b i = .compact)
    (hr : (studio b i).Good) (w : World)
include c hr

omit [Wake.Law] [Loading] c hr in
private lemma rig_x : RigOn (fun d => (horse b i d).x) (box w.width) := rig_load b i

private lemma rig_y : RigOn (fun d => (horse b i d).y) (box w.width) :=
  (Law.rig w hr).comp (rig_load b i) (fun _ h => Loading.near h c)

private lemma rig : RigOn (fun d => (horse b i d).now) (box w.width) :=
  Wake.rig_motion (rig_x w) (rig_y c hr w)

private lemma visit (d) (h : d ∈ box w.width) :
    (horse b i d).Visit w.width (studio b i) := by
  have hx := Loading.near h c
  exact Rider.makeVisit hr hx (Law.solves w hr hx)
    (Law.flux w hr hx (fun hn => by
      change (d.load b i).fm = 0
      rw [load_fm]
      obtain ⟨s, hs, e⟩ := h.2.2
      have zero : s.fm = 0 := congrArg (fun x => x.2.2) (hs.dry (w.fits hn))
      rw [show d.marks.fm = padSize • s.fm from congrArg Scratch.fm e.symm, zero,
        smul_zero, smul_zero]))
    (fun hre => (Law.real w hr hx hre).1)
    (Loading.fresh h)

private lemma reports : RigOn (fun d => (horse b i d).bill) (box w.width) :=
  Rider.rig_bill (rig_x w) (rig_y c hr w) rig_fresh hr (visit c hr w)

private lemma thin [TransportLaw] {d} (h : d ∈ box w.width)
    (off : ¬ AxisymmetricTransport.banked b i) (one : d.gas = 1) :
    Bound w.width thinRadius (horse b i d).now.m :=
  passive (rig c hr w).snd.snd (fun _ h => (visit c hr w _ h).m)
    (fun _ h he => Rider.dry w hr (visit c hr w _ h) (no_mass off he)
      ((load_fm _ _ _).trans (by rw [he, zero_smul])))
    h one

end

section
open ElasticDrive Wake Dial

public theorem send :
    WStep (SolvedLaw SceneLaw SceneEngineLaw FullBounds SceneRigLaw
      Wake.Law Loading TransportLaw)
      (: Dispatch) := by
  filter_upwards
  intros
  have hr (b i) := (Loading.canonical b i).toGood
  exact {
    disk := disk_box
    settings := fun {b _ p} c h =>
      ⟨duoSet_prod (offsets_ok (by rintro rfl; cases c) (Post.Okay.scene h))
        ((isDisk_duoSet disk_limits).zero),
        change_ok (c ▸ (show p.Okay _ from h)) b⟩
    project := project
    visit := fun c w _ => visit c (hr _ _) w _
    rig := fun c => rig c (hr _ _)
    reports := fun c w => reports c (hr _ _) w
    thin := fun c w => thin c (hr _ _) w }

end

end HarmonicTransfer.HorizontalSolver

end

end OAI.MathematicalPhysics.NavierStokes
