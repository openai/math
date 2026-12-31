module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.MaterialCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Perturbed passage and locality of solutions

Genuine perturbation: possibly non-closed momentum,
wider packet alphabet, long angular wake. Solve and
match on backward regions, given dry run properties.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set Filter HamiltonJacobi Packet
open scoped FastPack FastCache

variable [Scale]

/-!
## Wet solver, or perturbation around a nominal lane

We allow an arbitrary small change to the graph/force inputs (including
non-gradient forcing). The mass is filled with no change to the continuity
residual. This convention, convenient for estimates, requires us to make
a separate small correction to get the actual density.

Here we only prove crude quantitative bounds; for the paired estimates
we will first amplify perturbations from their true size (`duoGap`).
-/

section

namespace Seed
variable (a b : Seed) (u : Wind)

def perturbed := (a.orbit u).bump b.Y b.target

def wet : Slice :=
  let p := a.perturbed b u
  (p.Y, p.k, p.fill (a.base u).m a.root.continuity)

end Seed

abbrev mist := Real.exp (-1e26)

variable [Challenge]

/-- Conditions for a small perturbation of a pure run.
We keep the exact same bed. -/
structure Perturb (i : World) (a b : Seed) : Prop where
  fixed : b.root = a.root
  area : Good i.width (b.Z - a.Z)
  area_size : Pale i.width (b.Z - a.Z) mist
  force : VGood i.width (b.force - a.force)
  force_size : VPale i.width (b.force - a.force) mist

variable {i : World} {a b : Seed} {u : Wind} {a₀ : Seed}

lemma Perturb.self : Perturb i a a := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rw [sub_self]
  · exact .zero
  · exact .mono .zero (by tfast)
  · exact .zero
  · exact .axial (.mono .zero (by tfast))

lemma Perturb.area_eq (hp : Perturb i a b) : b.Y - a.Y = b.Z - a.Z := by
  rw [Seed.Y, Seed.Y, hp.fixed, add_sub_add_left_eq_sub]

lemma Perturb.target_eq (hp : Perturb i a b) :
    b.target - a.target = b.force - a.force := by
  rw [Seed.target, Seed.target, hp.fixed, add_sub_add_left_eq_sub]

section wet

namespace Licensed
variable (h : Licensed u a a₀)
include h

lemma trial (hp : Perturb i a b) : (a.orbit u).Trial i.width b.Y b.target ceiling mist := by
  have e : b.target - (a.orbit u).res = b.force - a.force := by rw [h.res, hp.target_eq]
  have f : b.Y - (a.orbit u).Y = b.Z - a.Z := hp.area_eq
  exact ⟨h.nice_at i, h.closed_k,
    f.symm ▸ hp.area, e.symm ▸ hp.force,
    f.symm ▸ hp.area_size.norm, e.symm ▸ hp.force_size.norm, by tfast⟩

lemma trial_self (i : World) : (a.orbit u).Trial i.width a.Y a.target ceiling 0 :=
  { h.trial (i := i) Perturb.self with
    diffY := by change ‖a.Y - a.Y‖ ≤ _; simp
    diffG := by rw [h.res]; simp
    tiny := by tfast }

lemma bumped (hp : Perturb i a b) :
    (a.orbit u).Bumped i.width b.target ceiling mist (a.perturbed b u) :=
  (h.trial hp).bump

lemma error (hp : Perturb i a b) :
    Good i.width (a.root.continuity - cont (a.perturbed b u).v (a.base u).m) := by
  have e : a.root.continuity = cont (a.orbit u).v (a.base u).m :=
    (eq_univ h.answers.continuity).symm
  have g := (h.bumped hp).goodV.cont_diff (rm h.envelope.m.widen)
  rw [e, ← neg_sub]
  exact g.neg

lemma filled (hp : Perturb i a b) :
    (a.perturbed b u).Filled i.width (a.base u).m a.root.continuity (a.wet b u).m :=
  (h.bumped hp).toNice.fill (h.error hp)

lemma self : a.wet a u = a.base u := by
  have hk : ‖(a.perturbed a u).k - (a.orbit u).k‖ ≤ 0 := by
    simpa only [mul_zero, Seed.perturbed] using (h.trial_self .dry).bump.diffK
  have ek := sub_eq_zero.mp (norm_le_zero_iff.mp hk)
  have ev : (a.perturbed a u).v = (a.base u).v := by rw [PacketPerturbation.v, ek]; rfl
  refine Prod.ext rfl (Prod.ext ek ?_)
  refine (h.trial_self .dry).bump.toNice.fill_same ?_
  change cont (a.perturbed a u).v _ = _
  rw [ev, ← Slice.continuity]
  exact eq_univ h.answers.continuity

end Licensed

variable {r q : 𝓡 → Seed}

/-- Arc with small perturbation. -/
structure WetArc (u : Wind) (r q : 𝓡 → Seed) (a₀ : Seed) (i : World) : Prop where
  dry : Disc r
  wet : Disc q
  licensed (x) (hx : ‖x‖ < 1) : Licensed u (r x) a₀
  perturb (x) (hx : ‖x‖ < 1) : Perturb i (r x) (q x)

namespace WetArc
variable (h : WetArc u r q a₀ i)
include h

lemma path : PureArc u r :=
  ⟨h.dry, fun x hx => (h.licensed x hx).toPureRun⟩

lemma target : Disc (fun x => (q x).target) := by
  have d : Disc (fun x => (r x).root.res) :=
    Asymptotic.Disc.resid (fun x hx => (h.licensed x hx).calm.near) h.dry.fst.fst h.path.arc.bed_k
  refine (Disc.add d h.wet.snd.snd).congr fun x hx => ?_
  rw [Seed.target, (h.perturb x hx).fixed]

lemma perturbed : PacketPerturbation.Arc i.width (fun x => (r x).perturbed (q x) u) :=
  (arc_licensed h.dry h.licensed i).bump (Disc.add h.wet.fst.fst h.wet.snd.fst) h.target
    fun x hx => (h.licensed x hx).trial (h.perturb x hx)

lemma solve : Disc (fun x => (r x).wet (q x) u) :=
  h.perturbed.Y.prodMk (h.perturbed.k.prodMk
    (h.perturbed.fill h.path.state.snd.snd (Asymptotic.Disc.cont h.path.arc.bed_v h.dry.fst.snd.snd)
      (fun x hx => ((h.licensed x hx).bumped (h.perturb x hx)).toNice)
      (fun x hx => (h.licensed x hx).error (h.perturb x hx))))

end WetArc
end wet

/-! ### Charge estimates -/

section
omit [Challenge]

namespace Envelope
variable {z : Slice} {w : Width} (hz : Envelope w z)
include hz

lemma ham : Pale w (ham z.Y z.k) (‖P‖ ^ 2) :=
  (half.mul ((hz.k.dot (hz.graph.sharp hz.k)).sub (hz.graph.coeff.mul
    ((hz.graph.pale.dt.add ((hz.graph.sharp hz.graph.grad).dot hz.k)).pow 2)))).mono (by tfast)

lemma res (hc : Closed z.k) : VPale w z.res (‖P‖ ^ 3) := by
  rw [Slice.res, resid, hc.curlAct, add_zero]
  exact ⟨(hz.k.1.dt.add hz.ham.dz).mono (by tfast), (hz.k.2.dt.add hz.ham.da).mono (by tfast)⟩

lemma continuity : Pale w z.continuity (‖P‖ ^ 3) :=
  ((hz.m.dt.add (hz.m.mul hz.v.1).dz).add (hz.m.mul hz.v.2).da).mono (by tfast)

end Envelope

lemma VPale.tagged {w x c} (hx : VPale w x c) : VTagged x c :=
  ⟨hx.1.bound, hx.2.bound⟩

lemma from_tag {w f c} (hf : RMacro w f) (ht : Tagged f c) : Pale w f c :=
  ⟨ht, hf.macro, hf.real⟩

lemma vfrom_tag {w x c} (hx : VMacro w x) (ht : VTagged x c) : VPale w x c :=
  ⟨from_tag hx.1 ht.1, from_tag hx.2 ht.2⟩

end

namespace Licensed
variable (h : Licensed u a a₀) (hp : Perturb i a b)
include h hp

lemma wet_graph : Graph i.width b.Y := by
  rw [Graph, ← sub_add_cancel b.Y a.Y, hp.area_eq, add_sub_assoc]
  exact (hp.area_size.add (Pale.widen h.graph)).mono (by tfast)

lemma fields : VPale i.width (a.wet b u).k ((‖P‖ ^ 3) ^ 10) ∧
    VPale i.width (a.wet b u).v ((‖P‖ ^ 3) ^ 10) := by
  have ht : VPale i.width b.target (‖P‖ ^ 3) := by
    rw [← sub_add_cancel b.target a.target, hp.target_eq, ← h.answers.res.eq]
    exact (hp.force_size.add (h.envelope.res h.closed_k).widen).mono (by tfast)
  have hy : Pale i.width b.Y (‖P‖ ^ 3) := (h.wet_graph hp).pale.mono (by tfast)
  have r := h.bumped hp
  have g := r.toNice
  have t := Toll.momentum (C := ‖P‖ ^ 3) (by tfast)
    g.near rfl g.charted r.curl_small (g.size.trans (by tfast)) hy.bound
    (by rw [← PacketPerturbation.res, r.force]; exact ht.tagged)
    r.goodK.silent (h.envelope.k.mono (by tfast)).tagged
  exact ⟨vfrom_tag g.km t.1, vfrom_tag g.vm t.2⟩

lemma mass_wet : Pale i.width (a.wet b u).m (‖P‖ ^ 200) := by
  have r := h.filled hp
  have m : RMacro i.width (a.wet b u).m :=
    sub_add_cancel (a.wet b u).m (a.base u).m ▸ r.good.rm.add (rm h.envelope.m.widen)
  have t := Toll.twist .density (r := ‖P‖ ^ 3) (by tfast)
    (h.bumped hp).toNice.charted (h.fields hp).2.tagged r.good.silent
    (h.envelope.m.mono (by tfast)).bound
    (by rw [Twist.op, r.eqn, ← eq_univ h.answers.continuity]; exact h.envelope.continuity.bound)
  exact (from_tag m t).mono (by tfast)

end Licensed

/-! ### Coupled estimates

Pair the dry and wet outputs. To pay for the normalized difference
we use a disc which at a tiny parameter gives exactly the actual
perturbation.
-/

abbrev inputSize := Real.exp 1e27
abbrev crude := Real.exp 1e29

/-- Two-world solve requirements. `a₀` specifies anchor
(for transfer; only matters when doing wide). -/
structure Cable (u : Wind) (d : Duo Seed) (a₀ : Seed) : Prop
    extends Licensed u (d .dry) a₀ where
  fixed (i : World) : (d i).root = (d .dry).root
  zFits : Fits (fun i => (d i).Z) inputSize
  fFits : Fits (fun i => (d i).force.1) inputSize
  gFits : Fits (fun i => (d i).force.2) inputSize

def pair (u : Wind) (d : Duo Seed) : Duo Slice :=
  fun i => (d .dry).wet (d i) u

namespace Cable

abbrev amp := cpowN (-2e27)
abbrev tinyPt := duoGap * amp⁻¹

def line (d : Duo Seed) (x : 𝓡) : Seed := d .dry + x • amp • duoDiff d

lemma line_zero (d) : line d 0 = d .dry := by simp [line]

lemma line_actual (d) : line d tinyPt = d .wet := by
  rw [line, tinyPt, smul_smul, mul_assoc, inv_mul_cancel₀ (cpowN_pos _).ne', mul_one, ← wet_eq]

private lemma line_est {x : 𝓡} (hx : ‖x‖ < 1)
    {f : Duo Qpkt} (hf : Fits f inputSize) :
    Good Challenge.goal (f .dry + x • amp • duoDiff f - f .dry) ∧
      Pale Challenge.goal (f .dry + x • amp • duoDiff f - f .dry) mist := by
  rw [add_sub_cancel_left]
  rw [smul_smul]
  exact ⟨hf.good_diff.smul _, (hf.clear.pale_diff.smul _).mono (by rw [norm_mul]; cost_le [hx])⟩

variable {d : Duo Seed} (h : Cable u d a₀)
include h

lemma perturb_line (x) (hx : ‖x‖ < 1) : Perturb .wet (d .dry) (line d x) where
  fixed := by
    change (d .dry).root + x • amp • duoDiff (fun i => (d i).root) = _
    rw [duoDiff, h.fixed .wet, sub_self, smul_zero, smul_zero, smul_zero, add_zero]
  area := (line_est hx h.zFits).1
  area_size := (line_est hx h.zFits).2
  force := ⟨(line_est hx h.fFits).1, (line_est hx h.gFits).1⟩
  force_size := ⟨(line_est hx h.fFits).2, (line_est hx h.gFits).2⟩

lemma perturb (i) : Perturb i (d .dry) (d i) := by
  rcases World.dry_or_wet i with rfl | rfl
  · exact .self
  rw [← line_actual d]
  exact h.perturb_line _ (by tfast)

lemma wetArc : WetArc u (fun _ => d .dry) (line d) a₀ .wet :=
  ⟨.const _, .line _ _, fun _ _ => h.toLicensed, h.perturb_line⟩

/-- Given regularity and a cost estimate on the perturbation line,
pay for the normalized duo estimate. -/
private lemma extract (proj : Slice → Qpkt)
    (hd : Disc (fun x => proj ((d .dry).wet (line d x) u)))
    (he : ∀ {i b}, Perturb i (d .dry) b →
      Pale i.width (proj ((d .dry).wet b u)) (‖P‖ ^ 200)) :
    Clear (fun i => proj (pair u d i)) crude := by
  refine Clear.assemble ?_ ?_
  · exact fun i => (he (h.perturb i)).mono (by tfast)
  have hb := isBox_pale (b := qSlab) World.wet.width (show 0 ≤ ‖P‖ ^ 200 by tfast)
  obtain ⟨g, hg, eg⟩ := hd.schwarz_exact hb.toIsDisk hb.isClosed (saturated_pale _ _)
    (fun x hx => he (h.perturb_line x hx))
    (show ‖tinyPt‖ < 1 by tfast)
  rw [line_actual, line_zero] at eg
  change tinyPt • g = proj (pair u d .wet) - proj (pair u d .dry) at eg
  rw [duoDiff, ← eg, tinyPt, mul_smul, inv_smul_smul₀ duoGap_ne]
  exact ((Pale.smul hg _).mono (by tfast)).bound

lemma dry : pair u d .dry = (d .dry).base u := h.self

lemma goodV (i) : VGood i.width ((pair u d i).v - (pair u d .dry).v) := by
  rw [h.dry]
  exact (h.bumped (h.perturb i)).goodV

lemma goodM (i) : Good i.width ((pair u d i).m - (pair u d .dry).m) := by
  rw [h.dry]
  exact (h.filled (h.perturb i)).good

lemma wet (i) (R) : Answers (d i) i.width R (pair u d i) := by
  have b := h.bumped (h.perturb i)
  have f := h.filled (h.perturb i)
  exact
    { area := rfl
      near := b.near
      res := .of_eq b.force
      continuity := .of_eq (by rw [h.fixed]; exact f.eqn)
      k := by
        rw [h.fixed, ← sub_add_sub_cancel _ ((d .dry).base u).k]
        exact b.goodK.add ⟨h.answers.k.1.widen, h.answers.k.2.widen⟩
      v := by
        rw [h.fixed, ← sub_add_sub_cancel _ ((d .dry).base u).v]
        exact b.goodV.add ⟨h.answers.v.1.widen, h.answers.v.2.widen⟩
      m := by
        rw [h.fixed, ← sub_add_sub_cancel _ ((d .dry).base u).m]
        exact f.good.add h.answers.m.widen }

lemma clear_v :
    Clear (fun i => (pair u d i).v.1) crude ∧ Clear (fun i => (pair u d i).v.2) crude :=
  have dv := h.wetArc.perturbed.v
  ⟨h.extract (fun z => z.v.1) (Disc.fst dv) (fun hp => (h.fields hp).2.1.mono (by tfast)),
   h.extract (fun z => z.v.2) (Disc.snd dv) (fun hp => (h.fields hp).2.2.mono (by tfast))⟩

lemma clear_m : Clear (fun i => (pair u d i).m) crude :=
  h.extract Slice.m h.wetArc.solve.snd.snd (fun hp => h.mass_wet hp)

end Cable

variable {r : 𝓡 → Duo Seed}

lemma Cable.arc
    (hd : ∀ i, Disc (fun x => r x i)) (h : ∀ x, ‖x‖ < 1 → Cable u (r x) a₀)
    (i : World) :
    WetArc u (fun x => r x .dry) (fun x => r x i) a₀ i :=
  ⟨hd _, hd _, fun x hx => (h x hx).toLicensed, fun x hx => (h x hx).perturb i⟩

end

/-!
## Dry comparison

This will give agreement through backward regions and, in
the padding solver, preservation of vertical rate. Propagate
any differential-algebra relation respected also by the wind
and the cut (`Seed.Rel.compare`).
-/

section
open Propagation

structure Root.Rel (R : Binary) (a b : Root) : Prop where
  Y : R a.Y b.Y
  shift : R a.shift b.shift
  m : R a.m b.m

structure Seed.Rel (R : Binary) (a b : Seed) : Prop where
  root : Root.Rel R a.root b.root
  Z : R a.Z b.Z
  force : Both R a.force b.force

structure Slice.Rel (R : Binary) (a b : Slice) : Prop where
  Y : R a.Y b.Y
  k : Both R a.k b.k
  m : R a.m b.m
  v : Both R a.v b.v

def Vertex.Rel (R : Binary) (x y : Vertex) := Both R x.1 y.1 ∧ R x.2 y.2

variable {u u' : Wind} {a b : Seed} {w w' : Width} {c c' : Qpkt} {R : Binary}

lemma Root.Rel.velocity {r r'} (h : Root.Rel R r r') (d : AlgRel R)
    (ha : r.Calm u) (hb : r'.Calm u') : Both R r.v r'.v :=
  have j : R r.J r'.J := d.add d.one (d.dz h.shift)
  ⟨d.mul (d.neg (d.dt h.shift)) (d.inverse j ha.Jsmall hb.Jsmall), d.zero⟩

lemma Seed.Rel.area (h : Seed.Rel R a b) (d : AlgRel R) : R a.Y b.Y :=
  d.add h.root.Y h.Z

lemma Seed.Rel.compare (h : Seed.Rel R a b) (d : AlgRel R)
    (hu : u.Fair) (hu' : u'.Fair) (ha : Settled a u w c) (hb : Settled b u' w' c')
    (hp : R u.p u'.p) (hs : R u.s u'.s) (hc : R c c')
    (ret : ∀ ⦃f g⦄, R f g → Silent f → Silent g → R (u.ret f) (u'.ret g)) :
    Slice.Rel R (a.state u c) (b.state u' c') := by
  have A := ha.sound
  have B := hb.sound
  have bed := d.transfer A.calm.near B.calm.near h.root.Y
  have v := h.root.velocity d A.calm B.calm
  have k := bed.mom v
  have Y := h.area d
  have move := d.transfer A.near B.near Y
  have slice {x y} (q : Vertex.Rel R x y) :
      Slice.Rel R (a.slice u x) (b.slice u' y) :=
    have g := d.vadd k (d.vmul hp q.1)
    ⟨Y, g, d.add h.root.m q.2, move.vel g⟩
  have N {f g} (q : R f g) (sf : Silent f) (sg : Silent g) : Both R (u.N f) (u'.N g) :=
    d.vmul hp (d.grad (ret q sf sg))
  have drive : Both R (a.drive u) (b.drive u') :=
    have q := d.vmul hs h.force
    have l := (A.scaled_force hu).silent
    have r := (B.scaled_force hu').silent
    ⟨ret q.1 l.1 r.1, ret q.2 l.2 r.2⟩
  have step {x y : Vertex} (hx : x.Valid w) (hy : y.Valid w') (q : Vertex.Rel R x y) :
      Vertex.Rel R (a.step u c x) (b.step u' c' y) := by
    have z := slice q
    have one : Both R (axial 1) (axial 1) := ⟨d.one, d.zero⟩
    have e : R (a.energy u x.1) (b.energy u' y.1) :=
      d.sub (d.mul (d.pow hs 2) (d.sub (move.ham z.k) (bed.ham k))) q.1.1
    have f : Both R (a.flux u x.1 x.2) (b.flux u' y.1 y.2) :=
      d.vsub (d.vmul z.m (d.vsub (d.vmul hs z.v) one))
        (d.vmul h.root.m (d.vsub (d.vmul hs v) one))
    have n := N e (A.energy_good hu hx.1).silent (B.energy_good hu' hy.1).silent
    have l := (A.flux_good hu hx.1 hx.2).silent
    have r := (B.flux_good hu' hy.1 hy.2).silent
    exact ⟨d.vmul hc (d.vsub drive n),
      d.neg (d.mul hc (d.add (N f.1 l.1 r.1).1 (N f.2 l.2 r.2).2))⟩
  have it (n : ℕ) :
      let x := (a.step u c)^[n] 0
      let y := (b.step u' c')^[n] 0
      x.Valid w ∧ y.Valid w' ∧ Vertex.Rel R x y := by
    induction n with
    | zero =>
      exact ⟨Vertex.valid_zero, Vertex.valid_zero, ⟨d.zero, d.zero⟩, d.zero⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨A.valid hu ha.cut_rm ih.1, B.valid hu' hb.cut_rm ih.2.1, step ih.1 ih.2.1 ih.2.2⟩
  have f := ha.tendsto
  have g := hb.tendsto
  exact slice
    ⟨⟨d.limit f.fst_nhds.fst_nhds g.fst_nhds.fst_nhds (fun n => (it n).2.2.1.1),
      d.limit f.fst_nhds.snd_nhds g.fst_nhds.snd_nhds (fun n => (it n).2.2.1.2)⟩,
     d.limit f.snd_nhds g.snd_nhds (fun n => (it n).2.2.2)⟩

end

/-!
## Locality of the dry iteration

The step map respects agreement through a past region. Thus we
may compare different seeds or different masks (in particular
the masked and unmasked runs). No differential inequalities
are needed since we use the iteration itself.
-/

section
open Propagation

structure Past (R : Set StripPoint) : Prop where
  op : IsOpen R
  back {x y : StripPoint} : x ∈ R → Frame.z y ≤ Frame.z x →
    ‖Frame.z x - Frame.z y‖ ≤ ‖emissionTimescale‖ * ‖P‖ → y ∈ R

abbrev Root.Match (R : Set StripPoint) := Root.Rel (Agree R)
abbrev Seed.Match (R : Set StripPoint) := Seed.Rel (Agree R)
abbrev Slice.Match (R : Set StripPoint) := Slice.Rel (Agree R)

variable {R : Set StripPoint}

lemma Root.Match.refl {r} : Root.Match R r r := ⟨same, same, same⟩
lemma Seed.Match.refl {a} : Seed.Match R a a := ⟨Root.Match.refl, same, VAgree.refl⟩

variable {u u' : Wind}

open HarmonicTransfer.Frame

abbrev Backward := Reaches P

lemma Wind.Fair.ray (hu : u.Fair) {x} (hx : x ∈ qSlab.dom) {s}
    (hs : s ∈ Icc Time.start (t x)) :
    Backward x (InverseSweeps.ray u.profile x s) := by
  have ht := Panel.t_dom hx
  have hd := Time.ordConnected.out Time.start_mem ht hs
  refine ⟨⟨InverseSweeps.ray_mem _ hx hd, by simp [InverseSweeps.ray, et_prod, ez_prod],
    by simp [InverseSweeps.ray, et_prod, ez_prod], (InverseSweeps.t_ray ..).trans_le hs.2⟩, ?_, ?_⟩
  · rw [InverseSweeps.z_ray]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (hu.speed_pos hx).le)
  · rw [InverseSweeps.z_ray, sub_add_cancel_left, norm_neg, norm_mul]
    refine mul_le_mul ?_ (hu.speed_le x) (norm_nonneg _) (norm_nonneg _)
    exact um_sub (Time.norm_le hd) (Time.norm_le ht)

variable {w w' : Width} {a b : Seed} {c d : Qpkt}

lemma Seed.Match.state (h : Seed.Match R a b)
    (hr : Past R) (hu : u.Fair) (hu' : u'.Fair) (hn : u.profile = u'.profile)
    (ha : Settled a u w c) (hb : Settled b u' w' d)
    (hc : Agree R c d) :
    Slice.Match R (a.state u c) (b.state u' d) := by
  have p : u.p = u'.p := congrArg (Pack.single 0) hn
  have s : u.s = u'.s := by rw [← hu.cancel' u'.s, p, hu'.inv, mul_one]
  refine h.compare (agree_rel hr.op) hu hu' ha hb (.of_eq p) (.of_eq s) hc ?_
  unfold Wind.ret
  rw [← hn]
  exact ByRet.agree hu.speed.toFlat.law hu.fast fun _ hx hxs _ hs =>
    hr.back hxs (hu.ray hx hs).left (hu.ray hx hs).dist

end

/-!
## Locality for paired solves

The two-world solver permits arbitrary small changes to the force
in the wet world, solved with nonlinear momentum equations
rather than closed Hamilton–Jacobi. Now use Lie flow around a
charted wet lane (still with small curl) to get uniqueness, when
comparing two solutions on a common past region.
-/

variable {R : Set StripPoint} {f g : Qpkt} {v w : V}

lemma here_iff : Here R (f - g) 0 ↔ Agree R f g :=
  ⟨fun h i _ hx hr => sub_eq_zero.mp (norm_le_zero_iff.mp (h.coeff hx hr i)),
   fun h => ⟨le_rfl, fun x hx hr => Pack.norm_le fun i =>
     norm_le_zero_iff.mpr (sub_eq_zero.mpr (h i x hx hr))⟩⟩

lemma vhere_iff : VHere R (v - w) 0 ↔ VAgree R v w :=
  and_congr here_iff here_iff

lemma lip_agree (h : Silent (f - g)) : Agree (lip R) f g :=
  fun i x hx hr => sub_eq_zero.mp (h i x hx (early_start.mono hr.2))

lemma lip_vagree (h : VSilent (v - w)) : VAgree (lip R) v w :=
  ⟨lip_agree h.1, lip_agree h.2⟩

/-- Needed reachability regions have thickness for estimating difference
derivatives with cap cost. -/
structure Range (R : Set StripPoint) : Prop extends Past R where
  thick : JetThick R qSlab.cap

variable {u : Wind}

lemma Past.through (hr : Past R) (hu : u.Fair)
    (hv : Charted v)
    (hf : ∀ x ∈ qSlab.dom, ‖ev x (v.1 - u.speed x • 1)‖ < ‖u.speed x‖) :
    Through R v := by
  refine ⟨hv, fun {a c f} hb hg => ?_⟩
  have hm : 0 ≤ max a (‖emissionTimescale‖ * c) := le_max_of_le_left hb.nonneg
  refine ⟨hm, fun x hx hs => ?_⟩
  have back (y) (hy : Reaches (u.speed x) x y) : y ∈ R :=
    hr.back hs hy.left (hy.dist.trans (mul_le_mul_of_nonneg_left (hu.speed_le _) (norm_nonneg _)))
  apply hv.sweep hx (hu.speed_pos hx) (fun y hy => ?_) hm
  · exact fun y hy ht => (hb.ev y hy.mem ⟨back y hy, ht⟩).trans (le_max_left ..)
  · intro y hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    rw [mul_right_comm ‖emissionTimescale‖ c]
    exact mul_le_mul (min_le_left ..) (hg.ev y hy.mem (back y hy))
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [← hu.behind hx hy]
    exact hf y hy.mem

lemma agree_cont (h : Through R v) (h₀ : Agree (lip R) f g)
    (hg : Agree R (cont v f) (cont v g)) : Agree R f g := by
  have e : Here R (cont v (f - g)) 0 := by rw [cont_sub]; exact here_iff.mpr hg
  exact here_iff.mp ((Twist.density.back h (here_iff.mpr h₀) e).mono (by simp))

abbrev thin := Real.exp (-4)

-- Absorption: the small momentum difference solves a Lie
-- equation forced by quadratic terms and small-curl terms.
private lemma unique_zero {Y k} (hr : Range R) (hn : Near Y)
    (ht : Through R (vel Y k)) (hc : ‖curl k‖ ≤ Real.exp (-2))
    (hb : VHere (lip R) w 0)
    (hs : VHere R w thin)
    (hg : VAgree R (resid Y (k + w)) (resid Y k)) :
    VHere R w 0 := by
  obtain ⟨r, hw, hmin⟩ := VHere.least R w
  have hcurl : Here R (curl (k + w)) (Real.exp (-2)) := by
    rw [curl, Prod.snd_add, Prod.fst_add, map_add, map_add, add_sub_add_comm]
    exact (Here.of_norm hc).add_same (((hs.2.dz hr.thick).sub hs.1.da).mono (by tfast))
  have hv := hw.mv hn.norm_mat
  have he := (((Here.of_norm norm_halfQ.le).mul (hs.dot hv)).grad hr.thick).add
    (show VHere R (curlAct _ (k + w)) _ from hcurl.smulV ⟨hv.2.neg, hv.1⟩)
  have hlie := (vhere_iff.mpr hg).sub he
  rw [resid_add, add_sub_right_comm, add_sub_cancel_left, add_sub_cancel_right] at hlie
  have himp := hmin _ (ht.back_lie hb hlie)
  exact hw.mono (by cost_le [himp, hw.nonneg])

/-- Given matching seeds and two runs on the whole range: if the first
has small curl and transports well, and their momenta are close, they match. -/
lemma Answers.unique {u u' : Wind} {a b} {i : Width} {x y} (hx : Answers a i R x)
    (hy : Answers b i R y)
    (hm : Seed.Match R a b) (ha : a.root.Calm u) (hb : b.root.Calm u') (hr : Range R)
    (ht : Through R x.v) (hc : ‖curl x.k‖ ≤ Real.exp (-2))
    (hs : VHere R (y.k - x.k) thin) :
    Slice.Match R x y := by
  have d := Propagation.agree_rel hr.op
  have bed : Join R a.root.Y b.root.Y := ⟨hr.op, ha.near, hb.near, hm.root.Y⟩
  have v : VAgree R a.root.v b.root.v := hm.root.velocity d ha hb
  have k := bed.mom v
  have target : VAgree R a.target b.target := (bed.res k).add hm.force
  have hj : Join R x.Y y.Y := ⟨hr.op, hx.near, hy.near, by rw [hx.area, hy.area]; exact hm.area d⟩
  have sub : lip R ⊆ R := fun _ hp => hp.1
  have hk : VAgree R x.k y.k := by
    apply VAgree.symm
    apply vhere_iff.mp
    refine unique_zero hr hx.near ht hc (vhere_iff.mpr (.symm ?_)) hs ?_
    · exact ((lip_vagree hx.k.silent).trans
        (k.mono sub)).trans (lip_vagree hy.k.silent).symm
    · rw [add_sub_cancel]
      exact (hj.res .refl).trans (((hx.res.trans target).trans hy.res.symm).symm)
  have hv := hj.vel hk
  have hg := (hx.continuity.trans (v.cont hm.root.m hr.op)).trans hy.continuity.symm
  refine ⟨hj.agree, hk, agree_cont ht ?_ (hg.trans (hv.symm.cont same hr.op)), hv⟩
  exact ((lip_agree hx.m.silent).trans (hm.root.m.mono sub)).trans (lip_agree hy.m.silent).symm

variable [Challenge]

namespace Cable

variable {d : Duo Seed} {a₀ : Seed} (h : Cable u d a₀)
include h

lemma calm_at (i) : (d i).root.Calm u := (h.fixed i).symm ▸ h.calm

lemma thin_change (i) : ‖(pair u d i).k - (pair u d .dry).k‖ ≤ thin := by
  rw [h.dry]
  exact (h.bumped (h.perturb i)).diffK.trans (by tfast)

lemma through (hr : Past R) (hw : Challenge.goal = .wide) (i) :
    Through R (pair u d i).v := by
  have hb := h.bumped (h.perturb i)
  have hv : ‖(pair u d i).v - ((d .dry).orbit u).v‖ < 1 :=
    hb.diffV.trans_lt (by tfast)
  apply hr.through h.fair hb.toNice.charted
  intro x hx
  have e (f g : Qpkt) : ev x (f + g) = ev x f + ev x g := Pack.ext fun _ => rfl
  rw [← sub_add_sub_cancel _ ((d .dry).orbit u).v.1, e]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt ?_ (h.forward (h.pass hw).1.unbiased x hx))
  rw [h.fair.norm_speed]
  exact (norm_ev_le ..).trans_lt ((norm_fst_le ((pair u d i).v - ((d .dry).orbit u).v)).trans_lt
    (hv.trans_le (h.fair.fast x hx)))

/-- Match any local run with a dry match. -/
lemma unique {u' : Wind} {b} (y : Duo Slice) (hr : Range R) {i : World}
    (hd : Slice.Match R (pair u d .dry) (y .dry))
    (hy : Answers b i.width R (y i))
    (hs : ‖(y i).k - (y .dry).k‖ ≤ thin)
    (hb : b.root.Calm u') (hm : Seed.Match R (d i) b) :
    Slice.Match R (pair u d i) (y i) := by
  cases hw : i.width with
  | narrow =>
    have : i = .dry := World.ext hw
    exact this.symm ▸ hd
  | wide =>
    apply (h.wet i R).unique hy hm (h.calm_at i) hb hr
      (h.through hr.toPast (World.goal_wide hw) i) (h.bumped (h.perturb i)).curl_small
    rw [← sub_add_sub_cancel _ (y .dry).k, ← sub_add_sub_cancel (y .dry).k (pair u d .dry).k,
      ← neg_sub (pair u d i).k (pair u d .dry).k]
    exact ((VHere.of_norm hs).add ((vhere_iff.mpr (VAgree.symm hd.k)).add
      (VHere.of_norm (h.thin_change i)).neg)).mono (by tfast)

lemma match_pair {u' e a₀'} (g : Cable u' e a₀') (hr : Range R)
    (hn : u.profile = u'.profile) (hm : ∀ i, Seed.Match R (d i) (e i)) (i) :
    Slice.Match R (pair u d i) (pair u' e i) := by
  refine h.unique _ hr ?_ (g.wet i R) (g.thin_change i) (g.calm_at i) (hm i)
  rw [h.dry, g.dry]
  exact (hm .dry).state hr.toPast h.fair g.fair hn h.settled g.settled same

end Cable

end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
