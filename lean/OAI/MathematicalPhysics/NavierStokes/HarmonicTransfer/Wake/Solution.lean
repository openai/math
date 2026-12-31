module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Solve
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.TrainTransportSolver
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Perturb.Pricing
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Horizontal solver near the reference

Iterate on the three sources for principal transport (with damping
in the axial equation). This way through the wake, one only solves
scalar transport, at the *reference* trajectory. The cost analysis
in Pricing ensures a strict gain for this iteration, including
paying for transport errors involving full physical derivatives.

This gain also gives analytic dependence via the box solver.
By working with a second, larger box, we have uniqueness among
solutions that are merely close in coarse norm. Finally if an
approximate solution satisfies exact momentum through the front,
iteration from here preserves the front data.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wake

open Analysis.AsymptoticField Ride

namespace Perturb

open Set TrigonometricField
open Compact (Coord Weight)
open Filter Topology
open scoped FastPack Pointwise

variable [Scale] [Challenge]

def impulse (r : Reference) (F : Run PhysQ) : Run PhysQ :=
  (ret r true F.du, ret r false F.dv, ret r false F.dm)

def trial (r : Reference) (F : Run PhysQ) := r.y + impulse r F

def advance (r : Reference) (x : Kit PhysQ) (F : Run PhysQ) :=
  F - x.residual (trial r F)

def source (r : Reference) (x : Kit PhysQ) :=
  boxLimit (advance r x)

def result (r : Reference) (x : Kit PhysQ) :=
  trial r (source r x)

variable {w : World} {u : Coord → Wt} {k : Size}
  {r : Reference} {x : Kit PhysQ} {F G y : Run PhysQ}

@[mk_iff]
structure Pass (w : World) (u : Coord → Wt) (k : Size) (F : Run PhysQ) : Prop where
  price : Price w.width u k.radius F
  silent : F.All Silent

lemma pass_closed : IsClosed {F | Pass w u k F} := by
  simp only [pass_iff, price_iff, Run.All, Run.rel_iff]
  exact ((Fare.closed ..).prod ((Fare.closed ..).prod (Fare.closed ..))).inter
    (isClosed_silent.prod (isClosed_silent.prod isClosed_silent))

lemma box : IsBox {F | Pass w u k F} where
  zero := ⟨Price.zero.up (by cases k <;> tfast), ⟨.zero, .zero, .zero⟩⟩
  add := by
    rintro _ _ ⟨p, s⟩ ⟨q, t⟩
    exact ⟨p.add q, ⟨s.du.add t.du, s.dv.add t.dv, s.dm.add t.dm⟩⟩
  smul := by
    rintro c _ hc ⟨p, s⟩
    exact ⟨(p.smul c).up (mul_le_of_le_one_left (by cases k <;> tfast) hc),
      ⟨s.du.smul c, s.dv.smul c, s.dm.smul c⟩⟩
  isClosed := pass_closed
  isBounded :=
    isBounded_iff_forall_norm_le.mpr ⟨_, fun _ h => (Pass.price h).norm⟩

abbrev QuietRun (w : World) (F : Run PhysQ) := F.All (· ∈ Quiet w.width)

lemma Pass.quiet (h : Pass w u k F) : QuietRun w F :=
  ⟨⟨h.price.du.train, h.silent.du⟩, ⟨h.price.dv.train, h.silent.dv⟩,
    ⟨h.price.dm.train, h.silent.dm⟩⟩

lemma winds_impulse (hr : r.Good) (h : QuietRun w F) : winds r (impulse r F) = F :=
  Prod.ext ((shuttle w.width hr _).right h.du)
    (Prod.ext ((shuttle w.width hr _).right h.dv) ((shuttle w.width hr _).right h.dm))

lemma impulse_winds (hr : r.Good) (h : QuietRun w F) : impulse r (winds r F) = F :=
  Prod.ext ((shuttle w.width hr _).left h.du)
    (Prod.ext ((shuttle w.width hr _).left h.dv) ((shuttle w.width hr _).left h.dm))

lemma trial_rig (hr : r.Good) (w) : RigOn (trial r) {F | QuietRun w F} := by
  have h : RigOn id {F | QuietRun w F} := RigOn.id
  have a := (shuttle w.width hr true).rig.comp h.fst (fun _ hf => Run.Rel.du hf)
  have b := (shuttle w.width hr false).rig.comp h.snd.fst (fun _ hf => Run.Rel.dv hf)
  have c := (shuttle w.width hr false).rig.comp h.snd.snd (fun _ hf => Run.Rel.dm hf)
  exact (RigOn.const r.y).add (a.prodMk (b.prodMk c))

lemma trial_silent (hr : r.Good) (h : QuietRun w F) :
    (trial r F).All Silent :=
  let s := (hr.success w.width).silent
  ⟨s.du.add ((shuttle w.width hr _).quiet h.du).2,
    s.dv.add ((shuttle w.width hr _).quiet h.dv).2,
    s.dm.add ((shuttle w.width hr _).quiet h.dm).2⟩

lemma trial_agrees (hr : r.Good) (h : QuietRun w F) (i : QuietRun w G)
    (e : RelRun Agrees F G) :
    RelRun Agrees (trial r F) (trial r G) := by
  have step {f g} (hf : f ∈ Quiet w.width) (hg : g ∈ Quiet w.width)
      (e : Agrees f g) (b : PhysQ) (d) :
      Agrees (b + ret r d f) (b + ret r d g) := by
    have a := (shuttle w.width hr d).front (Quiet.sub hf hg) (Agrees.sub_zero.mpr e)
    rw [(shuttle w.width hr d).sub hf hg] at a
    exact (Agrees.refl b).add (Agrees.sub_zero.mp a)
  exact ⟨step h.du i.du e.du _ _, step h.dv i.dv e.dv _ _, step h.dm i.dm e.dm _ _⟩

lemma advance_rig (hr : r.Good) :
    RigOn (Function.uncurry (advance r))
      ({x | Near w.width r x} ×ˢ {F | Pass w u k F}) := by
  have h : RigOn id ({x | Near w.width r x} ×ˢ {F | Pass w u k F}) := RigOn.id
  exact h.snd.sub (rig_residual h.fst
    ((trial_rig hr w).comp h.snd (fun _ hx => Pass.quiet hx.2))
    (fun _ hx => mild hr hx.1))

lemma Pass.deviation [Weight u]
    (h : Pass w u k F) (hr : r.Good) :
    Deviation w u r k (impulse r F) where
  hr := hr
  tight := hr.tight _
  du := (shuttle w.width hr _).fare h.silent.du h.price.du
  dv := (shuttle w.width hr _).fare h.silent.dv h.price.dv
  dm := (shuttle w.width hr _).fare h.silent.dm h.price.dm
  price := by rw [winds_impulse hr h.quiet]; exact h.price

abbrev factor := cpowN (-0.0001)

section Solve

variable [Weight u]

lemma Pass.advance_small (h : Pass w u k F) (hr : r.Good) (hx : Near w.width r x) :
    advance r x F ∈ factor • {F | Pass w u k F} := by
  have p := (h.deviation hr).gain hx
  rw [winds_impulse hr h.quiet, ← trial, ← advance] at p
  have s : (advance r x F).All Silent :=
    let q := silent_residual hx (mild hr hx) (trial_silent hr h.quiet)
    ⟨h.silent.du.sub q.du, h.silent.dv.sub q.dv, h.silent.dm.sub q.dm⟩
  refine ⟨factor⁻¹ • advance r x F, ?_, smul_inv_smul₀ (by tfast) _⟩
  exact ⟨(p.smul factor⁻¹).up (by cases k <;> tfast),
    ⟨s.du.smul _, s.dv.smul _, s.dm.smul _⟩⟩

lemma Pass.advance_pass (h : Pass w u k F) (hr : r.Good) (hx : Near w.width r x) :
    Pass w u k (advance r x F) :=
  box.smul_subset (by tfast) (h.advance_small hr hx)

omit [Weight u] in
lemma solve (w : World) (hr : r.Good) (u) [Weight u] (k : Size) :
    RigOn (source r) {x | Near w.width r x} ∧
    ∀ x, Near w.width r x →
      Pass w u k (source r x) ∧
      x.residual (result r x) = 0 ∧
      ∀ F, Pass w u k F →
        Tendsto (fun n => (advance r x)^[n] F) atTop (𝓝 (source r x)) := by
  obtain ⟨s, h⟩ := (box (w := w) (u := u) (k := k)).boxLimit_spec
    (advance r) (advance_rig hr) (show ‖factor‖ < 1 by tfast)
    (fun _ hx _ hp => Pass.advance_small hp hr hx)
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨a, b, c⟩ := h x hx
  change advance r x (source r x) = source r x at b
  delta result
  delta advance at b
  exact ⟨box.smul_subset (by tfast) a,
    sub_right_inj.mp (b.trans (sub_zero _).symm), c⟩

end Solve

/-! ## Comparison on the larger box -/

lemma rough (hr : r.Good) {f} (hf : Limit w 1 (Real.exp (-100)) f) (d : Bool) :
    Fare w.width (wind r d f) 1 (Real.exp (-80)) := by
  have h : Limit w 1 (Real.exp (-90)) (r.motion.D f) :=
    (((hf.dt.add (((hr.motion_u _).reweight 1).mul hf.dz)).add
      (((hr.motion_v _).reweight 1).mul hf.da)).add
      (((hr.motion_w _).reweight 1).mul hf.dq)).mono (by tfast)
  suffices s : Limit w 1 (Real.exp (-90)) (wind r d f) from
    (Fare.of_bound s).up (by tfast)
  apply h.add_same
  split
  · exact (((Facts.damp _).reweight 1).mul hf).mono (by tfast)
  · exact zero_bound (by tfast)

lemma represent (w : World) (hr : r.Good) (hy : Candidate w.width r y) :
    ∃ F, Pass w 1 .large F ∧ trial r F = y := by
  let e := y - r.y
  refine ⟨winds r e, ?_⟩
  have q : QuietRun w e := hy.1
  have n := hy.2
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at n
  refine ⟨⟨?_, ⟨(hr.quiet _ q.du).2, (hr.quiet _ q.dv).2, (hr.quiet _ q.dm).2⟩⟩, ?_⟩
  · exact
      ⟨(rough (w := w) hr (q.du.1.bound_one n.1) _).up (by tfast),
       (rough (w := w) hr (q.dv.1.bound_one n.2.1) _).up (by tfast),
       (rough (w := w) hr (q.dm.1.bound_one n.2.2) _).up (by tfast)⟩
  · rw [trial, impulse_winds hr q]
    exact add_sub_cancel _ _

omit [Challenge] in
lemma agrees_closed (G : Run PhysQ) : IsClosed {F | RelRun Agrees F G} := by
  simp only [RelRun, Run.rel_iff]
  exact (Agrees.closed_right _).prod ((Agrees.closed_right _).prod (Agrees.closed_right _))

lemma pivot (hr : r.Good) (hx : Near w.width r x)
    (h : QuietRun w F) (i : QuietRun w G) (e : RelRun Agrees F G)
    (he : (x.residual (trial r G)).All (Agrees 0)) :
    RelRun Agrees (advance r x F) G := by
  have g := agree_residual (trial_agrees hr h i e) (mild hr hx)
  have aux {f g a b : PhysQ} (h : Agrees f g) (d : Agrees a b) (e : Agrees 0 b) :
      Agrees (f - a) g := by
    have z := h.sub (d.trans e.symm)
    rwa [sub_zero] at z
  exact ⟨aux e.du g.du he.du, aux e.dv g.dv he.dv, aux e.dm g.dm he.dm⟩

omit [Challenge] in
lemma candidate_star (w : Width) (hr : r.Good) (g : Success w r x y) :
    Candidate w r (star y) := by
  have real : star r.y = r.y :=
    Prod.ext (play_star hr.real_run.du)
      (Prod.ext (play_star hr.real_run.dv) (play_star hr.real_run.dm))
  have s := (hr.success w).silent
  rw [Candidate, ← real, ← star_sub]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact Quiet.star ⟨g.change.du.train, g.silent.du.sub s.du⟩
  · exact Quiet.star ⟨g.change.dv.train, g.silent.dv.sub s.dv⟩
  · exact Quiet.star ⟨g.change.dm.train, g.silent.dm.sub s.dm⟩
  · exact (max_le g.change.du.star.norm
      (max_le g.change.dv.star.norm g.change.dm.star.norm)).trans (by tfast)

lemma result_good (hr : r.Good) (hx : Near w.width r x) :
    Success w.width r x (result r x) :=
  let h := (solve w hr pWeight .small).2 x hx
  (h.1.deviation hr).success hx (trial_silent hr h.1.quiet) h.2.1

lemma result_rig (w : World) (hr : r.Good) :
    RigOn (result r) {x | Near w.width r x} :=
  let h := solve w hr pWeight .small
  (trial_rig hr w).comp h.1 fun x hx => (h.2 x hx).1.quiet

lemma unique (w : World) (hr : r.Good) (hx : Near w.width r x)
    (hy : Candidate w.width r y) (he : x.residual y = 0) : result r x = y := by
  obtain ⟨F, h, rfl⟩ := represent w hr hy
  have e : advance r x F = F := by rw [advance, he, sub_zero]
  have ht := ((solve w hr 1 .large).2 x hx).2.2 F h
  simp only [Function.iterate_fixed e] at ht
  exact congrArg _ (tendsto_nhds_unique ht tendsto_const_nhds)

lemma real (w : World) (hr : r.Good) (hx : Near w.width r x) (hre : RelKit Conj x x) :
    star (motion x (result r x)) = motion x (result r x) ∧
    star (x.rr (result r x)) = x.rr (result r x) := by
  let y := result r x
  have h := result_good (w := w) hr hx
  have m := mild hr hx
  have g := conj.result hre (show RelRun Conj y (star y) from ⟨rfl, rfl, rfl⟩) m m
  have e := g.residual
  have hy : star y = y := by
    symm
    apply unique w hr hx (candidate_star _ hr h)
    have f : star (x.residual y) = x.residual (star y) :=
      Prod.ext e.du (Prod.ext e.dv e.dm)
    exact f.symm.trans ((congrArg star h.equation).trans (star_zero _))
  rw [hy] at g
  exact ⟨Prod.ext (Prod.ext g.u g.v) (Prod.ext g.w g.m), g.rr⟩

lemma front (w : World) (hr : r.Good) (hx : Near w.width r x)
    (hy : Candidate w.width r y) (he : (x.residual y).All (Agrees 0)) :
    RelRun Agrees (result r x) y := by
  obtain ⟨F, h, rfl⟩ := represent w hr hy
  obtain ⟨s, -, lim⟩ := (solve w hr 1 .large).2 x hx
  have m : MapsTo (advance r x) {F | Pass w 1 .large F} {F | Pass w 1 .large F} :=
    fun _ g => Pass.advance_pass g hr hx
  have e : RelRun Agrees (source r x) F := by
    apply (agrees_closed F).mem_of_tendsto (lim F h)
    apply Eventually.of_forall
    intro n
    induction n with
    | zero => exact ⟨.refl _, .refl _, .refl _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact pivot hr hx (Pass.quiet (m.iterate n h)) h.quiet ih he
  exact trial_agrees hr s.quiet h.quiet e

end Perturb

open Perturb

public theorem construct :
    WStep (Challenge) (Factory : Law) := by
  filter_upwards
  intros
  let f : Factory := ⟨result⟩
  exact ⟨f,
  { solves := fun w _ hr _ hx => result_good (w := w) hr hx
    flux := fun w _ hr _ hx => FluxLaw.flux w hr hx (result_good (w := w) hr hx)
    real := fun w _ hr _ hx hre => real w hr hx hre
    rig := fun w _ hr => result_rig w hr
    unique := fun w _ hr _ hx _ hy => unique w hr hx hy
    front := fun w _ hr _ hx _ hy => Perturb.front w hr hx hy }⟩

end HarmonicTransfer.Wake

end

end OAI.MathematicalPhysics.NavierStokes
