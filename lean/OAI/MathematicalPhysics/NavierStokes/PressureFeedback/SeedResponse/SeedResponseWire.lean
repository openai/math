module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Cinema
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Delivery
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

section

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {J : ℕ}

open FirstVariation
open Stress
open Real (exp)

namespace Reel

variable [p : Params] {d : Reel w J}

namespace Response
variable (h : d.Response)

theorem first : d.setup.seed.state = d.record h.a.z := d.record_seed.symm

theorem pilotRecord : d.fast.lead = d.record h.b.z := rfl

/-- Echo in physical-stack units (for the final cell's late solution). -/
def lateWave := d.shrink • h.a.mix h.b

end Response

variable {σ : ℝ} [Separated p]

namespace Paid
variable (h : d.Paid σ)

theorem cost : Tube 1024 (d.budget σ) (h.a.mix h.b) :=
  have ca : h.a.Fee d.seed := ⟨.fix, h.seedZ_cost.pad, h.seedF_cost.pad⟩
  have cb : h.b.Fee (d.high σ) := ⟨h.high_good, h.pilotZ_cost, h.pilotF_cost⟩
  (ca.mix cb).pad

theorem last :
    Flight.LastFee d.X h.lateWave h.send d.rise σ where
  quiet :=
    have c : d.quiet d.shrink := A.indep_const ..
    have q := h.a.quiet h.b
    ⟨fun i => c.mul (q.1 i), c.mul q.2⟩
  X_le := ⟨fun i => h.late (h.cost.vel.val i), h.late h.cost.scalar⟩
  S_le := h.send_le

theorem crossing :
    Crossing d.X d.cell d.k d.rise (d.s.stack.ei (Fin.last J).castSucc)
      d.pre d.v d.setup.seed d.setup.pulse d.dPre d.dv d.fast
      h.lateWave h.send (σ + fee) where
  pulse_le := h.pulse_le
  X_tone := ⟨fun i => (h.song (h.wave_single.1 i)).2.1, (h.song h.wave_single.2).2.1⟩
  X_le := h.X_le
  err_le := h.err_le
  eqn := h.equation
  cross := by
    rw [h.zoom, Response.lateWave, smul_smul, zoom_shrink, one_smul, h.first, h.pilotRecord]
    exact h.a.cross h.b _
  stress := by
    rw [h.zoom, Response.lateWave, Prod.smul_fst, smul_smul, zoom_shrink, one_smul,
      h.first, h.pilotRecord, h.a.stress]
    exact h.profile_gap

end Paid

theorem Response.reads (h : d.Response) :
    Reads d.setup d.s d.b d.drive d.fast (d.b.late d.s h.lateWave h.send) := by
  have L := h.ready.late h.lateWave h.sends_prior
  exact {
    wave := h.state_song h.wave_single
    echo := by
      rw [Flight.X_last]
      have D := h.a.darkMix h.b
      exact ⟨fun i => h.muted ((D.1 i).mul_left d.shrink),
        h.muted (D.2.mul_left d.shrink)⟩
    facts := L
    output _ hx := h.output _ hx
    trial σ rate bd :=
      have k : d.Paid σ := ⟨h, rate, h.ready.forward h.varies bd⟩
      h.ready.trial h.varies bd h.sends_prior h.weight k.last k.crossing
  }

end Reel

namespace Studio

variable [p : Params] (r : Studio w J) (s : Score w J) (b : Flight w J)

private def reel (dF : DifferentialLayer.Defo w.Sym) : Reel w J := ⟨r, s, b, dF⟩

variable [Separated p]

/-- The performance theorem. `Reel`s are now instantiated once for
each early drive; importantly, `setup` (including the seed)
does not depend on the drive. -/
theorem plays (h : r.Ready s b) :
    Plays (r.play s b) s b := by
  have v f : (r.reel s b f).Valid := ⟨h, h.ready.center⟩
  have a := v 0
  change Plays (r.reel s b 0).setup s b
  exact {
    seedOK := a.seedOK
    writes := a.state_song a.writes
    actuator i := a.song (a.pulseSingle i)
    ring_congr := (r.reel s b 0).ring_congr
    static := a.static
    echo f k :=
      have t : (r.reel s b f).Response := ⟨v f, k⟩
      ⟨_, _, t.reads⟩
  }

end Studio
end

/-! ## Agreement for silent strokes -/

section
variable [Scale]
open Stroke

def SameAction (U : Set 𝓡) (s t : Stroke) : Prop :=
  (∀ a ∈ U, ∀ M, EqOn (s.pass a M) (t.pass a M) U) ∧
  (∀ a ∈ U, ∀ M, EqOn (s.carry a M) (t.carry a M) U)

namespace SameAction

variable {U : Set 𝓡} {s t : Stroke}

private theorem idle (o : U.OrdConnected) (n : ∀ y ∈ U, s.n y = 0)
    (a) (ha : a ∈ U) (M y) (hy : y ∈ U) :
    s.pass a M y = M y ∧ s.carry a M y = M y := by
  have m : s.dl a M y = 0 := intervalIntegral_eq_zero_of_uIcc fun z hz => by
    simp [dn, N, n _ (o.uIcc_subset ha hy hz)]
  exact ⟨pass_idle (n y hy), by simp [carry, m]⟩

theorem off (o : U.OrdConnected)
    (n : EqOn s.n t.n U) (g : ∀ y ∈ U, t.n y = 0) : SameAction U s t := by
  have f y (hy : y ∈ U) := (n hy).trans (g y hy)
  exact ⟨fun a ha M y hy => (idle o f a ha M y hy).1.trans (idle o g a ha M y hy).1.symm,
    fun a ha M y hy => (idle o f a ha M y hy).2.trans (idle o g a ha M y hy).2.symm⟩

end SameAction
end

/-! ## Replaying on the larger board -/

section

open Relay

variable [Scale] [p : Params]
  {w w' : World Index} {e : Ship} {g : Deck} {b : ℝ}
  {s' : Score w' 16} {f' : Flight w' 16}
  {s : Score w 16} {f : Flight w 16}
  {r : Cinema} {c : Call}

/-- Replay data and hypotheses in the chosen cast (`b` gives
workspace resolution, primed variables original chamber). -/
structure Replay (r : Cinema) (e : Ship) (g : Deck) (b : ℝ)
    (s' : Score w' 16) (f' : Flight w' 16) (s : Score w 16) (f : Flight w 16) :
    Prop extends Cast e g b g.stop s' f' s f where
  ship : e.Ready g
  depot : Depot e g s' f'
  shines : r.Shines e g s' f'
  script : r.Print g s' f'
  fits : r.Fits e g s' f' b

namespace Replay

variable (h : Replay r e g b s' f' s f)
include h

theorem old : w'.OK := h.depot.ok.world

theorem onLane {q} (m : q ∈ r.Bases w) (v : q ∈ r.live) : q.1 ∈ g.lanes :=
  (h.shines.live (a := q) ⟨v, h.W ▸ m.1, trivial⟩).1

theorem base {q} (m : q ∈ (r.studio e g w).active) : q ∈ r.liveBase g :=
  ⟨h.onLane m.1 m.2, m.1.2, m.2⟩

theorem interval : uIcc w.start g.stop = g.span := by
  rw [h.start]
  exact uIcc_of_le (h.ship.start.le.trans h.ship.early)

theorem log (q) : (r.studio e g w).log q = fun t => e.rise t q.1 := by
  funext t
  simp only [Studio.log, Cinema.studio, Ship.boost, World.here, World.cap, h.world.inv_dx,
    sub_add_cancel]

theorem probe : 1 ≤ ‖w.da r.X‖ := by
  rw [h.shines.X, h.da, Real.one_le_exp_iff]
  change 0 ≤ Params.B _ 796.5
  exact (Params.B_pos ..).le

theorem setup : (r.studio e g w).SetUp s f where
  ready := by change f.Ready s r.X; rw [h.shines.X]; exact h.ready
  slots i := by
    change _ ↔ i = r.X ∨ i = r.Y
    rw [h.slot, h.shines.X, h.shines.Y]
    exact FinalInsertion.Master.slot_eq_last.trans or_comm
  distinct := by change r.X ≠ r.Y; rw [h.shines.X, h.shines.Y]; decide
  probe := h.probe
  stop := h.stop_mem
  ordered := by rw [h.start]; exact h.ship.start.trans_le h.ship.early
  live _ m := (h.base m).1
  weight := h.boost
  range _ _ := e.rise_range ..
  start _ := by rw [h.log, h.start]; exact h.ship.low _ _ h.ship.start.le
  ell := by rw [h.ell]; rfl

/-! ## Cutover -/

theorem off {q} (d : q ∈ r.Bases w \ r.live) :
    r.plus q = 0 ∧ r.minus q = 0 ∧ r.actuator q = 0 :=
  h.shines.off q (h.W ▸ d.1.1) d.1.2 d.2

theorem blank {q} (m : q.1 ∈ g.W \ g.lanes) (j : r.base q = q) :
    r.plus q = 0 ∧ r.minus q = 0 ∧ r.actuator q = 0 :=
  have x : q ∈ r.Bases w := ⟨h.W.symm ▸ m.1, j⟩
  h.off ⟨x, mt (h.onLane x) m.2⟩

private theorem cut {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {a : Venue Index → TY E} (k : r.Inks w' a)
    (z : ∀ q, q.1 ∈ g.W \ g.lanes → r.base q = q → ∀ t ∈ w'.U, ∀ y, a q t y = 0) :
    r.Inks w a :=
  h.cutover k (fun _ _ => rfl) fun p hp u =>
    z (r.base p.2) ⟨h.W ▸ hp.2.1, u⟩ (r.again ..) _ (h.times hp.1) _

private theorem cutRay {a : Venue Index → Ray} (k : r.InkRay w' a)
    (z : ∀ q, q.1 ∈ g.W \ g.lanes → r.base q = q → (a q).Blank w'.U) :
    r.InkRay w a where
  z := h.cut k.z fun q m j t ht y => congrFun ((z q m j).2 t ht).1 y
  m := h.cut k.m fun q m j _ _ y => congrFun (z q m j).1 y
  contour := h.cut k.contour fun q m j t ht y => congrFun ((z q m j).2 t ht).2.1 y
  clip := h.cut k.clip fun q m j t ht _ => ((z q m j).2 t ht).2.2

theorem ink : r.Ink w where
  plus := h.cutRay h.shines.ink.plus fun q m j => (h.shines.blank q m j).1
  minus := h.cutRay h.shines.ink.minus fun q m j => (h.shines.blank q m j).2.1
  amp := h.cut h.shines.ink.amp fun q m j _ _ _ => (h.shines.blank q m j).2.2
  plusAmp := h.cut h.shines.ink.plusAmp fun _ m j _ _ _ => (h.blank m j).1
  minusAmp := h.cut h.shines.ink.minusAmp fun _ m j _ _ _ => (h.blank m j).2.1
  actuator := h.cut h.shines.ink.actuator fun _ m j _ _ _ => (h.blank m j).2.2

end Replay

/-! ## Synchronizing on the lanes -/

namespace Replay

/-- Agreement on all lanes in the new world. -/
abbrev SyncV (g : Deck) (u : DifferentialLayer.Vec w.Sym) (v : DifferentialLayer.Vec w'.Sym) :=
  DifferentialLayer.VRel (Same g.lanes) u v

omit [Params] in
theorem SyncV.path {v : DifferentialLayer.Vec w.Sym}
    {u : DifferentialLayer.Vec w'.Sym} (k : SyncV g v u)
    {q} (l : q.1 ∈ g.lanes) {t} (ht : t ∈ w.U) :
    w.pathV q v t = w'.pathV q u t :=
  sameV.mp k (t, q) ⟨ht, l, trivial⟩

variable (h : Replay r e g b s' f' s f)
include h

theorem carrier (i) : SyncV g (s.wave i) (s'.wave i) :=
  h.overlap.same_wave _

theorem v : SyncV g (f.v last) (f'.v last) :=
  sameV.mpr fun p hp => (h.matchesLane p.2 hp.2.1).v _ hp.1

theorem bend : SyncV g (w.daAngle r.Y ∘ w.daAngle r.Y ∘ f.v last)
    (w'.daAngle r.Y ∘ w'.daAngle r.Y ∘ f'.v last) :=
  fun i => h.overlap.same_da (h.overlap.same_da (h.v i) _) _

private theorem nominal : SyncV g (r.nominal w).1 (r.nominal w').1 := by
  intro i p hp
  let Z q t y := (r.writeZ q t y).1 i
  have a : r.Inks w Z := h.ink.writeZ.fst.apply i
  have u : r.Inks w' Z := h.shines.ink.writeZ.fst.apply i
  exact (a.light h.world (.one h.probe) (h.overlap.first hp)).trans
    (u.light h.old (.one h.shines.probe) (h.overlap.second hp)).symm

omit h [Params] in
private theorem SyncV.smul {v : DifferentialLayer.Vec w.Sym}
    {u : DifferentialLayer.Vec w'.Sym} (k : SyncV g v u)
    (a : 𝓡) : SyncV g (a • v) (a • u) :=
  fun i p hp => by simp [k i p hp]

/-- In particular the seed carried to the new world is just the seed there. -/
theorem velocity : SyncV g (r.velocity s f) (r.velocity s' f') :=
  have R : (s.cell last).Rel (s'.cell last) (Same g.lanes) :=
    ⟨h.overlap.rel last, fun _ _ => rfl⟩
  SyncV.smul (R.addV (R.mulVec (R.frozen.km h.v) h.nominal)
    (R.mulVec (R.frozen.jacobian h.v) (R.h h.nominal))) _

/-! ## The cast acts on strokes as the original -/

theorem strokes {q} (l : q.1 ∈ g.lanes) (i) :
    SameAction w.U (f.stroke i q) (f'.stroke i q) := by
  have k := h.matchesLane q l
  by_cases a : s'.Active i q
  · have d : Stroke.Match w.U (f.stroke i q) (f'.stroke i q) := by
      refine ⟨fun t ht => ?_, k.k i, k.n i⟩
      change w.pathM q (f.cup i).F.1 t = _
      rw [h.ready.actual, h.F q l i.castSucc ht]
      exact ((h.depot.path.suits i).agree (h.sub l) a t (h.times ht)).1
    exact ⟨fun _ ha => d.pass h.world.ord ha,
      fun _ ha _ _ ht => d.carry h.world.ord ha ht (fun _ _ => rfl)⟩
  · have g := h.depot.path.tread (x := q) h.depot.ok i (h.sub l)
    exact SameAction.off h.world.ord (k.n i)
      (fun _ ht => g.silent a (h.times ht))

theorem dG {q} (l : q.1 ∈ g.lanes) (M) {t} (ht : t ∈ w.U) (y) :
    (r.studio e g w).dG f q M t y = (r.studio e g w').dG f' q M t y := by
  simp only [Studio.dG, Cinema.studio]
  have k := (h.strokes (q := r.place q 0 y) l last).2 _ h.world.start M ht
  rw [k, h.launch]

private theorem laneSend {x} (l : x ∈ g.lanes) :
    f.Sends g.stop x (r.signal x) := by
  have d := h.script.sends x l
  exact {
    ni := d.ni
    listen := h.launch.symm ▸ d.listen
    paint := h.launch.symm ▸ d.paint
    in_pass θ v i y hy := by
      have m := (h.strokes (q := (x, θ)) l i.castSucc).1 g.stop h.stop_mem
      have t := h.world.ord.uIcc_subset h.world.start h.stop_mem hy
      rw [m _ t]; exact d.in_pass θ v i (h.launch ▸ hy)
    out_pass θ v i y hy := by
      have m := (h.strokes (q := (x, θ)) l i.castSucc).1 _ h.world.start
      have t := h.world.ord.uIcc_subset h.world.start h.stop_mem hy
      rw [m _ t, h.launch]; exact d.out_pass θ v i (h.launch ▸ hy)
  }

theorem sends (x) (m : x ∈ w.W) : f.Sends g.stop x (r.signal x) := by
  by_cases l : x ∈ g.lanes
  · exact h.laneSend l
  · obtain ⟨n, i, j⟩ := h.script.off x ⟨h.W ▸ m, l⟩
    have v θ : (r.signal x).window θ = 0 := congrFun n θ
    exact {
      ni := by rw [n]; exact NearlyInternalOn.const _
      listen := by rw [i]; exact NearlyInternalOn.const _
      paint := by rw [j]; exact NearlyInternalOn.const _
      in_pass θ u := (u (v θ)).elim
      out_pass θ u := (u (v θ)).elim
    }

/-! ## Reissuing a play -/

theorem looks {q} (m : q ∈ r.liveBase g) {t} (ht : t ∈ w.U) (y) :
    let u := r.place q 0 y
    (r.studio e g w).Looks s f q t y u (r.film q).tri
      (w.pathM u (f.F last.castSucc).1 t) := by
  intro u
  have k := h.shines.looks _ m _ (h.times ht) y
  have l : u.1 ∈ g.lanes := m.1
  rw [h.F u l last.castSucc ht]
  exact {
    valid := k.valid
    perp := k.perp
    wx := ((h.carrier r.X).path l ht).trans k.wx
    wy := ((h.carrier r.Y).path l ht).trans k.wy
    pre_axis := by rw [h.B u l _ ht]; exact k.pre_axis
    F := k.F.trans (h.F u l _ ht).symm
    B := k.B.trans (h.B u l _ ht).symm
    B_axis := k.B_axis
    v := by rw [h.v.path l ht]; exact k.v
    v_axis := k.v_axis
    v'' := k.v''.trans (congrArg _ (h.bend.path l ht).symm)
    edge := k.edge
  }

theorem listen (q M) : (r.studio e g w).listen q M = r.listen g q M := by
  rw [Studio.listen, h.start]; rfl

theorem paints (u : Venue Index) (m : u.1 ∈ g.W) :
    let q := r.base u
    let d := r.signal u.1
    ∀ M, RegularOn M w.U → (∀ t ∈ w.U, (M t).trace = 0) →
    ∀ t ∈ w.U, (r.plus q * (r.studio e g w).listen q M) •
      (r.film q).color (r.duo q).plus t =
      d.window u.2 • d.play w.start g.stop last M t := by
  intro q d M n tr t ht
  by_cases l : u.1 ∈ g.lanes
  · rw [h.listen, h.start]
    exact h.script.paints u l M (n.ni.mono h.board.span)
      (fun t j => tr t (h.board.span j)) t (h.times ht)
  · have p : r.plus q = 0 := (h.blank (q := q) ⟨m, l⟩ (r.again ..)).1
    have z : d.window u.2 = 0 := congrFun (h.script.off u.1 ⟨m, l⟩).1 _
    rw [p, z, zero_mul, zero_smul, zero_smul]

/-- Putting the mobile data on the larger board. -/
theorem readyOnBoard : (r.studio e g w).Ready s f where
  toSetUp := h.setup
  ink := h.ink
  looks _ m _ ht := h.looks (h.base m) ht
  off _ d := h.off d
  waves q m := by
    rw [h.log, h.launch]
    exact (h.shines.waves q (h.base m)).trim h.times le_rfl
  prices _ m := h.shines.amps _ (h.base m)
  fix src n d := by
    obtain ⟨z, j, k⟩ := h.fits w s f h.toCast src n d
    refine ⟨z, j, ?_⟩
    intro q m
    have l := h.base m
    rw [h.launch]
    exact ⟨(k q l).1, fun M a v =>
      ((k q l).2 M a v).congr (fun _ ht => h.dG (q := q) l.1 _ ht)⟩
  sends := h.sends
  paints u m := h.paints u (h.W ▸ m)
  gate u m i a k := by
    by_cases l : u.1 ∈ g.lanes
    · exact h.script.gate u l i a ((h.gate u l i a).mp k)
    · have z : ((r.studio e g w).signal u.1).window = 0 :=
        (h.script.off _ ⟨h.W ▸ m, l⟩).1
      rw [z]; rfl

theorem spark (u : Venue Index) (m : u.1 ∈ g.W) {t} (ht : t ∈ g.span) :
    w.pathV u ((r.studio e g w).play s f).pulse t = r.spark u • asymptoticUnitVec 2 := by
  have a := h.ink.pulseM.light h.world (.one h.probe) (u := (t, u))
    ⟨h.board.span ht, h.W.symm ▸ m, trivial⟩
  funext i
  change ((scale • r.toTape.pulse w) i) (w.here (t, u)) = _
  by_cases k : i = 2 <;> simp [Tape.pulse, asymptoticUnitVec, k, a]
  rfl

theorem ring (x M t) : ((r.studio e g w).play s f).ring x M t = r.ring g x M t := by
  simp only [Studio.play, h.start]
  rfl

variable [Separated p]

theorem offers (j : r.Writes g c) :
    Offers e g (r.velocity s' f') s f ((r.studio e g w).play s f) c := by
  have k := Studio.plays _ _ _ h.readyOnBoard
  exact {
    plays := k
    stop := rfl
    probe := h.shines.X
    lanes := rfl
    k := rfl
    rise := rfl
    price := j.price
    seed _ l _ ht := h.velocity.path l (h.board.span ht)
    pulse u m t ht := by
      rw [h.spark u m ht, j.spark u m t ht, h.ell, smul_smul]
    stress M S _ m := by
      apply j.stress
      intro x l t ht
      obtain ⟨N, v, d⟩ := m x l
      rw [← h.ring, ← k.ring_congr x (show EqOn N _ (uIcc w.start g.stop)
        from h.interval.symm ▸ v)]
      exact (d ht).symm
  }

end Replay

/-! ## Wave response -/

/-- Replay theorem: the written call has the required leading
solution on every cast, with the required matches to the original
data as in `PressureFeedback.Relay.Answers`. -/
public theorem answers [Separated p]
    (ship : e.Ready g)
    (depot : Depot e g s' f') (shines : r.Shines e g s' f') (script : r.Print g s' f')
    (fits : r.Fits e g s' f' b) (j : r.Writes g c) :
    Answers e g b s' f' (r.velocity s' f') c := by
  intro w s f cast
  have h : Replay r e g b s' f' s f := ⟨cast, ship, depot, shines, script, fits⟩
  exact ⟨_, h.offers j⟩

end

end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
