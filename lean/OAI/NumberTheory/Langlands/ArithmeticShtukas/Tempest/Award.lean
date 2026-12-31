module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Pulse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Temper

/-!
# Fitting an engine

Once the arrangement is brisk, this is the wire-level challenge:
old supported horizontal arrows become east arrows, issued via
the angled polar intern. Replayed ray flashes resolve across replay by
graph cuts. The blade has the required flint of horizontally
fixed matrices. These challenge axioms suffice for an Engine.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter LatticeModifications Diagonal
open Caravel

namespace Harbor

variable {B : Backdrop} {P Q : WireSys B.N}
    {Ω : Store.{0}} {D : ChartBook Ω} {M : PackOn D B.N.op}
    {σ : SpoolData B.N.op}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
    [Reamp.{0}] [QLinear B.N.op]
    (d : Harbor M P.op Q.op σ) (z : g.Shop) (r : Regatta)


variable [TicketKit] [RankQuotients.{0}]

theorem blade_aurora (hr : d.Register z) (hb : r.Brisk)
    (m : (d.plan z r).Records) (j : (d.plan z r).Battery)
    (laws : ∀ u, (∃ depth, (j u).Laws depth) ∧ (j u).Horizontal d.sky.floor)
    (w : j.Lights) (fresh : Plan.Battery.Fresh d.sky.floor w) :
    ((d.helm z r).bladeScope m).Aurora (Plan.Battery.radiant w)
      (fun _ => Confluence.berth d.s d.seed) := by
  let y := yachtOf d.h
  let := y.sound
  let := y.t.qLinear_expansion
  let := y.tight.sound_contract
  have h := hr.fair .north .vert (armed hr.ready hb).blade
  choose a ha using fun i => (laws i).1
  refine Eventually.mono h ?_
  intro i hi p
  constructor
  · exact Diagonal.Stage.temper (hw := y.tight.prepared_contract)
      y.t.expand_bijective.surjective _ d.sky.floor w
      (.of_forall fun k => ⟨ha _, (laws _).2⟩)
      (fun _ _ _ => hi.rel p (d.low_pulse _ _ hr.ready _))
      (fun _ _ => fresh i _ _)
  · have room := ((other (d := d) .vert).lots hr.lots).room
    have space : d.vert.a.B.S.Bank d.vert.seedᶜ :=
      room.mono (compl_le_compl le_sup_left)
    intro X Y X' Y' x y f hf
    obtain ⟨p,g,_,hg,-,issued⟩ := (hi.printed.ticket (m i) m.late p).free _
      (.of_forall fun _ => space) x y f (aid _) hf (Stored.supports_aid ..)
    exact ⟨p,g,hg,fun k => ⟨(issued k).1,(issued k).2.1⟩⟩

theorem engine (hr : d.Register z) (hb : r.Brisk) :
    (d.helm z r).Engine d.sky.exp d.H.stored d.sky.floor where
  chains := helm_chains hr hb
  clear :=
    letI := d.north_sound
    .of_forall fun _ => Diagonal.Stage.clear d.H
  blade := d.blade_aurora _ _ hr hb
  replay m := by
    have h := hr.fair .vert .vert (armed hr.ready hb).replay
    unfold Cruise.Fair at h
    filter_upwards [h, d.brisk_wrap r] with i hi hw
    intro p X Y f g e
    exact hi.rel p (d.again_pulse _ _ _ hw.1 hw.2 _ _ e)
  intern m := by
    have h := hr.fair (.polar _) .vert (armed hr.ready hb).intern
    refine Eventually.mono h ?_
    intro i hi p X Y k hk
    obtain ⟨f,hf,pulse⟩ := d.sleet_pulse (d.tide r).tail ((d.tide r).blade.over i)
      (d.lateW r) (·.2) hr.ready k d.seed hk
    exact ⟨f,hf,hi.rel p pulse⟩

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Cumulus reading certificate
-/




namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}


abbrev Roster.star {p : Spark g} {A : Supply.Face} (hp : p.Short) (h : p.face ⊆ A) :
    Roster g :=
  ⟨A,p.colors,(p.star.face_nonempty _).mono h,hp.short⟩


variable [VelocityKit.{0}] [Reamp.{0}]

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)


variable {I J K' : Type} {E : UFrame I} {R : UFrame J} {T : UFrame K'}


theorem grows :
    c.drawer.Grows (fun w => w.val) :=
  fun _ _ _ h => ⟨_,c.d.s.D.slide_valid h⟩

omit [VelocityKit] [Reamp] in
theorem wrap {b : E.Branch R} {u w ζ} (hc : Vice.CanReplay c.U b u w ζ) :
    c.d.Wrap b u w ζ :=
  .of_forall fun i => ⟨hc.1 i,(b.back i).mono fun j hj => by rw [hc.2 j,hj]⟩

namespace Atmos

variable {c} (hc : c.Atmos)
include hc

theorem replay :
    c.replay.Live c.U := by
  intro I J E R b u w ζ hr
  have h := hc.sail .vert .vert (Harbor.okSpin hc.register.ready (c.wrap hr))
  exact ⟨h.ignited,fun hp hA => h.goes (.star hp hA)⟩

variable [TicketKit]

variable (e : Donor W.T.K) (he : e.p ∉ g.S₀) (ha : e.p ∉ S)


theorem step :
    Service.Reader.InStep (G := W.G S (h.next hs)) (W.widePort e he) c.drawer
      (c.reader e he ha) (px h hs) c.U := by
  intro I J E R B b u z w t ht ht' hle
  have rx := hc.receipt e he ha ht
  have rz := hc.receipt e he ha ht'
  exact Cruise.aligned rx.fare.fair rz.fare.fair
    (.of_forall fun i => (rz.row i).dims hc.register.ready (hle i) (rx.row i))

theorem live :
    (c.reader e he ha).Live (px h hs) (py h hs) c.U where
  lit ht := (hc.receipt e he ha ht).fare.ignited
  goes ht hp hA := (hc.receipt e he ha ht).fare.goes (.star hp hA)
  feeds := by
    intro I J I' J' E R E' R' B b u w b' τ ρ ht ht' hb
    have r := hc.receipt e he ha ht
    have r' := hc.receipt e he ha ht'
    exact Cruise.feeds hb (.of_forall fun i => (r.fine (τ i)).fine) r'.fare.fair
      (.of_forall fun i => Harbor.Broadcast.square hc.register.ready rfl rfl
        (r.row (τ i)) (r'.row i) (hb.traces i))

variable [RankQuotients.{0}]

theorem recorded :
    (c.reader e he ha).Recorded (px h hs) c.U c.replay := by
  intro I J E R a ζ hp u K T B b w ht
  have r := hc.receipt e he ha ht
  have r' := hc.receipt e he ha (ht.pre hp)
  have hw : c.d.Wrap a u (u ∘ a.base) ζ := c.wrap ⟨hp.tendsto,fun _ => rfl⟩
  have f := hc.sail .vert .vert (Harbor.okSpin hc.register.ready hw)
  exact Cruise.chains f.fair r.fare.fair r'.fare.fair
    (Harbor.Broadcast.spin_angle hc.register.ready hw r.live r'.live
      (.of_forall fun j => (b.back j).mono fun _ hk => congrArg ζ hk))

theorem capsule : c.Capsule where
  toAtmos := hc
  replay := hc.replay
  grows := c.grows
  live := hc.live
  recorded e he ha := hc.recorded e he ha
  step := hc.step
  engine r := by
    have t := Harbor.engine c.d W.shop r hc.register
    exact t

end Atmos

end Cumulus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
