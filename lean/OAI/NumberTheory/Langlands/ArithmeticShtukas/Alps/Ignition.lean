module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Latch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth
public import OAI.NumberTheory.Langlands.Closing

noncomputable section

/-!
# Universal clutch criterion

At scale one, even a temporary abacus stamp can be viewed as
an honest context. Thus nav lifts a packet arrow (program Go),
stroke is a growth arrow, and both are guarded. Uses any admitted
passage; no law on the reader needed.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications DG PIT

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {B : Playbill M D ι}

private theorem edge (s : B.Setup) (b : B.edict.Basic)
    {x y : B.seeds.Obj} (e : B.seeds.edge x y) :
    (∀ᶠ i in B.edict.st.U.f, (B.grove.sheet x).tag.year i ≤ (B.grove.sheet y).tag.year i) ∧
    B.edict.head.relax (B.grove.sheet x).tag.yaw (B.grove.sheet y).tag.yaw ∧
    B.edict.guard.OK B.edict.st.U (B.grove.mx _ e) := by
  cases e with
  | horizontal e d =>
    rw [← s.station, ← s.guard]
    refine ⟨e.legal.width, ?_, e.legal.accepts.mono fun _ h _ _ _ => h⟩
    change B.edict.head.eff (d - d)
    rw [sub_self]; exact b.heading.zero
  | vertical x d =>
    exact ⟨Filter.Eventually.of_forall (fun _ => le_rfl), d.down,
      b.guard.mono fun _ h _ _ _ => (h.1.id _).ofEq rfl⟩

/-- Any admitted passage, even restricted by the guard, yields
a clutch. -/
theorem clutch_of_admits (s : B.Setup) (b : B.edict.Basic) {p : Passage M D}
    (v : p.Admits B.edict) {allow : Cart.Allow M D}
    (ok : ∀ x y f, p.pass false x y f → B.edict.guard.OK B.edict.st.U f → allow x y f) :
    Cart.Clutch B allow := by
  have g : B.edict.guard.Good B.edict.st.U := b.guard.mono fun _ k => k.1
  intro σ _ k G u a t r
  have h := r.loaded s
  refine ⟨fun x z hz => ⟨h.marked x z,hz⟩, ?_, ?_⟩
  · intro x z w f hz hw
    have go := h.runs.go f
    let c : Context M D := ⟨a.stamp, B.grove.sheet (u.obj x)⟩
    have good : c.OK B.edict.st :=
      ⟨⟨r.scaled.allowed,r.scaled.mark,r.scaled.spare,r.scaled.tends⟩,
       (s.context _).parcel,r.seed x⟩
    have uses (z) : c.Use B.edict.st (a.ruler.sheet z).box.use :=
      ⟨(s.use (u.obj x) ⟨_,h.ok z⟩).1,r.packet z⟩
    apply ok
    · exact v.go c good (uses z) (uses w) (h.ok z) (h.ok w) hz hw go
    · exact (Loom.legal g go).2.wl g _
  · intro x y e z hx hy
    obtain ⟨width,yaw,guard⟩ := edge s b (u.map e)
    have stroke : B.edict.guard.OK B.edict.st.U (a.stroke B (u.map e) z) :=
      (guard.wl g _).wr g _
    refine ok _ _ _ (v.growth _ _ _ (h.lit hx) (h.lit hy) ?_ ?_ stroke) stroke
    · rw [a.plate_tag,a.plate_tag]
      exact width.mono fun _ l => add_le_add_left l _
    · rw [a.plate_tag,a.plate_tag]
      let r := (a.ruler.sheet z).tag.yaw
      change B.edict.head.eff (_ + r - (_ + r))
      rw [add_sub_add_right_eq_sub]; exact yaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

/-!
# Activation of clutch latches
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT Teller Wall
open scoped Ac

-- Platform/bill defeqs
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} [QLinear B.N] {g : Foundry B S}
variable {s : g.Shop} {Flt : Fleet B.rates p}
variable {c : t.DayRights s l y Flt} {μ : Mist l y t}
variable {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face}
variable {d : Deck U} {r : x.Forms t}


section Manor

omit [JacketKit]

variable [OpenWater] [HarborCore]
variable {D ι : Type} [AddCommGroup D] {a : Arena x t s U f D ι}

private theorem engage (ag : a.Manor) (ρ : x.Reads) :
    Cart.Clutch (a.platform ρ).full (a.vase.allow a.rd a.v) :=
  let β := a.vase.beta a.rd a.v
  let h := ag.roof β
  clutch_of_admits (B := (a.platform ρ).full) (ag.setup β (a.watch ρ)) (ag.basic β)
    h.valid.toAdmits (fun _ _ _ pass guard => ⟨pass,h.guard _ guard⟩)

private theorem trail (ag : a.Manor) (k : a.Trail) (s : k.platform.full.Setup) :
    Cart.Clutch k.platform.full ((k.office.lease k.edict.st).pass false) :=
  clutch_of_admits s (ag.ep k).basic (ag.writesEP k).laws.valid.toAdmits
    (fun _ _ _ pass _ => pass)

end Manor

variable [DayLaw]

private theorem bare (h : x.Stay t f d r) {H} (k : (h.bare c H).Trail) :
    k.platform.full.Polished f.cone (f.light (dims S)) :=
  (Rise.PageOK.age c h.span h.toArea k.seen).polished

variable [DepositLaw] [Custodian.Period.TillKit]

variable {z : Island l y} {Z : Finset ℕ} {α : Type} {L : Legend l y Z α}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f} {M : Maze t c.mood z L Q}

private theorem paid (pays : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r) (e : (pays.paid k h).Trail) :
    e.platform.full.Polished Q.footing.cone (f.light (dims S)) := by
  have seen : k.x.Clear μ f k.deck r k.H e.e e.n := e.seen
  exact (pays.endcap_valid
    (pays.visits h.toArea seen.toPageOK h.high)).on_.polished

private theorem ep_setup {D ι : Type} [AddCommGroup D] [Module ℚ D]
    {a : Arena x t s U f D ι} (run : Tale μ c a) : ∀ k : a.Trail, k.platform.full.Setup := by
  cases run with
  | thin h => exact fun k => (bare h k).toSetup
  | wide M pays k h => exact fun e => (bare h.stay e).toSetup
  | paid M pays k h => exact fun e => (paid (c := c) pays k h e).toSetup

public theorem ignition [OpenWater] [HarborCore]
    (manor : ∀ {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face} {D ι : Type}
      [AddCommGroup D] [Module ℚ D] {a : Arena x t s U f D ι}, Story μ c a → a.Manor) :
    Latch c μ where
  clutch run := engage (manor run.story)
  clutch_ep run k := trail (manor run.story) k (ep_setup run k)
  polished_ep := bare
  paid_ep := paid (c := c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
