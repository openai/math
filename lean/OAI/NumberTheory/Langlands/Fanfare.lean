module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Chime
public import OAI.NumberTheory.Langlands.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Dies
public import OAI.NumberTheory.Langlands.Tongs
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
import OAI.NumberTheory.Langlands.Estate
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Direct

/-!
# Powering bare axes

In both kinds of story the bare axis is already bright in the legacy
edict. Renew it by mirroring mint issues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac in
lemma Costume.Ready.rank_mint {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    {x : Costume E S} (h : x.Ready) {a : S.Record} {A} {v} (m : x.mint a A v) :
    x.B.rank v.carrier = 1 := by
  obtain ⟨_, w, r, rfl⟩ := m
  exact (h.rank w.carrier).trans r.rank

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open _root_.Filter Nickel

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}

open Wall Custodian

variable {Flt : Fleet B.rates p} (c : t.DayRights s l y Flt) {a : Arena x t s U f D ι}

namespace Arena

include c in
lemma Ground.exactTwin (h : a.Ground) (k : a.Trail) (i) : (k.twins i).Exact where
  charter := c.mood.charter
  soundD := h.status.sound i
  soundA _ := (h.ok k.seen).sound _
  trayD := rfl
  trayA _ := h.status.tray_ep (h.ok k.seen) _

abbrev harpInput (a : Arena x t s U f D ι) : Input a.engine :=
  fun i _ => x.dButtons t s i (a.r i)

abbrev Trail.harpInput (k : a.Trail) : Input k.engine :=
  fun i _ => x.epButtons s a.hp i (k.n i)

/-- Flint sparks of a bare input, at a trail. -/
structure HarpSparks (a : Arena x t s U f D ι) : Prop where
  accepts H i {A : Tokens} {v : (a.engine.R i).Mover A} :
    A ⊆ (a.old.st.K i).tokens →
    x.dButtons t s i (a.r i) A v →
    (a.rd.guard a.v H).accepts i (Forge.toCar i v)
  mint (k : a.Trail) i n (A : Tokens) :
    A ⊆ (a.old.st.K i).tokens →
    ∀ v : (a.engine.R i).Mover A, a.harpInput i n A v →
      ∃ v' : ∀ j, (k.engine.R ⟨i,j⟩).Mover A,
        (∀ j, k.harpInput ⟨i,j⟩ n A (v' j)) ∧
        ((k.twins i).fleet.enamel (a.j.level i)).MoverMate v v'

include c in
lemma HarpSparks.strikes (h : a.HarpSparks) (g : a.Ground) (k : a.Trail) :
    k.Strikes a.harpInput k.harpInput := by
  intro i n A _ sub v _ mk
  obtain ⟨v', mk', mate⟩ := h.mint k i n A sub v mk
  exact ⟨v', fun j => ⟨(g.exactTwin c k i).readyA.rank_mint (mk' j), mk' j⟩, mate⟩

omit [VelocityKit] in
lemma HarpSparks.stock (h : a.HarpSparks) (ages : a.Ages) (w : Qty) (H E k) :
    (a.harp w).Stock a.old.st (a.rd.guard a.v H) E k := by
  have old := ages.year.stocks.axis_stock (dims S) ages.year.sound f w E k
  refine old.mono fun i hi d A chip => ?_
  obtain ⟨v, r, -, mk⟩ := hi d A chip
  exact ⟨v, r, h.accepts H i chip.legal mk, mk⟩

end Arena

namespace Story

variable [JacketKit] [AddCommGroup D] [Module ℚ D] {μ : Mist l y t}
variable {c}
variable [SundayKit] [Period.TillKit]

lemma harp_bright (h : Story μ c a) {w : Qty} (sun : f.Sunray w) :
    (a.harp w).Bright w.path a.old := by
  have ages := h.ground.ages c
  cases h with
  | bare =>
    have t := ages.year.sun w sun
    exact ⟨t.axis, t.license⟩
  | paid _ p _ y =>
    have t := (p.fits _ (p.earns y.toStatus y.high)).bright sun
    exact ⟨t.axis, t.license⟩

lemma harp_bright_trail (h : Story μ c a) {w : Qty} (sun : f.Sunray w)
    (k : a.Trail) :
    (forge (w.height (dims S)) w k.harpInput).Bright w.path k.edict := by
  have ages := h.ground.ages c
  cases h with
  | bare =>
    have t := (ages.trail k).sun w sun
    exact ⟨t.axis, t.license⟩
  | paid _ p _ y =>
    exact (p.epFits (p.visits y.toArea (Rise.Clear.toPageOK k.seen) y.high)).bright sun

theorem nickel (h : Story μ c a) (b : a.Sponsor) (flint : a.HarpSparks) :
    a.Nickel a.beta where
  accepts := flint.accepts
  stock w E k := flint.stock (h.ground.ages c) w a.H E k
  bright sun := b.bright (P := a.harpInput) h.ground (h.harp_bright sun)
    (fun k => ⟨_, flint.strikes c h.ground k, h.harp_bright_trail sun k⟩)

end Story

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
