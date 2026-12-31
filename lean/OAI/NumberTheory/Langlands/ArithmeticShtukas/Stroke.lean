module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Swell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Tow
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Calendar and pulse

Pilot (`Amber`) supply. The `regatta` built around typhoon years.
Its slow years can operate both on the old and a newer (swift) deck;
swelled months sample the swift officers at a node of the original drum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission Supply PIT
open Tempest VHS Caravel
open _root_.CategoryTheory Filter _root_.Topology
open scoped Ac

/-- Aglet eligibility at a year-record, given eligible role supplies. -/
structure Amber {I : Type} (U : UFrame I) {σ : Theme I} (m : σ.Records) (F : Face)
    (r : Set ℕ) (a : Aglet I) : Prop where
  usage : Usage U m.kit F (fun _ => r) a.w
  width : HasWidth U F a.w a.width

namespace Amber

variable {I J : Type} {σ : Theme I} {τ : Theme J} {m : σ.Records} {U : UFrame I}
    {F : Face} {r : Set ℕ} {a : Aglet I}

theorem enlarge {n : σ.Records} (h : Amber U m F r a)
    (e : ∀ᶠ i in U.f, m.kit i ≤ n.kit i) : Amber U n F r a :=
  ⟨h.usage.enlarge e (fun _ => id) (.of_forall fun _ _ => id), h.width⟩

theorem read {V : UFrame J} (h : Amber U m F r a) {π : J → I} (p : Tendsto π V.f U.f)
    (n : τ.Records) (e : (fun j => m.kit (π j)) = n.kit) :
    Amber V n F r ⟨a.w ∘ π, a.width⟩ where
  width := ⟨h.width.supports, p.eventually h.width.current,
    p.eventually h.width.le, h.width.tendsto.comp p⟩
  usage := by
    have clean (g) (hg : Buffered U g a.w) : Buffered V g (a.w ∘ π) := by
      obtain ⟨f, hf, hh⟩ := hg
      exact ⟨f, hf, p.eventually hh⟩
    rw [← e]
    exact {
      valid := p.eventually h.usage.valid
      fits := p.eventually h.usage.fits
      regular := p.eventually h.usage.regular
      roles := p.eventually h.usage.roles
      spare := ⟨clean _ h.usage.spare.batchSpare, clean _ h.usage.spare.roleSpare⟩ }

/-- There are matches at any supported width of either sign,
not necessarily positive. -/
theorem obtain_width {d : Deck U} (v : m.decks d F) (s : r.Nonempty)
    (w : Qty) (hw : F.supports w) :
    ∃ a, Amber U m F r a ∧ a.width = w := by
  have rr : HasRole U (fun _ => r) := by
    obtain ⟨n, hn⟩ := s; exact ⟨n,.of_forall fun _ => hn⟩
  obtain ⟨Y, hu, hs⟩ := v.leading.refill rr (.empty)
    (.of_forall fun _ => Finset.empty_subset _) (.const v.growing hw)
  exact ⟨⟨Y, w⟩, ⟨hu,(Approaches.const hw).congr
    (hs.mono fun _ h => h.2.2.symm)⟩, rfl⟩

theorem lift {n : σ.Records} {d e : Deck U} (h : Amber U m F r a)
    (s : d ⊆ e) (v : m.decks d F) (w : n.decks e F) :
    Amber U n F r a :=
  h.enlarge (v.kit_le w s)

end Amber

namespace Drum

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes}
    {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs}

variable (d : Drum c) {I : Type} {U : UFrame I}

/-- Typhoon journey: any freshness frame. -/
abbrev regatta (i : Node d.G U) (t : Typhoon (d.quay i)) {N : Type} (n : UFrame N) :
    Regatta := ⟨I, U,_,(d.quay i).months, N, n, t.width⟩

theorem brisk (i : Node d.G U) (t : Typhoon (d.quay i)) {N : Type} (n : UFrame N) :
    (d.regatta i t n).Brisk :=
  tendsto_nhdsWithin_iff.mpr ⟨t.width_zero, .of_forall fun m => (t.width m).property⟩

abbrev plan (_d : Drum c) (r : Regatta) := c.d.plan W.shop r
abbrev helm (_d : Drum c) (r : Regatta) := c.d.helm W.shop r
abbrev chart (r : Regatta) (i : Node d.G r.y) : Chart (d.plan r) :=
  ⟨i.data, d.course⟩

/-- Authorization of any matching flag. -/
def Flies (r : Regatta) (i : Node d.G r.y) (a : (d.plan r).Flag) : Prop :=
  a.skiff.width = d.ζ ∧ Amber r.y i.data d.face Costume.seedRoles ⟨a.skiff.w, a.skiff.width⟩

abbrev old (i : Node d.G U) : Node d.G (d.quay i).slow :=
  nodePlay i (U.leftPlayback _)

abbrev swift (i : Node d.G U) : Node d.G (d.quay i).slow :=
  nodePlay (nodePlay i (fetch.rightPlayback U)) (U.rightPlayback _)

theorem old_stem {i : Node d.G U} (hi : Stem d.b d.G i) :
    Stem d.b d.G (d.old i) := hi.play _

theorem swift_stem {i : Node d.G U} (hi : Stem d.b d.G i) :
    Stem d.b d.G (d.swift i) := (hi.play _).play _

theorem old_le_swift {i : Node d.G U} (hi : Stem d.b d.G i) :
    (d.old i).tempo ≤ (d.swift i).tempo := by
  have a : i.tempo.Valid := hi.in_time
  exact Tempo.left_le_right a (a.play (fetch.rightPlayback U))

abbrev deck (i : Node d.G U) : Deck U := {i.card d.b.union}

theorem swift_sync {i : Node d.G U} (hi : Stem d.b d.G i)
    (b : (d.quay i).Rows) :
    (d.swift i).tempo.Sync ((d.quay i).swell.piece b) i.tempo := by
  have a : i.tempo.Valid := hi.in_time
  exact ((a.play (fetch.rightPlayback U)).sample U b.1).comp (a.sample fetch b.2)

theorem swift_deck_sync {i : Node d.G U} (hi : Stem d.b d.G i)
    (b : (d.quay i).Rows) :
    (d.deck (d.swift i)).Sync ((d.quay i).swell.piece b) (d.deck i) :=
  Deck.sync_singleton ⟨d.swift_sync hi b, rfl, rfl⟩

/-- Witness of a loss in the old slot. -/
def Loss (i : Node d.G U) (f : ℂ →L[ℝ] ℝ) (q : Sirocco) (P : d.K)
    (t : Typhoon (d.quay i)) {N : Type} (n : UFrame N) : Prop :=
  let r := d.regatta i t n
  ∃ a, d.Flies r i a ∧
    ∃ l : (d.chart r i).Live a, Tow (cox l) ∧
      ¬ Shelter (d.helm r) l (d.fee f t.outer.w (d.old i)) q P

/-- The pledge: given a series of bad findings at a fixed budget,
generate an actual loss at the old slot. **Not** claimed here;
the drummer's instruments allow the user to supply this for a
suitable campaign. -/
def Pledge (i : Node d.G U) (A : (d.quay i).Test) : Prop :=
  ∀ (f : ℂ →L[ℝ] ℝ), d.Par f →
    ∀ (q : Budget) (v : q.Valid) P (t : Typhoon (d.quay i)),
      t.Adverse (d.income f i) A (squall v) P → ∀ {N : Type} (n : UFrame N),
        d.Loss i f (squall v) P t n

end Drum
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}] [VelocityKit.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
    {hs : h.size < g.d.N} {c : Cumulus W S h hs}

namespace Capsule

variable (ok : c.Capsule) (r : Regatta)
include ok

theorem rank_home (X) :
    (c.d.plan W.shop r).home.rank X = c.σ.mass X := by
  rw [ok.mass]
  exact (ok.register.key _ .north).shiny.rank X

theorem rank_east (X) :
    (c.d.plan W.shop r).east.rank X = c.σ.mass X := by
  rw [ok.mass]
  exact (ok.register.key _ (.polar _)).shiny.rank X

/-- Any bounded passenger yields Cargo (bounded at home, east and vertically). -/
abbrev cargo (X : r.Y → W.bg.N.op)
    (bound : ∃ b, ∀ᶠ i in r.y.f, (c.d.plan W.shop r).home.rank (X i) ≤ b) :
    (c.d.plan W.shop r).Cargo :=
  ⟨X, bound,
    bound.imp fun _ hb => hb.mono fun _ h => by
      rw [Diagonal.Stage.rank_root, ← ok.rank_home r]
      exact h,
    bound.imp fun _ hb => hb.mono fun _ h => by
      rw [ok.rank_east, ← ok.rank_home r]
      exact h⟩

end Capsule
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
