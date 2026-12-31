module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Success
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Recognized.License
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Mend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Supports
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Exam

/-!
# Trial covers rank desks

Era-wide assertion: for almost every design, all positive words.
Single-slot means here every nonempty word (whether used in an
assembled stock or not). Through direct lags, at the given palette,
for every eligible excursion, including at a supporting road for
almost all designs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun Provenance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}
  {W : Hanger g}

variable {S : Finset Nat.Primes} {x : Parlor g}
    {d : Deck mainU} {m : ((W.G S (loose g)).script.theme MainIdx).Records}

lemma baseCalendar (r : rankRoll (W.G S (loose g)) x d m) :
    BaseCalendar d where
  valid := r.1.valid
  nonempty := r.1.nonempty
  main a ha := (r.1.all a ha).2

variable [RankQuotients.{0}]

/-- Success for all pools on the approved rank deck. -/
lemma rank (w : Recognized W.toPallas) (hS : g.S₀ ⊆ S)
    (r : rankRoll (W.G S (loose g)) x d m) :
    ∀ᶠ i in mainU.f, Success W.toPallas S hS (W.τ (loose g)) x.toRamp m.plan (design d i) :=
  success_deck w hS r.1.toUnder r.2.toOK


/-- Even on any pool including new badges, with once-and-for-all mending.
`mend_agree` at the original inventory. -/
lemma rank_extra (w : Recognized W.toPallas) (hS : g.S₀ ⊆ S)
    (r : rankRoll (W.G S (loose g)) x d m) (hx : Allowed x) :
    ∀ᶠ t in Draft.frame.f, ∀ A, Spaced x.shape A →
      Success W.toPallas S hS (W.τ (loose g)) x.toRamp
        (mend ((W.G S (loose g)).gPatch x.toRamp).agenda d m.plan)
        (bench t A) :=
  extra w hS hx.toVariegated (baseCalendar r) r.2.toOK

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
open LatticeModifications Supply AssayRun Provenance Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F} {x : Parlor g}

/-- Nonempty words at rank are single-slot. -/
lemma single (h : Allowed x) {A : Badges} (hne : A.Nonempty) (s : A.face ⊆ x.shape) :
    A.slots.card = 1 := by
  obtain ⟨n,hn⟩ := h.unary
  have ne : A.slots.Nonempty := Finset.image_nonempty.mpr hne
  have k : A.slots ⊆ x.shape.slots := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image_of_mem _ (s (Finset.mem_image_of_mem _ ha))
  exact le_antisymm ((Finset.card_le_card k).trans (by rw [hn, Finset.card_singleton]))
    (Finset.card_pos.mpr ne)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {S : Finset Nat.Primes} {r : Road g K (loose g)}

/-- At any supporting road the eligible direct probes are available. -/
lemma supporting (h : Supports S r x) :
    ∀ᶠ t in Draft.frame.f, (r.excursion _).Eligible S (mainMid.inn (t,0)) x.toRamp := by
  have e := h.eligible.cascade mainMid.cascade
  change (∀ᶠ t in Draft.frame.f, ∀ᶠ _ in UFrame.omega.f,
    (r.excursion _).Eligible S (mainMid.inn (t,0)) x.toRamp) at e
  simpa only [eventually_const] using e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
