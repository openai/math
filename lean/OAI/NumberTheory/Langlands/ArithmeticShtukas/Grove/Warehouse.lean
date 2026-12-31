module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Tree
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.TenderLocal

/-!
Auxiliary lemmas to implement the grove recipe by deterministically
choosing constant excursions and building missions yearwise.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Grove

open Tender

variable {B : Backdrop} {W : WireSys B.N} {t : Tree g B W}
  {s : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {N : ℕ}

variable [HasDonors g K]

lemma pick_wide (S σ) :
    (Road.pickN g K s S σ N).Wide S N :=
  (Road.exists_wide g K s S (Nat.cast_nonneg N) σ).choose_spec.1

lemma Room.eligible (h : Room g U x N) (hx : g.Variegated s U x) (S σ) :
    ((Road.pickN g K s S σ N).excursion I).Eligible S U x where
  ok := (pick_wide ..).ok
  nonempty := hx.nonempty
  all a ha := (pick_wide ..).color (hx.all a ha)
    (h.mono fun _ hi => Spacing.size_le.mp hi _ ha)

variable [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

lemma warehouse_local (U : UFrame I)
    (k : W.Junction (fun _ : I => o.sys))
    (T T' : I → Terrain l y) {w : Sigils}
    (hv : ∀ i, (T i).venue = (T' i).venue)
    (hc : ∀ i, ∀ a ∈ w.forget.face, (T i).colors a = (T' i).colors a)
    (hs : ∀ i, ∀ a ∈ w.forget.face, (T i).side a = (T' i).side a) :
    (Mission.mk I U T k).tender w = (Mission.mk I U T' k).tender w := by
  have e := funext fun i => Terrain.tender_local o (hv i) (hc i) (hs i)
  exact congrArg (Query.after U.f k.lift) e

end Grove
end OAI.NumberTheory.Langlands.ArithmeticShtukas
