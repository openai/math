module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Meet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Concert
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Stocks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Warehouse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fares

/-!
# Common lobby, also firing at others
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Hall

variable [VelocityKit.{0}] {T : WireSys W.bg.N} (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)

abbrev Hired (μ : (W.parquet S s).Spec T)
    (L : I → Lobby g.setup W.bg T x.shape W.f.tuner) :=
  ∃ D, ∀ᶠ i in U.f, (W.pit S).Serves (W.box S) (gear := W.gears)
    D (g.stageMaple s) x.shape (disc x i) μ (L i)

omit [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}] in
private lemma gather {A : Type*} {P : I → A → Prop} (h : ∀ᶠ i in U.f, ∃ a, P i a) :
    ∃ a : I → A, ∀ᶠ i in U.f, P i (a i) := by
  obtain ⟨_,a,_⟩ := h.exists
  let : Nonempty A := ⟨a⟩
  exact U.eventually_exists.mp h

private lemma hired_many [W.ConcertLaw] (hS : g.S₀ ⊆ S)
    (h : ∀ᶠ i in U.f, (g.stageMaple s).Still x.shape (disc x i)) :
    ∃ L, Hired W U x (.id (W.parquet S s)) L ∧
      ∀ {T : WireSys W.bg.N} [T.Complete] [T.Independent] (μ : (W.parquet S s).Spec T),
        ∃ L', Hired W U x μ L' ∧ ∀ᶠ i in U.f, (L i).Fires μ (L' i) := by
  let : Nonempty s.Packet := ⟨s.tail⟩
  obtain ⟨D,hD⟩ := W.showYear S hS s.Packet
  obtain ⟨L,hL⟩ := gather U (h.mono fun _ hi => hD (g.stageMaple_ok s) hi)
  refine ⟨L,⟨D,hL.mono fun _ hi => hi.1⟩,?_⟩
  intro T _ _ μ
  obtain ⟨L',h'⟩ := gather U (hL.mono fun _ hi => hi.2 μ)
  exact ⟨L',⟨D,h'.mono fun _ hi => hi.2⟩,h'.mono fun _ hi => hi.1⟩

lemma hires [HaveKinematics] [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K]
    [W.ConcertLaw] [HasDonors g W.T.K] (hS : g.S₀ ⊆ S) (hx : g.Variegated s U x) :
    ∃ L, Hired W U x (.id (W.parquet S s)) L ∧
      ∀ {T : WireSys W.bg.N} [T.Complete] [T.Independent] (μ : (W.parquet S s).Spec T),
        ∃ L', Hired W U x μ L' ∧ ∀ᶠ i in U.f, (L i).Fires μ (L' i) := by
  obtain ⟨N,hN⟩ := Grove.exists_room hx
  have h := hN.eligible (K := W.T.K) hx S 1
  obtain ⟨w,hw⟩ := h.ok.exists_lift (roundTrip W)
  exact hired_many W U x hS (disc_still h (fun a => h.ok.prime (hS a)) hw)

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
