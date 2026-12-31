module

public import OAI.NumberTheory.Langlands.Credit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TyrolExcursion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.DisplayProof
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Return

/-!
# A shuttle for badge comparisons on steady islands
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}

variable {μ : Mist l y t} {z : Island l y} {c : Cabin}
variable {Y : Bay M Q z} {β : Budget Q}

open Wedge Peak
namespace Bay


abbrev tab (Y : Bay M Q z) (μ : Mist l y t) (β : Budget Q)
    (c : Cabin) (d : Deck U) (r : (steady z c I).Forms t) (α) :=
  snapBadge ((M.stop f z U c r).v α) ((M.stop f z U c r).gen α) β.z
    (Y.credit μ c d r α β.s)

abbrev Below (Y : Bay M Q z) (μ : Mist l y t) (β : Budget Q)
    (c : Cabin) (d : Deck U) (r : (steady z c I).Forms t) (α α') :=
  Badge.Below β.k (Y.tab μ β c d r α) (Y.tab μ β c d r α')

abbrev tabAt (Y : Bay M Q z) (β : Budget Q)
    (c : Cabin) (d : Deck U) (r : (steady z c I).Forms t) (H : I → ℝ) (α) :=
  snapBadge ((M.stop f z U c r).v α) ((M.stop f z U c r).gen α) β.z
    ((Y.stall U c r H d α).wage β.s)

abbrev BelowAt (Y : Bay M Q z) (β : Budget Q)
    (c : Cabin) (d : Deck U) (r : (steady z c I).Forms t) (H : I → ℝ) (α α') :=
  Badge.Below β.k (Y.tabAt β c d r H α) (Y.tabAt β c d r H α')

structure Royal (Y : Bay M Q z) (μ : Mist l y t) (T : Rail M f) (β : Budget Q) : Prop where
  good : β.Good
  safe : Y.Safe μ T β.n
  trip : Expedition T β.n

namespace Royal
variable (h : Y.Royal μ T β) {d d' : Deck U} {r r' : (steady z c I).Forms t}
include h

lemma capped (p : (steady z c I).Port t f d r) (α) :
    (Y.tab μ β c d r α).Capped β.k :=
  h.good.wage (h.safe.certified p α)

lemma capped_at {H} (p : (steady z c I).TallPort μ f d r H) (α) :
    (Y.tabAt β c d r H α).Capped β.k :=
  h.good.wage (h.safe.cert p α)

variable [OfficeLaw] [BookLaw]

lemma shown [StripeLaw] [RoofLaw] [MarkerLaw] (p : (steady z c I).Port t f d r) :
    ∃ (A : Ac.{0}) (v : (steady z c I).Reads → Sight A),
      Angles z c v ∧ Exhibit β.k v (Y.tab μ β c d r) := by
  let : Nonempty (steady z c I).Reads := ⟨.ep false (fun _ _ => 1)⟩
  have u := h.safe.level_tall p
  exact ⟨_,_,h.safe.angles u,(h.safe.honest u).exhibit h.good⟩

variable [Price.InitialAPI] [SealLaw]

lemma replay {ρ : V.Reindex U} {d' : Deck V}
    {H} (p : (steady z c I).TallPort μ f d r H)
    (q : (steady z c J).TallPort μ f d' ((steady z c I).form r ρ) (H ∘ ρ))
    (sync : d.Sync ρ d')
    {α α' δ δ'} (r₁ : Policy.Replay ρ α δ) (r₂ : Policy.Replay ρ α' δ') :
    Y.BelowAt β c d' ((steady z c I).form r ρ) (H ∘ ρ) δ δ' → Y.Below μ β c d r α α' := by
  let X := Y.tab μ β c d r
  let Z := Y.tabAt β c d' ((steady z c I).form r ρ) (H ∘ ρ)
  have rep := h.safe.replay p q sync
  intro k a s
  obtain ⟨b,w⟩ := rep.passes a
  have eq : ∀ α δ, Policy.Replay ρ α δ → (Z δ).value b s = (X α).value a s := by
    intro α δ rel
    rw [Badge.value_sends (X := X α) (Y := Z δ) (h.capped_at q _) (w _ _ rel)
      (shows (rep.passport _ _ rel) (h.trip.rail.bench p.toPort) (h.trip.rail.bench q.toPort) h.good.spot)
      (h.safe.replay_credit h.good.eligible p q sync rel),one_smul]
  have m : Wedge.Coarser β.k ((Z δ).value b s) ((Z δ').value b s) := k b s
  rw [eq _ _ r₁,eq _ _ r₂] at m
  exact m

variable {d : Deck (U.bindConst V)} {di : I → Deck V}
    {r : (steady z c (Σ _ : I,J)).Forms t}


lemma scan [BUP.Law] (p : (steady z c _).Choir t f d di r) {α α'}
    {H} (l : (steady z c _).TallPort μ f d r H)
    (k : ∀ᶠ i in U.f,
      (steady z c J).TallPort μ f (di i) ((steady z c _).form r (rowIn J i)) (H ∘ rowIn J i))
    (ae : ∀ᶠ i in U.f, Y.Below μ β c (di i) ((steady z c _).form r (rowIn J i))
      (Policy.pre (rowIn J i) α) (Policy.pre (rowIn J i) α')) :
    Y.BelowAt β c d r H α α' := by
  let := p.ci
  let x := steady z c (Σ _ : I,J)
  let X := Y.tabAt β c d r H
  let Z := fun (α : x.Reads) i =>
    Y.tab μ β c (di i) (x.form r (rowIn J i)) (α.pre (rowIn J i))
  have ok := h.trip.rail.scan p
  suffices pay : Badge.PaysSomewhere U X Z 1 from pay.below one_pos ae
  refine Badge.pays (k := β.k) (fun α => p.rows.mono fun _ v => h.capped v _) ok.scans ?_
  intro α
  let w : ∀ i, (M.booths f V x r α i).C.Obj → ℂ := fun i => (Z α i).pay
  have cash : Funded U _ w :=
    Funded.wage h.good.eligible p.ci β.n (p.rows.mono fun _ v => ⟨_,h.safe.certified v _,rfl⟩)
  exact ⟨Funded.fits cash.crew (h.trip.rail.bench p.port) h.good.spot (ok.passport α),
    (cash.collect (T.scan U V x r α) 1).trans (h.safe.sample_credit h.good.eligible p l k α)⟩

end Royal
end Bay
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
