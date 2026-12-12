module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.SynchronizationMaps

/-! Filter limit of synchronized classes. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard Availability Filter

variable [M : World] [Arith M] [SmallKit M]
variable {ι : Type*} (F : Filter ι) [F.NeBot]

def limTraffic {ρ : ★ ℝ} {I : Type*} {b : I → ValuedLattice ρ} (t : ι → SynchronizedClass b) :
    SynchronizedClass b where
  Sync x := ∀ᶠ i in F, (t i).Sync x
  nonneg := by obtain ⟨i,_⟩ := (eventually_true (f := F)).exists; exact (t i).nonneg
  small_ h := by obtain ⟨i,h⟩ := h.exists; exact h.small
  top s := .of_forall fun i => (t i).top s
  bot s := .of_forall fun i => (t i).bot s
  prod_ h k := h.mp (k.mono fun _ k h => h.prod k)
  push_ h s f := h.mono fun _ h => h.push f s
  pull_ h s f := h.mono fun _ h => h.pull f s

variable {S : Scale} {P : Protocol S} (L : ι → P.Link)

def limLink : P.Link where
  sample := limTraffic F fun i => (L i).sample
  center := limTraffic F fun i => (L i).center
  specialize h s := Eventually.mono h fun i h => (L i).specialize h s
  wind := F.bind fun i => (L i).wind
  proper := by
    constructor
    intro h
    have e : ∀ᶠ i in F, ∀ᶠ _ in (L i).wind, False :=
      eventually_bind.mp (by rw [h]; exact eventually_bot)
    obtain ⟨_,e⟩ := e.exists
    exact e.exists.choose_spec
  broadcast h := eventually_bind.mpr (Eventually.mono h fun i h => (L i).broadcast h)

lemma limLink_sample {A} (x : P.Sample A) :
    (limLink F L).sample.Sync x ↔ ∀ᶠ i in F, (L i).sample.Sync x :=
  Iff.rfl

lemma limLink_center {A} (y : P.Center A) :
    (limLink F L).center.Sync y ↔ ∀ᶠ i in F, (L i).center.Sync y :=
  Iff.rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
