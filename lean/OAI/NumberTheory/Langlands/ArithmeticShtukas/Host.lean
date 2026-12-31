module

public import OAI.NumberTheory.Langlands.Cabin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Balmy

/-! A host for a D scene, bundling annulus year data and core frame. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}

abbrev Host (l : S.Scope p) (y : ℕ → S.QuakeShape) := Vesper l y × Cabin


namespace Vesper

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I} {f : Face} {v : I → Vesper l y}
variable {z : Ends v} {w : I → Venue l y} {t : Terrain l y}

lemma Welcomes.reindex (h : Welcomes U f v z w t)
    {I' : Type} {V : UFrame I'} (e : V.Reindex U) :
    Welcomes V f (v ∘ e) (fun i => z (e i)) (w ∘ e) t where
  stays := e.tendsto.eventually h.stays
  climate := {
    toLegal := h.climate.toLegal
    side c hc := e.tendsto.eventually (h.climate.side c hc)
    colors c hc := (h.climate.colors c hc).comp e.tendsto
    venue := fun s hs i d => e.tendsto.eventually (h.climate.venue s hs i d)
  }

lemma Welcomes.mono (h : Welcomes U f v z w t) {g} (e : g ⊆ f) :
    Welcomes U g v z w t where
  stays := Eventually.mono h.stays (fun _ hi s hs => hi s (by exact Finset.image_subset_image e hs))
  climate := h.climate.mono e

lemma Delight.mono {fits : Terrain l y → Prop} {P : Reach v} (h : Delight U f v fits P)
    {fits' : Terrain l y → Prop} (le : fits ≤ fits') {g} (e : g ⊆ f) :
    Delight U g v fits' P where
  tunes s hs := h.tunes s (by exact Finset.image_subset_image e hs)
  trap r z hz := by
    obtain ⟨w,t,a,b,c⟩ := h.trap r z hz
    exact ⟨w,t,a.mono e,le _ b,c⟩

end Vesper

namespace Host
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

abbrev Ends (x : Host l y) := x.1.a.Ends x.2.J

variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)

abbrev env := Prod.fst ∘ x
abbrev core := Prod.snd ∘ x
abbrev Ix := Cabin.Ix (core x)
abbrev era := Cabin.era U (core x)
abbrev fst := Cabin.fst U (core x)
abbrev flat := env x ∘ Sigma.fst (β:=fun i => (core x i).J)

abbrev Posts := Vesper.Ends (flat x)
abbrev Venues := Ix x → Venue l y
abbrev floors := Vesper.floors (flat x)
abbrev Welcomes := Vesper.Welcomes (era U x) f (flat x)
abbrev Balmy := Vesper.Balmy U f (env x)

end Host
end OAI.NumberTheory.Langlands.ArithmeticShtukas
