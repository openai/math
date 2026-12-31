module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Halftone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Tiled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Daily

/-! Daily via negative exposure and coasting. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply Cuisine Emission

open _root_.Filter Stereo Tide UV Origin Anchor
open scoped _root_.Topology

-- Projection aliases.
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {z : Origin l a}
variable {K : Career s U (fun _ => o.sys)} {G : Face} {σ : Bay G} {t : Buoy I B.N.op}
variable {T : I → Terrain l (fun _ => a)} {x : ℕ}

theorem circulation [Coast] {p : K.years.Buttons} {k : ℕ → ℕ} {d : Deck U}
    (a : Primed U p k G K.m) (r : Pose l → Radian K.years)
    (cents : ∀ f, z.Valid f → (r f).cents = z.rent f)
    (ready : ∀ f, z.Valid f → ReadyPose (r f) U K.m σ)
    (pre : ∀ (t : Buoy I B.N.op), t.Valid (quay K G) → σ.Wide t.fare →
      ∀ f, z.Valid f → Negative z K G t T x (r f) d f)
    (press : ∀ (t : Buoy I B.N.op), t.Valid (quay K G) → σ.Wide t.fare →
      ∃ W film, Halftone z K G t T x (W := W) film d) :
    z.Daily K T x σ (fun f => (r f).recipe U K.m) := by
  constructor
  · intro f hf
    exact ⟨(ready f hf).lamp, fun t v w => by
      obtain ⟨_,_,h⟩ := press t v w
      exact h.inked v w hf (pre t v w f hf) (ready f hf)⟩
  · refine tiled a (fun f hf => (ready f hf).lamp.live) ?_ ?_
    · intro f hf
      rw [← cents f hf]
      exact (ready f hf).paid
    · intro t v w
      obtain ⟨_,_,h⟩ := press t v w
      exact h.tiles v w r (pre t v w) ready

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
