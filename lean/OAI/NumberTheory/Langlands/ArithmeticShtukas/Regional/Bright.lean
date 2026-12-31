module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Condense

/-!
# Brightness in the far campaign

This simple observation applies to either kind of hovering campaign.
The far venue climate is at the mist. Hence any banner inside
the palette enjoys brightness as soon as one has a shining cradle at
the mist. The conclusion is stable through further angle/reindex.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Dawnfold Anchor Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F} {p : Nat.Primes}
variable {l : g.setup.Scope p} {I J : Type} {v : Hover l I} {f : Face}
variable {U : UFrame I} {V : UFrame J}

theorem bright
    (gl : v.Glides U f) {n : Cradle l v.shape}
    (shines : n.nest.Shines v.mist)
    {b : Banner l v.shape} (x : b.x ∈ f.slots)
    {r : J → Late I} (hr : Tendsto r V.f (later U).f) :
    n.Bright b V (fun j => (v.lifted (r j)).venue) := by
  obtain ⟨t,c⟩ := gl.climate
  have k := (gl.smoke c).venue _ x
  refine ⟨_,shines,fun H => ?_⟩
  unfold TagSynch
  exact eventually_all.mpr fun i => hr.eventually (k i H)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
