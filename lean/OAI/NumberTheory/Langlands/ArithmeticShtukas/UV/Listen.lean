module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Current
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Daily

/-!
# Receive paid grades at an actual appointment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable [Serre.Available.{0}]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (r : Mission.Run W o l (fun _ => a))
open scoped _root_.Topology

variable (K : Career s U W) (L : Career s V (fun _ => o.sys))
variable (k : Calendar K.years b L.years) (c : Tracks W (fun _ : J => o.sys))
variable (T : J → Terrain l (fun _ => a))
variable (D : Face)

/-- Can read any paid grade on the channel at actual. -/
def Listen (b : U.Branch V) (c : Tracks W (fun _ : J => o.sys)) : Prop :=
  ∀ (z : Origin l a) x f (t : Buoy I B.N.op), t.Valid (quay K D) →
    ∀ p, z.Paid K r x f t p →
    let t' := (t.reindex b.base).toSticker
    ∃ q : L.Issue t', Flows b c p q ∧
      Tendsto (fun j => z.miss f x (T j) (L.word t' j) (q j)) V.f (𝓝 0)

namespace Channel

variable {r K L D k c T}
variable {z : Origin l a} {x : ℕ} {u : Bay D} {f : Origin.Pose l}

lemma beams (lamp : StepLamp s) (h : Channel K L k c D)
    (read : Listen r K L T D b c) {R} (a : z.Story L T x u f R) :
    z.Beams K r L x u f h.plug R := by
  apply Origin.beams_of_flow _ _ _ _ _ lamp h
  intro t v w p hp
  obtain ⟨q, fl, ok⟩ := read z x f t v p hp
  exact ⟨q, fl, a.stamped _ (h.valid v) w q ok⟩

end Channel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
