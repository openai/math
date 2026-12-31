module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Listen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Axis

/-!
# Single-slot receipt issuance through an actual daily edition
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
variable (K : Career s U W) (L : Career s V (fun _ => o.sys))
variable (k : Calendar K.years b L.years) (c : Tracks W (fun _ : J => o.sys))
variable (T : J → Terrain l (fun _ => a))
variable (z : Origin l a) (x : ℕ) {D : Face} (u : Bay D)

/-- A single-slot ready press. -/
structure ReadyPress : Prop where
  channel : Channel K L k c D
  nav : Navigation channel.plug
  read : Listen r K L T D b c
  charged (f) : z.Valid f → z.Charged K r x u f
  sound : u.Sound

namespace ReadyPress

variable {r K L k c T z x u}
variable [Solver] (lamp : StepLamp s)
include lamp

variable {R : Fleet l V (gloss L)}

lemma produces (h : ReadyPress r K L k c T z x u)
    (a : z.Daily L T x u R) :
    ∃ R', z.Page K r x u R' := by
  have all (f : Origin.Pose l) : ∃ R', z.Valid f → z.Lit K r x u f R' := by
    by_cases v : z.Valid f
    · have t := a.story f v
      have e := h.channel.beams lamp h.read t
      obtain ⟨R',r⟩ := e.acquire (h.channel.solver _)
        ⟨_, fun _ x => x, h.channel.plug.whole⟩ h.sound
        (fun _ tv _ => h.channel.valid tv) (h.charged _ v) t.lamp
      exact ⟨R', fun _ => r⟩
    · exact ⟨⟨fun _ _ _ => ⊤⟩, fun hv => (v hv).elim⟩
  choose Q q using all
  exact ⟨Q,q⟩


lemma axis (h : ReadyPress r K L k c T z x u)
    (a : z.Daily L T x u R) {R'}
    (p : z.Page K r x u R') :
    Axis (m := K.m) (n := L.m) k z u R' R where
  plug := h.channel.plug
  nav := h.nav
  issue f v := by
    obtain ⟨fee,g,_⟩ := (p _ v).lamp.live
    have t := a.story f v
    exact ⟨⟨fee,g⟩, (h.channel.beams lamp h.read t).cross
      (h.channel.solver _) (p _ v) t.lamp⟩

end ReadyPress
end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
