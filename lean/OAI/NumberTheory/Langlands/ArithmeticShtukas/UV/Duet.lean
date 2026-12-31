module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Channel
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon

/-!
# Binary receipt through resonating escrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I J : Type} {W : I → WireSys B.N}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable [Serre.Available.{0}]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (r : Mission.Run W o l (fun _ => a))
variable (K : Career s U W) (L : Career s V (fun _ => o.sys))
variable (k : Calendar K.years b L.years) (c : Tracks W (fun _ : J => o.sys))
variable (T : J → Terrain l (fun _ => a))

abbrev plaque (K : Career s U W) (R : Recipe U (gloss K) (Plaque S)) : K.Draft :=
  ⟨fun t => R.k t.fare (t.batch K.lot)⟩

variable {r K L k c T}

/-- If both binary receipts answer to a common occurrence, they cross. -/
lemma duet [Solver] (lamp : Beacon s)
    {D : Face} (h : Channel K L k c D)
    (hf : K.f = D) (hf' : L.f = D)
    (e : Escrow D b c r T)
    {R : Recipe U (gloss K) (Plaque S)} {R' : Recipe V (gloss L) (Plaque S)}
    {g : Banner l a} {wide : Qty → Prop} {μ ν : Qty → ℝ}
    {w : J → ℝ} {f : L.Film w}
    (old : K.Resonates ⟨o,l,a,r,g⟩ wide μ (plaque K R))
    (new : L.Engages T g f wide ν (plaque L R'))
    (live : Live K.st R wide)
    (live' : Live L.st R' wide) :
    Cross h.plug wide R R' := by
  rcases K with ⟨_,_,f₁⟩
  rcases L with ⟨_,_,f₂⟩
  change f₁ = _ at hf
  change f₂ = _ at hf'
  subst f₁ f₂
  have sail := old.sail (lamp.actual h.step old.toBroker new e).1
  intro _ _ _ _ _ _ _ side
  exact (h.solver _).high live live' (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) sail side

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
