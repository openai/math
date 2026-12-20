module
public import OAI.NumberTheory.HeckeWeil.G.FactorDef
public import OAI.NumberTheory.HeckeWeil.EN.Anchors
public import OAI.NumberTheory.HeckeWeil.EN.Host

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR G

variable {s : Scale} {P : Type} {ν : P → ℝ}

/-- System decoded from anchors of cost zero. -/
structure Launch (T : Stage ν) {r : Recode (frame s) T.F} {κ : ℝ}
    (D : Anchors T.X r κ) where
  /-- Output entropy system. -/
  S : Sys s ν
  hosted : Hosted S
  /-- Input anchors specialized at each place. -/
  localD (v : P) : Anchors (T.Y v) r κ
  localD_eq (v A t) : (localD v).line A t = T.R v (D.line A t)
  /-- Generic decoding. -/
  gen : Decode D S.G
  /-- Local decoding. -/
  loc (v) : Decode (localD v) (S.L v)
  solar_dom {A} (v) {x : T.X (r A)} (hx : D.Fits x) : (localD v).Fits (T.R v x)
  solar {A} (v) {x : T.X (r A)} (hx : D.Fits x) :
    (loc v).get (T.R v x) = S.R v (gen.get x)

  height {A} {x : T.X (r A)} (hx : D.Fits x) :
    S.h (gen.get x) ≤ ↑((κ⁻¹) ^ 2 : ℝ) * T.h x

class LaunchAPI : Prop where
  launch {s : Scale} {P : Type} {ν : P → ℝ}
    (T : Stage ν) {r : Recode (frame s) T.F} {κ : ℝ}
    (D : Anchors T.X r κ) (pos : 0 < κ)
    (free : ∀ A t, T.h (D.line A t) = 0) : Nonempty (Launch T D)

  total {s : Scale} {F : Frame} {W : Web F} [CompleteCat W]
    {r : Recode (frame s) F} {κ : ℝ}
    (D : Anchors W r κ) (pos : 0 < κ) (factor : Factor W) : Nonempty (Total D)

  /-- Routing between decoded geometries. This only needs to respect
  tensoring by a decoded point. -/
  routing {s : Scale} {F : Frame} {W : Web F} [CompleteCat W]
    {r : Recode (frame s) F} {κ : ℝ} {D : Anchors W r κ}
    {G H : Geo s} (d : Decode D G) (e : Decode D H)
    (pos : 0 < κ) (factor : Factor W) :
    ∃ f : ∀ A, G A → H A,
      (∀ A (x y : G A), dist (f A x) (f A y) ≤ dist x y) ∧
      (∀ A B (g : Gate A B) (x : G A), f _ (g.act x) = g.act (f _ x)) ∧
      (∀ A t, f A (anchor t) = anchor t) ∧
      (∀ A (x : W (r A)), D.Fits x → f A (d.get x) = e.get x) ∧
      ∀ A B (z : G B) (x : W (r A)), D.Fits x →
        f _ (z ⊗ₑ d.get x) = f _ z ⊗ₑ e.get x

end OAI.NumberTheory.HeckeWeil.Ent
