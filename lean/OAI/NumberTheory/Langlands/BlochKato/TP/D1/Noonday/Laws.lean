module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Flint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cowl
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Step

/-!
# Two diagram inputs from ENV

`Ascent` says raise is decoded by a leg and its image detected there.
`Return` says decoded glow commutes with x-light and
covers y-leg output on suitably deep cap inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday

open Local Studio Function
open scoped DC
open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]
  {E : Point} {X : Warp E.R (Paint K)}
  {S : Shader p Unit} {T : ENV.Staff X Unit}
  (g : Gleam p X (tack K)) (O : Coat S T)

section
variable (D : Day K E) (m x y : ℕ)

/-- The ascent operator at stage m. -/
abbrev rise (a c : ℝ) (J) :=
  ((D.staff.raise x a 0 c 0).op m).cut (Set.empty_subset J)

/-- The igniter at stage m. -/
abbrev glow (e : Seam K) (c : ℝ) (r : Paint K)
    {J : Set (Paint K)} (sub : {seam x y e} ⊆ J) :=
  (((D.staff.move x y e c 0 0 0 r).op m).cut sub).putR ((D.lamp y J).op m)

end

local notation:max "Γ" v:arg => DC.Hom.cycles v 0
local notation "time" x:arg => timer p (tack K x)

/-- The day from the ENV staff. -/
abbrev today (p : ℕ) (T : ENV.Staff X Unit) : Day K E := ⟨p, X, T⟩

/-- Decode slot into coordinates on cap. -/
abbrev reader (m x : ℕ) (c : ℝ) (J d) :=
  (O.dec x c 0 m J d ()).comp (((T.patch x c 0).F m).slotCap [time x] J d)

local notation "D" => today p T

structure Ascent (m x : ℕ) (a c : ℝ) (J d) : Prop where
  reads (v) :
    Γ (reader O m x c J d) (Γ ((rise D m x a c J).diag d) v) =
      Γ ((g.lit m x).capOne J d (leg p a c)) (Γ (reader O m x a J d) v)
  sound (v z) :
    Γ ((g.lit m x).capOne J d (leg p a c)) z = Γ (reader O m x c J d) v →
      ∃ u, Γ ((rise D m x a c J).diag d) u = v

/-- Decode glow on cap. -/
abbrev beam (m x y : ℕ) (e : Seam K) (c : ℝ)
    {d₁ r d : Paint K} (pay : d₁ + r ≤ d) :=
  (O.dec x c 0 m _ d ()).comp
    ((glow D m x y e c r (Set.Subset.refl _)).capMap [time x] pay)

structure Return (m x y : ℕ) (e : Seam K) (c : ℝ)
    {d₁ r d d₂ : Paint K} (pay : d₁ + r ≤ d)
    (h : d₂ ≤ d) (t : ℝ) : Prop where
  seen : (X.F m).CapSeen (time y) [time x] {seam x y e} d
  comm (u v) :
    Γ (beam O m x y e c pay) (Γ ((g.lit m x).capOne _ _ u) v) =
      Γ ((g.lit m x).capOne _ _ u) (Γ (beam O m x y e c pay) v)
  round (v) :
    ∃ w, Γ (beam O m x y e c pay) w =
      Γ ((g.lit m y).capAct seen (leg p 0 t)) (Γ ((X.F m).capUp _ _ h) v)

structure Laws (s : Finset (Place ℚ)) (k : ℝ) : Prop where
  ascent (f : Flint K) {x y} (ne : x ≠ y) {a c : ℝ} (a0 : 0 < a) (ac : a < c) (m d) :
    Ascent g O m x a c {f.mark x y} d
  ticket (f : Flint K) {x y} (ne : x ≠ y) {c} (ok : f.b < c)
      {d₁ d} (pay : d₁ + f.fee s k x = d) :
    ∃ (P : Pin) (t : ℝ), 0 ≤ t ∧ ∃ d₂, ∃ h : d₂ ≤ d,
      d ≤ d₂ + tack K x P ∧
      ∀ m, Return g O m x y f.e c pay.le h t

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday
