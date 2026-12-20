module

public import OAI.NumberTheory.BSD.C08.Gain.Focus
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Core.UPTensor

public section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Kernel

class GainAPI : Prop where
  /-- Degree-gain inequality for a single test profile. -/
  gain {A : AC} [A.Tensor] [A.Conv]
      {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
      {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (w : ℝ) {F : Profile G} (hF : F.Lsc)
      {B : A.Bundle} (hB : B.Neutral)
      {Y : (T.tape w ⊗ᵦ B).UP} (hY : Y.Good)
      {X : B.UP} (hle : Y ≤ ((T.tape w).upRect B).cross (T.high w F) X)
      {U : B.UP} (hU : U.Cheap)
      (P : Profile G)
      {D : ℝ} (hD : 0 ≤ D)
      (hbound : ∀ (g : R.Germ) (u : Z G), 0 < P u → 0 < F (u * g.θ) →
        ∀ b > 0, b ≤ (u * g.θ).freq * (F (u * g.θ) + P u) →
          gap (g.red b X) (g.red b U) ≤ b * D) :
    let Y' := Y ⊓ ((T.tape w).upRect B).cross (T.low w P) U
    Y'.Good ∧ Y.price + F.comass * len Y ≤ Y'.price + F.comass * len Y' +
      T.rho * F.comass * D * (P.mass + F.height * (κ G).real (Function.support P))
  /-- Gain from a mask at low translate when adjoining a focused kernel. -/
  focus_gain {A : AC} [A.Tensor] [A.Conv]
      {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
      {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (z : Z G) {w : ℝ} (hw : 0 < w)
      {M : Profile G} (hM : M.Lsc)
      {b : ℝ} (hb : b < z.freq * M.mass) :
    ∀ᶠ F in T.focus z, ∀ (B : A.Bundle), B.Neutral →
      let C := T.tape w ⊗ᵦ B
      let K : C.Cut := T.K w F ⊗ₛ ⊤
      ∀ (Y : ℝ → C.Cut), (∀ᶠ n in Rot.up, C.Good (Y n)) →
        C.up Y ≤ ((T.tape w).upRect B).left (T.low w M) →
        ∀ ε > 0, ∀ᶠ n in Rot.up,
          C.price (Y n) + C.price K + b * gap (Y n) K ≤
            C.price (Y n ⊓ K) + C.price (Y n ⊔ K) + ε

namespace Good
export GainAPI (gain focus_gain)
end Good

end OAI.NumberTheory.BSD.Kernel
