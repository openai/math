module

public import OAI.NumberTheory.BSD.C08.Sections.Defs

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR ShaFiniteness Stage

class GammaLaws : Prop where
  Γ_clear {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    (w : ℝ) {B : A.Bundle} {X : B.Cut} (hX : B.Clear X) :
      T.Γ R w B X = ⊤ ⊗ₛ X

  Γ_mono {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    (w : ℝ) {B : A.Bundle} {X Y : B.Cut}
    (hX : R.Core B X) (hY : R.Core B Y) (hXY : X ≤ Y) :
      T.Γ R w B X ≤ T.Γ R w B Y

  Γ_inf {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    (w : ℝ) {B : A.Bundle} {X Y : B.Cut} (hX : R.Core B X) (hY : R.Core B Y) :
      T.Γ R w B (X ⊓ Y) = T.Γ R w B X ⊓ T.Γ R w B Y

  Γ_comap {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    (w : ℝ) {B C : A.Bundle} (f : B ⟶ᵦ C) (hB : B.Neutral)
    {Y : C.Cut} (hY : R.Core C Y) :
      T.Γ R w B (f.fiber.comap Y) =
        ((T.tape w).fiber.id ⊗ₕ f.fiber).comap (T.Γ R w C Y)

  Γ_cyl {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    (w : ℝ) {B C : A.Bundle} {X : B.Cut} (hX : R.Core B X) (hC : C.Neutral) :
      T.Γ R w (B ⊗ᵦ C) (X ⊗ₛ ⊤) =
        (Obj.assoc (T.tape w).fiber B.fiber C.fiber).hom.map (T.Γ R w B X ⊗ₛ ⊤)

  map_Γ_le_tape {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    {S : Kernel A G} (hS : S.Good R) {w v : ℝ}
    (f : (T.tape w).fiber ⟶ₒ (S.tape v).fiber)
    (hf : ∃ r > 0, ∀ (P : Profile G) (z : Z G), P.Thin z r →
      f.map (T.K w P) ≤ S.K v P)
    {B : A.Bundle} {X : B.Cut} (hX : R.Core B X) :
      (f ⊗ₕ B.fiber.id).map (T.Γ R w B X) ≤ S.Γ R v B X

  Γ_eq_comap_tape {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    {S : Kernel A G} (hS : S.Good R) {w v : ℝ}
    (f : (T.tape w).fiber ⟶ₒ (S.tape v).fiber)
    (hf : ∃ r > 0, ∀ (P : Profile G) (z : Z G), P.Thin z r →
      T.K w P = f.comap (S.K v P))
    {B : A.Bundle} {X : B.Cut} (hX : R.Core B X) :
      T.Γ R w B X = (f ⊗ₕ B.fiber.id).comap (S.Γ R v B X)

  leak_mask {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
    {B : A.Bundle} {X : B.Cut} (hX : R.Core B X) (ε : ℝ) (hε : 0 < ε) :
      ∃ r > 0, ∀ {T : Kernel A G} (_ : T.Good R) (w : ℝ) {P Q : Profile G} (_ : P ≤ Q)
        {z : Z G}, (Q - P).Thin z r →
        gap (T.Γ R w B X ⊓ T.K w P ⊗ₛ ⊤) ((T.K w Q).cross (R.tr B X z)) ≤
          T.rho * (Q.mass - P.mass) * ε

namespace Kernel.Good
export GammaLaws (Γ_clear Γ_mono Γ_inf Γ_comap Γ_cyl map_Γ_le_tape Γ_eq_comap_tape)
end Kernel.Good

namespace Rot.Core
export GammaLaws (leak_mask)
end Rot.Core

end OAI.NumberTheory.BSD
