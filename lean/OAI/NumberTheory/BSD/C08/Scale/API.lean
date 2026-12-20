module

public import OAI.NumberTheory.BSD.C08.Kernel
public import OAI.NumberTheory.BSD.C08.Core.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR

class ScaleAPI : Prop where
  good_tr_iff {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
    {B : A.Bundle} {X : B.Cut} (hX : R.Core B X) (z : Z G) :
      B.Good (R.tr B X z) ↔ B.Good X

  price_tr {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
    {B : A.Bundle} {X : B.Cut} (hX : R.Core B X) (z : Z G) :
      B.price (R.tr B X z) = z.freq * B.price X

  tr {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
    {B : A.Bundle} {X : B.Cut} (hX : R.Code B X) (z : Z G) :
      R.Code B (R.tr B X z)

  penalized_tr {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
    {B : A.Bundle} {X Y : B.Cut} (hX : R.Code B X) (hY : R.Code B Y) (hXY : X ≤ Y)
    (p : Penalty B.Cut) (hp : ∀ W ∈ p, R.Code B W) (z : Z G) (t : ℝ) :
      (B.D.penalize ((p.push (R.tr B · z)).scale z.freq)).callBetween
          (R.tr B X z) (R.tr B Y z) (z.freq * t) =
        z.freq * (B.D.penalize p).callBetween X Y t

  lawBetween_tr {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
    {B : A.Bundle} {X Y : B.Cut} (hX : R.Code B X) (hY : R.Code B Y) (hXY : X ≤ Y)
    (z : Z G) :
      B.D.lawBetween (R.tr B X z) (R.tr B Y z) = (B.D.lawBetween X Y).scale z.freq

  exists_cell {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} {T : Kernel A G} (hT : T.Good R)
    {w b ε : ℝ} (hw : T.rho * w = 1) (hb : 0 < b) (hε : 0 < ε) :
      ∃ P : Profile G, P.Lsc ∧ P.mass < w ∧ P.comass = b ∧
        R.Code (T.tape w) (T.K w P) ∧
        1 - ε < len (T.K w P) ∧
        -b - ε < (T.tape w).price (T.K w P) ∧
        (T.tape w).D.callOn (T.K w P) (-b) = 0 ∧
        ∃ δ F z, 0 < δ ∧ T.Focus F 1 δ ∧ P = F.tr z

  exists_aux {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} (R : Rot V G) [R.Rich] :
      ∃ C : A.Bundle, C.Neutral ∧ C.rank = 1 ∧
        ∀ (b : ℝ), 0 < b → ∀ (ε : ℝ), 0 < ε →
        ∃ J : C.Cut, R.Code C J ∧ 1 - len J < ε ∧ ((C.D.lawOn J).shift b).absMean < ε

namespace Rot
export ScaleAPI (exists_aux)

namespace Core
export ScaleAPI (good_tr_iff price_tr)
end Core

namespace Code
export ScaleAPI (tr penalized_tr lawBetween_tr)
end Code

end Rot

namespace Kernel.Good
export ScaleAPI (exists_cell)
end Kernel.Good

theorem Rot.Code.callBetween_tr [ScaleAPI] {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.Rich]
    {B : A.Bundle} {X Y : B.Cut} (hX : R.Code B X) (hY : R.Code B Y) (hXY : X ≤ Y)
    (z : Z G) (t : ℝ) :
    B.D.callBetween (R.tr B X z) (R.tr B Y z) (z.freq * t) =
      z.freq * B.D.callBetween X Y t := by
  simpa only [Penalty.zero_push, Penalty.zero_scale, Degree.penalize_zero] using
    hX.penalized_tr hY hXY 0 (by simp) z t

end OAI.NumberTheory.BSD
