module

public import OAI.NumberTheory.BSD.C09.Star.Defs
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C08.Diag.Def

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09
open HeckeWeil.AR Filter Topology

class SpokesAPI : Prop where
  /-- Fixed-data comparison at late frequencies. -/
  pressure_late {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle} {ι : Type} [Finite ι]
    (s : Spokes T B ι) {M : B.Cut} {p : ι → Profile G} (w : ℝ)
    (hs : s.Good) (hM : B.Good M) (hp : ∀ i, T.cost.Regular (p i)) :
    Tendsto (fun z => B.D.callOn (s.opp z p M) (-(w * z.freq)) / z.freq)
      (comap Z.freq atTop) (𝓝 (len (s.sec w p M)))

  /-- Comparison for clear data. -/
  pressure_clear {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle} {ι : Type} [Finite ι]
    (s : Spokes T B ι) {M : B.Cut} {p : ι → Profile G} (w : ℝ)
    (hs : s.Clear) (hM : B.Clear M) (hp : ∀ i, T.cost.Regular (p i)) (z : Z G) :
    B.D.callOn (s.opp z p M) (-(w * z.freq)) / z.freq = len (s.sec w p M)

  /-- Masked deletion. -/
  deletion {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle} {ι : Type} [Finite ι]
    (s : Spokes T B ι) {M : B.Cut} {p : ι → Profile G} (w : ℝ)
    (hs : s.Good) (hM : B.Good M) (hp : ∀ i, T.cost.Regular (p i))
    {P : Profile G} (hP : T.cost.Regular P) :
    len (s.sec w p M ⊓ ((⊤ : B.Cut) ⊗ₛ T.K w P)) =
      len (s.sec (w - P.mass) p M)

  uniform {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {ι : Type} [Finite ι]
    (w : ℝ) {p q : ι → Profile G}
    (hp : ∀ i, T.cost.Regular (p i)) (hq : ∀ i, T.cost.Regular (q i))
    (hqp : ∀ i, (q i).Inside (p i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {B : A.Bundle} (s : Spokes T B ι) {M : B.Cut},
      B.Neutral → s.Clear → B.Good M →
      B.D.callOn (s.opp 1 p M) (-w) ≤ len (s.sec w q M) + ε * len M - C * B.price M

  good_opp {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle} {ι : Type} [Finite ι]
    (s : Spokes T B ι) {M : B.Cut} {p : ι → Profile G}
    (hs : s.Good) (hM : B.Good M) (hp : ∀ i, T.cost.Regular (p i))
    (z : Z G) : B.Good (s.opp z p M)

  good_whisker {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle} {ι : Type}
    (s : Spokes T B ι) (hs : s.Good) (D : A.Bundle) : (s.whisker D).Good
  clear_whisker {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle} {ι : Type}
    (s : Spokes T B ι) (hs : s.Clear) {D : A.Bundle} (hD : D.Neutral) :
    (s.whisker D).Clear
  good_last {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle}
    (v : ℝ) {X : B.Cut} (hX : B.Good X) : (Spokes.last T B v X).Good
  clear_last {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound] {B : A.Bundle}
    (v : ℝ) {X : B.Cut} (hX : B.Clear X) : (Spokes.last T B v X).Clear

namespace Spokes
export SpokesAPI (pressure_late pressure_clear deletion uniform good_opp
  good_whisker clear_whisker good_last clear_last)
end Spokes

end OAI.NumberTheory.BSD.C09
