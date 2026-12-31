module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Crew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll

/-! # Year chambers for a diadem -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Clearance Stereo Supply Latitude Mountain Cuisine Emission VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {G : GGov g K} {I J : Type} {U : UFrame I} {V : UFrame J}

structure Coronation (B M : Type) (Y : B → Bool → Face) where
  b : B
  i : Bool
  t : TariffCard
  a : ℚ
  ζ : PIT.Qty
  ξ : PIT.Qty
  rX : ℝ
  Ω : M
  z : Y b i → ℂ
  zone : z ∈ (Lab.orthant (Y b i)).tube
  r : ℝ
  k : Knapsack

abbrev Diadem (g : Config F) :=
  Coronation (Spark g) (Worth.Mask g.setup) (fun b i => (xy b i).fy)

structure Dress (G : GGov g K) (U : UFrame I) where
  x : Crew K (G.script.theme I)
  poll : Poll G U x.years

abbrev Dress.p (D : Dress G U) := D.x.p

namespace Diadem
variable (c : Diadem g)

abbrev faces := xy c.b c.i
abbrev sigma := VHS.strait c.b c.i c.t c.a
abbrev game : Game (Worth.Mask g.setup) :=
  ⟨c.faces, c.sigma, c.ζ, c.ξ, c.rX, c.Ω, c.z, c.zone, sequence g, c.r⟩

variable (D : Dress G U)

abbrev recipe (m : (G.script.theme I).Records) :=
  D.poll.recipe m c.i c.a

abbrev shell (m : (G.script.theme I).Records) : Shell c.game D.x.years U m where
  cfg := c.k.cfg D.x
  recp := c.recipe D m

/-- Y kit agrees with native layout. -/
def Same : Prop :=
  c.k.Y.layouts D.x = (fun i => ⟨(D.x.years i).rolesSeed, (D.x.years i).rolesTest,
    (D.x.years i).regionSeed, (D.x.years i).regionTest⟩)

structure Cut : Prop where
  fee : 0 < c.t.g
  aperture : 0 < c.a
  sound : c.k.Sound
  wide : Cache.Open c.sigma.left c.ξ

end Diadem
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
