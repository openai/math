module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Seated
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Counter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Orchestra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Couple
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Deckhouse

/-!
# Joint hypotheses for coat synthesis

Besides house, orchestra and counter, we require existence at the
given constant for ordinary and Hop movements. On the ordinary side
we allow arbitrarily high extra local p toll, so that no n-dependent
loss at other places is hidden in this hypothesis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {g : Gleam p X (tack K)}
  {x y : ℕ} {E : Seam K}
  {ax cx ay cy l h b : ℝ}
  {m n : ℕ} {r d : Paint K}

local notation "sp" m:max => Fabric.powSpokes (Warp.F X m) I
local notation "Y" => Staff.patch T y ay cy
local notation "Z" => Staff.patch T x ax cx
local notation "C" => ({seam x y E} : Set (Paint K))
local notation "Price'" => Coat.Price O D x y E ax cx ay cy l h b
local notation "move'" m:max r:max => Fabric.Op (Warp.F Y m) (Warp.F Z m) C r

local notation "E₀" => tariff K D (Coat.c O) x b
local notation "dx" => Coat.due O x ax cx m
local notation "dy" => Coat.due O y ay cy m
local notation "tx" => timer p (tack K x)
local notation "ty" => timer p (tack K y)

variable (X ρ D) in
def Meter (c : ℝ) : Prop :=
  ∀ m {x y} {E : Seam K} {l h b}, x ≠ y → E.Sash l h b → 0 < b →
    ∃ t : ℝ, 0 ≤ t ∧
      ∃ V : Matrix I I ((X.F m).Op (X.F m) {seam x y E}
        (tariff K D c x b + timer p (tack K x) t)), Score ρ V

structure Mesa (S : Shader p I) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (D : Finset (Place ℚ)) (g : Gleam p X (tack K)) (c : ℝ) : Prop where
  pos : 0 < c
  budget : S.budget ≤ c
  house : ∃ t, House X p t
  counter : Counter S ρ g
  res (z) : ρ ((base p).galMap z) = S.ρ z
  orchestra : Orchestra X ρ D
  vicinal : g.Vicinal
  table : S.Table D c g
  meter : Meter X ρ D c

theorem Coat.Cushioned.ok (k : O.Cushioned ρ g) (x u v) : (O.probe x u v).OK :=
  (k.license x u v).toOK

namespace Mesa

variable (k : Mesa S ρ D g O.c)
include k

theorem tariff_nn (e : Price' r) : 0 ≤ E₀ :=
  tariff_nonneg k.pos.le e.pos.le

theorem tune (e : Price' r) : (g.venue x y E).Tuned l h b :=
  (k.vicinal.fit e.ne e.sash e.pos).toTuned

theorem couple (e : Price' r) (m) : (X.F m).Couple p x y C :=
  let ⟨_,u⟩ := k.house
  u.couple e.ne e.neat.nonneg e.neat.compact m

theorem couple_patch (c : O.Cushioned ρ g) (e : Price' r) (z a v m) :
    ((T.patch z a v).F m).Couple p x y C :=
  let ⟨_,u⟩ := k.house
  (Coat.house (c.ok z a v) u).couple e.ne e.neat.nonneg e.neat.compact m

theorem hop (e : Price' r) {d'} (i : d + E₀ ≤ d') :
    ∃ H, S.Hop (g.venue x y E) ax cx ay cy (d := d) (d' := d') H :=
  k.table e.ne e.sash e.pos e.eligible i

end Mesa
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
