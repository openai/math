module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Firefly
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.WeatherGrid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Showing

/-!
# The power license

A perch earns powering for contacts at released tasks, given
the stated authorizations and positivity on the Y plate.
These are claims relative to `BurnLaw`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Cache Sweep Probe

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {U : UFrame I}

/-- Fluidity / volume positivity for the right leg. -/
def Radiant (x : Years K S) (U : UFrame I) (m : S.Records) (F : Face) : Prop :=
  ∃ vol, Positive U m.kit F m.scale (x.machine m).book
      (fun i => (x.lamp m i).cost) vol ∧ ∀ w, F.White w → 0 < vol (fun c => w c)

namespace Thermo

variable [Serre.Available.{0}] {t : Twin} {o : Thermo t}
    {m : S.Records} {x : Years K S}
    {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Drum authorization. -/
def Swinging (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (g : Grant Z x U m) (τ : Task Z) : Prop :=
  ∀ l, o.Satellite h τ l →
    let p := o.trolley h g τ l
    Nonempty (p.Voucher p.hull) ∧ p.Realizes p.rack

variable [MintLaw]

structure Blazing (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (g : Grant Z x U m) (τ : Task Z) (r : Meter) : Prop where
  x : (o.dialX h).Spins o.d
  y : (o.dialY h).Spins o.d
  rate : 0 < g.rate
  pos : 0 < τ.a
  motor {y b} : b ∈ (o.gift h g τ).T y →
    ∃ s, Engine (o.dialX h) (cashBow τ.mask b) r g.rate τ.a ((y:ℝ)-τ.label) s
  nonempty_T {y} : o.High τ y → ((o.gift h g τ).T y).Nonempty
  nonempty_S (y) : ((o.gift h g τ).S y).Nonempty
  motion {y b} : b ∈ (o.gift h g τ).S y →
    r.Clutches (o.dialX h) (o.dialY h) b.tgt.ob τ.a ((y:ℝ)-τ.label) g.rate

end Thermo

class BurnLaw : Prop where
  blaze [Serre.Available.{0}] [MintLaw] [DG.RoofLaw] [PricingAPI]
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {U : UFrame I}
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {o : Thermo t} {m : S.Records} {x : Years K S}
    {h : Perch x U t.fx t.fy m} {g : Grant Z x U m}
    {p s τ} {r : Meter} :
      o.Permit p s h g τ → Radiant x U m t.fy →
      r.OK → o.Released h g τ r →
      o.Swinging h g τ → o.Showing h g τ →
      o.Blazing h g τ r

namespace Thermo

variable [Serre.Available.{0}] [MintLaw]
    {Z : Type} [GeneralizedBooleanAlgebra Z] {t : Twin} {o : Thermo t}
    {m : S.Records} {c : Crew K S} {g : Bids Z c U m} {τ : Task Z}
    {r : Meter} {k : Knapsack}

lemma Blazing.powered
    (b : o.Blazing (k.perch c U t m) (g τ) τ r) :
    (o.pack k c U m g).Powered τ r :=
  fun _ _ => b.motor

lemma Blazing.pair {bx by' : ℚ}
    (b : o.Blazing (k.perch c U t m) (g τ) τ r) (high : o.card.bar ≤ bx) :
    Wet.Pair (o.pack k c U m g) r bx by' τ where
  rate := b.rate
  x := by
    obtain ⟨op,hop⟩ := b.nonempty_T (show o.High τ (τ.label + bx*τ.a) from
      add_le_add le_rfl (mul_le_mul_of_nonneg_right high b.pos.le))
    obtain ⟨_,e⟩ := b.motor hop
    exact ⟨op,hop,e.clutch⟩
  y := by
    obtain ⟨op,hop⟩ := b.nonempty_S (τ.label + by'*τ.a)
    exact ⟨op,hop,b.motion hop⟩

lemma kiln {n : ℕ} {D : Set (Task Z)}
    (exp : r.g ≤ (standardGrid o.d n).g) (ne : D.Nonempty)
    (b : ∀ k : Knapsack, k.Sound → ∀ τ ∈ D, o.Blazing (k.perch c U t m) (g τ) τ r) :
    Kiln o c U m g (standardGrid o.d n) D r :=
  fun k hk =>
    let ⟨_,mem⟩ := ne
    ⟨standardGrid_ready (b k hk _ mem).x _, fun τ a => (b k hk τ a).powered, exp⟩

end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
