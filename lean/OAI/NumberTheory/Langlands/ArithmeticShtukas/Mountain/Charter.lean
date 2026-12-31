module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alpine
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed

/-!
# Charter

Raw authority requirements at a station and on single roads.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory
open Cuisine Cache Sweep Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} {c : Crew K S} {d : Crew K T}
    {b : U.Branch V} {x : Years K S} {y : Years K T}
variable [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {t : Twin} {m m' : S.Records} {n : T.Records}

namespace Thermo

structure Charter (o : Thermo t) (p : x.Buttons) (s : ℕ → ℕ)
    (g : Grant Z x U m) (τ : Task Z) : Prop where
  ready : o.Ready s
  pos : 0 < τ.a
  rate : 0 < g.rate
  tide : Tide.Ready U p s t m
  live : Tide.Live (m.station U t.face) g.recipe (o.strait τ.a).Wide
  bountyX : g.recipe.Bountiful (m.station U t.face) (x.viewer m)
    (o.strait τ.a).Wide (m.station U t.fx)
  bountyY : g.recipe.Bountiful (m.station U t.face) (x.viewer m)
    (o.strait τ.a).Wide (m.station U t.fy)

lemma Charter.license {o : Thermo t} {p : x.Buttons} {s} {g : Grant Z x U m} {τ}
    (h : o.Charter p s g τ) : o.License p s g τ :=
  ⟨h.ready, h.pos, h.rate, h.tide.l.age, h.tide.r.age⟩

lemma Charter.listed {o : Thermo t} {p : x.Buttons} {s} {g : Grant Z x U m} {τ}
    (a : o.Charter p s g τ) {h : Perch x U t.fx t.fy m} (v : h.Valid U) :
    h.Listed p s (o.strait τ.a) g.recipe where
  toReady := a.tide
  valid := ⟨v, a.tide.l.age, a.tide.r.age⟩
  sound := a.ready.sound a.pos
  live := a.live
  bountyX := a.bountyX
  bountyY := a.bountyY

/-- Ingredient for authorizing an inclusion road, in addition
to axis qualification. -/
structure Elevate (o : Thermo t) (p : x.Buttons) (s : ℕ → ℕ)
    (g : Grant Z x U m) (g' : Grant Z x U m') (τ : Task Z) : Prop where
  src : o.Charter p s g τ
  tgt : o.Charter p s g' τ
  rate : g.rate = g'.rate
  cross : Tide.RiseCross x t.face m m' (o.strait τ.a).Wide g.recipe g'.recipe
  switching : Tide.Switching (m'.station U t.face) t g'.recipe (o.strait τ.a).Wide

structure LiftOff (o : Thermo t) (σ : Shift x b y)
    (p : x.Buttons) (p' : y.Buttons) (s : ℕ → ℕ)
    (g : Grant Z x U m) (g' : Grant Z y V n) (τ : Task Z) : Prop where
  src : o.Charter p s g τ
  tgt : o.Charter p' s g' τ
  rate : g.rate = g'.rate
  closed : ∀ᶠ i in U.f, ∀ h, ((σ.calendar.scope m n).foot i h).lens.Closed
  cross (plug : (σ.calendar.harbor t.face m n).Plugged) :
    Tide.Cross plug (o.strait τ.a).Wide g.recipe g'.recipe

end Thermo

namespace Thermo

variable [MintLaw] [DG.RoofLaw]

/-- Authority specific to one perch, not including passage
to another, bigger layout. -/
structure Hostel (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (g : Grant Z x U m) (τ : Task Z) : Prop where
  unlock {l} : o.Satellite h τ l → (o.trolley h g τ l).Safe → o.Unlocked h g τ
  showing : o.Unlocked h g τ → o.Showing h g τ
  plain : o.Unlocked h g τ → (o.carousel h g τ).Plain o.d
  unison {τ' : Task Z} : τ.a = τ'.a → τ.mask = τ'.mask →
    o.Unlocked h g τ → o.Unlocked h g τ' →
    (o.gift h g τ).Unison (o.gift h g τ') τ τ'
      (x.enlarge U h.A h.C .direct t.fx m)

end Thermo

class CharterLaw : Prop where
  hostel [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw]
    {t : Twin} {o : Thermo t} {τ : Task Z} {m} {s}
    {x : Years K S} {p} {g : Grant Z x U m} {h : Perch x U t.fx t.fy m} :
    o.Charter p s g τ → h.Valid U → o.Hostel h g τ
  flex [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw]
    {t : Twin} {o : Thermo t} {τ : Task Z} {m} {s}
    {x : Years K S} {p} {g : Grant Z x U m} {h h' : Perch x U t.fx t.fy m} :
    o.Charter p s g τ → h.Valid U → h'.Valid U → h.B = h'.B →
    x.Growth U h.A h'.A →
    o.Unlocked h g τ → o.Unlocked h' g τ →
    let e := x.enlarge U h.A h'.A .direct t.fx m
    ∀ ⦃y a⦄, a ∈ (o.gift h g τ).T y →
      ∃ b ∈ (o.gift h' g τ).T y, a.Square b e e
  alpine [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw]
    {t : Twin} {o : Thermo t} {τ : Task Z} {m} {s}
    {c : Crew K S} {g : Grant Z c.years U m} :
    o.Charter c.p s g τ → o.Alpine s c U m g τ
  incl [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw]
    {t : Twin} {o : Thermo t} {τ : Task Z} {m} {s}
    {c : Crew K S} {g : Grant Z c.years U m}
    {m'} {g' : Grant Z c.years U m'} :
    o.Elevate c.p s g g' τ →
    c.years.Incl U c.p s t.fx m m' 1 →
    c.years.Incl U c.p s t.fy m m' 1 →
    o.Railway s (.incl c U m m') g g' τ
  back [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw]
    {t : Twin} {o : Thermo t} {τ : Task Z} {m} {s}
    {c : Crew K S} {g : Grant Z c.years U m}
    {m'} {g' : Grant Z c.years U m'} :
    o.Elevate c.p s g g' τ →
    Fast c U s t.fx m m' →
    Fast c U s t.fy m m' →
    o.Railway s (.back c U m m') g' g τ
  emit [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I}
    {Z : Type} [GeneralizedBooleanAlgebra Z] [MintLaw] [DG.RoofLaw]
    {t : Twin} {o : Thermo t} {τ : Task Z} {m} {s}
    {c : Crew K S} {g : Grant Z c.years U m}
    {J : Type} {V : UFrame J} {T : Theme J} {d : Crew K T} {b : U.Branch V}
    {σ : Shift c.years b d.years} {n} {h : Grant Z d.years V n} :
    o.LiftOff σ c.p d.p s g h τ →
    σ.Adjusts c.streets d.streets →
    σ.Air c.p d.p s t.fx m n 1 →
    σ.Air c.p d.p s t.fy m n 1 →
    o.Railway s (.emit σ m n) g h τ

alias Thermo.Charter.hostel := CharterLaw.hostel
alias Thermo.Charter.flex := CharterLaw.flex
alias Thermo.Charter.alpine := CharterLaw.alpine
alias Thermo.Elevate.incl := CharterLaw.incl
alias Thermo.Elevate.back := CharterLaw.back
alias Thermo.LiftOff.emit := CharterLaw.emit

namespace Thermo

variable [CharterLaw] [MintLaw] [DG.RoofLaw] [PricingAPI]

lemma trek_of
    {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
    {G : Face} {z : Ridge T V} {r : Route G z} {P : Pack S U}
    {σ : Shift c.years b d.years} {π : (W.bind R).Reindex V}
    {o : Thermo t} {s} {τ : Task Z}
    {g : Grant Z c.years U P.m} {u : Stages Z d r} {q : RowGrants Z d π z.data}
    (l : σ.Adjusts c.streets d.streets)
    (x : r.Sent σ π c.p d.p s t.fx P 1)
    (y : r.Sent σ π c.p d.p s t.fy P 1)
    (a : o.LiftOff σ c.p d.p s g (u .w) τ)
    (e : ∀ {i j}, Camp.Leg i j → o.Elevate d.p s (u i) (u j) τ)
    (f : o.Landing s (.scan d π z.data) (u .e) q τ) :
    o.Trek s σ π r g u q τ where
  emit := a.emit l x.air y.air
  up h := (e h.leg).incl (x.incl h.leg) (y.incl h.leg)
  down h := (e h.leg).back (x.fastLeg h) (y.fastLeg h)
  scan := f

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
