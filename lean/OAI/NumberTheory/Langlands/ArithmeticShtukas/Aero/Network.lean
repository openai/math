module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Radio

/-!
# Earning the award at a finite station

Final step in the station assay. The deal on the two masts talks to
the active binary recipe, and the masts are tuned to the signal.
When the arithmetic delivers the allowance, we get a pair of
columns of sensors with small gap and the promised difference.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair
open PIT Cuisine Tide Supply Anchor
open UV Origin

variable {d : ℕ}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
variable {l : S.Scope q} {a : S.QuakeShape} {o : Origin l a} {B : Blueprint l}
variable {t : Stereo.Twin} {σ : Strait t} {Ω : Plaque S}

open Illum Emission

variable {p : Plate d 0}
variable {f : Starlight} {I : Type} {U : UFrame I}
variable [Serre.Available.{0}] [DG.Db.Law]
variable {e : Spool f U} {z : f.records I} {c : Seal.Mode}

local notation "M" => Years.machine (f.years I) z
local notation "L" => Years.lamp (f.years I) z

set_option backward.isDefEq.lazyProjDelta false

variable {s : Spectrum p} {m : Odometer S}
local notation "O" => f.bare U t.fx z c

/-- The UV strip and meter are honoring the blueprint here. -/
structure Airs (o : Origin l a) (σ : Strait t) (B : Blueprint l)
    (m : Odometer S) (n : ℕ)
    (P : StripPair l U L) (r : Recipe U L (Plaque S)) : Prop where
  vol : Worthy (z.station U t.fy) L m.len
  left : Unfrayed o (z.station U t.fx) σ.left.Wide P.x
  right : Unfrayed o (z.station U t.fy) σ.right.Wide P.y
  base : P.BaseAt o σ z r
  quota : B.Quota o σ z m.fee P n

variable {x : Mast e z t.fx c p} {y : Mast e z t.fy c p}

/-- Swell package at this spectrum, including joint packets of unit grade. -/
structure Full (x : Mast e z t.fx c p) (y : Mast e z t.fy c p)
    (s : Spectrum p) : Prop where
  left : x.Plump s.x
  right : y.Plump s.y
  joint (i j) : UnitSwell M (z.station U t.face)
    (s.x i + s.y j) ((x.tray i).mul (y.tray j))

open scoped Ac

/-- The deal is recording the binary recipe on the test trays.
Includes compatibility of the two passive-active readings. -/
structure Synced (x : Mast e z t.fx c p) (y : Mast e z t.fy c p)
    (s : Spectrum p) (m : Odometer S)
    (D : Deal x.hall y.hall (Plaque S)) (r : Recipe U L (Plaque S)) : Prop where
  mass (i j) : D.mass (x.eye i) (y.eye j) = m.cost s i j
  add (i j) : Mask.Add (m.cost s i j)
  left (i) : Draws (x.cast i)
  right (j) : Draws (y.cast j)
  joint (i j) :
    ∃ θ : Shade (x.hall.wire (x.eye i) ⊗ₒ y.hall.wire (y.eye j))
        (meal U L ((x.tray i).mul (y.tray j))),
      CastRect (x.cast i) (y.cast j) θ ∧
        ∀ b, θ.sub (D.ker (x.eye i) (y.eye j) b) = r.k (s.x i + s.y j) _ b

variable {D : Deal x.hall y.hall (Plaque S)} {r : Recipe U ((f.years I).lamp z) (Plaque S)}
    {P : StripPair l U ((f.years I).lamp z)}
    {J : Pose l → (f.bare U t.fx z c).C.ac}
    {u : ∀ k, Mor (f.bare U t.fx z c).seed (J k)} {n : ℕ}

theorem Synced.tests
    (syn : Synced x y s m D r)
    (wide : s.Wide σ)
    (air : Airs o σ B m n P r)
    (full : Full x y s)
    (clear : x.Clear s.x o P.x u) :
    ∃ X Y, Tests o B m s n D x.α y.α X Y ∧
      ∀ i k, o.Valid k →
        (x.hall.atom (x.eye i)).Sees (feed x.setup (u k)) (X i k) := by
  choose θ rects kernel using syn.joint
  let X := fun i => ((syn.left i).vote
    (air.left (wide.x i) (full.left.swell i))).some
  let Y := fun j => ((syn.right j).vote
    (air.right (wide.y j) (full.right.swell j))).some
  exact ⟨_, _, tests_cast wide full.left.swell full.right.swell full.joint
    air.base air.quota rects kernel X Y, fun i _ => clear.sees (X i)⟩

/-- Cash in the award at a station. -/
theorem PicksUp.earns [AllLengths (f.A U)]
    {R : Request p Ω (Pose l)} {K h δ award : ℝ}
    (won : PicksUp.{0} o B m s K h δ R n award)
    (wide : s.Wide σ)
    (air : Airs o σ B m n P r)
    (full : Full x y s)
    (clear : x.Clear s.x o P.x u)
    (syn : Synced x y s m D r)
    {bank χ ψ} {N : Type*} {sp : N → Mor (O).seed (O).seed}
    (plays : Tune bank D x.α y.α χ ψ Ω K h)
    (charge : IsCharge χ) (speaks : Spoken x.setup sp) :
    Award sp (fun i => u (R.left i)) x.α.price χ award (δ * award) := by
  have cal : Calibrated m s D x.α y.α :=
    ⟨syn.mass,syn.add,fun i => (full.right.len air.vol i).le⟩
  obtain ⟨_,_,test,sees⟩ := syn.tests wide air full clear
  apply award_feed x.setup speaks charge
  apply won.hit plays cal test
  obtain ⟨_,_,ready,_⟩ := won
  exact fun i k => sees i _ (ready.good k).left

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
