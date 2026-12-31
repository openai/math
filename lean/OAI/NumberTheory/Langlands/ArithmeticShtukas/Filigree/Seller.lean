module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lounge
public import OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals.Opal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree
public import OAI.NumberTheory.Langlands.Sounds

/-!
Horizontal clearance solver, stationary colors at multiple CM donors.

At each field of a `Showroom` (donor occupancy of radial year
geometry), we will want narrow KH certificates simultaneously. A Sale
is an absolute chest at a conjunction of such quotes, approved in any of
many narrow Campaigns. Note the precise **per active donor** nature: one
can ask for approval through different aperture clearances, and even
when eligibility fails at the other donors.

This file defines the availability of sales (`Seller`). Interface layer. For radial geometry from Lounge: the `floor`
can be built from any chamber with stock furnishing the radius mint family
for mission eligibility across the roster.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree

open LatticeModifications LatticeModifications.Filigree Supply KH Orchard Filter

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {t : Tree g K B W}

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma slot_eq {p q : Nat.Primes} (l : g.setup.Scope p) (l' : g.setup.Scope q) :
    g.slot l = g.slot l' := by
  ext : 1
  · rfl
  · funext i; rw [g.slot_step, g.slot_step]

def pier {a : g.setup.QuakeShape} {p : Nat.Primes} (l : g.setup.Scope p)
    (h : a = g.slot l) : Rise l Unit where
  y _ := a
  neutral _ s := by rw [h]; exact g.shape_neutral l _ _ s

/-- Eligible color at a given donor. Short regular colors with rational
lengths will work at any admissible index. -/
structure Iris (p : Nat.Primes) (c : g.clock.Color) : Prop where
  regular : g.d.Regular g.clock c
  rat : g.clock.RatLen c
  shutter (j) : c j ≤ FieldSetup.shutter + Digit.logP p


/-- All-β hub year terrain, at least through current slot colors
the stationary eligible iris. -/
structure Tint {a : g.setup.QuakeShape} {p : Nat.Primes} {l : g.setup.Scope p}
    (h : a = g.slot l) (X : Col → g.clock.Color) (f : Face)
    {y} (u : Terrain l y) : Prop where
  iris : ∀ c ∈ f, Iris (g := g) p (X c)
  fixed : ∀ c ∈ f, u.colors c = X c
  falseSide : ∀ c ∈ f, u.side c = false
  pinned (j) : Pinned (pier l h) u j

variable (t) in
/-- Raw request. -/
structure Showroom where
  roster : Set (Index g K)
  map : g.setup.FanMap
  shape : g.setup.QuakeShape
  inlay : Inlay shape
  radii : Radii inlay
  fit (i : roster) : shape = g.slot (t.scope i)
  floor (i : roster) : Filigree.District (pier (t.scope i) (fit i))

namespace Showroom
variable (s : Showroom t) (D : Daylight g.setup)
  (H : (i : Index g K) → Legend.Patch (t.scope i))

abbrev rise (i : s.roster) := pier _ (s.fit i)
abbrev Pin := Draw s.map s.inlay

structure Ready : Prop where
  finite : s.roster.Finite
  apart : Set.InjOn (fun i : Index g K => i.1.p) s.roster
  sound (i) : (s.floor i).Sound D (H i)
  radial (i h) : ∃ x : Gem (s.rise i) s.Pin,
    x.Cut (s.floor i).toll (s.floor i).Y ∧
      (∀ m, x.foot m = s.map.foot (t.scope i) m.1) ∧
      ∀ m, x.pose m = beamPose s.radii (t.scope i) (t := s.map) h m


structure Sale (X : Col → g.clock.Color) (v : B.Opals g.setup W) : Prop where
  zero (w) : v 0 w = ⊥
  paid (i : s.roster) {I : Type} {U : UFrame I} {y} {d : Deck U}
    {T : I → Terrain (t.scope i) y} {F' f j C} :
    (∀ᶠ n in U.f, Tint (s.fit i) X f (T n)) →
    Campaign (s.floor i) D (H i) d T F' f j C →
      (s.floor i).Paid d T f j C (fun _ => v.visit (t.turn i))

end Showroom

/-- Absolute receipts for radial donors. -/
def Seller (t : Tree g K B W) (D : Daylight g.setup)
    (H : (i : Index g K) → Legend.Patch (t.scope i)) : Prop :=
  ∀ s : Showroom t, s.Ready D H → ∀ X, ∃ v, s.Sale D H X v

/-! Default short colors. -/
section

omit [GenericKit] [VelocityKit] [Serre.Available]

variable {p : Nat.Primes} {l : g.setup.Scope p}

lemma Iris.short {c : g.clock.Color} (hp : p ∉ g.S₀)
    (h : g.d.Short g.clock c) (r : g.clock.RatLen c) :
    Iris (g := g) p c := by
  refine ⟨h.regular,r,fun j => (h.lt j).le.trans ?_⟩
  have ha : (6:ℝ) ≤ p.val := by exact_mod_cast (g.good hp).large
  have hb := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<4/3 by norm_num)
  have hc := Real.log_le_log (show (0:ℝ)<(4/3)^6 by positivity)
    ((by norm_num : (4/3)^6 ≤ (6:ℝ)).trans ha)
  rw [Real.log_pow] at hc
  unfold FieldSetup.shutter Digit.logP
  linarith

lemma tags_zero (g : Config F) (p : Nat.Primes) :
    g.tags p (g.d.highFold 0).turn = fun _ => FieldSetup.Coil.beta p := by
  funext j
  cases j with
  | inl i =>
    rw [g.tags_inl,Lists.turn_highFold_zero]
    exact Tag.F_zero _
  | inr i => exact isEmptyElim i

lemma bank_eq_plainLag (g : Config F) {p : Nat.Primes} (l : g.setup.Scope p)
    (d : Donor K) (X) :
    g.bankVisit l (Visit.high d 0) X = g.plainLag l 0 X := by
  have colors : g.clock.fold p (g.d.highFold 0) ∘ X = X := by
    funext c j
    unfold Function.comp ClockData.fold ClockData.shift
    refine (add_eq_left.mpr ?_)
    unfold ClockData.extend
    cases j.1 <;> simp [Fold.lag]
  have sides : g.bankSide p (g.d.highFold 0) (g.d.highFold 0) ∘ X = fun _ => false := by
    funext; simp [Config.bankSide]
  unfold Config.bankVisit Config.bank Visit.high Visit.one
  dsimp only
  rw [colors,sides]
  rfl

lemma Tint.plainLag {a} {X : Col → g.clock.Color} {f : Face}
    (h : a = g.slot l)
    (hc : ∀ c ∈ f, Iris (g := g) p (X c)) :
    Tint h X f (g.plainLag l 0 X) := by
  subst a
  refine ⟨hc,fun _ _ => rfl,fun _ _ => rfl,fun j => ?_⟩
  exact congrArg (FieldSetup.Scope.Quake.mk _) (tags_zero _ _)

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree
