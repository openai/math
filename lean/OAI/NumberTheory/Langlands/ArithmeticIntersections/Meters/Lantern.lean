module

public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Volume
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Shelf

/-!
# Looking at a sample display through the raw scenes

Abstract "raw spot" (Lantern) bundles a local system recovered by scanning a
film at drawer index n; m is the heater level, an additional parameter.
Used as presentation of *any* one choice of the spot parameters in the actual
raw systems. A SweepSpot in the broader manuscript vocabulary might be called
a raw point at one measured place.

Sharing this small API helps separate proving algebraic distance rules for
the clips from proving that we can use the raw systems simultaneously.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Measurements ProbabilityTheory
open scoped SG

abbrev Draw (n : ℕ) := Drawer n.factorial
abbrev Bank (n : ℕ) := Shelf (Draw n)

/-- One raw spot. -/
structure Lantern (p : Nat.Primes) where
  m : ℕ
  n : ℕ
  ear : Ear p
  C : Ac.{0}
  [tensor : Tensor C]
  [rows : Rows C]
  L : LabelCat C (Bank n)
  [law : L.Law]
  w : Stand L ear.r
  k : w.film.price.Recovery

attribute [instance] Lantern.tensor Lantern.rows Lantern.law

/-- Centered Gaussian pair displacement. -/
def Snow {C : Ac.{0}} [Tensor C] [Rows C]
    {T : LMS C} {A : Row C} (x y : T A) : Prop :=
  displacement x y = gaussianReal 0 (dist x y ^ 2).toNNReal

namespace Lantern

variable {p : Nat.Primes} (j : Lantern p)

abbrev S : LMS j.L.cat := j.k.S

abbrev Space (s : Bank j.n) := j.S (j.L.sensorRow s)

def base (s : Bank j.n) : j.Space s :=
  j.w.mark j.k _ (j.ear.r.base j.m s)

def Painted (s : Bank j.n) (x : j.ear.r.Clip s.flat) (y : j.Space s) : Prop :=
  j.w.mark j.k _ x = y


def couple {s t : Bank j.n} (x : j.Space s) (y : j.Space t) : j.Space (s ⋄₉ t) :=
  j.S.act (j.L.sensorMul s t) (j.S.mul x y)

def wire {s t : Bank j.n} (g : GA s t) (x : j.Space s) : j.Space t :=
  j.S.act (j.L.sensorMap g) x

/-- Good spot, for the purposes of Stage calculations. -/
structure Shines : Prop where
  scans : j.w.Scans j.k
  pure : j.S.Pure
  conv : j.S.Convolution
  agree (s : Bank j.n) {x y : j.ear.r.Clip s.flat}
      (hx : j.ear.r.Tame Epoch.norming x) (hy : j.ear.r.Tame Epoch.norming y)
      (h : ∀ᶠ z in haze.f, x z = y z) :
    j.w.mark j.k s x = j.w.mark j.k s y

/-- Loose envelope for the spot filters. Spot-goodness is always included. -/
def sky (U : UFrame ℕ) (p : Nat.Primes) : Filter (Lantern p) where
  sets := {A | ∀ᶠ m : ℕ in atTop, ∀ᶠ n in U.f,
    ∀ j : Lantern p, j.m = m → j.n = n → j.Shines → j ∈ A}
  univ_sets := .of_forall fun _ => .of_forall fun _ _ _ _ _ => trivial
  sets_of_superset h e := Filter.Eventually.mono h fun _ hm =>
    hm.mono fun _ hn j a b c => e (hn j a b c)
  inter_sets h k := (Filter.Eventually.and h k).mono fun _ ⟨hm,km⟩ =>
    (hm.and km).mono fun _ ⟨hn,kn⟩ j a b c => ⟨hn j a b c, kn j a b c⟩



variable (U : UFrame ℕ) (p : Nat.Primes)

lemma sky_ev (q : Lantern p → Prop) :
    (∀ᶠ j in sky U p, q j) ↔
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in U.f, ∀ j : Lantern p,
      j.m = m → j.n = n → j.Shines → q j :=
  Iff.rfl

lemma sky_shines : ∀ᶠ j in sky U p, j.Shines :=
  (sky_ev ..).mpr (.of_forall fun _ => .of_forall fun _ _ _ _ hj => hj)

lemma sky_m : Tendsto m (sky U p) atTop := by
  intro s h
  apply (sky_ev ..).mpr
  filter_upwards [h] with m hm
  exact .of_forall fun _ _ e _ _ => Set.mem_preimage.mpr (e.symm ▸ hm)

lemma sky_M : Tendsto (fun j => (j.m : ℝ)) (sky U p) atTop :=
  tendsto_natCast_atTop_atTop.comp (sky_m U p)

lemma sky_n : Tendsto n (sky U p) U.f := by
  intro s h
  apply (sky_ev ..).mpr
  apply Filter.Eventually.of_forall
  intro m
  filter_upwards [h] with n hn j _ e _
  exact Set.mem_preimage.mpr (e.symm ▸ hn)

end Lantern

/-- A point array in the raw systems. -/
abbrev Gleam (p : Nat.Primes) (s : ChainShelf) :=
  (j : Lantern p) → j.Space (s j.n)

def Gleam.base (p : Nat.Primes) (s : ChainShelf) : Gleam p s :=
  fun j => j.base _

/-- The array from a Grant, at fixed time t. -/
def Grant.glimpse {s : ChainShelf} (g : Grant s) (p : Nat.Primes) (t : ℝ) : Gleam p s :=
  fun j => j.w.mark j.k _ (g j.n j.ear.listener j.m t)


variable {p : Nat.Primes} {s : ChainShelf}
open Lantern

abbrev Scripts (p : Nat.Primes) (s : ChainShelf) :=
  (m n : ℕ) → Volume p (s n).flat

def Scripts.project [VerticalSystem] (c : Scripts p s) : Gleam p s :=
  fun j => j.w.mark j.k _ (Volume.openAt (c j.m j.n) j.ear)

structure Affordable [VerticalSystem] (U : UFrame ℕ) (x : Gleam p s) : Prop where
  snow : ∀ᶠ j in sky U p, Snow (j.base _) (x j)
  bound : ∃ D : ℝ, ∀ᶠ j in sky U p, dist (j.base _) (x j) ^ 2 ≤ D
  listed : ∃ c : Scripts p s, ∀ᶠ j in sky U p, x j = Scripts.project c j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
