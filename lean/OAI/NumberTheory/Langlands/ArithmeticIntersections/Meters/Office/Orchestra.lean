module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.CastList
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Stereo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SolarCharge

/-!
# Circuit diagram using a speaker sequence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [HaveSun]

namespace Office
open Decks

variable {o : Office d}

abbrev bundle (o : Office d) := o.A.asB.bdl
abbrev Lats (o : Office d) (p : Nat.Primes) := (B.prime p).Lat o.bundle

abbrev spec (B : Base) [Full B.R] (p : Nat.Primes) := (B.prime p).canSpec

def mesh (s : ℕ) := 1 / (s+1 : ℝ)

structure Orchestra (o : Office d) where
  T (s : ℕ) : Speakers o.bundle

/-- Background arrow. -/
abbrev Circuit (o : Office d) :=
  ∀ s, (o.V.story.Word s × o.V.story.Word s) → Mor o.bundle.inB o.bundle.inB

abbrev highpay (o : Office d) (J : ℝ) (s : ℕ) :=
  scale s * rayHeat (S := Generic B) o.f J

namespace Orchestra

variable (u : o.Orchestra)

structure Plays : Prop where
  sound (s) : (u.T s).Sound o.g.R
  hit (s) : Hits (spec B) (u.T s).s o.g.R (mesh s) o.f
  aim (s) : Hits (spec B) (u.T s).t o.g.R (mesh s) o.y

@[instance_reducible] def wires (c : o.Circuit) : d.c.Wires o.V.story :=
  fun J s =>
    let H := scale s * J
    { support := (u.T s).bass (d.c.S s) (c s) H
      long := (u.T s).plain (d.c.S s) (c s) H
      short := (u.T s).short (d.c.S s) (c s) H o.g.κ
      base := o.highpay J s }

variable (p : Nat.Primes)

@[instance_reducible] def bassLow : o.StringSet p := fun s =>
  ⟨(u.T s).inlet p o.g.z, high ((u.T s).s.bass p o.g.z)⟩

@[instance_reducible] def bassHigh : o.StringSet p := fun s =>
  ⟨low ((u.T s).t.bass p o.g.z), (u.T s).outlet p o.g.z⟩

@[instance_reducible] def lead (h : ℝ) (s : ℕ) := Crate.canonical ((u.T s).s.plain p h)

@[instance_reducible] def follow (s : ℕ) := Crate.canonical ((u.T s).t.plain p 1)

@[instance_reducible] def plainLow (h : ℝ) : o.StringSet p := fun s =>
  (u.lead p h s).reed

@[instance_reducible] def plainHigh : o.StringSet p := fun s =>
  (u.follow p s).reed

end Orchestra

structure GoodReed {p : Nat.Primes} (r : Reed (Harp.port p o.A)) : Prop where
  inlet : Bundle.BoundedSlopes r.inlet.port
  outlet : Bundle.BoundedSlopes r.outlet.port

def GoodSong (r : o.StringSet p) (a : o.P) : Prop :=
  (∀ s, GoodReed (o := o) (r s)) ∧ Sings r a

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
