module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkCris
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkAway

/-!
# Input for horizontal lift at a finite prime

Closure of two methods:

* Primitive periods at a bounded point on a split semi-abelian variety.
* Two-grade coefficient packet, e.g. higher twists of elliptic coefficients,
  as kernel in a designated sequence.

The latter method doesn't require 1-motive multiplication towers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Matrix Matrix

namespace BSD.P4.Fax
open Common Hodge

namespace Packet
variable {p ℓ : Nat.Primes}


open Polynomial

/-- Type I: unramified, rational polynomial relation off 1. -/
structure Flat (V : CRep ℚ_[ℓ] (Gp p)) (H : Subgroup (Gp p)) (w : Gp p) : Prop where
  unram : ∀ g ∈ H, g ∈ localInertia ℚ_[p] → V.ρ g = 1
  rational : ∃ P : ℚ[X], P.eval 1 ≠ 0 ∧
    aeval (V.ρ (w⁻¹)) (P.map (algebraMap ℚ ℚ_[ℓ])) = 0

/-- Type II: two unramified grades with scalar rational action ≠ 0, 1. -/
structure Fold (V : CRep ℚ_[ℓ] (Gp p)) (H : Subgroup (Gp p)) (w : Gp p) where
  U : Submodule ℚ_[ℓ] V
  stable : ∀ g ∈ H, ∀ x ∈ U, V.ρ g x ∈ U
  unram₁ : ∀ g ∈ H, g ∈ localInertia ℚ_[p] → ∀ x ∈ U, V.ρ g x = x
  unram₂ : ∀ g ∈ H, g ∈ localInertia ℚ_[p] → ∀ x, V.ρ g x - x ∈ U
  bot : ℚ
  top : ℚ
  bot₀ : bot ≠ 0
  bot₁ : bot ≠ 1
  top₀ : top ≠ 0
  top₁ : top ≠ 1
  bot_act : ∀ x ∈ U, V.ρ (w⁻¹) x = (bot : ℚ_[ℓ]) • x
  top_act : ∀ x, V.ρ (w⁻¹) x - (top : ℚ_[ℓ]) • x ∈ U


def Good (V : CRep ℚ_[ℓ] (Gp p)) : Prop :=
  ∃ H : Subgroup (Gp p), IsOpen (H : Set (Gp p)) ∧
    ∀ w ∈ H, ∀ d : ℤ, 4 ≤ d → localDegreeMap ℚ_[p] w = ZHat.gen ^ d →
      Flat V H w ∨ Nonempty (Fold V H w)

end Packet

/-- Packet criterion on a coefficient, on a potential-decomposition subgroup. -/
def PacketAt (Y : Coeff) (p ℓ : Nat.Primes) : Prop :=
  Packet.Good (Y.atPrime p ℓ).V

def HighSeed {A : Primary} (π : A ⟶ Primary.unit) (p : Nat.Primes) : Prop :=
  ∃ (Y : Primary) (i : Y ⟶ A), Coeff.Designated i.hom π.hom ∧
    ∀ᶠ ℓ in cofinite, PacketAt Y.obj p ℓ

inductive SeedCert (p : Nat.Primes) :
    {A : Primary} → (A ⟶ Primary.unit) → ((ℓ : Nat.Primes) → A.obj.ι → ℚ_[ℓ]) → Prop
  | low {Y : GS ℚ} [Y.IsSplitSemiAV] (M : OneMotive Y .one)
      (h : M.point () ∈ Y.boundedAt p) :
      SeedCert p (A := M.primary) ⟨M.π⟩ (fun ℓ => M.primAway p ℓ ())
  | high {A} {π : A ⟶ Primary.unit} {v} (h : HighSeed π p) : SeedCert p π v


/-- Proposed local period column. -/
structure FormIn (A : Primary) (p : Nat.Primes) where
  v (ℓ : Nat.Primes) : A.obj.ι → ℚ_[ℓ]
  fixed : ∀ ℓ ≠ p, ∀ g, (A.obj.atPrime p ℓ).V.ρ g (v ℓ) = v ℓ
  integ : ∀ᶠ (ℓ : Nat.Primes) in cofinite, ∀ i, ∃ z : ℤ_[ℓ], (z : ℚ_[ℓ]) = v ℓ i
  period : Cris (base p) (A.obj.localRep p).V
  phi : Cris.phi (base p) _ period = period

variable {A B : Primary} {p : Nat.Primes}

def ResidualAt (π : A ⟶ Primary.unit) (p ℓ : Nat.Primes) : Prop :=
  ℓ ≠ p ∧ ∀ x : A.obj.ι → ZMod (ℓ.val ^ 1),
    π.hom.matrix.castInt _ *ᵥ x = 0 →
    (∀ g, ((A.obj.atPrime p ℓ).act g).map (PadicInt.toZModPow 1) *ᵥ x = x) → x = 0

namespace FormIn

structure Unitary (x : FormIn A p) (π : A ⟶ Primary.unit) : Prop where
  proj : ∀ ℓ ≠ p, (π.hom.matrix.castInt ℚ_[ℓ] *ᵥ x.v ℓ) () = 1
  period_proj : (Cris.map (base p) (π.hom.localV p) x.period).val =
    Periods.pure p _ (Pi.single () 1)

structure Align (x : FormIn A p) (y : FormIn B p) (f : A.obj ⟶ B.obj) : Prop where
  away : ∀ ℓ ≠ p, f.matrix.castInt _ *ᵥ x.v ℓ = y.v ℓ
  here : Cris.map (base p) (f.localV p) x.period = y.period

/-- Closure rules for finite horizontal lift. Present by seeds (residual test
and seed may use *different* coefficient primes), and by diagrams. In
`collect` the two reporting maps must jointly give a designated inclusion,
when linearly combined via some postcompositions. In `down` the reporting map
has a left inverse up to a scalar. -/
inductive Safe : {A : Primary} → FormIn A p → Prop
  | atomic {A : Primary} {x : FormIn A p} {π} (u : x.Unitary π)
      (r : ∃ ℓ, ResidualAt π p ℓ) (cert : SeedCert p π x.v) :
      Safe x
  | post {A B : Primary} {x : FormIn A p} {y : FormIn B p} {f}
      (h : Safe x) (a : x.Align y f) :
      Safe y
  | down {A B : Primary} {x : FormIn A p} {y : FormIn B p} {f}
      (h : Safe y) (a : x.Align y f) (g : B.obj ⟶ A.obj)
      {k : ℕ} (pos : 0 < k) (tr : f ≫ g = k • 𝟙 A.obj) :
      Safe x
  | collect {A B C : Primary} {x : FormIn A p} {y : FormIn B p} {z : FormIn C p} {f g}
      (hy : Safe y) (hz : Safe z) (a : x.Align y f) (b : x.Align z g)
      (D E : Primary) (v : B.obj ⟶ D.obj) (w : C.obj ⟶ D.obj) (q : D.obj ⟶ E.obj)
      (k : Coeff.Designated ((f ≫ v) + (g ≫ w)) q) :
      Safe x

end FormIn

/-- Local period input for finite horizontal lift with projection to unit. -/
structure Input (π : A ⟶ Primary.unit) (p : Nat.Primes) extends FormIn A p where
  unitary : toFormIn.Unitary π
  safe : toFormIn.Safe

variable {π : A ⟶ Primary.unit}

lemma Input.proj (x : Input π p) (ℓ) (e : ℓ ≠ p) :
    (π.hom.matrix.castInt ℚ_[ℓ] *ᵥ x.v ℓ) () = 1 :=
  x.unitary.proj ℓ e

lemma Input.period_proj (x : Input π p) :
    (Cris.map (base p) (π.hom.localV p) x.period).val =
      Periods.pure p _ (Pi.single () 1) :=
  x.unitary.period_proj

abbrev Input.atomic (x : FormIn A p) (u : x.Unitary π)
    (r : ∃ ℓ, ResidualAt π p ℓ) (cert : SeedCert p π x.v) :
    Input π p :=
  ⟨x,u,.atomic u r cert⟩


/-- Input of a bounded point. -/
@[instance_reducible] def Input.low {Y : GS ℚ} [Y.IsSplitSemiAV]
    (M : OneMotive Y .one) (p : Nat.Primes) (h : M.point () ∈ Y.boundedAt p) :
    Input (A := M.primary) ⟨M.π⟩ p :=
  .atomic {
    v ℓ := M.primAway p ℓ ()
    fixed ℓ _ g := M.primAway_fixed p ℓ () g
    integ := by
      filter_upwards [M.eventually_coe_primAwayInt p] with ℓ e i
      exact ⟨M.primAwayInt p ℓ () i,congrFun (e () h) i⟩
    period := M.primCris p ()
    phi := M.phi_primCris p ()
  } {
    proj ℓ e := by
      change ((M.projMat ℤ).castInt _ *ᵥ M.primAway p ℓ ()) () = _
      rw [OneMotive.castInt_projMat, OneMotive.mulVec_projMat, M.proj_primAway p ℓ e h,
        Pi.single_eq_same]
    period_proj := M.π_primCris p h
  } (by
    obtain ⟨q,ne,k⟩ := ((eventually_cofinite_ne p).and
      (M.eventually_fixed_ext_mod p)).exists
    refine ⟨q,ne,fun v hv e => k 1 v 0 ?_ e (fun _ => mulVec_zero _)⟩
    rw [map_zero]
    change (M.projMat ℤ).castInt _ *ᵥ v = 0 at hv
    rwa [OneMotive.castInt_projMat,OneMotive.mulVec_projMat] at hv
  ) (.low M h)

end BSD.P4.Fax

end OAI.NumberTheory.BirchSwinnertonDyer
