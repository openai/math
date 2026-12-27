module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Cochain
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Prescribing layer depths and coefficient tests

The conditions use arithmetic data (calibration in a separate file) but do not
require section data, cohomological lengths, or successful-test oracles. One can
use them in the following order:

1. Set the compact degree d to be recovered: through 2 or 3 before saving, 3 after.
2. Safe level to save an axis (d = 2): can take a product of cyclotomic layers,
   uniformly for fixed annihilator and action field.
3. Global tests for the largest compact pieces in degree d. Easy for d = 3.
   In degree 2 a Picard-class killing extension is used.
4. Local tests for local pieces in degree d−1 (also on inputs used in global tests).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers

open Impact

abbrev Level (G : Type) [Group G] [TopologicalSpace G] :=
  OpenNormalSubgroup G

/-- No prime divisors outside S; implies e ≠ 0. -/
def Weight (S : Finset Nat.Primes) (e : ℕ) : Prop :=
  ∀ p : Nat.Primes, p.val ∣ e → p ∈ S

/-- How far to go up the cyclotomic towers. -/
abbrev Lease (S : Finset Nat.Primes) :=
  {p : Nat.Primes // p ∈ S} → ℕ

variable {G : Type} [Group G] [TopologicalSpace G] {S : Finset Nat.Primes}

def Within (e : ℕ) (l : Lease S) : Prop :=
  ∀ p, l p ≠ 0 → p.val.val ∣ e

def Supported (S : Finset Nat.Primes) (M : Coeff G) : Prop :=
  Weight S (Nat.card M.B)

def Split (e : ℕ) (H : Level G) (M : Coeff G) : Prop :=
  (∀ x : M.B, e • x = 0) ∧
  ∀ g ∈ H, ∀ x : M.B, M.act g x = x

def Depth (e : ℕ) (H : Subgroup G) (N : Level G) : Prop :=
  e ∣ Nat.card (H.map (QuotientGroup.mk' N.toSubgroup))

/-- Kill crossed homomorphisms, for example into roots of unity. -/
def Clears {e : ℕ} (χ : G →ₜ* (ZMod e)ˣ) (H N : Level G) : Prop :=
  N ≤ H ∧
  ∀ f : H.toSubgroup → ZMod e, Continuous f →
    (∀ g h, f (g * h) = f g + (χ g.val).val * f h) →
    ∀ g, g.val ∈ N → f g = 0

variable {V Q : Type} [Group Q] [TopologicalSpace Q] {D : V → Type}
  [∀ v, Group (D v)] [∀ v, TopologicalSpace (D v)]

structure Tableau (S : Finset Nat.Primes) (loc : ∀ v, D v →ₜ* Q) where
  arch : V → Prop
  /-- Cyclotomic at supported exponents (other entries unused). -/
  mu (e : ℕ) : Q →ₜ* (ZMod e)ˣ
  /-- Cyclotomic at positive exponents. -/
  nu (v : V) (e : ℕ) : D v →ₜ* (ZMod e)ˣ
  /-- Class number at each finite level. -/
  size : Level Q → ℕ
  lease : Lease S → Level Q

namespace Tableau

variable {loc : ∀ v, D v →ₜ* Q} (t : Tableau S loc)

/-- Sufficient local degrees above H for all finite places in the problem. -/
def Deep (e : ℕ) (H N : Level Q) : Prop :=
  ∀ v, ¬ t.arch v → Depth e (H.toSubgroup ⊓ (loc v).toMonoidHom.range) N

def Prepared (e : ℕ) (H : Level Q) (M : Coeff Q) : Prop :=
  Weight S e ∧ Split e H M ∧
  (∀ g ∈ H, t.mu e g = 1) ∧
  (∀ g ∈ H, t.mu 4 g = 1)

/-- Safe to save an axis. -/
def Safe (M : Coeff Q) (N : Level Q) : Prop :=
  ∃ e H, t.Prepared e H M ∧ t.Deep e H N

/-- Prescription to attain the greatest compact piece by table test.

In degree 3 no archimedean condition or local degrees needed.
In degree 2 first specify splitting and sufficient local degrees (J).
Then kill Picard classes: one can adjoin roots for principal powers of ideals —
take all crossed characters at exponent e ^ (class number), so one allows
the principal powers to be unit ideal too. -/
def GlobalTest (d : ℤ) (M : Coeff Q) (N : Level Q) : Prop :=
  if d = 2 then
    ∃ e H J, t.Prepared e H M ∧ t.Deep e H J ∧ J ≤ H ∧
      Clears (t.mu (e ^ t.size J)) J N
  else
    ∃ e H, Weight S e ∧ Split e H M ∧
      (∀ g ∈ H, t.mu e g = 1) ∧ Depth e H.toSubgroup N

/-- Prescription to attain the greatest local piece.

At infinity one just takes all the way up. At finite places:
in local degree 2, arrange enough depth; in local degree 1, kill Kummer classes
on the splitting field. -/
def LocalTest (d : ℤ) (v : V) (M : Coeff (D v)) (N : Level (D v)) : Prop :=
  (t.arch v → N.toSubgroup = ⊥) ∧
  (¬ t.arch v → ∃ e H, e ≠ 0 ∧ Split e H M ∧
    (∀ g ∈ H, t.nu v e g = 1) ∧
    (if d = 2 then Clears (t.nu v e) H N else Depth e H.toSubgroup N))

structure Supply : Prop where
  archFaithful (v) : t.arch v → Function.Injective ((t.mu 4).comp (loc v))
  /-- Spend k units at p by using the cyclotomic character mod p^(k+2)
  raised to p(p−1); k = 0 thus gives no contribution from p. -/
  cyclo (l) (g) : g ∈ t.lease l ↔
    ∀ p : {p : Nat.Primes // p ∈ S},
      t.mu (p.val.val ^ (l p + 2)) g ^ (p.val.val * (p.val.val - 1)) = 1
  cyclic (l) : IsCyclic (Q ⧸ (t.lease l).toSubgroup)
  anti : Antitone t.lease
  deep (e) (H) : Weight S e → ∃ l, Within e l ∧ t.Deep e H (t.lease l)
  clears (e) (H) : Weight S e → ∃ N, Clears (t.mu e) H N
  clearsLocal (v e H) : e ≠ 0 → ∃ N, Clears (t.nu v e) H N
  depthLocal (v e) (H : Level (D v)) :
    ¬ t.arch v → e ≠ 0 → ∃ N, Depth e H.toSubgroup N

  safe_mono {M N N'} : t.Safe M N → N' ≤ N → t.Safe M N'
  exists_safe (M) : Supported S M →
    ∃ l, Within (Nat.card M.B) l ∧ t.Safe M (t.lease l)
  exists_globalTest (d M) : Supported S M → ∃ N, t.GlobalTest d M N
  exists_localTest (d v M) : ∃ N, t.LocalTest d v M N

end Tableau

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers
