module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage.Plain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.SeasonValid

/-! D Authority interpreted as winning its season at every width. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage

open CategoryTheory.Langlands

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary
variable {I : Type} {U : UFrame I} (v : t.Voyage l y U)

abbrev validPlain (m : I → Cabin) (p : t.bids (v.fx m) v.z v.A) (r : ℝ) (e : I → ℝ) :=
  Ordinary.Valid U (v.plain e).P (v.plain e).D r ((v.plain e).lineup m)
    (fun i => genRed (e i) (p i))

lemma auth_iff (m) (p) (r : ℝ) :
    t.Auth U (v.fx m) v.z v.A r p ↔ ∀ e, (∀ i, 1 ≤ e i) → v.validPlain m p r e := by
  simp only [validPlain,v.plain_lineup]
  change _ ↔ ∀ e, (∀ i, 1 ≤ e i) →
    (v.mcap m).WinAward U (v.mtier m) r e ((v.mcap m).reads e p)
  exact ⟨fun h _ he => Award.win h (.of_forall fun i => zero_le_one.trans (he i)),
    fun h => award_of_win h⟩

lemma reissue (m : I → Cabin) (j : ∀ i, (m i : Cabin).Reindex (v.core i))
    {p : t.bids v.x v.z v.A} {q : t.bids (v.fx m) v.z v.A} {r}
    (h : ∀ᶠ i in U.f, t.ReplaysFG (v.x i) (j i) (p i) (q i))
    (hp : t.Auth U v.x v.z v.A r p) :
    t.Auth U (v.fx m) v.z v.A r q := by
  refine (v.auth_iff m q r).mpr fun e he => ?_
  have pos i := zero_lt_one.trans_le (he i)
  exact (v.plain_fair pos).replay_valid v.core m j
    (h.mono fun i h => h _ (he i)) ((v.auth_iff v.core p r).mp hp e he)

lemma clear {p : t.bids v.x v.z v.A} {r} {w}
    {q : ∀ j : Host.Loft v.x, FCut d (loc B S v.z v.A j.1)}
    (h : Host.LoftStays U v.f v.x w)
    (hq : FAuth d (Host.loft U v.x) (Host.loftFloors v.x w)
      (fun j => v.z j.1) v.A r q)
    (tie : ∀ᶠ i in U.f, p i = t.combine (v.x i) (fun j => q ⟨i,j⟩)) :
    t.Auth U v.x v.z v.A r p := by
  refine (v.auth_iff v.core p r).mpr fun e he => ?_
  have pos i := zero_lt_one.trans_le (he i)
  have award := Award.win (d := fun j => e j.1) hq (.of_forall fun j => (pos j.1).le)
  refine (v.plain_fair pos).air_valid v.core
    (k := fun j => genRed (e j.1) (q j)) ?_ ((v.plain_air pos h).symm.valid award)
  filter_upwards [tie] with i ht
  rw [ht]
  exact (t.scene (v.x i).1.a _).double.genRed_genStitch _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
