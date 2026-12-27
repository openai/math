module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia.Compact
public import Mathlib.RepresentationTheory.Invariants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ALog

/-!
# Lattice count by the Frobenius sequence
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away
open Common CRep Modular Inertia

variable {p q : Nat.Primes}

section
variable {R : Type} [CommRing R] (T : CRep R (Gq q))

abbrev glen : Submodule R T := Inertia.V T

lemma mem_glen (x : T) : x ∈ glen T ↔ ∀ g ∈ Iq q, T.ρ g x = x :=
  ⟨fun h g hg => h ⟨g,hg⟩, fun h g => h g g.2⟩

def stream : Representation R (Gq q) (glen T) := T.ρ.toInvariants (Iq q)

/-- Identity minus geometric Frobenius on invariants. -/
def ledge : Module.End R (glen T) := 1 - stream T (Fq q)⁻¹

lemma ledge_range : LinearMap.range (ledge T) = LinearMap.range (first T) := by
  let u := stream T (Fq q)
  have surj := ((Module.End.isUnit_iff u).mp ((Group.isUnit _).map _)).2
  have e (x) : ledge T (u x) = first T x := by
    rw [ledge, LinearMap.sub_apply, Module.End.one_apply, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    exact Subtype.ext (val_first T x).symm
  refine le_antisymm ?_ (by rintro _ ⟨x,rfl⟩; exact ⟨_,e x⟩)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := surj x
  exact ⟨_,(e y).symm⟩

end

variable (T : CRep ℤ_[p] (Gq q)) [Module.Finite ℤ_[p] T] [IsModuleTopology ℤ_[p] T]

lemma count (u : IsUnit (q.val : ℤ_[p])) :
    Nat.card T.H1 = Nat.card (glen T ⧸ LinearMap.range (ledge T)) *
      Nat.card (LinearMap.ker (weir T)) := by
  obtain ⟨a,_,h,k,l,_⟩ := tight_sequence T u
  rw [← Nat.card_congr T.h1Equiv.toEquiv,
    (LinearMap.ker (neck T)).card_eq_card_quotient_mul_card,
    Nat.card_congr (neck T).quotKerEquivRange.toEquiv, k.linearMap_ker_eq,
    ledge_range, ← h.linearMap_ker_eq, l.linearMap_ker_eq, Nat.card_congr a.quotKerEquivRange.toEquiv]

lemma balance (hne : p ≠ q)
    (h : Finite (glen T ⧸ LinearMap.range (ledge T)))
    (k : Finite (LinearMap.ker (weir T))) :
    (alog p T.H1 : ℤ) - alog p (T.H 2) =
      alog p (glen T ⧸ LinearMap.range (ledge T)) -
        ((alog p ((T ⧸ T.soot) ⧸ LinearMap.range (weir T)) : ℤ) -
          alog p (LinearMap.ker (weir T))) := by
  have u : IsUnit (q.val : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes p.2 q.2).mpr (fun e => hne (Subtype.ext e))))
  rw [alog_congr p (top_iso T u).some.toEquiv]
  unfold alog
  rw [count T u, padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne']
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away
