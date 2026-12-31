module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Ink

/-!
# Partial K recipes used in trading

A stage consists of
* a list of legal K-stock inputs, in labeled positions (`Root`);
* a stack `A` with varying scale assignments compatible with an
  open recipe (`Made`). The stack will control the recipe's expense
  through the zero-control plate. Its badge provides an upper bound
  for the recipe budget by the stage price. The nonzero control is used
  to maintain this bound as the recipe evolves.

For now, no ports are marked as outputs; rather, we will maintain a
cast of live actors, stopping wherever we please to use them at actual
new ports via `Delivers`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue}

/-- K economy interface. -/
structure Teller (V : Venue) where
  P : File V → Prop
  rigid : Bool
  h : Bundle V → ℝ
  h_nonneg (u) : 0 ≤ h u
  h_phi {u} : Generated P u.file → h u ≤ u.file.phi
  admit : AdmitsBundles P rigid
  deliver : Delivers P rigid h

structure Load (T : Teller V) where
  I : Type
  [finite : Fintype I]
  u : I → Bundle V
  legal (i) : Generated T.P (u i).file

attribute [instance] Load.finite

variable {T : Teller V} {m : ℕ}

abbrev Load.frame (x : Load T) := Literal.Step.base x.u

/-- Family of slot assignments for the inputs. -/
structure Past (x : Load T) (m : ℕ) where
  wire (i : x.I) : ℕ → (x.u i).file.A.C → ℕ
  real (i g) : (x.u i).file.A.Realizes (wire i g)
  early (i g c) : wire i g c < m

namespace Past
variable {x : Load T} (p : Past x m)

def assign (g : ℕ) (c : x.frame.C) : ℕ := p.wire c.1 g c.2

def Complete := ∀ r, x.frame.Realizes r →
  ∃ g, ∀ i j, p.assign g i < p.assign g j ↔ r i < r j

lemma finite (i) : (Set.range (p.wire i)).Finite := by
  refine (Set.finite_range (fun f : (x.u i).file.A.C → Fin m =>
    fun c => (f c).val)).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨fun c => ⟨_,p.early i g c⟩,rfl⟩

end Past

/-- Label and position assignments for the inputs. -/
structure Root {x : Load T} (p : Past x m) (L : Type) where
  proj : L ≃ ∀ i, (x.u i).file.L
  pos : x.I → Clock
  late (i) : TailClock m (pos i)

namespace Load
variable (x : Load T)

def cap := ∑ i, (x.u i).file.cap

/-- Deduction from the raw badge price (where we count no
input height discounts). -/
def discount := ∑ i, ((x.u i).file.phi - T.h (x.u i))

lemma discount_nonneg : 0 ≤ x.discount :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (T.h_phi (x.legal _))

end Load

variable {x : Load T} {p : Past x m} {L : Type}

namespace Root
variable (R : Root p L)

def pr (i) (a : L) := R.proj a i

def code : Code L := ⨆ i, (x.u i).port.code.pull (R.pr i)

variable [Finite L]

/-- Plate from inputs alone. -/
def scene : Raster V L := fun σ =>
  ⨆ i, (((mix (fun g => (x.u i).page (p.wire i g))) σ).vert
    ((R.pos i).read σ)).pull (R.pr i)

end Root

variable [Finite L]

def Made (R : Root p L) (A : Stack V L) (c : ℝ) :=
  ∃ s C d H, Ink m R.code s C ∧ plate A = R.scene ⊔ s ∧ x.cap + C ≤ H ∧
    Badge A d H (c + x.discount)

/-- A stage at price c. -/
structure Paid (R : Root p L) (A : Stack V L) (c : ℝ) : Prop where
  made : Made R A c
  complete : p.Complete

variable {R : Root p L} {A : Stack V L} {c : ℝ}

lemma Made.cost (h : Made R A c) {c'} (le : c ≤ c') : Made R A c' :=
  let ⟨_,_,_,_,a,b,g,k⟩ := h
  ⟨_,_,_,_,a,b,g,k.cost (by gcongr)⟩

namespace Paid
variable (h : Paid R A c)
include h

lemma cost {c'} (le : c ≤ c') : Paid R A c' :=
  ⟨h.made.cost le,h.complete⟩

lemma budget : Budget A (c + x.discount) :=
  let ⟨_,_,_,_,_,_,_,k⟩ := h.made
  ⟨_,_,k⟩

lemma sound : Sound A := h.budget.sound

variable {P : Piece V L} {n : ℕ} {fee : ℝ}

lemma attach_gain (a : Affordable A P n fee)
    (ink : Ink m R.code (fun σ => P (σ,σ n)) fee)
    (F : Finset Nat.Primes) (g : Nat.Primes → ℝ)
    (hg : ∀ q ∈ F, Reaches through
      (fun σ => (attach A P n σ 0).loss q - (A σ 0).loss q) (g q)) :
    Paid R (attach A P n) (c + fee - ∑ q ∈ F, g q) := by
  obtain ⟨_,_,_,_,i,e,l,k⟩ := h.made
  exact ⟨⟨_,_,_,_,i.sup ink,by rw [← sup_assoc,← e]; rfl,
    by rw [← add_assoc]; exact add_le_add l le_rfl,
    (a.badge_gain k F g hg).cost (by linarith)⟩,h.complete⟩

lemma attach (a : Affordable A P n fee)
    (ink : Ink m R.code (fun σ => P (σ,σ n)) fee) :
    Paid R (attach A P n) (c + fee) := by
  simpa using h.attach_gain a ink ∅ 0 (by simp)

end Paid

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
