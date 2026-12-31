module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Carpet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Mixed
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# PP conditions for a pair

The slots need not be literal intersections of the tests; instead
they are approximated from above by finite-run tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Spike Script ED Filter Topology

variable {D P : Type} [AddCommGroup P] (c : Catalog D P)

section

variable {L : Type} [Lattice L] [OrderTop L]
    (W : (Bool → P) → L)

def wall (p : Bool → P) (x : P × P) :=
  W (p - Pi.single false x.1) ⊔ W (p - Pi.single true x.2)

def tests (d : D) (u : Finset (P × P)) : Finset (P × P) := by
  classical exact u.filter (fun x => c.Test d x.1 x.2)

def sieve (d : D) (p : Bool → P) (u : Finset (P × P)) :=
  W p ⊓ (c.tests d u).inf (wall W p)

omit [AddCommGroup P] in
@[simp] lemma mem_tests {x : P × P} {d : D} {u : Finset (P × P)} :
    x ∈ c.tests d u ↔ x ∈ u ∧ c.Test d x.1 x.2 :=
  by classical exact Finset.mem_filter

omit [AddCommGroup P] in
lemma tests_eq {d : D} {u : Finset (P × P)} (h : ∀ x ∈ u, c.Test d x.1 x.2) :
    c.tests d u = u := Finset.ext fun _ => c.mem_tests.trans (and_iff_left_of_imp (h _))

lemma le_sieve {d : D} {p : Bool → P} {u : Finset (P × P)} {a : L} :
    a ≤ c.sieve W d p u ↔ a ≤ W p ∧ ∀ x ∈ u, c.Test d x.1 x.2 → a ≤ wall W p x := by
  simp [sieve, le_inf_iff, Finset.le_inf_iff]

lemma sieve_anti (d : D) (p : Bool → P) : Antitone (c.sieve W d p) := by
  intro u v h
  have h' := (c.le_sieve W (d := d) (p := p) (u := v)).mp (le_refl _)
  exact (c.le_sieve W).mpr ⟨h'.1, fun _ hx => h'.2 _ (h hx)⟩

lemma sieve_empty (d : D) (p : Bool → P) : c.sieve W d p ∅ = W p := by
  apply eq_of_forall_le_iff
  simp [le_sieve]

end

section

variable {L : Type} [CompleteLattice L]
    (W : (Bool → P) → L)

lemma z_sieves (d : D) (p : Bool → P) :
    c.z W d p = ⨅ u, c.sieve W d p u := by
  apply eq_of_forall_le_iff
  intro a
  rw [le_z_iff, le_iInf_iff]
  simp_rw [le_sieve]
  exact ⟨fun h _ => ⟨h.1, fun _ _ => h.2 _ _⟩, fun h =>
    ⟨(h ∅).1, fun x y => (h {(x, y)}).2 _ (Finset.mem_singleton_self _)⟩⟩

lemma z_le_sieve (d : D) (p : Bool → P) (u) : c.z W d p ≤ c.sieve W d p u := by
  rw [z_sieves]
  exact iInf_le _ _

end

variable {K V : Type} [CommRing K]
variable {X : Type} [AddCommGroup X] [Module K X]

/-- Seams `Z` realized as limits of the sieve net from above. -/
structure Arrives (a : Carpet K X) (W : (Bool → P) → AddSubgroup X)
    (Z : D → (Bool → P) → AddSubgroup X) : Prop where
  nice {d} : c.Good d → ∀ p, a.Nice (Z d p)
  le {d} : c.Good d → ∀ p u, Z d p ≤ c.sieve W d p u
  limit {d} : c.Good d → ∀ p,
    Tendsto (fun u => a.size (c.sieve W d p u)) atTop (𝓝 (a.size (Z d p)))

variable [Preorder P] [Division] [TorsionData]

/-- Sharpness and mixed bounds for a PP pair model extended by limiting seams. -/
structure Volume (μ : MixedRate D V) (a : Carpet K X)
    (W : (Bool → P) → AddSubgroup X)
    (Z : D → (Bool → P) → AddSubgroup X)
    (Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X)) (f : ℝ) : Prop where
  arrives : c.Arrives a W Z
  sharp : c.Sharp W Z a.size f
  mixed : c.Mixed μ a.rank (fun d p => Z d p) Γ f

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
