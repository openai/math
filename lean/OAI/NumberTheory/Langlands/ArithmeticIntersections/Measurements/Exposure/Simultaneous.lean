module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Install
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Common

/-!
# Simultaneous aperture semantics by sections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator OC Filter

universe u

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X]
variable {I : ℕ → Type u}

/-- Through each section: pick one local scene from each fiber I n. -/
structure Family (p : ℕ) [Fact p.Prime] (N : Type) (I : ℕ → Type u) where
  c : (n : ℕ) → I n → LocalScene p N
  U : Ultrafilter ℕ
  hU : U.toFilter ≤ atTop

namespace Family

variable (F : Family p N I)

def window (i : (n : ℕ) → I n) : Window p N :=
  ⟨fun n => F.c n (i n), F.U,F.hU⟩

def Free (v : ∀ n j, Scope (F.c n j).D.data X)
    (x : ∀ n j, Probe (F.c n j).D.data X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F.U, ∀ j, (v n j).Budget (x n j) ε

variable [∀ n, Nonempty (I n)]

theorem Free_iff (v : ∀ n j, Scope (F.c n j).D.data X)
    (x : ∀ n j, Probe (F.c n j).D.data X) :
    F.Free v x ↔ ∀ i : (n : ℕ) → I n,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F.U, (v n (i n)).Budget (x n (i n)) ε := by
  refine ⟨fun h i ε he => (h ε he).mono fun _ g => g _, fun h ε he => ?_⟩
  have this (n) : ∃ j, (v n j).Budget (x n j) ε → ∀ k, (v n k).Budget (x n k) ε := by
    by_cases H : ∀ k, (v n k).Budget (x n k) ε
    · exact ⟨Classical.ofNonempty,fun _ => H⟩
    · obtain ⟨k,hk⟩ := not_forall.mp H
      exact ⟨k,fun g => (hk g).elim⟩
  choose i hi using this
  exact (h i ε he).mono fun n g => hi n g

/-- For simultaneous (*uniform*) freedom at all samples, impose
the profile criteria on every section. -/
theorem uniform_iff (v : ∀ n j, Scope (F.c n j).D.data X)
    (x : ∀ n j, State (F.c n j).D.data X) :
    F.Free v (fun n j => (x n j).val) ↔ ∀ i : (n : ℕ) → I n,
      (F.window i).Free (fun n => (v n (i n)).state) (fun n => x n (i n)) :=
  (F.Free_iff ..).trans (forall_congr' fun i =>
    (Lens.free_iff (w := F.window i) (fun n => v n (i n)) _).symm)

end Family

/-- Price-independent sale in a sequence that implements simultaneously. -/
theorem simultaneous [Process] [Literal.Helpers]
    (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop)
    {s : ℕ → Scale} {f : (n : ℕ) → Frame (s n)}
    {x : (n : ℕ) → (c : FixedScene (f n) p N) → State c.D.data X}
    (h : ∀ n, Common (x n)) :
    ∃ K : (n : ℕ) → Kit (s n) p N X, ∃ t : ℕ → ℝ,
      ∀ c : (n : ℕ) → FixedScene (f n) p N,
        Implements (w := ⟨fun n => (c n).toLocalScene, U, hU⟩)
          ⟨K,t⟩ (fun n => x n (c n)) := by
  obtain ⟨d,-,hd,e⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose K t a using fun n => h n _ (hd n)
  exact ⟨K, fun n => t n + d n, fun c => implements e fun n => a n (c n)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
