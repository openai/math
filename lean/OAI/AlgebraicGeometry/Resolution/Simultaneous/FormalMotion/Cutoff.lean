module

public import Mathlib.RingTheory.Algebraic.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic
public import OAI.RingTheory.LogValuation.Subalgebra

/-!
# Conditions on individual letters

In the orbit argument we use two hypotheses per letter. First, it should
have polynomial action on enough elements so the resulting trajectory
series are algebraic in the trajectory parameters. Second, it is used
only up to a certain cost: we require a cutoff certificate. This is like
a one-variable degree bound; the first finitely many terms of an expansion
suffice to compute Gauss value, even allowing linear combinations with
scalars from any valued field extension.

See `FormalMotion.IsAlgebraic`, `FormalMotion.HasCutoff`.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

variable {k K Γ X : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K}

/-- K is algebraic over elements with polynomial action. -/
def IsAlgebraic (σ : FormalMotion A) : Prop :=
  Algebra.IsAlgebraic (Algebra.adjoin k {x : K | ∃ N, ∀ j > N, σ.taylor j x = 0}) K

/-- Cutoff certificate, valid at all valuations above a given valuation and agreeing
on a set of marks. Uniform cutoff in families. -/
def HasCutoff (σ : FormalMotion A) (s : Set X) (m : X → LogValuation K Γ) (c : X → Γ) (L : Set K) :
    Prop :=
  ∀ {n : ℕ} (f : Fin n → K), (∀ i, f i ∈ A) → ∃ N : ℕ, ∀ x ∈ s, ∀ v : LogValuation K Γ,
    (m x).LeOn A v → Set.EqOn (m x) v L → ∀ j > N, ∃ b : Fin (N + 1) → K,
      (∀ r, v (b r) + ↑(j • c x) ≤ ↑(r.val • c x)) ∧
      ∀ i, σ.taylor j (f i) = ∑ r, b r * σ.taylor r.val (f i)

variable {σ : FormalMotion A}

lemma isAlgebraic_of_adjoin {ι : Type*} (y : ι → K)
    (h : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) K)
    (hy : ∀ i, ∃ N, ∀ j > N, σ.taylor j (y i) = 0) : σ.IsAlgebraic := by
  let S := Algebra.adjoin k {x : K | ∃ N, ∀ j > N, σ.taylor j x = 0}
  have hle : Algebra.adjoin k (Set.range y) ≤ S :=
    Algebra.adjoin_mono (Set.range_subset_iff.mpr hy)
  exact ⟨fun x => (h.isAlgebraic x).tower_top_of_subalgebra_le hle⟩

variable {s : Set X} {m m' : X → LogValuation K Γ} {c c' : X → Γ} {L L' : Set K}

lemma HasCutoff.pullback {Y : Type*} {t : Set Y} {g : Y → X}
    (h : σ.HasCutoff s m c L) (hg : Set.MapsTo g t s) :
    σ.HasCutoff t (fun y => m (g y)) (fun y => c (g y)) L :=
  fun f hf => (h f hf).imp fun _ hN _ hy => hN _ (hg hy)

lemma HasCutoff.mono (h : σ.HasCutoff s m c L)
    (hm : ∀ x ∈ s, (m x).LeOn A (m' x)) (heq : ∀ x ∈ s, Set.EqOn (m x) (m' x) L)
    (hc : ∀ x ∈ s, c' x ≤ c x) (hL : L ⊆ L') : σ.HasCutoff s m' c' L' := by
  intro n f hf
  obtain ⟨N, hN⟩ := h f hf
  refine ⟨N, fun x hx v hv hev j hj => ?_⟩
  obtain ⟨b, hb, hf'⟩ := hN x hx v ((hm x hx).trans hv) ((heq x hx).trans (hev.mono hL)) j hj
  refine ⟨b, fun r => ?_, hf'⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r.val ≤ j by omega)
  specialize hb r
  have cancel (t : WithBot Γ) (w : Γ) : t + ↑w ≤ ↑w ↔ t ≤ 0 := by
    rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := w)) (x := t) (y := 0), zero_add]
  rw [add_comm r.val, add_smul, WithBot.coe_add, ← add_assoc, cancel] at hb ⊢
  exact le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (nsmul_le_nsmul_right (hc x hx) _))) hb

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
