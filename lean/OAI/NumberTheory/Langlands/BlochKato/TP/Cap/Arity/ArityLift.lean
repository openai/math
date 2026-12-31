module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ArityAPI.Arity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Arity.ArityTransfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Arity.ArityFund

/-!
# Polynomial cap lift from exchange
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Arity

variable {I X : Type}

def gens (q : X → I → Mat K0) : Set (X → K0) :=
  {g | ∃ i a b, g = fun t => q t i a b}

lemma polynomial (q : X → I → Mat K0) {d g} (h : Built (gens q) d g) :
    ∃ p : Poly I, (∀ t, subst (q t) p = g t) ∧
      ∀ (R : Type) [CommRing R] [Algebra K0 R] (Q : I → Mat R),
        Built (⋃ i, entries (Q i)) d (subst Q p) := by
  induction h with
  | const d a =>
    exact ⟨MvPolynomial.C a, by simp [subst], fun _ _ _ _ =>
      by rw [subst, MvPolynomial.aeval_C]; exact Built.const ..⟩
  | var ha =>
    obtain ⟨i, a, b, rfl⟩ := ha
    refine ⟨MvPolynomial.X (i, a, b), by simp [subst], fun R _ _ Q => ?_⟩
    rw [subst, MvPolynomial.aeval_X]
    exact Built.var (Set.mem_iUnion.mpr ⟨i, a, b, rfl⟩)
  | add _ _ h k =>
    obtain ⟨u, eu, hu⟩ := h
    obtain ⟨v, ev, hv⟩ := k
    exact ⟨u + v, by simp [eu, ev], fun _ _ _ _ => by rw [map_add]; exact (hu ..).add (hv ..)⟩
  | mul _ _ h k =>
    obtain ⟨u, eu, hu⟩ := h
    obtain ⟨v, ev, hv⟩ := k
    exact ⟨u * v, by simp [eu, ev], fun _ _ _ _ => by rw [map_mul]; exact (hu ..).mul (hv ..)⟩

lemma of_exchange [Quartic] [Package] (h : ∀ X, Exchange X) : ArityAPI := by
  constructor
  intro I inst
  -- Work on the universal tuple of reference caps.
  let X := I → {p : P × Mat K0 // IsRef p.1 p.2}
  let x (i : I) (t : X) := (t i).val.1
  let q (t : X) (i : I) := (t i).val.2
  have f (i) : Funded (gens q) 1 (C (x i)) :=
    Funded.of_ref (fun t => (t i).property) (fun a b => .var ⟨i, a, b, rfl⟩)
  obtain ⟨v, hv, b⟩ := (Funded.total (h X) f).ref_cap
  choose p ep bp using fun i j => polynomial q (b i j)
  refine ⟨Matrix.of p, fun R _ _ _ _ => transfer _ ?_, fun R _ _ Q i j => bp i j R Q⟩
  intro y u hu
  let t : X := fun i => ⟨(y i, u i), hu i⟩
  have eq : op (Matrix.of p) u = v t := Matrix.ext fun i j => ep i j t
  rw [eq]
  simpa only [Finset.sum_apply] using! hv t

end Arity

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
