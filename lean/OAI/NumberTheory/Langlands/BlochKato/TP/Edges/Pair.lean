module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Actor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Bills

/-!
# Pairing row for degree-four column
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

open Code

variable [Division] [TorsionData] [TorsionLaws]
  [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

variable {R : Type} [CommRing R] [Algebra K0 R] {ι : Type} [Fintype ι]

private def Rep (D : AddSubgroup R) (w : ι → R) (r : R) : Prop :=
  ∃ v : ι → R, (∀ i, v i ∈ D) ∧ ∑ i, v i * w i = r

omit [Algebra K0 R] [Division] [TorsionData] [TorsionLaws]
  [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws] in
private theorem Rep.add {D : AddSubgroup R} {w : ι → R} {r s}
    (h : Rep D w r) (k : Rep D w s) : Rep D w (r + s) := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := k
  exact ⟨v+u, fun i => D.add_mem (hv i) (hu i), by simp [add_mul, Finset.sum_add_distrib]⟩

private theorem rep_ten (x : Mark R) (h : x.Regular) (f : Module.Basis ι K0 (code 4 0))
    (a : P) (D : AddSubgroup R) (r : R) (hr : ∀ g ∈ unary 6, r * x.eval 6 g ∈ D)
    {g} (hg : g ∈ unary 10) :
    Rep D (fun i => x.eval 4 (shift4 a (f i))) (r * x.eval 10 g) := by
  let k : (code 4 0) →ₗ[K0] R := x.eval 4 ∘ₗ shiftLinear a ∘ₗ (code 4 0).subtype
  have chunk (p : code 4 0) {v} (hv : v ∈ unary (10-4)) :
      Rep D (fun i => k (f i)) (r * x.eval 10 (shift4 a p * v)) := by
    norm_num at hv
    have e := h.mul (unary_shift4 a _ p.2) hv
    norm_num at e
    rw [e,mul_comm _ (x.eval 6 v), ←mul_assoc]
    refine ⟨fun i => r * x.eval 6 ((f.repr p i) • v), fun i => hr _ (Submodule.smul_mem _ _ hv), ?_⟩
    have ksum := congrArg k (f.sum_repr p)
    simp only [map_sum, map_smul] at ksum
    change _ = _ * k p
    rw [← ksum, Finset.mul_sum]
    simp
  obtain ⟨p,q,hpq⟩ := shift_pair a
  obtain ⟨_,hv,_,hu,rfl⟩ := hpq.generate _ (by norm_num) _ hg
  rw [map_add, mul_add]
  exact (chunk p hv).add (chunk q hu)

theorem pair (x : Mark R) (h : x.Regular)
    (f : Module.Basis ι K0 (code 4 0)) (a : P) (D : AddSubgroup R)
    (s t : R)
    (row : s * x.eval 2 (col false) + t * x.eval 2 (col true) = 1)
    (cost : ∀ i j : ℕ, i+j = 5 → ∀ g ∈ unary 6, s^i * t^j * x.eval 6 g ∈ D) :
    ∃ v : ι → R, (∀ i, v i ∈ D) ∧ ∑ i, v i * x.eval 4 (shift4 a (f i)) = 1 := by
  let w := fun i => x.eval 4 (shift4 a (f i))
  have recu (n i j : ℕ) (e : i+j+n=5) (d : ℚ) (hd : d+2*n=10) (g) (hg : g ∈ unary d) :
      Rep D w (s^i * t^j * x.eval d g) := by
    induction n generalizing i j d g with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,add_zero] at hd
      subst d
      exact rep_ten x h f a D _ (cost i j (by omega)) hg
    | succ n ih =>
      have hd' : d+2+2*n = 10 := by push_cast at hd; linarith
      have l := ih (i+1) j (by omega) _ hd' _ (unary_mul hg (col_mem false))
      have r := ih i (j+1) (by omega) _ hd' _ (unary_mul hg (col_mem true))
      rw [h.mul hg (col_mem _), pow_succ] at l r
      convert l.add r using 1
      nth_rw 1 [← mul_one (s^i), ← row]
      ring
  change Rep D w 1
  simpa [h.one] using recu 5 0 0 rfl 0 (by norm_num) _ unary_one
