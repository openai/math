module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Spread
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Products
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Localization
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineOps
import OAI.NumberTheory.BSD.RADCOM.EC.H.Chart

/-!
# Spreading on ample spaces
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space
variable {A : Type} [CommRing A] {X : Space A}

namespace Line


private theorem pull_sum_aux {Y : Space A} {ι : Type} [Fintype ι] (L : ι → Line X)
    (f : Y ⟶ X) : (∑ i, L i).pull f = ∑ i, (L i).pull f :=
  map_sum (Line.pullAdd f) _ _

theorem AmpleCover.pi_sum {ι : Type} [ft : Fintype ι] {Y : ι → Space A} {L : ∀ i, Line (Y i)}
    (h : ∀ i, (L i).AmpleCover) :
    (∑ i, (L i).pull (Space.proj Y i)).AmpleCover := by
  revert ι
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro α β _ e ih Y L h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have hh := (ih (fun i => h (e i))).pull (ChartAffine'.iso (piIndexIso e Y))
    rw [← Equiv.sum_comp e]
    rw [pull_sum_aux] at hh
    exact hh
  · intro Y L h
    rw [Fintype.sum_empty]
    exact .affine_zero ((IsAffine.pt A).of_iso (piEmptyIso Y).symm)
  · intro _ _ ih Y L h
    have hh := ((h none).external (ih (fun i => h (some i)))).pull
      (ChartAffine'.iso (piOptionIso Y))
    rw [pull_add, pull_sum_aux, pull_sum_aux] at hh
    rw [Fintype.sum_option]
    exact hh

private theorem of_affine (h : X.IsAffine) (M : Line X) {R} (x : X R) :
    ∃ s ∈ M.sects, IsUnit (s x) := by
  obtain ⟨n,s,t,hs,_,e⟩ := h.dual_line M
  have u : IsUnit (∑ i, s i x * t i x) := by
    simp only [← Fn.mul_apply, ← Fn.sum_apply, e, Fn.one_apply, isUnit_one]
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum u
  exact ⟨_, hs i, isUnit_of_mul_isUnit_left hi⟩

theorem AmpleCover.exists_unit {L : Line X} (h : L.AmpleCover) (M : Line X)
    {R} (x : X R) : ∃ n : ℕ, 0 < n ∧ ∃ s ∈ (n • L + M).sects, IsUnit (s x) := by
  have := h.admissible
  obtain ⟨ι,T,ht,hl⟩ := h
  obtain ⟨i,hi⟩ := ht.covers x
  have ha := ht.affine i
  obtain ⟨n,hn,s,hs,e⟩ := hl i
  rw [e] at hi ha
  change IsUnit (s x) at hi
  let y : ((n • L).D hs).space R := ⟨x, hi⟩
  obtain ⟨t,ht,hx⟩ := of_affine ha (M.pull _) y
  obtain ⟨m,u,hu,eu⟩ := exists_extend (Admissible.bounded X) hs M ht
  refine ⟨n + m*n, by omega, s*u, ?_, hi.mul ?_⟩
  · rw [add_smul, mul_smul, add_assoc]
    exact mul_mem hs hu
  · have e := congrArg (Fn.eval y) eu
    change u x = s x ^ m * _ at e
    exact e.symm ▸ ((hi.pow _).mul hx)

variable {B : Type} [CommRing B] [IsLocalRing A] [IsLocalRing B] {φ : A →+* B}

/-- It suffices to prove spreading for positive powers of an ample line,
assuming density and an injective base extension. -/
theorem Spread.of_ample {L : Line X} (ha : L.AmpleCover)
    (hd : X.Dense Set.univ) (hinj : Function.Injective φ)
    (h : ∀ n : ℕ, 0 < n → (n • L).Spread φ)
    (M : Line X) : M.Spread φ := by
  apply of_cover hd hinj
  intro R x
  obtain ⟨n,hn,s,hs,hx⟩ := ha.exists_unit (-M) x
  exact ⟨_, _, hs, hx, by rw [add_left_comm, add_neg_cancel, add_zero]; exact h n hn⟩

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
