module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Generalized eigenspaces of a commuting family

Totality, independence and functoriality lemmas used to split the detection
argument in Paper 5 (detec:weights) into recurrences.
-/

@[expose] public section

open Module Module.End

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

variable {K M N I : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- Simultaneous generalized eigenspace. -/
def joint (T : I → End K M) (e : I → K) : Submodule K M :=
  ⨅ i, (T i).maxGenEigenspace (e i)

variable {T : I → End K M} {e : I → K} {v : M}

lemma mem_joint : v ∈ joint T e ↔ ∀ i, v ∈ (T i).maxGenEigenspace (e i) :=
  Submodule.mem_iInf _

lemma of_eigen_joint (h : ∀ i, T i v = e i • v) : v ∈ joint T e :=
  mem_joint.mpr fun i => (mem_maxGenEigenspace ..).mpr ⟨1, by simp [h]⟩

lemma map_mem_joint {S : I → End K N} (f : M →ₗ[K] N)
    (hf : ∀ i x, f (T i x) = S i (f x)) (hv : v ∈ joint T e) :
    f v ∈ joint S e := by
  rw [mem_joint]; intro i
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace ..).mp (mem_joint.mp hv i)
  rw [mem_maxGenEigenspace]; use n
  rw [← f.map_zero, ← hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply, mul_apply, ih]
    simp [hf]

private lemma smaller [FiniteDimensional K M] :
    WellFounded ((· < ·) : Submodule K M → _ → Prop) :=
  Subrelation.wf (fun {_ _} => Submodule.finrank_lt_finrank_of_lt)
    (measure (fun p : Submodule K M => finrank K p)).wf

variable (hT : ∀ i j, Commute (T i) (T j))
include hT

lemma map_joint (i : I) (hv : v ∈ joint T e) : T i v ∈ joint T e :=
  mem_joint.mpr fun j =>
    mapsTo_maxGenEigenspace_of_comm (hT j i) _ (mem_joint.mp hv j)

/-- Totality of the simultaneous generalized eigenspaces of commuting operators. -/
lemma iSup_joint_eq_top [FiniteDimensional K M] [IsAlgClosed K] :
    (⨆ e, joint T e) = ⊤ := by
  refine top_unique ?_
  suffices ∀ p : Submodule K M, (∀ i, ∀ v ∈ p, T i v ∈ p) → p ≤ ⨆ e, joint T e from
    this ⊤ (by simp)
  intro p; induction p using (smaller (K := K) (M := M)).induction with
  | h p ih =>
    intro hp
    by_cases h : ∀ i, ∃ x, p ≤ (T i).maxGenEigenspace x
    · choose b hb using h
      exact (show p ≤ joint T b from le_iInf hb).trans (le_iSup ..)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (hp i)
        (iSup_maxGenEigenspace_eq_top (T i))]
      refine iSup_le fun x => ih _ (lt_of_le_not_ge inf_le_left (fun h =>
        hi x (h.trans inf_le_right))) ?_
      exact fun j v hv =>
        ⟨hp j v hv.1, mapsTo_maxGenEigenspace_of_comm (hT i j) x hv.2⟩

/-- A nonzero simultaneous generalized eigenspace contains an eigenvector. -/
lemma exists_eigen_of_joint [FiniteDimensional K M] (he : joint T e ≠ ⊥) :
    ∃ v : M, v ≠ 0 ∧ ∀ i, T i v = e i • v := by
  suffices ∀ p : Submodule K M, (∀ i, ∀ v ∈ p, T i v ∈ p) → p ≤ joint T e → p ≠ ⊥ →
      ∃ v : M, v ≠ 0 ∧ ∀ i, T i v = e i • v from
    this _ (fun i _ hv => map_joint hT i hv) le_rfl he
  intro p; induction p using (smaller (K := K) (M := M)).induction with
  | h p ih =>
    intro hp hp' hp0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    by_cases h : ∀ i, T i v = e i • v
    · exact ⟨v, hv0, h⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    let q := p ⊓ (T i).genEigenspace (e i) 1
    have hq : q < p := lt_of_le_not_ge inf_le_left fun h =>
      hi (mem_genEigenspace_one.mp (h hv).2)
    refine ih q hq (fun j x hx =>
      ⟨hp j x hx.1, mapsTo_genEigenspace_of_comm (hT i j) _ _ hx.2⟩) (hq.le.trans hp') ?_
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace ..).mp (mem_joint.mp (hp' hv) i)
    intro hq0; apply hv0
    clear hi hv0
    induction n generalizing v with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ, mul_apply] at hn
      have hnv : (T i - e i • (1 : End K M)) v ∈ p := by
        simpa using p.sub_mem (hp i v hv) (p.smul_mem (e i) hv)
      have hvq : v ∈ q := ⟨hv, mem_genEigenspace_one.mpr (by
        simpa [sub_eq_zero] using ih _ hnv hn)⟩
      simpa [hq0] using hvq

open Finset in
/-- Independence of spaces with distinct joint generalized eigenvalues. -/
lemma joint_independent {J : Type*} {s : Finset J} {b : J → I → K}
    (hb : Function.Injective b) {z : J → M} (hz : ∀ j ∈ s, z j ∈ joint T (b j))
    (hsum : ∑ j ∈ s, z j = 0) {j : J} (hj : j ∈ s) : z j = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    by_cases h : ∀ k ∈ s, k = j
    · have hsing : s = {j} := Finset.ext fun k => by
        rw [mem_singleton]
        exact ⟨h k, fun h => h ▸ hj⟩
      simpa [hsing] using hsum
    push Not at h
    obtain ⟨k, hk, hne⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hb.ne hne.symm)
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace ..).mp (mem_joint.mp (hz k hk) i)
    -- Kill component k.
    let U : End K M := (T i - b k i • 1) ^ n
    have hU (l) : Commute (T l) U := by
      apply Commute.pow_right
      apply (hT l i).sub_right
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commute_algebraMap_right ..
    have hs : ∑ l ∈ s.erase k, U (z l) = 0 := by
      have := congrArg U hsum
      rw [map_sum, ← sum_erase_add _ _ hk, show U (z k) = 0 from hn, add_zero, map_zero] at this
      exact this
    have hU0 : U (z j) = 0 := by
      refine ih _ (erase_ssubset hk) (z := fun l => U (z l)) ?_ hs
        (mem_erase.mpr ⟨hne.symm, hj⟩)
      intro l hl
      exact mem_joint.mpr fun i' =>
        mapsTo_maxGenEigenspace_of_comm (hU i') _
          (mem_joint.mp (hz _ (mem_of_mem_erase hl)) i')
    exact Submodule.disjoint_def.mp ((T i).disjoint_genEigenspace hi ⊤ ⊤)
      _ (mem_joint.mp (hz _ hj) i) ((mem_maxGenEigenspace ..).mpr ⟨n, hU0⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
