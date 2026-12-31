module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud

/-! # Costs of lattice residues -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)


lemma TanShift_cset_h {s t : Set X} (hs : E.Stable s) (ht : E.Stable t) :
    T.target.h (T.cset s) (T.cset t) = E.h s t :=
  tendsto_nhds_unique
    (T.tendsto_h (Eventually.of_forall fun _ => hs) (Eventually.of_forall fun _ => ht))
    (by simp)

lemma sub_h_add {U V : Submodule E.R X} (h : U ≤ V) :
    E.h univ (V : Set X) + E.h (V : Set X) U = E.h univ (U : Set X) := by
  let f := U.mkQ
  have hp : f ⁻¹' ((V.map f) : Set (X ⧸ U)) = (V : Set X) :=
    congrArg (fun S : Submodule E.R X => (S : Set X))
      ((Submodule.comap_map_mkQ U V).trans (sup_eq_right.mpr h))
  have q := (E.equivar_linearMap f).h_preimage univ ((V.map f) : Set (X ⧸ U))
  rw [hp,image_univ, U.mkQ_surjective.range_eq] at q
  rw [q,← E.length_map_mkQ, ← E.length_quotient, ← E.length_quotient,
    E.length_quotient_add_length]


/-- Cost of vanishing modulo an integer. -/
def index (_A : ProLattice E X) (n : ℕ) : ℝ≥0∞ :=
  E.h univ (range (fun x : X => n • x))

lemma index_finite {n : ℕ} (hn : 0 < n) : A.index n ≠ ⊤ := by
  have h : range (fun x : X => n • x) = {x : X | ∃ y, x = n • y} := by
    ext x; simp only [mem_range,mem_ofPred_eq]
    exact exists_congr fun _ => eq_comm
  rw [index,h]
  exact A.finite hn

include A in
lemma nsmul_injective {n : ℕ} (hn : 0 < n) : Function.Injective (fun x : X => n • x) := by
  intro x y h
  change n • x = _ at h
  rw [← sub_eq_zero]
  have hc : (A.C:ℝ)*1 < ((A.C+1)*n : ℕ) := by
    rw [mul_one]
    exact_mod_cast show A.C < (A.C+1)*n from Nat.lt_succ_self _ |>.trans_le
      (Nat.le_mul_of_pos_right _ hn)
  apply A.detect le_rfl hc
  rw [mul_smul, smul_sub, h, sub_self, smul_zero]
  exact A.zero_mem le_rfl

lemma index_one : A.index 1 = 0 :=
  Point.stable_univ.h_subset fun x _ => ⟨x,one_smul _ _⟩


lemma index_mul {m : ℕ} (hm : 0 < m) (n : ℕ) :
    A.index (m*n) = A.index m + A.index n := by
  let f (k : ℕ) : X →ₗ[E.R] X := k • LinearMap.id
  have h : (f (m*n)).range ≤ (f m).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨n • x,(mul_smul m n x).symm⟩
  have hp : f m ⁻¹' range (f (m*n)) = range (f n) := by
    ext x
    change (∃ y, (m*n) • y = m • x) ↔ (∃ y, n • y = x)
    apply exists_congr
    intro y
    rw [mul_smul]
    exact (A.nsmul_injective hm).eq_iff
  have hc := (E.equivar_linearMap (f m)).h_preimage univ (range (f (m*n)))
  rw [hp,image_univ] at hc
  change _ = _ + E.h univ (range (f n))
  rw [hc]
  exact (sub_h_add h).symm

lemma index_pow {m : ℕ} (hm : 0 < m) (n : ℕ) :
    A.index (m^n) = n * A.index m := by
  induction n with
  | zero => simp [index_one]
  | succ n ih =>
    rw [pow_succ,index_mul _ (pow_pos hm _),ih,Nat.cast_succ, add_mul, one_mul]


theorem copy_index (n : ℕ) :
    T.target.h univ (range fun x : T.copy X => n • x) = A.index n := by
  let f : X →ₗ[E.R] X := n • LinearMap.id
  have h : T.cset (range f) = range fun x : T.copy X => n • x := by
    rw [← image_univ,T.cset_image f Point.stable_univ,T.cset_univ,image_univ,
      show T.extend f = n • LinearMap.id from lin_nsmul T n]
    rfl
  rw [← h,← T.cset_univ]
  exact TanShift_cset_h T Point.stable_univ (E.stable_submodule f.range)

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
