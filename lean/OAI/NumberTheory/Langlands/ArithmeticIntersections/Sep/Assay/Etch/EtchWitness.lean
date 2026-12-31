module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Etch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Vol

/-!
# Witnesses between etchings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B}
  {p : B → ℕ+} {A D E A' D' : Row s.C}
  {R T C R' T' C' : Type}
  {r : ∀ K, R ≃ s.I A.obj K} {t : T ≃ s.Tape p A.grade}
  {X : Tri F R T C} {x : s.Page p A}

namespace Etch

open Matrix Blk

lemma witness [NumberField F] [Fintype C] [Fintype C'] (S : Sheet F)
    {Y : Tri F R T C'} {y : s.Page p A}
    (h : Etch r t X x) (k : Etch r t Y y)
    (M : Matrix C' C F) (mat : X.mat = Y.mat * M)
    (score : ∀ i j, M i j ≠ 0 → X.score j ≤ Y.score i) :
    S.Witness x (aid _) y :=
  .mk .rfl fun _ he => by
    filter_upwards [S.eventual_log_le (MatBD.const (r := .slow) M) he] with K hM
    obtain ⟨c,h⟩ := h K
    obtain ⟨d,k⟩ := k K
    rw [s.band_aid, h.eq, k.eq]
    refine ⟨reindex d c M, ?_, fun i j a => ?_⟩
    · rw [eye_mul,reindex_mat,reindex_mat,re_mul,mat]
    · rw [add_comm]
      exact add_le_add (score _ _ a) (hM _ _ a)

lemma witness_self [NumberField F] [Fintype C] (S : Sheet F)
    {y : s.Page p A} (h : Etch r t X x) (k : Etch r t X y) :
    S.Witness x (aid _) y :=
  h.witness S k 1 (by rw [Matrix.mul_one]) (fun i j hij => by
    by_cases i = j
    · subst i; exact le_rfl
    · simp [one_apply, *] at hij)

lemma iso [NumberField F] [Fintype C] (S : Sheet F)
    {y : s.Page p A} (h : Etch r t X x) (k : Etch r t X y) :
    (S.rel s p).Iso x (.refl A) y :=
  ⟨h.witness_self S k, k.witness_self S h⟩

lemma raw [Fintype R] [Fintype T] [Fintype C] (S : Sheet F)
    (h : Etch r t X x) (K : ℕ+) :
    (S.raw K).val (x.tri K) = (S.raw K).val X := by
  obtain ⟨c,k⟩ := h K
  rw [k.eq]
  exact (S.law K).reindex h.sound ..

lemma vol [CharZero F] [Fintype R] [Fintype T] [Fintype C] {S : Sheet F}
    (h : Etch r t X x) {u} (hu : ∀ K, S.raw K = u) :
    S.vol x = u.val X :=
  tendsto_nhds_unique (S.tendsto_vol _) (by simp_rw [h.raw, hu]; exact tendsto_const_nhds)

end Etch
end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
