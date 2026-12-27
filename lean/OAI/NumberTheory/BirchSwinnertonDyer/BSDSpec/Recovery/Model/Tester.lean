module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local.Verify
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie

/-! # Tester of all Euler factors -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
open BSD Common Local Abelian

open Filter FP
open scoped Classical

private lemma euler_match (T : Target) (p : FPlace ℚ) :
    EulerMatch T.av.av p (T.P p.q) := by
  have := congrFun ((isEuler_iff T.av.av T.D).mp T.euler) p.toPrime
  rw [ofCovariant_apply] at this
  change toC (T.P _) = _
  conv_lhs => rw [p.q_eq]
  exact this

private lemma metadata {M : Data} {T : Target} (h : M.Shows T) :
    M.Displays T.av.av.spec ∧ M.g = T.av.av.dim :=
  ⟨h.1, h.2.trans ((lieBasis_iff _ _).mp ⟨T.X.b⟩).symm⟩

private lemma exists_place (p : ℕ) (hp : p.Prime) : ∃ v : FPlace ℚ, v.q = p :=
  ⟨ratPlace ⟨p,hp⟩,rfl⟩

private lemma correct_test (M : Data) (T) (h : M.Shows T) (p : ℕ) (hp : p.Prime) :
    ∀ᶠ k in atTop, ∀ zs,
      test (M,p,zs,k) ↔ zs = row (T.P p) := by
  obtain ⟨p,rfl⟩ := exists_place p hp
  exact (correct (euler_match T p)).mono fun _ h' _ =>
    (test_iff (metadata h)).trans (h' _)

section Search

noncomputable section

variable (v : (Data × ℕ × List ℤ × ℕ) × ℕ → Prop)

private def packet := FP.enum (List ℤ × ℕ)
private def tries (M : Data) (p k i : ℕ) : Prop :=
  v ((M,p,(packet i).1,k),(packet i).2)
private def maxPrecision (M : Data) (p t : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ExLt t (tries v M p k)) t
private def run (x : Data × ℕ × ℕ) : List ℤ :=
  (packet (firstLt x.2.2 (tries v x.1 x.2.1 (maxPrecision v x.1 x.2.1 x.2.2)))).1

private lemma fast (hv : F v) : F (run v) := by
  unfold run maxPrecision tries packet
  with_reducible_and_instances fun_prop

private lemma predicts (hv : ∀ x, test x ↔ ∃ i, v (x,i))
    (M : Data) (T) (h : M.Shows T) (p : ℕ) (hp : p.Prime) :
    ∀ᶠ t in atTop, run v (M,p,t) = row (T.P p) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (correct_test M T h p hp)
  obtain ⟨j,hj⟩ := (hv _).mp ((hk k le_rfl _).mpr rfl)
  obtain ⟨i,hi⟩ : ∃ i, packet i = (row (T.P p), j) := enum_surjective _ _
  filter_upwards [eventually_gt_atTop i, eventually_ge_atTop k] with t ti tk
  let l := maxPrecision v M p t
  have hstart : ExLt t (tries v M p k) := ⟨i,ti,by simpa [tries,hi] using hj⟩
  have hl : k ≤ l := Nat.le_findGreatest tk hstart
  obtain ⟨z,hz,he⟩ : ExLt t (tries v M p l) :=
    Nat.findGreatest_spec (P := fun k => ExLt t (tries v M p k)) tk hstart
  exact (hk l hl _).mp ((hv _).mpr ⟨_, firstLt_spec ((firstLt_min t he).trans_lt hz)⟩)

end
end Search

public theorem nonempty_tester : Nonempty Tester := by
  obtain ⟨v,hf,hv⟩ := test_re
  exact ⟨{ run := run v, fast_run := fast v hf, predicts := predicts v hv }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
