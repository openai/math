module

public import OAI.NumberTheory.Langlands.AG.Spawn
public import OAI.NumberTheory.Langlands.AG.Crest
import OAI.NumberTheory.Langlands.AG.QC.SplitIncl.Split
import OAI.NumberTheory.Langlands.AG.TotalChern

/-!
# The normal formulas for perfect line spaces

Strong orientation, projective law and Chern polynomial.
To get the relation directly with normal rather than conormal
conventions, use the subline sequence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Pennon
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]
  {X Y : Space k} {M : QC X} {m : ℕ}

private lemma vanishing (r : M.HasRank m) (pos : 0 < m) (L : QC.Line X)
    {f : L.sheaf ⟶ M} (h : QC.SplitIncl f) :
    ∑ j ∈ Finset.range (m+1), chern M j * (-c1 L)^(m-j) = 0 := by
  obtain ⟨Q, q, rq, t⟩ := h.quotient_rank L.isLine r
  have w := totalChern_ses L.isLine.isBundle r.isBundle rq.isBundle f q
    (fun _ x => ⟨(t x).inj, (t x).exact, (t x).surj⟩)
  rw [totalChern_line, add_mul, one_mul, mul_assoc] at w
  have u (d) : chern M (d+1) = chern Q (d+1) + c1 L * chern Q d := by
    simpa using congrArg (PowerSeries.coeff (d+1)) w
  have v (d : ℕ) :
      ∑ j ∈ Finset.range (d+1), chern M j * (-c1 L)^(d-j) = chern Q d := by
    induction d with
    | zero => simp [chern_zero r.isBundle, chern_zero rq.isBundle]
    | succ d hd =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, u]
      have a : ∑ j ∈ Finset.range (d+1), chern M j * (-c1 L)^(d+1-j)
          = chern Q d * -c1 L := by
        rw [← hd, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [show d+1-j=d-j+1 by omega, pow_succ, mul_assoc]
      rw [a]; ring
  exact (v m).trans (chern_above rq (by omega))

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [FlatAPI k] [ProjChowAPI k] [Grass.API] [AmpleAPI]
  [ChartedAPI k] [ChowModelAPI k] [Zariski X] [PerfectLocal p X]

/-- Normal bundle data for the perfected projective bundle of lines. -/
lemma normal (r : M.HasRank m) (pos : 0 < m) (q : Y ⟶ X) (L : QC.Line Y)
    (h : Y ⟶ (Pennon M).perfection p) [IsIso h]
    (over : (h ≫ perfection.proj p _) ≫ π M = q)
    (e : ((flag M).pull (h ≫ perfection.proj p _)).sheaf ≅ L.sheaf) :
    ∃ Q : Op q, Q.Strong (1-m) ∧ Q.NormalBundle (-c1 L) (chern M) m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  subst q
  have sq : IsPullback h ((h ≫ perfection.proj p _) ≫ π M)
      (perfection.proj p _ ≫ π M) (𝟙 X) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc]⟩
  rw [← c1_iso (L := (flag M).pull _) e, show (1:ℤ)-n.succ = -n by omega]
  obtain ⟨_, Q, strong, proj⟩ := (crest p r).base sq
  refine ⟨Q, strong, ?_, ?_, chern_degree r.isBundle, chern_zero r.isBundle, ?_⟩
  · rwa [dual_charge, ← A.pull_comp, map_neg, ← c1_pull] at proj
  · exact (Op.graded _ 1).neg_mem (c1_degree _)
  · simp_rw [← chern_pull r.isBundle]
    exact vanishing (r.pull _) pos _
      (QC.SplitIncl.pull (fun _ => split M) (h ≫ perfection.proj p _))

end OAI.NumberTheory.Langlands.AG.Pennon
