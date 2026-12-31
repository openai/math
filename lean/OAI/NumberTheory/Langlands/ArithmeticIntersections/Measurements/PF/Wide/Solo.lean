module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Ungrouping sensors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

variable {N L X : Type} [VerticalSystem] [Nontrivial N] [Finite L] [Finite X]

/-- A single sensor with relative record sites `S`. -/
def solo (B : Samples N) (a : Apt N) (u : L → X) (c : ℝ)
    (S : Set Plane) (y : X → AlgClosure ℚ) (f : Plane → ℝ) (s : X → ℝ) : B.Pack L :=
  B.pull u (B.vert c
    ((fun p i =>
        let d := B.loc p i
        ((⨆ v : S, d.D.record (a.site v.val) id) ⊔
          d.test a 0 (Reading.physical (fun x => letter (B.emb p i (y x)))) f).val)
      * B.score 0 id s))

omit [VerticalSystem] in
private lemma repeatRecord {D : ProbeData} {I : Type} [Fintype I] [Nonempty I]
    (R : State D X) (T : I → State D X) :
    (R ⊔ ⨆ i, T i).val = ∏ i, (R ⊔ T i).val := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  generalize h : (Finset.univ : Finset I) = A
  have k : A.Nonempty := h ▸ Finset.univ_nonempty
  clear h
  induction k using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i A _ _ ih =>
    rw [Finset.sup_cons, Finset.prod_cons, ← ih, ← State.val_sup]
    congr 1
    ac_rfl


omit [VerticalSystem] [Nontrivial N] in
private lemma addCopies {I : Type} [Fintype I] [Nonempty I]
    (B : Samples N) (u : L → X) (c : ℝ) (x : I → B.Pack X) (s : I → X → ℝ) :
    B.pull u (B.vert c ((∏ i, x i) * B.score 0 id (∑ i, s i))) =
      ∏ i, B.pull u (B.vert c (x i * B.score 0 id (s i))) := by
  generalize h : (Finset.univ : Finset I) = A
  have k : A.Nonempty := h ▸ Finset.univ_nonempty
  clear h
  induction k using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i A _ _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons, ← ih,
      show B.score 0 id (s i + ∑ j ∈ A, s j) = _ from B.score_add ..,
      mul_mul_mul_comm, Samples.vert_mul, Samples.pull_mul]

/-- One may group (or ungroup) even after determining prices. -/
theorem Cluster.solo_prod (r : Cluster N L) [Nonempty r.I] (B : Samples N)
    (t c : ℝ) (s : r.I → r.X → ℝ) (v : r.I → ℝ) :
    (∏ i, solo B r.apt r.symbol c (Set.range (fun z => t • r.m.w z))
        (includeY r.F r.y i) (fun q => t * r.m.f i q + v i) (s i))
      = r.readAt B t c (∑ i, s i) v := by
  simp only [solo, readAt]
  rw [← addCopies]
  congr 3
  funext p k
  simp only [listen, sense, Finset.prod_apply,
    iSup_subtype, iSup_range]
  rw [repeatRecord]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
