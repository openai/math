module

import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.Classify
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Grass.Lift
import OAI.NumberTheory.Langlands.AG.Op.OverProj
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Polynomial tests for tuples of lines -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space QC

section
variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C]
  {X Y : C} {f : Y ⟶ X} {Q : Op f} {ξ : A Y} {r : ℕ}

private lemma bundle_mul (h : Q.ProjLaw ξ r) (i : ℕ) (x : A X) :
    Q.bundlePut ξ (Category.comp_id f) i x =
    Q.thenAs (ξ ^ i * A.pull f x) (Category.id_comp f) := by
  change Op.capOut _ _ (Op.capIn _ _ _) = _
  rw [Op.capIn_eq_capOut h.proper.rep]
  exact Op.assoc Q (A.pull f x) (ξ ^ i) h.proper.rep (.id _) (.id _)
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)


private lemma pb_span (h : Q.ProjLaw ξ r) {d} (hs : Q.Strong d) (b : A Y) :
    ∃ a : ℕ → A X, (∑ i ∈ Finset.range r, ξ ^ i * A.pull f (a i)) = b := by
  obtain ⟨a,e⟩ := (h.ops (.id _) (Category.comp_id f)).spanning
    (Q.thenAs b (Category.id_comp f))
  simp_rw [bundle_mul h] at e
  exact ⟨a,hs.cancel (.id _) (Category.id_comp f)
    (by rw [← Op.thenAsₗ_apply, map_sum]; exact e)⟩

private lemma pb_primitive (p : Polynomial ℚ) (h : Q.ProjLaw ξ (p.natDegree + 1))
    (hn : Function.Injective (algebraMap ℚ (A X))) (e : p.aeval ξ = 0) : p = 0 := by
  let b (i : ℕ) : A X := algebraMap _ _ (p.coeff i)
  have he (i) : ξ ^ i * A.pull f (b i) = p.coeff i • ξ ^ i := by
    rw [mul_comm]
    simp [b, Algebra.smul_def]
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : i < p.natDegree + 1
  · apply hn
    rw [map_zero]
    refine (h.ops (.id _) (Category.comp_id f)).injective
      (a := b) (b := fun _ => 0) ?_ i hi
    simp only [map_zero, Finset.sum_const_zero]
    simp only [bundle_mul h, he]
    simp only [← Op.thenAsₗ_apply, ← map_sum, ← Polynomial.aeval_eq_sum_range,
      e, map_zero]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  [Good (pt k)] [BMLaws (Space k)] [CycleAPI k] [ChowPointAPI k]

private lemma pt_A_bij : Function.Bijective (algebraMap ℚ (A (pt k))) := by
  have h (x : ℚ) : (algebraMap _ (A (pt k)) x).eval (ptClass k) = x • ptClass k := by
    rw [Algebra.algebraMap_eq_smul_one]
    change Op.onClass (ptClass k) _ (x • Op.unit _) = _
    rw [map_smul]
    exact congrArg (x • ·) (Op.unit_eval _)
  constructor
  · intro x y e
    exact ptClass_span.1 ((h x).symm.trans (by rw [e,h]; rfl))
  · intro a
    obtain ⟨x,e⟩ := ptClass_span.2 (a.eval (ptClass k))
    exact ⟨x,(pt_duality k).ext ((h x).trans e)⟩


variable [Orientation k] [ChernAPI k] [ProjChowAPI k] {σ : Type}

lemma poly_zero_of_lines (p : MvPolynomial σ ℚ)
    (h : ∀ (X : Space k) [Good X] (L : σ → QC.Line X),
      MvPolynomial.aeval (fun i => c1 (L i)) p = 0) :
    p = 0 := by
  let w (n : ℕ) : ℚ := (n:ℚ) + 1
  apply MvPolynomial.funext_set (fun _ => Set.range w) (fun _ =>
    Set.infinite_range_of_injective fun _ _ e => Nat.cast_injective (add_right_cancel e))
  intro z hz
  let t (i : σ) := Polynomial.X * Polynomial.C (z i)
  let q := MvPolynomial.aeval t p
  suffices e : q = 0 by
    have d := congrArg (Polynomial.aeval (1:ℚ)) e
    rw [show q = MvPolynomial.aeval t p from rfl, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at d
    simpa [t,MvPolynomial.aeval_eq_eval] using d
  let F := free (pt k) (Fin (q.natDegree + 1))
  have hf : F.HasRank (q.natDegree + 1) := by simpa using free_hasRank (pt k) (Fin (q.natDegree + 1))
  have := (projLaw hf).proper.rep.source
  apply pb_primitive _ (projLaw hf) pt_A_bij.1
  rw [show q = MvPolynomial.aeval t p from rfl, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]

  have realize (i : σ) : ∃ L : Line (ProjB F),
      Polynomial.aeval (hyperplane F) (t i) = c1 L := by
    let M : Line (ProjB F) := ⟨_,Grass.hasRank_Q F 1⟩
    obtain ⟨n,en⟩ := hz i trivial
    dsimp [t]
    rw [map_mul,Polynomial.aeval_X, Polynomial.aeval_C, ← en]
    clear en
    induction n with
    | zero => exact ⟨M, by simp [w]; rfl⟩
    | succ n ih =>
      obtain ⟨L,e⟩ := ih
      exact ⟨L.mul M, by
        rw [show w _ = w n + 1 by simp [w], map_add, map_one, mul_add,
          e, mul_one, c1_mul]
        rfl⟩
  choose L e using realize
  rw [funext e]
  exact h _ L

variable [FlatAPI k] {R : CommAlgCat.{0} k}

private lemma line_tower (L : σ → Line (Spec R)) (s : Finset σ) :
    ∃ (X : Space k) (_ : Good X) (f : Spec R ⟶ X) (U : σ → Line X),
      (∀ i ∈ s, Nonempty (((U i).pull f).sheaf ≅ (L i).sheaf)) ∧
      (∀ S : Subalgebra ℚ (A X), (∀ i ∈ s, c1 (U i) ∈ S) → ∀ b, b ∈ S) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨pt k, ‹_›, toPt _, fun _ => ⟨free _ Unit, by
      simpa using free_hasRank (pt k) Unit⟩, by simp, fun S _ b => ?_⟩
    obtain ⟨x,rfl⟩ := pt_A_bij.2 b
    exact S.algebraMap_mem x
  | @insert j s hj ih =>

    obtain ⟨X,_,f,U,e,hU⟩ := ih
    obtain ⟨r,q,hq⟩ := finite_free_quotient (L j).isLine.isBundle.isFinite
    let F := free X (Fin r)
    let g := Grass.lift f F (L j).isLine q hq
    let π := Grass.π F 1
    let M : Line (ProjB F) := ⟨_,Grass.hasRank_Q ..⟩
    let V (i) := if i = j then M else (U i).pull π
    have H := free_hasRank X (Fin r)
    refine ⟨_,(projLaw H).proper.rep.source,g,V,?_,?_⟩
    · intro i hi
      by_cases h : i = j
      · subst i
        simp only [V,ite_eq_left]
        exact ⟨Grass.liftIso ..⟩
      · rw [show V i = _ from ite_eq_right h]
        exact e i ((Finset.mem_insert.mp hi).resolve_left h)
    · intro S hv b
      have hm : hyperplane F ∈ S := by
        have := hv j (by simp)
        simpa only [V, ite_eq_left] using! this
      have hp : ∀ x, A.pull π x ∈ S := by
        refine hU (S.comap (A.pull π)) (fun i hi => ?_)
        have := hv i (Finset.mem_insert_of_mem hi)
        simpa only [V, ite_eq_right (show i ≠ j by rintro rfl; exact hj hi), c1_pull] using! this
      obtain ⟨a,rfl⟩ := pb_span (projLaw H) (grass_smooth H 1).strong b
      exact S.sum_mem fun _ _ => S.mul_mem (S.pow_mem hm _) (hp _)

omit [Good (pt k)] [BMLaws (Space k)] [CycleAPI k] [ChowPointAPI k] [ProjChowAPI k] [FlatAPI k] in
lemma pull_line_poly {X Y : Space k} (L : σ → Line X) (f : Y ⟶ X)
    (M : σ → Line Y) (h : ∀ i, c1 ((L i).pull f) = c1 (M i))
    (p : MvPolynomial σ ℚ) :
    A.pull f (MvPolynomial.aeval (fun i => c1 (L i)) p) =
      MvPolynomial.aeval (fun i => c1 (M i)) p := by
  rw [← AlgHom.comp_apply,MvPolynomial.comp_aeval]
  simp_rw [← c1_pull,h]

lemma classify_poly [Finite σ] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [AffineHomotopyAPI k] {Y : Space k} [Good Y] (L : σ → Line Y) :
    ∃ (R T : CommAlgCat.{0} k) (_ : PerfectRing R p) (_ : PerfectRing T p)
      (f : Spec R ⟶ Y) (g : Spec R ⟶ Spec T) (M : σ → Line (Spec T)),
      BHomotopy f ∧ (∀ i, Nonempty (((L i).pull f).sheaf ≅ ((M i).pull g).sheaf)) ∧
        Function.Surjective (MvPolynomial.aeval (R := ℚ) (fun i => c1 (M i))) := by
  let := Fintype.ofFinite σ
  obtain ⟨_,_,f,hf⟩ := spec_basis p Y
  obtain ⟨X,_,x,U,e,hU⟩ := line_tower (fun i => (L i).pull f) Finset.univ
  obtain ⟨T,_,t,ht⟩ := spec_basis p X
  obtain ⟨W,g,a,s⟩ := obtain_pb t x
  have h' := (ht.base s).comp hf
  have := h'.rep.source
  obtain ⟨R,_,r,hr⟩ := spec_basis p W
  refine ⟨R,T,‹_›,‹_›,r ≫ a ≫ f,r ≫ g, fun i => (U i).pull t, hr.comp h',?_,?_⟩
  · intro i
    change Nonempty (_ ≅ ((U i).pull (r ≫ g ≫ t)).sheaf)
    rw [s.w]
    obtain ⟨ei⟩ := e i (Finset.mem_univ i)
    exact ⟨(pull (r ≫ a)).mapIso ei.symm⟩
  · intro b
    have hb : Function.Bijective (A.pull t) :=
      ht.bijective (.id _) (.id_vert t)
    obtain ⟨x,rfl⟩ := hb.2 b
    obtain ⟨q,rfl⟩ := hU (MvPolynomial.aeval (R := ℚ) (fun i => c1 (U i))).range
      (fun i _ => ⟨_, MvPolynomial.aeval_X _ i⟩) x
    exact ⟨q,(pull_line_poly U t _ (fun i => rfl) q).symm⟩

end OAI.NumberTheory.Langlands.AG
