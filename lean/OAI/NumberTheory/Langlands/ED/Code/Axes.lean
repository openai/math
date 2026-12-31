module

public import OAI.NumberTheory.Langlands.ED.Code.Matching
public import OAI.NumberTheory.Langlands.ED.Code.Slices
public import OAI.NumberTheory.Langlands.ED.Diagonal

/-!
# Section generators on free sets of axes

Pulling back along a split projection is onto on sections.
In particular each free set of rows has the same gamma generation as
a coordinate system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

variable {ι n : Type} [Fintype ι] [Fintype n]

omit [Fintype ι] in
lemma rows_split [DecidableEq ι] (p : ι → n → P) (hp : LinearIndependent P p) :
    ∃ q : Matrix n ι P, of p * q = 1 := by
  classical
  obtain ⟨L,h⟩ := extend_independent hp (fun i : ι => Pi.single i (1 : P))
  refine ⟨of (fun k j => L (Pi.single k 1) j), ?_⟩
  ext i j : 1
  have e : ∑ k, p i k • Pi.single k 1 = p i := by
    funext k; simp [Pi.single_apply]
  have h' := congrFun ((congrArg L e).trans (h i)) j
  simpa [map_sum, Pi.single_apply, one_apply, mul_apply, eq_comm] using h'

variable [Division] [TorsionData] [TorsionLaws] [Division.Laws]

lemma gamma_of_split [DecidableEq ι] (p : Matrix ι n P) (q : Matrix n ι P)
    (he : p*q = 1) (W : Width ι) {f} (hf : f ∈ gamma (W.pull p)) :
    ∃ g ∈ gamma W, f = fun x => g (p *ᵥ x) := by
  classical
  have h := gamma_pull hf (fromCols q (1-q*p))
  rw [← Width.pull_mul, mul_fromCols, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, he, Matrix.one_mul, sub_self, Width.pull_fst] at h
  obtain ⟨g,hg,eq⟩ := gamma_box_induction h (motive := fun F =>
      ∃ g ∈ gamma W, ∀ x y, F (Sum.elim x y) = g x)
    (by
      intro u hu v hv
      obtain ⟨c,rfl⟩ := gamma_constants hv
      exact ⟨_, (gamma W).smul_mem c hu, fun _ _ => mul_comm ..⟩)
    (by
      rintro _ _ ⟨g,hg,h⟩ ⟨g',hg',h'⟩
      exact ⟨_, (gamma W).add_mem hg hg', fun _ _ => by rw [Pi.add_apply,h,h']; rfl⟩)
  refine ⟨g,hg,funext fun x => ?_⟩
  dsimp only at eq
  rw [← eq _ x, fromCols_mulVec]
  change _ = f (q *ᵥ (p *ᵥ x) + (1-q*p) *ᵥ x)
  rw [mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]

lemma gamma_diagonal (r : ι → ℚ) {f} (hf : f ∈ gamma (Width.diag r))
    {motive : ((ι → P) → K0) → Prop}
    (prod : ∀ g : ι → P → K0, (∀ i, g i ∈ unary (r i)) →
      ∀ c : K0, motive (fun x => c * ∏ i, g i (x i)))
    (add : ∀ a b, motive a → motive b → motive (a+b)) : motive f := by
  classical
  rw [← Width.pull_one (Width.diag r)] at hf
  exact gamma_diag_induction _ 1 (by simp) (by simp) r hf
    (by simpa using prod) add

def boxWidth (p : ι → n → P) (d : ι → ℕ) : Width n :=
  ∑ i, d i • Width.sq (p i)

section

omit [Division] [TorsionData] [TorsionLaws] [Division.Laws] [Fintype n]

lemma boxWidth_axes [DecidableEq ι] (d : ι → ℕ) :
    boxWidth (fun i => Pi.single i 1) d = Width.diag (fun i => d i) := by
  change _ = Width.diagLinear _
  have e : ∑ i, d i • (Pi.single i 1 : ι → ℚ) = (fun i => (d i : ℚ)) := by
    funext j
    simp [Pi.single_apply]
  rw [← e, map_sum]
  simp_rw [map_nsmul, Width.diagLinear_apply]
  simp [boxWidth, Width.sq_single_one]

lemma boxWidth_pull (p : ι → n → P) (d : ι → ℕ) :
    (Width.diag (fun i => d i)).pull (of p) = boxWidth p d := by
  classical
  rw [← boxWidth_axes]
  change Width.pullLinear ℚ _ _ = _
  simp only [boxWidth, map_sum, map_nsmul, Width.pullLinear_apply,
    Width.sq_pull]
  simp

@[simp] lemma boxWidth_zero (p : ι → n → P) : boxWidth p 0 = 0 := by simp [boxWidth]

lemma boxWidth_add (p : ι → n → P) (d e) :
    boxWidth p (d+e) = boxWidth p d + boxWidth p e := by
  simp [boxWidth, add_smul, Finset.sum_add_distrib]

@[simp] lemma boxWidth_single [DecidableEq ι] (p : ι → n → P) (i : ι) :
    boxWidth p (Pi.single i 1) = Width.sq (p i) := by
  simp [boxWidth, Pi.single_apply]

end

variable [Phases] [InfiniteLaws]

omit [Division.Laws] in
lemma thetaAlong_mem (p : n → P) (t : P) :
    thetaAlong p t ∈ gamma (Width.sq p) := by
  unfold thetaAlong; simpa using gamma_of_unary (thetaBar_mem t) p

/-- Peel off one factor from a chosen axis. -/
lemma gamma_peel [DecidableEq ι] {p : ι → n → P} (hp : LinearIndependent P p)
    (d : ι → ℕ) (i : ι)
    {motive : ((n → P) → K0) → Prop}
    (step : ∀ t, ∀ g ∈ gamma (boxWidth p d), motive (thetaAlong (p i) t * g))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    {f} (hf : f ∈ gamma (boxWidth p (d + Pi.single i 1))) :
    motive f := by
  obtain ⟨q,he⟩ := rows_split p hp
  rw [← boxWidth_pull] at hf
  obtain ⟨f',hf',rfl⟩ := gamma_of_split _ _ he _ hf
  refine gamma_diagonal _ hf' (motive := fun g => motive (fun x => g (of p *ᵥ x)))
    ?_ (fun _ _ ha hb => add _ _ ha hb)
  intro g hg
  let h (y : ι → P) := ∏ j ∈ Finset.univ.erase i, g j (y j)
  let F (c : K0) (v : P → K0) (y : ι → P) := c * (v (y i) * h y)
  have mem (c) (v) (hv : v ∈ unary (d i)) :
      (fun x => F c v (of p *ᵥ x)) ∈ gamma (boxWidth p d) := by
    rw [← boxWidth_pull]
    refine gamma_pull ?_ _
    let u := Function.update g i v
    have hv' := gamma_diag (fun j => d j) (g := u) (by
      intro j
      by_cases e : j = i
      · subst j; simpa [u]
      · simpa [u,e] using hg j)
    have e : F c v = c • (fun y => ∏ j, u j (y j)) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      dsimp only [F,h]
      rw [show u i = v by simp [u]]
      rw [Finset.prod_congr (g := fun j => u j (y j)) rfl (fun j hj => by
        simp [u, (Finset.mem_erase.mp hj).1])]
    rw [e]
    exact (gamma _).smul_mem _ hv'
  have main (v) (hv : v ∈ unary (Fintype.card (Option (Fin (d i))))) :
      ∀ c, motive (fun x => F c v (of p *ᵥ x)) := by
    rw [unary_span] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨t,rfl⟩ := hv
      let w := ∏ j, thetaBar (t (some j))
      have hw : w ∈ unary (d i) := by
        rw [show d i = Fintype.card (Fin (d i)) by simp, unary_span]
        exact Submodule.subset_span ⟨fun j => t (some j), rfl⟩
      intro c
      rw [Fintype.prod_option]
      convert step (t none) _ (mem c w hw) using 1
      funext x
      change c * ((thetaAlong _ _ x * _) * _) = _ * (c * (_ * _))
      rw [mul_assoc, mul_left_comm]
      rfl
    | zero =>
      intro c
      convert step 0 0 ((gamma _).zero_mem) using 1
      funext x
      simp [F]
    | add _ _ _ _ ih ih' =>
      intro c
      convert add _ _ (ih c) (ih' c) using 1
      funext x
      simp [F, add_mul, mul_add]
    | smul a _ _ ih =>
      intro c
      convert ih (c*a) using 1
      funext x
      simp [F,mul_assoc]
  intro c
  convert main (g i) (by simpa using hg i) c using 1
  funext x
  dsimp only [F,h]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

omit [Division] [TorsionData] [TorsionLaws] [Division.Laws] [Phases] [InfiniteLaws] in
@[elab_as_elim] lemma slots_induction [DecidableEq ι] {motive : (ι → ℕ) → Prop}
    (zero : motive 0)
    (step : ∀ d i, motive d → motive (d + Pi.single i 1))
    (d : ι → ℕ) : motive d := by
  suffices ∀ x, motive x → motive (x+d) by simpa using this 0 zero
  refine Pi.single_induction (fun d => ∀ x, motive x → motive (x+d)) d ?_ ?_ ?_
  · simp
  · intro a b ha hb x hx
    rw [← add_assoc]
    exact hb _ (ha x hx)
  · intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      intro x hx
      rw [Pi.single_add, ← add_assoc]
      exact step _ i (ih x hx)

end OAI.NumberTheory.Langlands.ED.Code
