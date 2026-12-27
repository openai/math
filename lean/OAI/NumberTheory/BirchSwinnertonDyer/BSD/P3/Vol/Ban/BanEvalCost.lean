module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Price estimates for evaluation

In particular, to estimate a map between two raw summands one can give an ambient
matrix inducing the map on the subspaces. Then one only pays for the matrix, not
either idempotent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban

open CategoryTheory BSD.Log BSD.Bound BSD.Probe
open scoped ENNReal

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {ι κ : Type*} {A B W : Ban 𝕜 P}

section Product


omit [P.Saturated] in
private theorem assemble {X : P.RAb} (a : X.Part) (p : ι → X.Part) (s : Finset ι)
    {U : P.C} (x : X U) (hx : a x) :
    cost (fun f => ∀ i ∈ s, p i (X.res f x)) ≤ ∑ i ∈ s, h a (p i) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact (cost_le (𝟙 _) (by simp)).trans (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hi' : (p i).cost x ≤ h a (p i) :=
      le_iSup_of_le U (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
    refine le_trans ?_ (add_le_add hi' le_rfl)
    refine cost_bind _ (fun f hf => le_trans ?_ (ih (X.res f x) (a.res f hx)))
    refine cost_mono (fun g hg j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl|h
    · simpa using (p j).res g hf
    simpa using hg j h

variable [Fintype ι] {C : ι → Ban 𝕜 P}

/-- Joint ball test price. -/
theorem ocost_le_family (f : A ⟶ B) (g : ∀ i, A ⟶ C i) (t : ℝ) (u : ι → ℝ)
    (cond : ∀ {U : P.C} (x : A.obj U), A.ball 1 x →
      (∀ i, (C i).ball (Real.exp (u i)) ((g i).hom x)) → B.ball (Real.exp t) (f.hom x)) :
    ocost f t ≤ ∑ i, ocost (g i) (u i) := by
  simp_rw [ocost_preimage]
  let p i := ((C i).ball (Real.exp (u i))).preimage (g i).hom
  refine iSup_le fun U => iSup_le fun x => iSup_le fun hx => ?_
  refine le_trans ?_ (assemble (A.ball 1) p Finset.univ x hx)
  exact cost_mono fun a ha => cond _ ((A.ball 1).res a hx) (fun i => ha i (Finset.mem_univ _))

end Product

variable {R S : Type*} [Ring R] [Ring S]
variable {ρ : R →+* End W} {W' : Ban 𝕜 P} {σ : S →+* End W'} {X Y : Raw R} {Z : Raw S}

theorem ocost_le_evalProj (f : A ⟶ (evalRaw ρ).obj X) (t : ℝ) :
    ocost f t ≤ ∑ i, ocost (f ≫ evalProj ρ X i) t :=
  ocost_le_family _ _ _ _ fun _ _ h => (evalRaw_mem_ball ..).mpr h

@[simp]
theorem ocost_evalProj (ρ : R →+* End W) (X : Raw R) (i) :
    ocost (evalProj ρ X i) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  exact fun _ _ hx => (evalRaw_mem_ball ..).mp hx i

theorem ocost_evalIncl (ρ : R →+* End W) (X : Raw R) (i) (t : ℝ) :
    ocost (evalIncl ρ X i) t ≤ ∑ j, ocost (ρ (X.proj j i)) t := by
  simpa using ocost_le_evalProj (evalIncl ρ X i) t

theorem ocost_evalProj_comp_le (ρ : R →+* End W) (X : Raw R) (i) (g : W ⟶ A) (t : ℝ) :
    ocost (evalProj ρ X i ≫ g) t ≤ ocost g t := by
  simpa using ocost_comp (evalProj ρ X i) g 0 t

theorem ocost_comp_evalProj_le (f : A ⟶ (evalRaw ρ).obj X) (i) (t : ℝ) :
    ocost (f ≫ evalProj ρ X i) t ≤ ocost f t := by
  simpa using ocost_comp f (evalProj ρ X i) t 0

theorem ocost_eval_entry (ρ : R →+* End W) (f : X ⟶ Y) (j i) (t u : ℝ) :
    ocost (ρ (f.matrix j i)) (t + u) ≤
      (∑ k, ocost (ρ (X.proj k i)) t) + ocost ((evalRaw ρ).map f) u := by
  rw [←evalIncl_map_proj]
  exact (ocost_comp ..).trans (add_le_add (ocost_evalIncl ..) (ocost_comp_evalProj_le ..))


theorem ocost_eval_matrix
    (f : (evalRaw ρ).obj X ⟶ (evalRaw σ).obj Z)
    (M : Z.shape → X.shape → (W ⟶ W'))
    (cond : ∀ j, f ≫ evalProj σ Z j = ∑ i, evalProj ρ X i ≫ M j i)
    (t : ℝ) :
    ocost f (t + ell (Fintype.card X.shape)) ≤ ∑ j, ∑ i, ocost (M j i) t := by
  refine (ocost_le_evalProj ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [cond j, ←Finset.card_univ]
  exact (ocost_sum_const ..).trans (Finset.sum_le_sum fun i _ => ocost_evalProj_comp_le ..)

theorem ocost_evalRaw (ρ : R →+* End W) (f : X ⟶ Y) (t : ℝ) :
    ocost ((evalRaw ρ).map f) (t + ell (Fintype.card X.shape)) ≤
      ∑ j, ∑ i, ocost (ρ (f.matrix j i)) t :=
  ocost_eval_matrix _ _ (evalRaw_map_proj ρ f) _

theorem evalRaw_map_proj_of_matrix (ρ : R →+* End W) (f : X ⟶ Y)
    (M : Matrix Y.shape X.shape R) (h : M * X.proj = f.matrix) (j) :
    (evalRaw ρ).map f ≫ evalProj ρ Y j =
      ∑ i, evalProj ρ X i ≫ ρ (M j i) := by
  refine (rawFrame ρ X).incl_ext (fun i => ?_)
  change evalIncl ρ X i ≫ _ = evalIncl ρ X i ≫ _
  rw [evalIncl_map_proj, ←h, Matrix.mul_apply, map_sum]
  simp only [map_mul, End.mul_def, Preadditive.comp_sum, evalIncl_proj_assoc]

theorem ocost_evalRaw_of_matrix (ρ : R →+* End W) (f : X ⟶ Y)
    (M : Matrix Y.shape X.shape R) (h : M * X.proj = f.matrix) (t : ℝ) :
    ocost ((evalRaw ρ).map f) (t + ell (Fintype.card X.shape)) ≤
      ∑ j, ∑ i, ocost (ρ (M j i)) t :=
  ocost_eval_matrix _ _ (evalRaw_map_proj_of_matrix ρ f M h) _

@[simp]
theorem ocost_evalIncl_free (ρ : R →+* End W) (m : BSD.Log.Shape) (i) :
    ocost (evalIncl ρ (Raw.free R m) i) 0 = 0 := by
  refine nonpos_iff_eq_zero.mp ((ocost_evalIncl ..).trans (Finset.sum_nonpos fun j _ => ?_))
  change ocost (ρ ((1 : Matrix m m R) j i)) 0 ≤ 0
  rw [Matrix.one_apply]
  split
  · rw [map_one]; exact (ocost_id W le_rfl).le
  · rw [map_zero]; exact (ocost_zero _).le

/-- For endomorphisms of the unit object, price as a raw scalar matrix is exactly
the same as scalar price via the ring map. -/
theorem ocost_eval_unit (ρ : R →+* End W) (f : Raw.unit R ⟶ Raw.unit R) (t : ℝ) :
    ocost ((evalRaw ρ).map f) t = ocost (ρ (f.matrix () ())) t := by
  let p := evalProj ρ (Raw.unit R) ()
  let i := evalIncl ρ (Raw.unit R) ()
  have e : p ≫ i = 𝟙 _ := (rawFrame ρ _).unitIso.hom_inv_id
  have h : i ≫ (evalRaw ρ).map f ≫ p = ρ (f.matrix () ()) :=
    evalIncl_map_proj ..
  have z : ocost i 0 = 0 := ocost_evalIncl_free ..
  apply le_antisymm
  · have h' : p ≫ ρ (f.matrix () ()) ≫ i = (evalRaw ρ).map f := by
      rw [←h,Category.assoc,Category.assoc,e,Category.comp_id,←Category.assoc,e,Category.id_comp]
    rw [←h']
    refine (ocost_evalProj_comp_le ..).trans ?_
    simpa [z] using ocost_comp (ρ (f.matrix () ())) i t 0
  · rw [←h]
    have k := ocost_comp i ((evalRaw ρ).map f ≫ p) 0 t
    rw [z,zero_add,zero_add] at k
    exact k.trans (ocost_comp_evalProj_le ..)

theorem ocost_eval_scalar (ρ : R →+* End W) (r : R) (t : ℝ) :
    ocost ((evalRaw ρ).map (Raw.scalar R r)) t = ocost (ρ r) t :=
  ocost_eval_unit ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban
